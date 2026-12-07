// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The line-per-module form of `g17 check --json-lines` and the compact
// `--summary` content (docs/machine-interface.md). Records are produced one
// module at a time and written as they are produced, so the memory the
// output takes is that of one module's records, whatever the size of the
// workspace.

import { once } from "node:events";
import type { Kernel } from "./kernel.ts";
import type { ContinuedCheck } from "./continued-check.ts";
import type { LoadedModule } from "./module-source-loader.ts";
import {
  admittedTheorems, MACHINE_PROTOCOL_VERSION, machineCheckFailure, presentFile, presentTheorem,
  shadowedPropertyWarnings, sorryDiagnostic, withoutProofStates,
} from "./machine-interface.ts";
import { checkedModuleRenderer, shadowedProperties, workbenchFileSummary, type WorkbenchFile } from "./workbench.ts";
import { theoremFacts } from "./axiom-audit.ts";
import { theoremCitations } from "./export.ts";
import { attachReleasedTheorems, type ReleasedTheorem } from "./released-proofs.ts";
import { releaseCheckedTheorems } from "./surface.ts";

/**
 * Write each record as one line of JSON, waiting for the stream to drain
 * whenever it reports a full buffer: a record is turned into text only when
 * the previous ones have been taken, and is garbage once written.
 */
export async function writeJsonLines(stream: NodeJS.WritableStream, records: Iterable<unknown>): Promise<void> {
  for (const record of records) {
    if (!stream.write(`${JSON.stringify(record)}\n`)) await once(stream, "drain");
  }
}

/**
 * What a streamed check keeps of each module once it is checked. Its
 * records are rendered after the whole closure is checked, and they read a
 * module's proofs and tactic traces only to render that module's theorems:
 * with `--summary` no module's, and otherwise only the entries'. The proofs
 * and traces of every other module are released as soon as it is checked
 * (Kernel.releaseTheoremProofs), so the memory of a check is that of the
 * module being checked, the statements its imports export, and what is
 * rendered, rather than every proof of the closure. When theorems are
 * rendered, a released theorem keeps what its proof cites, and with audits
 * its audit facts (src/released-proofs.ts), so the dependencies and audits
 * of the rendered theorems are those the released proofs would give.
 */
export class CheckedProofRelease {
  private readonly released = new Map<string, ReleasedTheorem>();
  /** How many of the kernel's theorems were admitted before the module being checked. */
  private position: number;
  private readonly options: CheckedProofReleaseOptions;
  constructor(kernel: Kernel, options: CheckedProofReleaseOptions) {
    this.position = kernel.theorems.size;
    this.options = options;
  }

  /**
   * After a module is checked into `kernel`: release the theorems admitted
   * since the previous module, unless the module is kept. A continued check
   * calls it for the modules it keeps only, each in the fork of the kernel
   * that holds the previous one, so the theorems since the position are
   * the module's own.
   */
  readonly afterModule = (kernel: Kernel, module: LoadedModule): void => {
    const names: string[] = [];
    let index = 0;
    for (const name of kernel.theorems.keys()) if (index++ >= this.position) names.push(name);
    this.position = kernel.theorems.size;
    if (this.options.record) attachReleasedTheorems(kernel, this.released);
    if (this.options.keep(module)) return;
    if (this.options.record) {
      for (const name of names) {
        if (!kernel.theoremProofs.has(name)) continue;
        this.released.set(name, { ...theoremCitations(kernel, name), ...(this.options.audit ? { audit: theoremFacts(kernel, name) } : {}) });
      }
    }
    releaseCheckedTheorems(kernel, names);
  };
}

export interface CheckedProofReleaseOptions {
  /** Whether a module's proofs are kept, because its theorems are rendered. */
  readonly keep: (module: LoadedModule) => boolean;
  /** Whether a released theorem keeps what its proof cites, for the dependencies of rendered theorems. */
  readonly record: boolean;
  /** Whether a released theorem keeps its audit facts too. */
  readonly audit: boolean;
}

export interface CheckStreamInput {
  readonly kernel: Kernel;
  /** The modules the check loaded, dependencies before dependents. */
  readonly checked: readonly LoadedModule[];
  /** The entry files, resolved: their theorems are reported, the other modules are context. */
  readonly entries: readonly string[];
  readonly sources: readonly WorkbenchFile[];
  readonly roots: readonly string[];
  readonly continued?: ContinuedCheck;
  /** Module, file, theorem names, and admitted theorems alone, without rendering a theorem. */
  readonly summary: boolean;
  /** The proof states of the theorems that did not fail. */
  readonly states: boolean;
  readonly audit?: (theorem: string) => unknown;
  readonly started: number;
}

/** The names of a loaded module's theorems that have a `sorry` of their own, in order. */
function admittedNames(item: LoadedModule): string[] {
  return [...new Set(item.sorries.map(sorry => sorry.theorem))];
}

/**
 * The records of a check, in order: one `module` record per loaded module,
 * one `failure` record per failure, one `skippedAfterFailure` and one
 * `skipped` record per such module, and a final `summary` record. A module
 * record carries that module's entries of the single-object result's
 * arrays under the same names; with `summary`, only its theorem names and
 * the names of its admitted theorems.
 */
export function* checkStreamRecords(input: CheckStreamInput): Generator<Record<string, unknown>> {
  const { kernel, checked, continued } = input;
  const entries = new Set(input.entries);
  const failures = continued?.failures ?? [];
  const skipped = continued?.skipped ?? [];
  const skippedAfterFailure = continued?.skippedAfterFailure ?? [];
  const where = (item: { readonly module?: string; readonly file: string }) => ({ ...(item.module ? { module: item.module } : {}), file: item.file });
  let theoremCount = 0;
  let admittedCount = 0;
  if (input.summary) {
    for (const item of checked) {
      const admitted = admittedNames(item);
      if (entries.has(item.file)) { theoremCount += item.theorems.length; admittedCount += admitted.length; }
      yield { type: "module", ...where(item), status: entries.has(item.file) ? "checked" : "context", theorems: item.theorems, admitted };
    }
  } else {
    const renderer = checkedModuleRenderer(kernel, checked, input.sources, {
      includeKernelDetails: false, includeDependencies: true, includeReports: true, moduleRoots: input.roots, includeProofStates: input.states,
    });
    for (const item of checked) {
      const record = renderer.loadedRecord(item);
      if (!entries.has(item.file)) {
        yield { type: "module", ...where(item), status: "context", checked: [record] };
        continue;
      }
      const rendered = renderer.theorems(item);
      const theorems = rendered.map(theorem => presentTheorem(theorem, input.audit ? { audit: input.audit } : {}));
      const admitted = admittedTheorems(theorems);
      const sorries = renderer.sorries.filter(sorry => sorry.file === item.file);
      theoremCount += theorems.length;
      admittedCount += admitted.length;
      yield {
        type: "module", ...where(item), status: "checked",
        files: [presentFile(workbenchFileSummary(item.file, item, rendered), theorems, item.module, true)],
        checked: [record],
        theorems,
        admitted,
        sorries,
        evaluations: item.evaluations.map(evaluation => ({ file: item.file, ...evaluation })),
        diagnostics: [...sorries.map(sorryDiagnostic), ...shadowedPropertyWarnings(shadowedProperties(kernel, [item]))],
      };
    }
  }
  for (const item of failures) {
    const failed = machineCheckFailure(item.error, [{ name: item.file, source: item.source }], input.roots);
    const diagnostic = failed.diagnostics[0]!;
    yield input.summary ? { type: "failure", module: item.module, file: item.file, ...diagnostic } : {
      type: "failure", module: item.module, file: item.file, ...diagnostic,
      theorems: input.states ? failed.theorems : withoutProofStates(failed.theorems),
      admitted: failed.admitted,
      diagnostics: failed.diagnostics,
    };
  }
  for (const item of skippedAfterFailure) yield { type: "skippedAfterFailure", ...item };
  for (const item of skipped) yield { type: "skipped", ...item };
  yield {
    type: "summary",
    ok: failures.length === 0, version: MACHINE_PROTOCOL_VERSION, operation: "check",
    status: failures.length ? "failed" : "checked",
    foundation: kernel.foundationReport(),
    ...(input.summary ? {} : { digest: kernel.digest() }),
    modules: checked.length,
    failedModules: new Set(failures.map(item => item.module)).size,
    skippedModules: skipped.length,
    theorems: theoremCount,
    admittedTheorems: admittedCount,
    milliseconds: Number((performance.now() - input.started).toFixed(3)),
  };
}

/**
 * The single-object `--summary` result from the records: `checked` holds
 * the module records, `failures`, `skipped`, and `skippedAfterFailure` the
 * others, beside the summary's fields.
 */
export function checkSummaryObject(records: Iterable<Record<string, unknown>>): Record<string, unknown> {
  const lists: Record<string, Record<string, unknown>[]> = { checked: [], failures: [], skippedAfterFailure: [], skipped: [] };
  const key: Record<string, string> = { module: "checked", failure: "failures", skippedAfterFailure: "skippedAfterFailure", skipped: "skipped" };
  let summary: Record<string, unknown> = {};
  for (const { type, ...record } of records) {
    if (type === "summary") summary = record;
    else lists[key[type as string]!]!.push(record);
  }
  const { milliseconds, ...rest } = summary;
  return { ...rest, ...lists, milliseconds };
}

/**
 * The records of a check that stopped at a failure without `--continue`:
 * the failure, as its single-object form carries it, and a summary.
 */
export function* checkFailureRecords(failure: Record<string, unknown>, failed: ReturnType<typeof machineCheckFailure>, options: {
  readonly summary: boolean; readonly states: boolean; readonly started: number;
}): Generator<Record<string, unknown>> {
  const diagnostic = failed.diagnostics[0];
  yield options.summary ? { type: "failure", ...diagnostic } : {
    type: "failure", ...diagnostic,
    theorems: options.states ? failed.theorems : withoutProofStates(failed.theorems),
    admitted: failed.admitted,
    diagnostics: failed.diagnostics,
  };
  yield {
    type: "summary", ok: false, version: MACHINE_PROTOCOL_VERSION, operation: "check", status: "failed",
    kind: failure.kind, message: failure.message,
    milliseconds: Number((performance.now() - options.started).toFixed(3)),
  };
}
