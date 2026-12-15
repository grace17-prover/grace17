// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// A streamed check releases each module's proofs once it is checked
// (CheckedProofRelease): the records, the audits through released
// theorems, and the environment digest are those of a check that keeps
// every proof, and the released proofs are gone from the kernel.

import test from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { app, clearInternedNodes, termCanonical, termEquals, v } from "../src/ast.ts";
import { auditTheoremAxioms } from "../src/axiom-audit.ts";
import { CheckedProofRelease, checkStreamRecords } from "../src/check-stream.ts";
import { checkContinuing } from "../src/continued-check.ts";
import type { Kernel } from "../src/kernel.ts";
import { loadModuleGraph, type LoadedModule } from "../src/module-loader.ts";
import { createSetTheoryKernel } from "../src/zfg.ts";

// A admits a theorem and proves one with excluded middle; B cites both;
// C fails a theorem; D imports C and is skipped; E cites B, which cites A.
function workspace(): { directory: string; files: string[] } {
  const directory = mkdtempSync(join(tmpdir(), "g17-release-"));
  const write = (name: string, body: string): string => {
    const file = join(directory, `${name}.g17`);
    writeFileSync(file, body);
    return file;
  };
  const files = [
    write("A", "module A\n\ntheorem a.refl (x : Set)\n  shows x = x\nproof\n  rfl\n\n" +
      "theorem a.open (x : Set)\n  shows x = x\nproof\n  sorry\n"),
    write("B", "module B\nimport A\n\ntheorem b.uses (x : Set)\n  shows x = x\nproof\n  exact a.open\n\n" +
      "theorem b.refl (x : Set)\n  shows x = x\nproof\n  exact a.refl\n"),
    write("C", "module C\nimport B\n\ntheorem c.broken (x : Set)\n  shows x = x\nproof\n  exact nonsense\n"),
    write("D", "module D\nimport C\n\ntheorem d.refl (x : Set)\n  shows x = x\nproof\n  rfl\n"),
    write("E", "module E\nimport B\n\ntheorem e.uses (x : Set)\n  shows x = x\nproof\n  exact b.uses\n"),
  ];
  return { directory, files };
}

interface Run { readonly kernel: Kernel; readonly records: unknown[]; readonly checked: readonly LoadedModule[] }

function run(files: readonly string[], entries: readonly string[], roots: readonly string[], options: {
  readonly summary: boolean; readonly release: boolean; readonly continuing: boolean;
}): Run {
  let kernel = createSetTheoryKernel({ profile: "ZFG" });
  const entrySet = new Set(entries);
  const release = options.release ? new CheckedProofRelease(kernel, {
    keep: item => !options.summary && entrySet.has(item.file), record: !options.summary, audit: !options.summary,
  }) : undefined;
  const hook = release ? { afterModule: release.afterModule } : {};
  let checked: readonly LoadedModule[];
  let continued;
  if (options.continuing) {
    continued = checkContinuing(kernel, files.map(file => ({ file })), roots, undefined, hook);
    kernel = continued.kernel;
    checked = continued.loaded;
  } else checked = loadModuleGraph(kernel, files, roots, hook);
  const checkedKernel = kernel;
  const records = [...checkStreamRecords({
    kernel, checked, entries, roots, summary: options.summary, states: true, started: performance.now(),
    ...(continued ? { continued } : {}),
    sources: entries.map(name => ({ name, source: readFileSync(name, "utf8") })),
    audit: name => auditTheoremAxioms(checkedKernel, name),
  })].map(({ milliseconds: _milliseconds, ...record }) => record);
  return { kernel, records, checked };
}

test("a streamed check that releases proofs reports what one that keeps them does", () => {
  const { directory, files } = workspace();
  try {
    const roots = [directory];
    for (const continuing of [false, true]) {
      const given = continuing ? files : files.slice(0, 2);
      for (const summary of [true, false]) {
        // Only B is an entry: A is checked as its import, and released.
        const entries = [files[1]!];
        const kept = run(given, entries, roots, { summary, release: false, continuing });
        const released = run(given, entries, roots, { summary, release: true, continuing });
        assert.deepEqual(released.records, kept.records, `continuing ${continuing}, summary ${summary}`);
        assert.equal(released.kernel.digest(), kept.kernel.digest());
        assert.ok(kept.kernel.theoremProofs.has("A.a.refl"));
        assert.ok(!released.kernel.theoremProofs.has("A.a.refl") && !released.kernel.theoremTacticTraces.has("A.a.refl"));
        assert.ok(released.kernel.theorems.has("A.a.refl"));
        // The entry's theorems are kept for rendering unless only the summary is asked for.
        assert.equal(released.kernel.theoremProofs.has("B.b.refl"), !summary);
        // An audit through a released theorem is the audit through its
        // proof; a summary renders no theorem and audits none.
        if (!summary) {
          for (const name of ["B.b.uses", "B.b.refl"]) {
            assert.deepEqual(auditTheoremAxioms(released.kernel, name), auditTheoremAxioms(kept.kernel, name));
          }
          const audit = auditTheoremAxioms(released.kernel, "B.b.uses");
          assert.ok(audit.hereditary.some(name => name.includes("a.open")), JSON.stringify(audit.hereditary));
        }
      }
    }
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("the dependencies of a rendered theorem reach through released theorems that cite released theorems", () => {
  const { directory, files } = workspace();
  try {
    const roots = [directory];
    const entries = [files[4]!];
    for (const continuing of [false, true]) {
      const given = continuing ? files : [files[0]!, files[1]!, files[4]!];
      const kept = run(given, entries, roots, { summary: false, release: false, continuing });
      const released = run(given, entries, roots, { summary: false, release: true, continuing });
      assert.deepEqual(released.records, kept.records, `continuing ${continuing}`);
      assert.ok(!released.kernel.theoremProofs.has("B.b.uses") && !released.kernel.theoremProofs.has("A.a.open"));
      // E rests on A's admission through B, as its record says.
      const module = released.records.find(record => (record as { file?: string }).file === files[4]) as {
        theorems: { name: string; dependencies: { axioms: string[]; theorems: string[] } }[];
      };
      const theorem = module.theorems.find(item => item.name === "E.e.uses")!;
      assert.ok(theorem.dependencies.axioms.some(name => name.includes("a.open")), JSON.stringify(theorem.dependencies));
      assert.deepEqual(theorem.dependencies.theorems, ["A.a.open", "B.b.uses"]);
      assert.deepEqual(auditTheoremAxioms(released.kernel, "E.e.uses"), auditTheoremAxioms(kept.kernel, "E.e.uses"));
    }
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("a released theorem's admission event no longer carries its proof", () => {
  const { directory, files } = workspace();
  try {
    const { kernel } = run(files.slice(0, 2), [files[1]!], [directory], { summary: true, release: true, continuing: false });
    const events = kernel.admissionEventsSince({ eventCount: 0, environment: "" });
    const event = events.find(item => item.operation === "addTheorem" && item.payload.name === "A.a.refl");
    assert.ok(event);
    assert.ok(!("proof" in event.payload));
    assert.ok("statement" in event.payload);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("clearing the interned nodes keeps built nodes valid and builds equal ones afresh", () => {
  const before = app("f", v("x"));
  assert.equal(app("f", v("x")), before);
  clearInternedNodes();
  const after = app("f", v("x"));
  assert.notEqual(after, before);
  assert.ok(termEquals(after, before));
  assert.equal(termCanonical(after), termCanonical(before));
  assert.equal(app("f", v("x")), after);
});
