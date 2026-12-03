// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The memory a multi-module check keeps. Checks a file's import closure as
// `g17 check --summary` does, sampling the live heap after a full collection
// every N modules, and then reports what the kernel still holds by kind:
// tactic traces, proofs held by admission events, the declaration cache with
// the instance answers and interned syntax nodes, and the rest (statements,
// surface environment, prepared tables).
//
//   node --expose-gc --max-old-space-size=12288 scripts/benchmark-check-memory.ts \
//     [--keep] [--every N] [--module-root dir]... File.g17
//
// Without --keep each module's proofs are released once it is checked, as a
// streamed check does (CheckedProofRelease); with --keep nothing is.

import { resolve } from "node:path";
import { CheckedProofRelease } from "../src/check-stream.ts";
import { loadModuleGraph } from "../src/module-loader.ts";
import { releaseCheckedTheorems } from "../src/surface.ts";
import { createSetTheoryKernel } from "../src/zfg.ts";

const gc = (globalThis as { gc?: () => void }).gc;
if (!gc) throw new Error("run with node --expose-gc");
const args = process.argv.slice(2);
const roots = [resolve("lib")];
let keep = false;
let every = 50;
let entry: string | undefined;
for (let index = 0; index < args.length; index += 1) {
  const arg = args[index]!;
  if (arg === "--keep") keep = true;
  else if (arg === "--every") every = Number(args[++index]);
  else if (arg === "--module-root") roots.unshift(resolve(args[++index]!));
  else entry = arg;
}
if (!entry) throw new Error("usage: benchmark-check-memory.ts [--keep] [--every N] [--module-root dir]... File.g17");

const megabytes = (bytes: number): number => Math.round(bytes / 2 ** 20);
const live = (): number => { gc(); return process.memoryUsage().heapUsed; };
const kernel = createSetTheoryKernel({ profile: "ZFG" });
const start = performance.now();
const samples: { modules: number; seconds: number; liveMB: number; module?: string }[] = [];
let peak = live();
let count = 0;
const release = keep ? undefined : new CheckedProofRelease(kernel, { keep: () => false, record: false, audit: false });
const checked = loadModuleGraph(kernel, [entry], roots, {
  afterModule: (current, module) => {
    release?.afterModule(current, module);
    count += 1;
    if (count % every !== 0) return;
    const used = live();
    peak = Math.max(peak, used);
    samples.push({ modules: count, seconds: Math.round((performance.now() - start) / 1000), liveMB: megabytes(used), ...(module.module ? { module: module.module } : {}) });
  },
});
const seconds = Math.round((performance.now() - start) / 1000);
const total = live();
peak = Math.max(peak, total);

// What the kernel holds at the end, by kind; each step frees what the earlier
// steps left reachable only through it.
const retained: Record<string, number> = {};
const measure = (label: string, drop: () => void): void => {
  const before = live();
  drop();
  retained[label] = megabytes(before - live());
};
measure("tacticTraces", () => kernel.theoremTacticTraces.clear());
measure("theoremProofs", () => kernel.theoremProofs.clear());
measure("admissionEventProofs", () => kernel.releaseTheoremProofs([...kernel.theorems.keys()]));
measure("declarationCacheAndInternedNodes", () => releaseCheckedTheorems(kernel, []));
retained.rest = megabytes(live());

console.log(JSON.stringify({
  entry, release: !keep, modules: checked.length, seconds, peakLiveMB: megabytes(peak), finalLiveMB: megabytes(total), retainedMB: retained, samples,
}, null, 2));
