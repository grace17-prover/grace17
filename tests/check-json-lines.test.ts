// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// `g17 check --json-lines`, one line per module, and `--summary`, the
// compact content a status report reads: the lines join to the single
// object, and scripts/blueprint-status.ts reads them and fails loudly when
// its check dies.

import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";

const project = resolve(import.meta.dirname, "..");

function g17(...args: string[]) {
  return spawnSync(process.execPath, ["--disable-warning=ExperimentalWarning", join(project, "bin", "g17.ts"), ...args], { cwd: project, encoding: "utf8" });
}

type Line = Record<string, unknown> & { type: string };
const lines = (text: string): Line[] => text.trim().split("\n").map(line => JSON.parse(line) as Line);

// A admits a theorem, B fails one, C imports B and is skipped, D cites A's admission.
function workspace(): { directory: string; files: string[] } {
  const directory = mkdtempSync(join(tmpdir(), "g17-lines-"));
  const write = (name: string, body: string): string => {
    const file = join(directory, `${name}.g17`);
    writeFileSync(file, body);
    return file;
  };
  const files = [
    write("A", "module A\n\ntheorem a.refl (x : Set)\n  shows x = x\nproof\n  rfl\n\ntheorem a.open (x : Set)\n  shows x = x\nproof\n  sorry\n"),
    write("B", "module B\nimport A\n\ntheorem b.good (x : Set)\n  shows x = x\nproof\n  rfl\n\ntheorem b.broken (x : Set)\n  shows x = x\nproof\n  exact nonsense\n"),
    write("C", "module C\nimport B\n\ntheorem c.refl (x : Set)\n  shows x = x\nproof\n  rfl\n"),
    write("D", "module D\nimport A\n\ntheorem d.uses (x : Set)\n  shows x = x\nproof\n  exact a.open\n"),
  ];
  return { directory, files };
}

test("check --json-lines writes one line per module whose arrays join to the single object", () => {
  const { directory, files } = workspace();
  try {
    for (const states of [[], ["--no-states"]]) {
      const single = g17("check", "--json", "--continue", ...states, "--module-root", directory, ...files);
      const streamed = g17("check", "--json-lines", "--continue", ...states, "--module-root", directory, ...files);
      assert.equal(single.status, 1, single.stderr);
      assert.equal(streamed.status, 1, streamed.stderr);
      assert.equal(streamed.stderr, "");
      const one = JSON.parse(single.stdout);
      const records = lines(streamed.stdout);
      assert.deepEqual(records.map(item => item.type), ["module", "module", "failure", "skipped", "summary"]);
      const modules = records.filter(item => item.type === "module");
      const failures = records.filter(item => item.type === "failure");
      const joined = (key: string): unknown[] => modules.flatMap(item => (item[key] as unknown[] | undefined) ?? []);
      assert.deepEqual(joined("checked"), one.checked);
      assert.deepEqual([...joined("theorems"), ...failures.flatMap(item => item.theorems as unknown[])], one.theorems);
      assert.deepEqual([...joined("admitted"), ...failures.flatMap(item => item.admitted as unknown[])], one.admitted);
      assert.deepEqual(joined("sorries"), one.sorries);
      assert.deepEqual(joined("files"), one.files.filter((file: { status: string }) => file.status === "checked"));
      assert.deepEqual(failures.map(({ type: _type, theorems: _theorems, admitted: _admitted, diagnostics: _diagnostics, ...rest }) => rest), one.failures);
      assert.deepEqual(records.filter(item => item.type === "skipped").map(({ type: _type, ...rest }) => rest), one.skipped);
      const summary = records.at(-1)!;
      assert.equal(summary.ok, false);
      assert.equal(summary.status, "failed");
      assert.equal(summary.digest, one.digest);
      assert.deepEqual([summary.modules, summary.failedModules, summary.skippedModules, summary.theorems, summary.admittedTheorems], [2, 1, 1, 3, 1]);
      // Without states a checked theorem has neither `initial` nor `steps`; the failed one keeps its partial trace.
      const checkedTheorem = joined("theorems")[0] as Record<string, unknown>;
      assert.equal("steps" in checkedTheorem, states.length === 0);
      assert.ok(Array.isArray((failures[0]!.theorems as { status: string; steps?: unknown[] }[]).find(theorem => theorem.status === "failed")?.steps));
    }
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("check --summary gives module, file, theorem names, admitted theorems, and failures, as lines or one object", () => {
  const { directory, files } = workspace();
  try {
    const streamed = g17("check", "--json-lines", "--summary", "--continue", "--module-root", directory, ...files);
    assert.equal(streamed.status, 1, streamed.stderr);
    const records = lines(streamed.stdout);
    assert.deepEqual(records.filter(item => item.type === "module").map(({ file: _file, ...rest }) => rest), [
      { type: "module", module: "A", status: "checked", theorems: ["A.a.refl", "A.a.open"], admitted: ["A.a.open"] },
      { type: "module", module: "D", status: "checked", theorems: ["D.d.uses"], admitted: [] },
    ]);
    const failure = records.find(item => item.type === "failure")!;
    assert.deepEqual([failure.module, failure.file, failure.line, failure.theorem], ["B", files[1], 12, "B.b.broken"]);
    assert.ok(!("theorems" in failure));
    assert.ok(!("digest" in records.at(-1)!));
    const single = g17("check", "--json", "--summary", "--continue", "--module-root", directory, ...files);
    assert.equal(single.status, 1, single.stderr);
    const one = JSON.parse(single.stdout);
    assert.deepEqual(one.checked, records.filter(item => item.type === "module").map(({ type: _type, ...rest }) => rest));
    assert.deepEqual(one.failures, [(({ type: _type, ...rest }) => rest)(failure)]);
    assert.deepEqual(one.skipped.map((item: { module: string }) => item.module), ["C"]);
    assert.equal(one.ok, false);
    // A check that stops without --continue ends its lines with a summary all the same.
    const stopped = lines(g17("check", "--json-lines", "--summary", "--module-root", directory, files[1]!).stdout);
    assert.deepEqual(stopped.map(item => item.type), ["failure", "summary"]);
    assert.equal(stopped[1]!.ok, false);
    // --summary is a content of the JSON output.
    const misuse = g17("check", "--summary", "--module-root", directory, files[0]!);
    assert.equal(misuse.status, 2);
    assert.match(misuse.stderr, /--summary .* takes --json or --json-lines/);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("blueprint-status reads the summary lines and fails loudly, writing nothing, when a batch's check dies", () => {
  const directory = mkdtempSync(join(tmpdir(), "g17-status-"));
  try {
    const blueprint = join(directory, "blueprints", "Toy");
    mkdirSync(join(blueprint, "Part"), { recursive: true });
    writeFileSync(join(blueprint, "Part", "A.g17"), "module Toy.Part.A\n\ntheorem a.refl (x : Set)\n  shows x = x\nproof\n  rfl\n\ntheorem a.open (x : Set)\n  shows x = x\nproof\n  sorry\n");
    writeFileSync(join(blueprint, "B.g17"), "module Toy.B\nimport Toy.Part.A\n\ntheorem b.refl (x : Set)\n  shows x = x\nproof\n  rfl\n");
    const readme = join(blueprint, "README.md");
    const original = "# Toy\n\n<!-- blueprint-status -->\n<!-- /blueprint-status -->\n";
    writeFileSync(readme, original);
    const status = (heap?: string) => spawnSync(process.execPath, ["--disable-warning=ExperimentalWarning", join(project, "scripts", "blueprint-status.ts"), "blueprints/Toy", "--write"], {
      cwd: directory, encoding: "utf8", env: { ...process.env, G17_STATUS_BATCHES: "2", ...(heap ? { G17_STATUS_HEAP: heap } : {}) },
    });
    // A heap far too small for the prelude: the check runs out of memory.
    const died = status("12");
    assert.equal(died.status, 2, died.stdout + died.stderr);
    assert.match(died.stderr, /the check of batch 1 of 2 .* (was killed by SIG[A-Z]+|exited with status \d+) and ended without its summary record/);
    assert.match(died.stderr, /nothing was written/);
    assert.equal(readFileSync(readme, "utf8"), original);
    const run = status();
    assert.equal(run.status, 0, run.stdout + run.stderr);
    assert.match(readFileSync(readme, "utf8"), /\| Toy\.B \| 1 \| 1 \| 0 \|\n\| Toy\.Part\.A \| 2 \| 1 \| 1 \|\n\| \*\*total\*\* \| \*\*3\*\* \| \*\*2\*\* \| \*\*1\*\* \|/);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});
