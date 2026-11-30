// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The dependencies of a proof are collected over its DAG. A tactic proof
// shares subproofs, so a proof whose tree is exponentially large can be
// small; a check whose workspace holds an admission collects every
// theorem's dependencies to report the dependent ones, and must do so in
// time linear in the DAG. When exact fails, the message names where the
// established formula and the goal first differ.

import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const project = fileURLToPath(new URL("..", import.meta.url));

// Each step cites the previous fact twice, so the proof of chain is a DAG
// of about 50 nodes whose tree has 2⁵⁰ leaves.
const steps = 50;
const shared = [
  "module Shared",
  "",
  "theorem twice (x A : Set)",
  "  requires first : x ∈ A",
  "  requires second : x ∈ A",
  "  shows x ∈ A",
  "proof",
  "  exact first",
  "",
  "theorem chain (x A : Set)",
  "  requires h0 : x ∈ A",
  "  shows x ∈ A",
  "proof",
  ...Array.from({ length: steps }, (_, index) => `  have h${index + 1} := twice with h${index}, h${index}`),
  `  exact h${steps}`,
  "",
].join("\n");

// The importing module cites chain and holds an admission, which turns on
// the collection of dependencies.
const user = `module User
import Shared

theorem downstream (x A : Set)
  requires h : x ∈ A
  shows x ∈ A
proof
  exact chain with h

theorem unfinished (x A : Set)
  requires h : x ∈ A
  shows x ∈ A
proof
  sorry
`;

test("the dependencies of a proof with shared subproofs are collected in time linear in its DAG", () => {
  const directory = mkdtempSync(join(tmpdir(), "g17-proof-dependencies-"));
  try {
    writeFileSync(join(directory, "Shared.g17"), shared);
    writeFileSync(join(directory, "User.g17"), user);
    const started = performance.now();
    const run = spawnSync(process.execPath,
      ["--disable-warning=ExperimentalWarning", join(project, "bin", "g17.ts"), "check", "--json",
        "--module-root", directory, join(directory, "User.g17")],
      { cwd: project, encoding: "utf8", timeout: 30_000, maxBuffer: 64 * 1024 * 1024 });
    const elapsed = performance.now() - started;
    assert.equal(run.signal, null, `the check did not finish within 30 seconds (${elapsed.toFixed(0)} ms)`);
    const result = JSON.parse(run.stdout) as {
      theorems: { name: string; status: string; dependencies?: { theorems: string[] } }[];
    };
    const statuses = Object.fromEntries(result.theorems.map(item => [item.name, item.status]));
    assert.equal(statuses["User.downstream"], "proved");
    assert.equal(statuses["User.unfinished"], "admitted");
    const downstream = result.theorems.find(item => item.name === "User.downstream")!;
    assert.deepEqual(downstream.dependencies?.theorems.filter(name => name.startsWith("Shared.")),
      ["Shared.chain", "Shared.twice"]);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});

test("exact whose proof establishes another formula names the first subterm where they differ", () => {
  const directory = mkdtempSync(join(tmpdir(), "g17-exact-difference-"));
  try {
    writeFileSync(join(directory, "Differ.g17"), `module Differ

theorem differ (x A B C : Set)
  requires h : x ∈ {A, {C, x}}
  shows x ∈ {A, {B, x}}
proof
  exact h
`);
    const run = spawnSync(process.execPath,
      ["--disable-warning=ExperimentalWarning", join(project, "bin", "g17.ts"), "check", join(directory, "Differ.g17")],
      { cwd: project, encoding: "utf8", timeout: 30_000 });
    assert.equal(run.signal, null);
    assert.notEqual(run.status, 0);
    assert.match(run.stdout + run.stderr,
      /proof establishes x ∈ \{A, \{C, x\}\}, but the goal is x ∈ \{A, \{B, x\}\}; they first differ at C, where the goal has B/);
  } finally {
    rmSync(directory, { recursive: true, force: true });
  }
});
