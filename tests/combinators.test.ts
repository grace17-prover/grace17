// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The tactic combinators t <;> u, try t, and all_goals t, induction xs <;> t,
// and simp [*].

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, body: string) =>
  checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\nimport Grace.Core.List\nimport Grace.Cumulus.Int\n${body}` }]);

test("induction xs <;> simp [defs, *] proves a list law in one line", () => {
  const result = check("InductionChain", `
def app {A : Set} (xs ys : List(A)) -> List(A)
  | [], ys => ys
  | x :: tail, ys => x :: app(tail, ys)

theorem app.nil {A : Set} (xs : List(A))
  shows app(xs, []) = xs
proof
  induction xs <;> simp [app, *]
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("t <;> u runs u on every goal t leaves, all_goals on every goal, and try forgives a failure", () => {
  const result = check("Combinators", `
theorem chained (a b : Nat)
  requires h : a ≤ b
  shows a ≤ b + 1 ∧ a ≤ b + 2
proof
  constructor <;> omega

theorem every (a b : Nat)
  requires h : a ≤ b
  shows a ≤ b + 1 ∧ a ≤ b + 2
proof
  constructor
  all_goals omega

theorem forgiven (a : Nat)
  shows a + 0 = a
proof
  try linarith
  try omega
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("a step after try still fails when the goal is not proved", () => {
  assert.throws(() => check("TryLeaves", `
theorem open (a : Nat)
  shows a = a + 1
proof
  try omega
`), /1 goal remains; next is a = a \+ 1/u);
});
