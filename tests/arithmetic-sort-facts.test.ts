// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The arithmetic tactics establish the sort of each atom themselves: an
// application such as abs(A), u(n), or a finite sum over a real sequence is
// placed in ℝ by the typing rules of the library, with the local facts
// their side conditions need, so no `have … ∈ ℝ by typecheck` line precedes
// linarith, ring, linear_combination, or arith. An atom no fact, binder, or
// typing rule places is named in the error.

import test from "node:test";
import assert from "node:assert/strict";
import { callMachineMethod } from "../src/index.ts";

interface CheckResult {
  status: string;
  theorems: { name: string; status: string }[];
  diagnostics: { severity: string; line: number; message: string }[];
}

function run(source: string): CheckResult {
  return callMachineMethod("check", {
    files: [{ name: "ArithmeticSortFacts.g17", source }],
  }) as CheckResult;
}

function check(source: string): void {
  const result = run(source);
  const errors = result.diagnostics
    .filter(item => item.severity === "error")
    .map(item => `line ${item.line}: ${item.message}`);
  const unproved = result.theorems
    .filter(item => item.status !== "proved")
    .map(item => `${item.name}: ${item.status}`);
  assert.deepEqual([...errors, ...unproved], [], errors.join("\n"));
  assert.ok(result.theorems.length > 0, "the module declares theorems");
}

function errorOf(source: string): string {
  const messages = run(source).diagnostics
    .filter(item => item.severity === "error")
    .map(item => item.message);
  assert.ok(messages.length > 0, "the proof fails");
  return messages.join("\n");
}

const real = `module ArithmeticSortFacts
import Grace.Cumulus.Real.FiniteSum
import Grace.Cumulus.Real.AbsoluteValue
`;

const natural = `module ArithmeticSortFacts
import Grace.Cumulus.Nat.Order
`;

test("linarith, ring and linear_combination place typed real atoms without sort facts", () => {
  check(real + `
theorem absolute_shift (A B : Real)
  requires h : abs(A) ≤ abs(B)
  shows abs(A) - 1 < abs(B)
proof
  linarith

theorem absolute_ring (A B : Real)
  shows abs(A) * (abs(B) + 1) = abs(A) * abs(B) + abs(A)
proof
  ring

theorem absolute_combination (A B : Real)
  requires h : abs(A) = 2 * abs(B)
  shows abs(A) + abs(B) = 3 * abs(B)
proof
  linear_combination h
`);
});

test("a typing rule's side condition is discharged from the local facts", () => {
  check(real + `
theorem sequence_bound (u : Set) (n : Nat)
  requires sequence : RealSequence(u)
  requires h : (u(n):R) ≤ ∑ i < n, u(i)
  shows (u(n):R) - (∑ i < n, u(i):R) ≤ 0
proof
  linarith

theorem sequence_ring (u : Set) (n : Nat)
  requires sequence : RealSequence(u)
  shows ((u(n):R) + (∑ i < n, u(i):R)) * 2 = (∑ i < n, u(i):R) + (u(n):R) + (u(n):R) + (∑ i < n, u(i):R)
proof
  ring
`);
});

test("linarith names a real atom that nothing places", () => {
  const message = errorOf(real + `
theorem unplaced (X : Set)
  requires h : (X:R) + 1 ≤ 2
  shows (X:R) ≤ 1
proof
  linarith
`);
  assert.match(message, /linarith found no checked real-order derivation: X is not known to be real; add a fact such as X ∈ ℝ, a binder \(X : Real\)/);
});

test("arith and linarith name a natural atom that nothing places", () => {
  for (const tactic of ["arith", "linarith"]) {
    const message = errorOf(natural + `
theorem unplaced (n : Set) (m : Nat)
  requires h : (n:N) + m ≤ 3
  shows (n:N) ≤ 3
proof
  ${tactic}
`);
    assert.match(message, /n is not known to be a natural number; add a fact such as n ∈ ℕ, a binder \(n : Nat\)/, tactic);
  }
});

test("a placed atom is not named when the arithmetic itself fails", () => {
  const message = errorOf(real + `
theorem false_bound (A : Real)
  shows abs(A) ≤ 1
proof
  linarith
`);
  assert.match(message, /linarith found no checked real-order derivation/);
  assert.doesNotMatch(message, /not known to be real/);
});
