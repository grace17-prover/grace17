// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, source: string) =>
  checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\n${source}` }]) as { ok: boolean; error?: unknown; sorries?: unknown[] };

test("ring normalizes in a commutative semiring, whose scope has no subtraction", () => {
  const section = `import Grace.Cumulus.Algebra.Ring.SemiringSum

section Semirings
variable (A add zero mul one : Set)
hypothesis semiring : CommSemiring(A, add, zero, mul, one)
notation ring S := (A, add, zero, mul, one)
`;
  const result = check("SemiringRing", section + `
theorem square (x y : Set)
  requires hx : x ∈ A
  requires hy : y ∈ A
  shows (x + y) * (x + y) = x * x + 2 * x * y + y * y
proof
  ring

theorem typed (x : Set) (m : Nat)
  requires hx : x ∈ A
  shows ∀ k ∈ m, x ^ k + 1 ∈ A
proof
  typecheck
end Semirings
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
  assert.throws(() => check("SemiringMinus", section + `
theorem bad (x : Set)
  requires hx : x ∈ A
  shows x - x = 0
proof
  sorry
end Semirings
`), /S is a semiring: it has no subtraction/u);
});

test("simp evaluates closed arithmetic and simplifies summands; ∑ C(n, k) = 2ⁿ is the binomial theorem at 1, 1", () => {
  const result = check("RowSum", `import Grace.Cumulus.Nat.Semiring

theorem folded (n : Nat)
  shows (1 + 1) * n = 2 * n
proof
  simp

theorem binomial.row_sum (n : Nat)
  shows ∑ k ≤ n, (n choose k) = 2 ^ n
proof
  have expansion := add_pow at ℕ, natAddition, 0, natMultiplication, 1, 1, 1, n with *
  simpa using expansion
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
  assert.deepEqual(result.sorries ?? [], []);
});

test("linarith reads |t| by its bounds and signs, expands products, takes listed facts; nlinarith multiplies hypotheses", () => {
  const result = check("RealArithmetic", `import Grace.Cumulus.Real.AbsoluteValue
import Grace.Cumulus.Real.Power
import Grace.Cumulus.Real.Natural

theorem triangle (x y : Real)
  shows abs(x + y) ≤ abs(x) + abs(y)
proof
  linarith

theorem reverse (x y : Real)
  shows abs(x) - abs(y) ≤ abs(x - y)
proof
  linarith

theorem commute (x y z : Real)
  requires h : x * y ≤ z
  shows y * x ≤ z
proof
  linarith

theorem amgm (x y : Real)
  shows 4 * x * y ≤ (x + y) ^ 2
proof
  nlinarith [realMulValue.square_nonnegative at x - y]

theorem product_bound (a b c d : Real)
  requires ha : 0 ≤ a
  requires hab : a ≤ b
  requires hc : 0 ≤ c
  requires hcd : c ≤ d
  shows a * c ≤ b * d
proof
  nlinarith
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});
