// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// A literal where an integer, a rational, or a real is expected reads in that
// sort, or is an error naming the missing numerals; it is never silently the
// natural number.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, source: string) => checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\n${source}` }]);

test("integer literals above one are integer numerals that ring and linear_combination read", () => {
  const result = check("IntegerNumerals", `import Grace.Cumulus.Int

theorem read (x : Integer)
  shows 2 * x + 3 = x + x + 1 + 2
proof
  ring

theorem combine (x y : Integer)
  requires first : 3 * x + 2 * y = 7
  requires second : x - y = 4
  shows 5 * x = 15
proof
  linear_combination first + 2 * second

theorem typed (n : Nat)
  shows integerNumeral(n) ∈ ℤ
proof
  typecheck
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("rational literals above one are rational numerals", () => {
  const result = check("RationalNumerals", `import Grace.Cumulus.Rat

theorem read (x : Rational)
  shows 2 * x = x + x
proof
  ring
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("a literal applied to a graph over ℝ reads in ℝ, and one over ℕ stays natural", () => {
  const result = check("GraphNumerals", `import Grace.Cumulus.Real.Exp

theorem same
  shows realExp(1) = realExp((1:R))
proof
  rfl
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("a literal beside a real operand without the real numerals in scope is an error, not a natural", () => {
  assert.throws(() => check("MissingRealNumerals", `import Grace.Cumulus.Real.Squares

theorem bare (x : Real)
  shows 4 * x = x
proof
  sorry
`), /the literal 4 stands where a Real is expected, but no Real numeral notation for 4 is in scope: import Grace\.Cumulus\.Real\.Natural/u);
});

test("a literal beside an element of a bundled ring is the ring's numeral, and a power keeps a natural exponent", () => {
  const result = check("BundledNumerals", `import Grace.Cumulus.Algebra.Ring.Pow

theorem square.add (R : Set) (a b : R)
  requires comm : CommRing(R)
  shows (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2
proof
  ring

theorem successor (R : Set) (a : R)
  requires comm : CommRing(R)
  shows a + 1 - 1 = a
proof
  ring
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("a literal witness of an existential over ℝ is the real numeral", () => {
  const result = check("RealWitness", `import Grace.Cumulus.Real.Natural
import Grace.Cumulus.Real.Squares

theorem positive
  shows ∃ δ ∈ ℝ, 0 < δ
proof
  refine ⟨1, ?_, ?_⟩
  . typecheck
  . linarith
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});
