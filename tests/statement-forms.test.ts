// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Statement forms: absolute-value bars, subset binders, binders typed by a
// structure value over an earlier structure binder, numerals beside a
// structure's elements in equations, and an operation refused for operands
// that lie in another structure.

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const statements = (imports: string, body: string): Map<string, string> => {
  const result = checkWorkbenchFiles([{ name: "Forms.g17", source: `module Forms\n${imports}\n${body}` }]);
  assert.equal(result.ok, true);
  return new Map(result.theorems.map(item => [item.name.replace(/^Forms\./u, ""), item.statement]));
};

test("bars read as the absolute value, nested ones included", () => {
  const read = statements("import Grace.Cumulus.Real.Positive\nimport Grace.Cumulus.Real.PositivityCore", `
theorem bars (x y e : Real)
  requires |x| < e
  requires |y| < e
  shows |x + y| < e + e
proof
  linarith

theorem nested (x y : Real)
  shows ||x| - |y|| ≤ |x - y|
proof
  sorry
`);
  assert.equal(read.get("bars"), "∀ x y e : ℝ, abs(x) < e → abs(y) < e → abs(x + y) < e + e");
  assert.equal(read.get("nested"), "∀ x y : ℝ, abs(abs(x) - abs(y)) ≤ abs(x - y)");
});

test("a subset binder (S ⊆ A) is a set variable guarded by inclusion", () => {
  const read = statements("import Grace.Cumulus.Real.Positive", `
predicate Bounded (S ⊆ ℝ) := ∃ M ∈ ℝ, ∀ x ∈ S, x ≤ M
`);
  assert.equal(read.size, 0);
});

test("a structure binder places later binders typed by a value built over it", () => {
  const read = statements("import Grace.Cumulus.Algebra.Polynomial.Degree", `
theorem commutes (R : CommRing) (p q : polynomialRing(R, 1))
  shows p * q = q * p
proof
  sorry

theorem domain (R : IntegralDomain) (p q : polynomialRing(R, 1))
  requires p ≠ 0
  shows deg(R, p * q) = deg(R, p) + deg(R, q)
proof
  sorry
`);
  assert.match(read.get("commutes")!, /p \* q = q \* p/u);
  const domain = read.get("domain")!;
  assert.match(domain, /Ring\.mul\(polynomialRing\(R, 1\)\)\(p, q\)/u);
  assert.doesNotMatch(domain, /R\.mul/u);
  assert.match(domain, /p ≠ Ring\.zero\(polynomialRing\(R, 1\)\)/u);
});

test("a numeral beside an element of a structure is that structure's numeral in = and ≠", () => {
  const read = statements("import Grace.Cumulus.Algebra.Ring", `
theorem nonzero (R : CommRing) (x : R)
  requires x ≠ 0
  requires x = 1
  shows x = x
proof
  rfl
`);
  assert.equal(read.get("nonzero"), "∀ R, ∀ x, CommRing(R) → x ∈ R → x ≠ R.zero → x = R.one → x = x");
});

test("an operation is refused for operands that lie in another structure, never read in the naturals", () => {
  assert.throws(() => checkWorkbenchFiles([{ name: "Forms.g17", source: `module Forms
import Grace.Cumulus.Algebra.Ring
theorem elsewhere (R S p : Set)
  requires CommRing(R)
  requires p ∈ Ring.carrier(S)
  shows p * p = p
proof
  sorry
` }]), /\* here is R\.mul, on R\.carrier, but p lies in S\.carrier/u);
});

test("linear maps, dimensions, and degrees state rank-nullity and the degree of a product", () => {
  const read = statements("import Grace.Cumulus.Algebra.Module.Linear", `
theorem rank_nullity (K : Field) (V W : Set) (T : V →ₗ[K] W)
  requires FiniteDimensional(K, V)
  shows dim(K, V) = dim(K, V, ker(T)) + dim(K, W, im(T))
proof
  sorry
`);
  assert.match(read.get("rank_nullity")!, /LinearMap\(T, V, K, W\) → FiniteDimensional\(K, V\) → dim\(K, V\) = dim\(K, V, ker\(T\)\) \+ dim\(K, W, im\(T\)\)/u);
});

test("a chained comparison is the conjunction of its links", () => {
  const read = statements("import Grace.Cumulus.Real.Positive", `
theorem chained (x a b : Real)
  requires a ≤ x < b
  shows a < b
proof
  linarith
`);
  assert.equal(read.get("chained"), "∀ x a b : ℝ, a ≤ x ∧ x < b → a < b");
});

test("linarith splits a real disequality, and arith hands a disjunction to omega", () => {
  const read = statements("import Grace.Cumulus.Real.Positive\nimport Grace.Cumulus.Int", `
theorem apart (x : Real)
  requires x ≠ 1
  shows 1 - x ≠ 0
proof
  linarith

theorem above (x : Real)
  requires x ≠ 1
  requires 1 ≤ x
  shows 1 < x
proof
  linarith

theorem small (n : Nat)
  requires ¬(1 < n)
  shows n = 0 ∨ n = 1
proof
  arith
`);
  assert.equal(read.size, 3);
});

test("a sum in ℝ reads natural quotients in its body as reals, inside a lambda argument too", () => {
  const read = statements("import Grace.Cumulus.Real.HarmonicSeries\nimport Grace.Cumulus.Real.Analysis.Sequences", `
theorem harmonic (L : Real)
  shows ConvergesTo((n ∈ ℕ ↦ ∑ k < n, 1 / (k + 1)), L)
proof
  sorry
`);
  assert.match(read.get("harmonic")!, /1 \/ realNat\(k \+ 1\)/u);
  assert.doesNotMatch(read.get("harmonic")!, /quotientNat/u);
});

test("the only operator in scope is refused for an operand of another number sort", () => {
  assert.throws(() => checkWorkbenchFiles([{ name: "Forms.g17", source: `module Forms
import Grace.Cumulus.Geometry.Distance
theorem squared (a b : Point)
  shows distance(a, b) ^ 2 = distance(a, b) ^ 2
proof
  rfl
` }]), /distance\(a, b\) is ℝ, but the only \^ in scope is Nat; import Grace\.Cumulus\.Real\.Power/u);
});

test("strong induction on a natural, generalizing, with nlinarith over the naturals", () => {
  const read = statements("import Grace.Cumulus.NumberTheory.RootTwo\nimport Grace.Cumulus.Nat.OrderLemmas", `
theorem root_two (p q : Nat)
  requires q ≠ 0
  shows p * p ≠ 2 * (q * q)
proof
  induction p using strong generalizing q
  intro equation
  have evenSquare : Even(p * p) := ⟨q * q, by arith⟩
  obtain ⟨j, jNat, rfl⟩ := Even.of_square with evenSquare
  have smaller : q < j + j by nlinarith
  have halved : q * q = 2 * (j * j) by arith
  have jPositive : j ≠ 0 by nlinarith
  exact ih with q, smaller, j, jPositive, halved
`);
  assert.equal(read.size, 1);
});

test("a numeral beside a term a typing rule places in a carrier is that structure's numeral", () => {
  const read = statements("import Grace.Cumulus.Complex.FundamentalTheoremPolynomial", `
theorem root (p : polynomialRing(complexRing, 1))
  requires 0 < deg(complexRing, p)
  shows ∃ z ∈ complexRing, eval(complexRing, p, z) = 0
proof
  exact complexes.exists_root with *
`);
  assert.match(read.get("root")!, /0 < deg\(complexRing, p\) → ∃ z ∈ complexRing\.carrier, eval\(complexRing, p, z\) = complexRing\.zero/u);
});

test("in a ring scope a literal filling a Set parameter beside no ring element is an error, not the ring's numeral", () => {
  assert.throws(() => checkWorkbenchFiles([{ name: "Forms.g17", source: `module Forms
import Grace.Cumulus.Complex.FundamentalTheoremPolynomial
section Complexes
notation ring ℂ := (complexCarrier, complexAdd, complexZero, complexNeg, complexMul, complexOne)
theorem t (p : polynomialRing(complexRing, 1))
  shows p = p
proof
  rfl
end Complexes
` }]), /the literal 1 fills polynomialRing's parameter I : Set beside no element of the ring ℂ.*\(1:N\).*ℂ\[1\]/u);
});

