// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, source: string) =>
  checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\n${source}` }]) as { ok: boolean; error?: unknown; sorries?: unknown[] };

/** The message a failing check reports, whether it throws or returns it. */
const failure = (name: string, source: string): string => {
  try {
    const result = check(name, source);
    return result.ok ? "" : JSON.stringify(result.error ?? result);
  } catch (error) {
    return error instanceof Error ? error.message : String(error);
  }
};

test("ring and field clear denominators proved nonzero, and say which divisor or difference stands in the way", () => {
  const imports = `import Grace.Cumulus.Real.Inverse
import Grace.Cumulus.Real.Power
import Grace.Cumulus.Real.Natural
`;
  const result = check("FieldClearing", imports + `
theorem square.add_inverse (x : Real)
  requires nonzero : x ≠ 0
  shows (x + 1 / x) ^ 2 = x ^ 2 + 2 + 1 / x ^ 2
proof
  field

theorem cancel (e k : Real)
  requires positive : 0 < k
  shows e / k * k = e
proof
  ring

theorem product (x : Real)
  requires nonzero : x ≠ 0
  shows x / (x * x) = 1 / x
proof
  ring
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
  assert.match(failure("FieldUnproved", imports + `
theorem unknown (x y : Real)
  shows x / y * y = x
proof
  ring
`), /ring could not prove y ≠ 0/u);
  assert.match(failure("FieldWrong", imports + `
theorem wrong (x : Real)
  requires nonzero : x ≠ 0
  shows x / x = 2
proof
  ring
`), /with the denominators cleared the difference is -x, not 0/u);
});

test("linarith reads min through its bounds and cases, positivity signs it, and nlinarith multiplies the bounds", () => {
  const result = check("MinBounds", `import Grace.Cumulus.Real.Natural
import Grace.Cumulus.Real.Power
import Grace.Cumulus.Real.MinMax

theorem below (x d : Real)
  requires close : x < min(1, d)
  shows x < 1
proof
  linarith

theorem positive (d : Real)
  requires dPositive : 0 < d
  shows 0 < min(1, d)
proof
  linarith

theorem signed (e k : Real)
  requires ePositive : 0 < e
  requires kPositive : 0 < k
  shows 0 < min(1, e / k)
proof
  positivity

theorem square.continuous (a : Real)
  shows ∀ ε ∈ ℝ, 0 < ε → ∃ δ ∈ ℝ, 0 < δ ∧ ∀ x ∈ ℝ, abs(x - a) < δ → abs(x ^ 2 - a ^ 2) < ε
proof
  intros ε εIn positive
  have kPositive : 0 < 1 + 2 * abs(a) by linarith
  have cancel : ε / (1 + 2 * abs(a)) * (1 + 2 * abs(a)) = ε by field
  refine ⟨min(1, ε / (1 + 2 * abs(a))), _, (by positivity), ?_⟩
  intros x xIn close
  have factor : x ^ 2 - a ^ 2 = (x - a) * (x + a) by ring
  have sumBound : abs(x + a) ≤ 1 + 2 * abs(a) by linarith
  rw [factor, abs.mul]
  nlinarith
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("arith adds the facts register arith gives: 0 < n! and 1 < p from Prime(p)", () => {
  const result = check("ArithFacts", `import Grace.Cumulus.NumberTheory.DivisibilityMore
import Grace.Cumulus.NumberTheory.Divisors
import Grace.Cumulus.Combinatorics.Binomial

theorem prime.above (n : Nat)
  shows ∃ p, Prime(p) ∧ n < p
proof
  have big : 1 < n! + 1 by arith
  obtain ⟨p, prime, divides⟩ := natural.exists_prime_divisor with big
  refine ⟨p, prime, _⟩
  by_contra small
  have factor := divides.factorial_of_le at p, n with (by arith), (by arith)
  have one := divides.add_cancel_left with factor, divides
  exact Prime.not_divides_one with prime, one
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("simp reads a ↔ rule whose left side is an equation, and a partial at list names the trailing parameters", () => {
  const result = check("GroupUnit", `import Grace.Cumulus.Algebra.Group.Homomorphism

theorem hom.map_one (f G H : Set)
  requires hom : f : G →* H
  shows f(G.one) = H.one
proof
  simpa using GroupHom.map_mul at G.one, G.one with hom
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("private declarations stay in their module, and local registrations end with their section", () => {
  const library = `module ScopedLib
import Grace.Cumulus.Nat.Order

private theorem helper (n : Nat)
  shows n + 0 = n
proof
  arith

theorem main (n : Nat)
  shows n + 0 + 0 = n
proof
  rw [helper, helper]

section Scratch
variable (m : Nat)

theorem doubled
  shows m + 0 = m
proof
  arith

local register simp doubled

theorem uses
  shows m + 0 + 0 = m
proof
  simp
end Scratch
`;
  const files = (user: string) => [{ name: "ScopedLib.g17", source: library }, { name: "ScopedUser.g17", source: `module ScopedUser\nimport ScopedLib\n${user}` }];
  const run = (user: string): string => {
    try {
      const result = checkWorkbenchFiles(files(user)) as { ok: boolean; error?: unknown };
      return result.ok ? "" : JSON.stringify(result.error ?? result);
    } catch (error) { return error instanceof Error ? error.message : String(error); }
  };
  assert.equal(run(`
theorem viaMain (n : Nat)
  shows n + 0 + 0 = n
proof
  exact main
`), "");
  assert.match(run(`
theorem viaHelper (n : Nat)
  shows n + 0 = n
proof
  exact helper
`), /private to its module/u);
  assert.match(run(`
theorem afterSection (k : Nat)
  shows k + 0 + 0 = k
proof
  simp
`), /goal remains/u);
});

test("search lists private declarations only when asked, and counts them when nothing else matches", async () => {
  const { LibrarySearchIndex } = await import("../src/library-search.ts");
  const index = new LibrarySearchIndex();
  index.updateFile("Scoped.g17", `module Scoped
private theorem helper (n : Nat)
  shows n + 0 = n
proof
  arith

theorem main (n : Nat)
  shows n + 0 + 0 = n
proof
  rw [helper, helper]
`);
  const names = (query: string) => index.search(query, 10).results.map(item => `${item.name}${item.private ? " private" : ""}`);
  assert.deepEqual(names("name:helper"), []);
  assert.equal(index.search("name:helper", 10).privateMatches, 1);
  assert.deepEqual(names("name:helper visibility:all"), ["helper private"]);
  assert.deepEqual(names("name:main visibility:private"), []);
  assert.deepEqual(names("name:main"), ["main"]);
});

test("tauto reasons in first-order logic, opening and instantiating quantifiers and definitions", () => {
  const result = check("FirstOrderTauto", `import Grace.Cumulus.Set.Core

theorem drinker (A D : Set)
  requires nonempty : ∃ a, a ∈ A
  shows ∃ x ∈ A, (x ∈ D → ∀ y ∈ A, y ∈ D)
proof
  tauto

theorem swap (A B R : Set)
  requires h : ∃ x ∈ A, ∀ y ∈ B, (x, y) ∈ R
  shows ∀ y ∈ B, ∃ x ∈ A, (x, y) ∈ R
proof
  tauto

theorem barber (B S : Set)
  requires shaves : ∀ x, (x, B) ∈ S ↔ ¬((x, x) ∈ S)
  shows False
proof
  tauto

theorem transitive (A B C : Set)
  requires ab : A ⊆ B
  requires bc : B ⊆ C
  shows A ⊆ C
proof
  tauto
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
  assert.match(failure("FirstOrderWrong", `import Grace.Cumulus.Set.Core

theorem wrong (A B R : Set)
  requires h : ∀ y ∈ B, ∃ x ∈ A, (x, y) ∈ R
  shows ∃ x ∈ A, ∀ y ∈ B, (x, y) ∈ R
proof
  tauto
`), /the first-order search, opening and instantiating the quantifiers, found no proof within its limits/u);
});

test("simp at several facts and the goal, a powerset membership read as a subset, and nested bounded binders", () => {
  const result = check("SimpTargets", `import Grace.Cumulus.Set.Function
import Grace.Cumulus.Set.Core

def diagonal (A f : Set) : Set := { y ∈ A | y ∉ f(y) }

theorem cantor (A f : Set)
  requires function : f : A → 𝒫(A)
  shows ¬(∀ S ∈ 𝒫(A), ∃ x ∈ A, f(x) = S)
proof
  intro onto
  obtain ⟨a, aIn, same⟩ := onto at diagonal(A, f) with (by simp [diagonal])
  have iff : a ∈ f(a) ↔ a ∈ diagonal(A, f) by rw same
  simpa [diagonal, aIn] using iff

theorem opened (U F : Set)
  requires m : ∀ X ∈ 𝒫(U), ∀ Y ∈ 𝒫(U), X ⊆ Y → F(X) ⊆ F(Y)
  requires n : ∀ X ∈ 𝒫(U), X ⊆ U
  shows U = U
proof
  simp [Subset] at m n
  rfl
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("intros looks through ⊆ and is a no-op without binders; typecheck reads memberships in set-builders; (by tactics : P)", () => {
  const result = check("IntrosTypecheck", `import Grace.Cumulus.Algebra.Group.Subgroup

theorem Subgroup.inter (H K G : Set)
  requires subH : Subgroup(H, G)
  requires subK : Subgroup(K, G)
  shows Subgroup(H ∩ K, G)
proof
  refine ⟨(Subgroup.group with subH), _, _, _, _⟩ <;> intros <;> typecheck
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
  const ascribed = check("AscribedScript", `import Grace.Cumulus.Int

theorem residues (n : Nat)
  shows n % 2 = 0 ∨ n % 2 = 1
proof
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with r | r
  . left
    exact r
  . right
    exact r
`);
  assert.equal(ascribed.ok, true, JSON.stringify(ascribed.error ?? ascribed).slice(0, 2000));
});

test("have takes binders as a local lemma, and an induction case may leave its hypothesis unnamed", () => {
  const result = check("LocalLemmas", `import Grace.Cumulus.Algebra.Group.Basic
import Grace.Cumulus.List.IfThenElse

section Squares
variable (G : Set)
hypothesis group : Group(G)

theorem commutative_of_square_one (a b : G)
  requires square : ∀ x ∈ G, x * x = G.one
  shows a * b = b * a
proof
  have selfInverse (x : G) : x⁻¹ = x by exact inv_eq_of_mul_eq_one_right with (square with x, *)
  rw [← selfInverse at a * b, mul_inv_rev, selfInverse, selfInverse]
end Squares

def double (xs : List(ℕ)) -> List(ℕ)
  | [] => []
  | x :: rest => x :: x :: double(rest)

theorem double.nonempty (x : Nat) (xs : List(ℕ))
  shows double(x :: xs) ≠ []
proof
  induction xs
  | [] => simp [double]
  | y :: rest => simp [double]
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("statements read as written: det(A * B), G ⧸ ker(φ) ≃* im(φ), ⟨_, proof⟩ infers its witness, IntegralDomain(R)", () => {
  const result = check("Statements", `import Grace.Cumulus.Algebra.Ring.DeterminantProduct
import Grace.Cumulus.Algebra.Ring.MatrixEntries
import Grace.Cumulus.Algebra.Group.FirstIsomorphism
import Grace.Cumulus.Algebra.Polynomial.Degree

theorem determinant.mul (R : Set) (n : Nat) (A B : R ^ n × n)
  requires comm : CommRing(R)
  shows det(A * B) = det(A) * det(B)
proof
  exact Matrix.det_mul at R, n, A, B, A * B with comm, rfl

theorem first_isomorphism (φ G H : Set)
  requires hom : φ : G →* H
  shows G ⧸ ker(φ) ≃* im(φ)
proof
  exact ⟨_, (GroupHom.first_isomorphism_range with hom)⟩

section Degree
variable (R : Set)
hypothesis domain : IntegralDomain(R)

theorem degree.mul (p q : polynomialRing(R, 1)) (a b : Nat)
  requires degreeP : HasDegree(R, p, a)
  requires degreeQ : HasDegree(R, q, b)
  shows HasDegree(R, p * q, a + b)
proof
  sorry
end Degree
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("rank–nullity states itself with the library's linear algebra: ker(T), im(T), HasDim", () => {
  const result = check("RankNullity", `import Grace.Cumulus.Algebra.Module.Linear

theorem rank_nullity (K V W T : Set) (n : Nat)
  requires field : Field(K)
  requires moduleV : Module(V, K)
  requires moduleW : Module(W, K)
  requires linear : LinearMap(T, V, W, K)
  requires finiteDim : HasDim(K, V, V.carrier, n)
  shows ∃ a b ∈ ℕ, HasDim(K, V, ker(T), a) ∧ HasDim(K, W, im(T), b) ∧ n = a + b
proof
  sorry
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("ℝ⁺ names the positive reals, and members of a set of reals read as reals without casts", () => {
  const result = check("PositiveReals", `import Grace.Cumulus.Real.Analysis.Intervals
import Grace.Cumulus.Real.Positive

predicate UniformlyContinuousOn (f : ℝ → ℝ) (S ∈ 𝒫(ℝ)) :=
  ∀ ε ∈ ℝ⁺, ∃ δ ∈ ℝ⁺, ∀ x y ∈ S, abs(x - y) < δ → abs(f(x) - f(y)) < ε

theorem half (ε : Set)
  requires positive : ε ∈ ℝ⁺
  shows 0 < ε / 2
proof
  linarith
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("a closed instance does not claim operands it is not known to hold: importing ℤ's ring changes no reading", () => {
  const message = failure("ClosedInstance", `import Grace.Cumulus.Algebra.Ring.Integers

theorem unplaced (a b : Set)
  shows a + b = b + a
proof
  sorry
`);
  assert.doesNotMatch(message, /^$/u);
  assert.doesNotMatch(message, /integerRing/u);
});
