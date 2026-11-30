// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { createZfgKernel, formatFormula, loadModuleSourceGraph } from "../src/index.ts";
import type { Kernel } from "../src/index.ts";

// An expression annotation such as (c:R) checks the sort of the term it is
// written on and selects an overload; it never changes what a term means.
// An annotation that contradicts a sort the term already has from its
// context, or the sort of the operand beside it, is an error.

function load(module: string, body: string, imports = "import Grace.Cumulus.Real.Natural"): Kernel {
  const kernel = createZfgKernel();
  loadModuleSourceGraph(kernel, [{ file: `${module}.g17`, source: `module ${module}\n${imports}\n\n${body}` }], ["lib"]);
  return kernel;
}

const realRing = "notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)";

test("a real annotation on a member of ℕ in a set-builder is an error, not a coerced equation", () => {
  // The bound c is natural, so c = add(n, 1) is a natural equation. A real
  // annotation on c once made the equation read c = realNat(n + 1).
  assert.throws(() => load("ColumnCount", `section ColumnCount
${realRing}
def counted (n : Set) : Set :=
  { c ∈ ℕ | (c:R) ≤ 1 ∧ c = add(n, 1) }
end ColumnCount
`), /expression c annotated R \(Real\) already has type Nat from its context/);
  const kernel = load("ColumnCount", `section ColumnCount
${realRing}
theorem small (c : Real)
  shows (c:R) ≤ c
proof
  sorry
def counted (n : Set) : Set :=
  { c ∈ ℕ | c = add(n, 1) }
end ColumnCount
`);
  const membership = kernel.definitions.get("ColumnCount.counted")!.properties.get("membership")!;
  assert.match(formatFormula(membership), /c = n \+ 1/);
  assert.doesNotMatch(formatFormula(membership), /realNat/);
});

test("a real annotation on a term placed in ℕ by a fact in scope is an error", () => {
  assert.throws(() => load("Placed", `section Placed
${realRing}
theorem placed (n c : Set)
  requires natural : n ∈ ℕ
  requires member : c ∈ ℕ
  requires small : (c:R) ≤ 1
  shows c = add(n, 1)
proof
  sorry
end Placed
`), /expression c annotated R \(Real\) already has type Nat from its context/);
});

test("a real annotation on a natural modulus does not make its power a real power", () => {
  // With two rings in scope, M ^ k once took the real ring from (M:R)
  // although M ∈ ℕ placed it in neither.
  assert.throws(() => load("Modulus", `section Modulus
notation ring ℂ := (complexCarrier, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)
${realRing}
theorem modulus (M k : Set)
  requires natural : M ∈ ℕ
  requires exponent : k ∈ ℕ
  requires positive : 1 ≤ (M:R)
  shows M ^ k = M ^ k
proof
  sorry
end Modulus
`, `import Grace.Cumulus.Complex.Core
import Grace.Cumulus.Algebra.Group.Power
import Grace.Cumulus.Real.Natural`), /expression M annotated R \(Real\) already has type Nat from its context/);
});

test("an annotation does not coerce the other side of an equation or a comparison", () => {
  assert.throws(() => load("Equated", `theorem equated (n x : Set)
  requires natural : n ∈ ℕ
  shows (x:R) = add(n, 1)
proof
  sorry
`), /expression x annotated R \(Real\) meets n \+ 1 of type Nat in x = n \+ 1/);
  assert.throws(() => load("Compared", `theorem compared (n : Nat) (x : Set)
  shows (x:R) ≤ n
proof
  sorry
`), /expression x annotated R \(Real\) meets n of type Nat in x ≤ n/);
  assert.throws(() => load("Summed", `section Summed
${realRing}
theorem summed (n x : Set)
  requires natural : n ∈ ℕ
  shows (x:R) + n = n + (x:R)
proof
  sorry
end Summed
`), /expression x annotated R \(Real\) meets n of type Nat in x \+ n/);
});

test("an annotation that agrees with its context, or places an unplaced term, is accepted", () => {
  const kernel = load("Agreeing", `theorem redundant (n : Nat) (x : Real)
  shows (x:R) ≤ n
proof
  sorry

theorem member (x y : Set)
  requires real : x ∈ ℝ
  shows (x:R) ≤ (y:R) ∨ (x:R) = realNat(1) ∨ (y:R) ≤ 1
proof
  sorry

theorem numerals (n : Nat)
  shows (0:R) ≤ realNat(n) ∧ n ≤ add(n, (2:N))
proof
  sorry
`);
  // The context makes x real, so the coercion of n is the context's.
  assert.match(formatFormula(kernel.theorems.get("Agreeing.redundant")!), /realNat\(n\)/);
  assert.match(formatFormula(kernel.theorems.get("Agreeing.member")!, { raw: true }), /relates\(realLe, x, y\)/);
});

test("an annotation in a defunique does not reach the generated theorems of a later one", () => {
  // Both uniqueness theorems name their second value uniqueOther; the real
  // annotation the first writes on it belongs to the first declaration.
  const kernel = load("Chosen", `defunique bigger (x : Set) (r ∈ ℝ) :=
  (x:R) ≤ (r:R)
proof
  sorry
uniqueness
  sorry

defunique whole (m : Set) (n ∈ ℤ) :=
  n = integerOfNat(m)
proof
  sorry
uniqueness
  sorry
`, "import Grace.Cumulus.Real.Natural\nimport Grace.Cumulus.Int.Core");
  assert.match(formatFormula(kernel.theorems.get("Chosen.whole.unique")!), /uniqueOther = integerOfNat\(m\)/);
});

const signatures = `def wrap (n : Nat) : Set := {n}
def keep (s : Set) : Set := {s}
def double (n : Nat) : Nat := n + n
def halve (x : Real) : Real := x
def realBox (r ∈ ℝ) : Set := {r}
predicate Small (n : Nat) := n ∈ ℕ
defgraph bump (k : Nat) : Nat := succ(k)
`;

function statement(shows: string, requires = ""): string {
  return `theorem stated (x m : Set)\n${requires}  shows ${shows}\nproof\n  sorry\n`;
}

test("a parameter's declared sort places its argument against an annotation", () => {
  assert.throws(() => load("Argument", signatures + statement("wrap((x:R)) = wrap((x:R))")),
    /expression x annotated R \(Real\) is placed in Nat by the parameter n of wrap/);
  assert.throws(() => load("Bounded", signatures + statement("realBox((x:N)) = x")),
    /expression x annotated N \(Nat\) is placed in Real by the parameter r of realBox/);
  assert.throws(() => load("Predicate", signatures + statement("Small((x:R))")),
    /expression x annotated R \(Real\) is placed in Nat by the parameter n of Small/);
  assert.throws(() => load("Graph", signatures + statement("bump((x:R)) = x")),
    /expression x annotated R \(Real\) is placed in Nat by the domain of bump/);
  // An application inserts no coercion: a natural annotation on the
  // argument of a real parameter contradicts the parameter.
  assert.throws(() => load("Coerced", signatures + statement("halve((x:N)) = x")),
    /expression x annotated N \(Nat\) is placed in Real by the parameter x of halve/);
});

test("only an annotation written on the argument itself counts against its parameter", () => {
  // An annotation outside a theorem lasts for the module, and a later
  // binder of the same name is another variable: the integer a bound by
  // ∀ a ∈ ℤ is not the natural a of the definition above it.
  load("Elsewhere", `def halfOf (a : Set) : Set :=
  { q ∈ ℕ | add(q, q) ≤ (a:N) }

predicate Shifted (ψ : Set) :=
  ∀ a ∈ ℤ, ψ(integerAddValue(a, integerOne)) = ψ(a)
`, "import Grace.Cumulus.Real.Natural\nimport Grace.Cumulus.Int.Arithmetic\nimport Grace.Cumulus.Int.Ring");
});

test("a declared result sort against an annotation names the expression and the declaration", () => {
  assert.throws(() => load("Result", signatures + statement("(double(m):R) = (double(m):R)")),
    /expression double\(m\) annotated R \(Real\) already has type Nat from the result sort of double; an annotation checks a sort/);
});

test("nested applications place each argument by its own parameter", () => {
  assert.throws(() => load("Inner", signatures + statement("wrap(double((x:R))) = x")),
    /expression x annotated R \(Real\) is placed in Nat by the parameter n of double/);
  assert.throws(() => load("Outer", signatures + statement("halve((double(x):N)) = x")),
    /expression double\(x\) annotated N \(Nat\) is placed in Real by the parameter x of halve/);
});

test("a Set parameter places nothing, and an annotation agreeing with a parameter is accepted", () => {
  const kernel = load("Agreeing", signatures + `theorem stated (x m y : Set)
  shows keep((x:R)) = keep((x:R)) ∧ wrap((m:N)) = wrap(double((m:N))) ∧ realBox((y:R)) = halve((y:R))
proof
  sorry
`);
  assert.match(formatFormula(kernel.theorems.get("Agreeing.stated")!), /keep\(x\)/);
  // A numeral annotation selects the numeral written, so a natural (1:N)
  // stays natural as the argument of a real parameter.
  load("Numeral", signatures + statement("halve((1:N)) = halve(1)"));
});
