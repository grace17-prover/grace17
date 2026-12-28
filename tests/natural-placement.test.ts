// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { canonical, createZfgKernel, loadModuleSourceGraph } from "../src/index.ts";

// An overloaded arithmetic token on operands whose syntax fixes no sort is
// placed by the typing rules and instances of the functions they apply,
// their premises left as proof obligations, and an operand placed nowhere
// is an error rather than a natural reading.
const prefix = `module Placement
import Grace.Cumulus.Cardinal.Enumeration
import Grace.Cumulus.Real.Natural

def twice (n : Nat) : Set := n + n

instance twice.natural (n : Nat)
  shows Nat(twice(n))
proof
  unfold twice
  typecheck
`;

function load(source: string) {
  const kernel = createZfgKernel();
  loadModuleSourceGraph(kernel, [{ file: "Placement.g17", source }], ["lib"]);
  return kernel;
}

function failure(source: string): string {
  try {
    load(source);
  } catch (error) {
    return error instanceof Error ? error.message : String(error);
  }
  throw new Error("expected a failure");
}

test("operands placed by a typing rule and by an instance take the natural operation", () => {
  const kernel = load(prefix + `
theorem ruleAndInstance (S : Set) (n : Nat)
  requires finite : Finite(S)
  shows cardinality(S) + twice(n) = twice(n) + cardinality(S)
proof
  sorry

theorem ruleAlone (S T : Set)
  shows cardinality(S) + cardinality(T) = cardinality(T) + cardinality(S)
proof
  sorry

theorem instanceAndLiteral (n : Nat)
  shows twice(n) + 1 = 1 + twice(n)
proof
  sorry

theorem ruleOrder (S : Set) (n : Nat)
  shows cardinality(S) * twice(n) ≤ twice(n) * cardinality(S)
proof
  sorry
`);
  for (const name of ["ruleAndInstance", "ruleAlone", "instanceAndLiteral", "ruleOrder"]) {
    const statement = canonical(kernel.theorems.get(`Placement.${name}`)!);
    assert.doesNotMatch(statement, /real|rational/i, name);
    assert.match(statement, /Nat\.Rec\.(add|mul)"|LessEqual"/, name);
  }
});

test("an operand no rule, instance, or fact places is an error, not a natural reading", () => {
  assert.match(failure(prefix + `
theorem unplaced (S T : Set)
  shows cardinality(S) + T = T + cardinality(S)
proof
  sorry
`), /cannot resolve notation \+ for operand types/);
});

test("an order between operands placed nowhere, variables included, is an error, not a natural reading", () => {
  const message = failure(prefix + `
def f (x : Set) : Set := x

theorem unplacedOrder (a b : Set)
  requires h : f(a) ≤ f(b)
  shows f(a) ≤ f(b)
proof
  exact h
`);
  assert.match(message, /cannot read f\(a\) ≤ f\(b\): f\(a\) and f\(b\) are placed in no ordered sort/);
  assert.match(message, /\(f\(a\):N\)/);
  assert.match(message, /\(f\(a\):R\)/);
  assert.match(failure(prefix + `
def f (x : Set) : Set := x

theorem unplacedStrict (a b : Set)
  shows f(a) < f(b) ∨ f(b) ≤ f(a)
proof
  sorry
`), /placed in no ordered sort/);
  assert.match(failure(prefix + `
def f (x : Set) : Set := x

theorem unplacedBesideVariable (a b : Set)
  shows a ≤ f(b)
proof
  sorry
`), /cannot read a ≤ f\(b\): .*as in \(f\(b\):N\)/);
  assert.match(failure(prefix + `
theorem bareVariables (a b : Set)
  shows a < b ∨ b ≤ a
proof
  sorry
`), /cannot read a < b: a and b are placed in no ordered sort/);
  // An operand placed in ℕ by a fact, a membership, a typing rule, or an
  // annotation, or a numeral beside it, keeps the natural order.
  const kernel = load(prefix + `
def f (x : Set) : Set := x

theorem byFact (a b : Set)
  requires natural : Nat(f(b))
  shows f(a) ≤ f(b) ∨ f(b) < f(a)
proof
  sorry

theorem byRule (S T : Set)
  shows cardinality(S) ≤ cardinality(T) ∨ twice(cardinality(S)) < f(T)
proof
  sorry

theorem byAnnotation (a b : Set)
  shows (f(a):N) ≤ f(b) ∧ 0 ≤ f(a)
proof
  sorry

theorem byMembership (a b : Set)
  requires natural : a ∈ ℕ
  shows a ≤ b
proof
  sorry
`);
  for (const name of ["byFact", "byRule", "byAnnotation", "byMembership"]) {
    const statement = canonical(kernel.theorems.get(`Placement.${name}`)!);
    assert.doesNotMatch(statement, /real|rational/i, name);
    assert.match(statement, /LessEqual"/, name);
  }
});

// A goal of a natural induction's zero case prints succ(0) as 1; written
// back as the argument of a real parameter, an annotated (1:N) or a
// spelled succ(0) stays the natural one, and only a bare 1 is the real one.
test("an annotated or spelled natural numeral keeps its sort as a typed argument", () => {
  const kernel = load(prefix + `
theorem written (X : Real)
  shows realAddValue(X, (1:N)) = realAddValue(X, succ(0)) ∧ realAddValue(X, 1) = realAddValue(X, (1:R))
proof
  sorry
`);
  const statement = kernel.theorems.get("Placement.written")!;
  assert.equal(statement.tag, "forall");
  const conjunction = (statement as { body: { right: { left: unknown; right: unknown } } }).body.right;
  const natural = canonical(conjunction.left);
  const real = canonical(conjunction.right);
  assert.doesNotMatch(natural, /realOne/);
  assert.equal((real.match(/realOne/g) ?? []).length, 2);
});

test("an operand whose rules place it in two sorts asks for an annotation", () => {
  assert.match(failure(prefix + `
def amb (x : Set) : Set := x

theorem amb.natural (n : Nat)
  shows Nat(amb(n))
proof
  unfold amb
  typecheck

theorem amb.real (X : Real)
  shows Real(amb(X))
proof
  unfold amb
  typecheck

theorem ambiguous (y z : Set)
  shows amb(y) + amb(z) = amb(z) + amb(y)
proof
  sorry
`), /cannot resolve notation \+ between amb\(y\) and amb\(z\): amb\(y\) could be the Nat one or the Real one; annotate it, as in \(amb\(y\):N\) or \(amb\(y\):R\)/);
});

test("a definition's declared result sort places its values, inside a recursion too", () => {
  const kernel = load(`module Placement
import Grace.Cumulus.Real.Natural

def indicator (P : Set) : Nat := 1

def count (xs : List(ℕ)) → Nat
  | List.nil => 0
  | List.cons(X, rest) => indicator(X) + count(rest)
  descends xs
`);
  assert.ok(kernel.definitions.has("Placement.count"));
});

test("a missing typed numeral names the declaring module when it is loaded, and the module to import when none is", () => {
  const unloaded = failure(`module Placement
import Grace.Cumulus.Real.Order

theorem zero (x : Real)
  shows x ≤ x ∨ (0:R) = (0:R)
proof
  sorry
`);
  assert.match(unloaded, /no Real numeral notation for 0 is in scope: import Grace\.Cumulus\.Real\.Natural, which declares the Real numerals/);
  const kernel = createZfgKernel();
  assert.throws(() => loadModuleSourceGraph(kernel, [
    { file: "Numerals.g17", source: "module Numerals\nimport Grace.Cumulus.Real.Natural\n" },
    { file: "Placement.g17", source: `module Placement
import Grace.Cumulus.Real.Order

theorem zero (x : Real)
  shows x ≤ x ∨ (0:R) = (0:R)
proof
  sorry
` }], ["lib"]), /no Real numeral notation for 0 is in scope: it is declared in Grace\.Cumulus\.Real\.Addition and Grace\.Cumulus\.Real\.Natural; import one of them/);
});

// A typing rule with a premise that is no predicate, `n ≠ 0`, places a
// value where a fact in scope states the premise and nowhere else; a
// section theorem with such a premise counts the same way.
test("a typing rule with a side condition places a value where a fact states the condition", () => {
  const sided = prefix + `
def half (n : Nat) : Set := n

theorem half.natural (n : Nat)
  requires nonzero : n ≠ 0
  shows Nat(half(n))
proof
  sorry

section Values
variable (n : Set)
hypothesis natural : Nat(n)

def twiceHalf : Set := half(n)

section Nonzero
hypothesis nonzero : n ≠ 0

theorem twiceHalf.natural
  shows Nat(twiceHalf)
proof
  sorry

theorem sectionPlaced
  shows twiceHalf + twiceHalf = twiceHalf * twiceHalf
proof
  sorry

end Nonzero
end Values
`;
  const kernel = load(sided + `
theorem placed (n : Nat)
  requires nonzero : n ≠ 0
  shows half(n) + half(n) = half(n) * half(n)
proof
  sorry
`);
  for (const name of ["placed", "sectionPlaced"]) {
    const statement = canonical(kernel.theorems.get(`Placement.${name}`)!);
    assert.match(statement, /Nat\.Rec\.add"/, name);
    assert.match(statement, /Nat\.Rec\.mul"/, name);
  }
  assert.match(failure(sided + `
theorem unplaced (n : Nat)
  shows half(n) + half(n) = half(n) * half(n)
proof
  sorry
`), /cannot resolve notation \+ for operand types/);
  // The refinement search never applies such a rule.
  assert.throws(() => load(sided + `
theorem viaSearch (n : Nat)
  requires nonzero : n ≠ 0
  shows Nat(half(n))
proof
  typecheck
`));
});

test("a graph's codomain places its values", () => {
  const kernel = load(`module Placement
import Grace.Cumulus.Real.Natural

defgraph shift (n ∈ ℕ) : ℕ := n
proof
  sorry

theorem graphValue (n : Nat)
  shows shift(n) + shift(n) = shift(n) * shift(n)
proof
  sorry
`);
  const statement = canonical(kernel.theorems.get("Placement.graphValue")!);
  assert.match(statement, /Nat\.Rec\.add"/);
  assert.match(statement, /Nat\.Rec\.mul"/);
});
