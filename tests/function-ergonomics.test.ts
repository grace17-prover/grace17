// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Functions as a mathematician writes them: g ∘ f without carriers, the
// arrows ↪ ↠ ⤖, intros through a typing conjunct, a local fact applied
// across nested binders, and rw at a fact binding a law's carriers from
// its guards.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, body: string) =>
  checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\nimport Grace.Cumulus.Set.Function.Composite\n${body}` }]);

test("the composite of injections is injective in two lines", () => {
  // Injectivity by application, written with an arrow as the library
  // writes its function predicates, which makes it a guard that typing
  // reads through; declared in one module and used from another.
  const definition = `module Injections
import Grace.Cumulus.Set.Function.Composite

predicate Injection (f A B : Set) := FunctionBetween(f, A, B) ∧ (∀ x ∈ A, ∀ y ∈ A, f(x) = f(y) → x = y)
notation mixfix "_ : _ ⇉ _" => Injection

instance Injection.function (f A B : Set)
  requires injective : Injection(f, A, B)
  shows f : A → B
proof
  exact injective.left
`;
  const use = `module UseInjections
import Injections

theorem composite.injection (f g A B C : Set)
  requires hf : f : A ⇉ B
  requires hg : g : B ⇉ C
  shows g ∘ f : A ⇉ C
proof
  intros x hx y hy same
  exact hf with hx, hy, (hg with same)

theorem composite.value (f g A B C x : Set)
  requires hf : f : A ⇉ B
  requires hg : g : B ⇉ C
  requires hx : x ∈ A
  requires known : g(f(x)) ∈ C
  shows (g ∘ f)(x) ∈ C
proof
  exact known
`;
  const result = checkWorkbenchFiles([{ name: "Injections.g17", source: definition }, { name: "UseInjections.g17", source: use }]);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("the library's composite laws and arrows read as on paper", () => {
  const result = check("Arrows", `
theorem value (f g A B C x : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  requires hx : x ∈ A
  shows (g ∘ f)(x) ∈ C
proof
  rw composite.apply
  have middle := FunctionBetween.apply_closed with hf, hx
  exact FunctionBetween.apply_closed with hg, middle

theorem injective (f g A B C : Set)
  requires hf : f : A ↪ B
  requires hg : g : B ↪ C
  shows g ∘ f : A ↪ C
proof
  exact composite.injective with hf, hg
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("a local fact with nested binders takes its premises in one list", () => {
  const result = check("Nested", `
theorem both (A : Set, P : Set)
  requires h : ∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ P → (y, x) ∈ P
  requires a : 0 ∈ A
  requires b : 1 ∈ A
  requires p : (0, 1) ∈ P
  shows (1, 0) ∈ P
proof
  exact h with a, b, p

theorem later_premise (m : Nat) (P Q : Set)
  requires close : ∀ n ∈ ℕ, n ∈ Q → n ∈ P
  requires far : m ∈ Q
  shows m ∈ P
proof
  exact close with far

theorem only_last (A : Set, P : Set)
  requires h : ∀ x ∈ A, ∀ y ∈ A, (x, y) ∈ P → (y, x) ∈ P
  requires a : 0 ∈ A
  requires b : 1 ∈ A
  requires p : (0, 1) ∈ P
  shows (1, 0) ∈ P
proof
  exact h with p
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});
