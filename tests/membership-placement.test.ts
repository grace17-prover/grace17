// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { canonical, createZfgKernel, loadModuleSourceGraph, type Kernel } from "../src/index.ts";

// A membership fact x ∈ ℝ in scope places the variable x in Real for the
// order and arithmetic notation around it, as a binder (x : Real) does; so
// does the binder of a bounded quantifier or a set-builder. Membership that
// disagrees with another placement of the same variable is an error naming
// both sources.

const prefix = `module Membership
import Grace.Cumulus.Real.Field
import Grace.Cumulus.Real.Rationals
import Grace.Cumulus.Real.Integer
`;

function load(source: string): Kernel {
  const kernel = createZfgKernel();
  loadModuleSourceGraph(kernel, [{ file: "Membership.g17", source: prefix + source }], ["lib"]);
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

function statement(kernel: Kernel, name: string): string {
  return canonical(kernel.theorems.get(`Membership.${name}`)!);
}

test("a membership hypothesis places a variable for the order and arithmetic around it", () => {
  const kernel = load(`
theorem real (X H : Set)
  requires realX : X ∈ ℝ
  requires realH : H ∈ ℝ
  requires lt : X < H
  shows X ≤ H + 1
proof
  have le : X ≤ H by linarith
  linarith

theorem numbers (q z n : Set)
  requires rational : q ∈ ℚ
  requires integer : z ∈ ℤ
  requires natural : n ∈ ℕ
  shows q < q + q ∧ z ≤ z ∧ n < n + 1
proof
  sorry
`);
  assert.match(statement(kernel, "real"), /realLess.*realLe.*realAdd/s);
  const numbers = statement(kernel, "numbers");
  assert.match(numbers, /rationalLess.*rationalAdd/s);
  assert.match(numbers, /integerLe/);
  assert.doesNotMatch(numbers, /real/);
});

test("a section hypothesis places a variable in the theorems of the section", () => {
  const kernel = load(`
section Bounds
variable (X H : Set)
hypothesis realX : X ∈ ℝ
hypothesis realH : H ∈ ℝ

theorem ordered
  requires lt : X < H
  shows X ≤ H
proof
  linarith
end Bounds
`);
  assert.match(statement(kernel, "ordered"), /realLess.*realLe/s);
});

test("a bounded binder and a set-builder binder place their variable in the body", () => {
  const kernel = load(`
theorem bounded
  shows ∀ x ∈ ℝ, ∃ y ∈ ℝ, x < y + 1
proof
  sorry

def ray (A : Real) : Set := { x ∈ ℝ | A < x }
def square (A : Set) : Set := { x ∈ ℝ | x * x ≤ x }
def above (A : Real) : Set := ⋃({ x ∈ ℝ | x < A })
`);
  assert.match(statement(kernel, "bounded"), /realLess.*realAdd/s);
});

test("a variable placed nowhere is still an error", () => {
  assert.match(failure(`
theorem unplaced (X H : Set)
  requires realX : X ∈ ℝ
  shows H < H
proof
  sorry
`), /H and H are placed in no ordered sort/);
});

test("membership agreeing with a binder, an annotation, or a sort fact is accepted", () => {
  load(`
theorem agree (x y z : Set) (w : Real)
  requires realX : x ∈ ℝ
  requires realY : y ∈ ℝ
  requires sortY : Real(y)
  requires realW : w ∈ ℝ
  shows (x:R) < x + w ∧ y ≤ w
proof
  sorry
`);
});

test("membership disagreeing with another placement is an error naming both sources", () => {
  assert.match(failure(`
theorem binder (n : Nat)
  requires real : n ∈ ℝ
  shows n < n
proof
  sorry
`), /n is placed in Real by the fact n ∈ ℝ and in Nat by its binder \(n : Nat\)/);
  assert.match(failure(`
theorem twoFacts (x : Set)
  requires real : x ∈ ℝ
  requires natural : x ∈ ℕ
  shows x < x
proof
  sorry
`), /x is placed in Real by the fact x ∈ ℝ and in Nat by the fact x ∈ ℕ/);
  assert.match(failure(`
theorem annotation (x : Set)
  requires real : x ∈ ℝ
  shows (x:N) < x
proof
  sorry
`), /expression x annotated N \(Nat\) already has type Real from its context, by the fact x ∈ ℝ/);
  assert.match(failure(`
theorem annotationFirst (x : Set)
  requires order : (x:N) ≤ 1
  requires real : x ∈ ℝ
  shows x < x
proof
  sorry
`), /x is placed in Real by the fact x ∈ ℝ and in Nat by the annotation \(x:N\)/);
  assert.match(failure(`
theorem sortFact (x : Set)
  requires real : x ∈ ℝ
  requires natural : Nat(x)
  shows x + x = x
proof
  sorry
`), /x is placed in Real by the fact x ∈ ℝ and in Nat by the fact/);
  assert.match(failure(`
theorem inProof (x : Set)
  requires real : x ∈ ℝ
  shows x ∈ ℝ
proof
  have rational : x ∈ ℚ by sorry
  have order : x ≤ x by sorry
  exact real
`), /x is placed in Real by the fact x ∈ ℝ and in Rational by the fact x ∈ ℚ/);
});
