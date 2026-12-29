// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// if c then a else b in definitions: its declared result type, simp with
// the condition in context, split by cases on the condition, and printing.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const insertion = `module Insertion
import Grace.Cumulus.List.IfThenElse

def ins (x : Nat, xs : List(ℕ)) -> List(ℕ)
  | x, [] => [x]
  | x, y :: rest => if x ≤ y then x :: y :: rest else y :: ins(x, rest)
`;

test("a definition by if has its result type, and simp reads the if from the condition in context", () => {
  const result = checkWorkbenchFiles([{ name: "Insertion.g17", source: `${insertion}
theorem ins.small (x y : Nat) (rest : List(ℕ))
  requires le : x ≤ y
  shows ins(x, y :: rest) = x :: y :: rest
proof
  simp [ins]

theorem ins.large (x y : Nat) (rest : List(ℕ))
  requires gt : ¬(x ≤ y)
  shows ins(x, y :: rest) = y :: ins(x, rest)
proof
  simp [ins]
` }]);
  // The declared result List(ℕ) of ins is proved with the definition; the
  // module would not check otherwise.
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("split proves a goal with an if by cases on its condition, written as the definition wrote it", () => {
  const result = checkWorkbenchFiles([{ name: "Insertion.g17", source: `${insertion}
theorem ins.length (x : Nat) (xs : List(ℕ))
  shows length(ins(x, xs)) = succ(length(xs))
proof
  induction xs
  | [] => simp [ins, length]
  | y :: rest using ih =>
    simp [ins]
    split
    . simp [length]
    . simp [length, ih]
` }]);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
  const proof = result.theorems.find(item => item.name === "Insertion.ins.length")!;
  const steps = JSON.stringify(proof);
  assert.match(steps, /if x ≤ y then x :: y :: rest else y :: ins\(x, rest\)/u);
  assert.match(steps, /"h","formula":"x ≤ y"|x ≤ y/u);
});

test("any proposition, a Boolean term, or a condition on the recursion itself can decide an if", () => {
  const result = checkWorkbenchFiles([{ name: "General.g17", source: `module General
import Grace.Cumulus.List.IfThenElse
import Grace.Cumulus.Nat.Parity

def bound (x A : Set) : Set := if ∀ y ∈ A, y ∈ x then x else A

theorem bound.when (x A : Set)
  requires all : ∀ y ∈ A, y ∈ x
  shows bound(x, A) = x
proof
  unfold bound
  split
  . rfl
  . contradiction

def halve (n : Nat) : Set := if Even(n) then 0 else 1

theorem halve.even (n : Nat)
  requires even : Even(n)
  shows halve(n) = 0
proof
  simp [halve, even]

def pick (t : Bool) (a b : Set) : Set := if t then a else b

theorem pick.true (a b : Set)
  shows pick(Bool.true, a, b) = a
proof
  unfold pick
  split
  . rfl
  . exfalso
    exact h with rfl

def keepIfLong (xs : List(ℕ)) -> List(ℕ)
  | [] => []
  | x :: rest => if length(keepIfLong(rest)) = 0 then [x] else x :: keepIfLong(rest)
` }]);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
  const shown = JSON.stringify(result.theorems.find(item => item.name.endsWith("bound.when")));
  assert.match(shown, /if ∀ y ∈ A, y ∈ x then x else A/u);
});

test("a recursive call in a condition is held to the termination rules", () => {
  const definition = (clause: string) => checkWorkbenchFiles([{ name: "Recursion.g17", source: `module Recursion
import Grace.Cumulus.List.IfThenElse

def f (xs : List(ℕ)) -> List(ℕ)
  | [] => []
  | x :: rest => ${clause}
` }]);
  assert.equal(definition("if length(f(rest)) = 0 then [x] else x :: f(rest)").ok, true);
  assert.throws(() => definition("if length(f(x :: rest)) = 0 then [x] else rest"),
    /Recursive call of Recursion\.f is not on a structurally smaller value/u);
  assert.throws(() => definition("if ∀ ys ∈ 𝒫(rest), length(f(ys)) = 0 then [x] else rest"),
    /a recursive call in the condition of if … then … else … cannot depend on ys, which the condition binds/u);
});
