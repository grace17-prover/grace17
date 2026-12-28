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
