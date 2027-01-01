// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Gaps found while writing Mathematics in Grace17, each now the natural
// proof: intro through a defined goal, and the integer reading of a natural
// in an integer equation.

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, source: string): void => {
  const result = checkWorkbenchFiles([{ name: `${name}.g17`, source }]) as { ok: boolean; error?: unknown; sorries?: unknown[] };
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 1500));
};

test("intro opens a defined goal: A ∈ 𝒫(B) to its elements, Uncountable(X) to its negation", () => {
  check("Intros", `module Intros
import Grace.Cumulus.Set
import Grace.Cumulus.Cardinal

theorem powerset (A B : Set)
  requires AB : A ⊆ B
  shows A ∈ 𝒫(B)
proof
  intros x xA
  exact AB with x, xA

theorem uncountable (X : Set)
  requires notCountable : ¬Countable(X)
  shows Uncountable(X)
proof
  intro countable
  exact notCountable with countable
`);
});

test("a natural beside an integer in an equation is read as an integer", () => {
  check("Bezout", `module Bezout
import Grace.Cumulus.NumberTheory

theorem bezout (a b : Integer)
  shows ∃ u, Integer(u) ∧ ∃ v, Integer(v) ∧ u * a + v * b = integerGCD(a, b)
proof
  exact integerGCD.bezout
`);
});

