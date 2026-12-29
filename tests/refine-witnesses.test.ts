// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// refine ⟨w, _, …⟩ fills the bound of a witness, w ∈ ℕ for ∃ a ∈ ℕ, itself.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

test("the bound of a witness needs no proof of its own", () => {
  const result = checkWorkbenchFiles([{ name: "Witnesses.g17", source: `module Witnesses
import Grace.Cumulus.Int

theorem coins (n : Nat)
  requires eight : n = 8
  shows ∃ a ∈ ℕ, ∃ b ∈ ℕ, n = 3 * a + 5 * b
proof
  refine ⟨1, _, 1, _, _⟩
  omega
` }]);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("a _ that is not a witness bound is still a goal for the next lines", () => {
  const result = checkWorkbenchFiles([{ name: "Holes.g17", source: `module Holes
import Grace.Cumulus.Int

theorem both (a b : Nat)
  requires h : a ≤ b
  shows a ≤ b + 1 ∧ a ≤ b + 2
proof
  refine ⟨_, _⟩
  . omega
  . omega
` }]);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});
