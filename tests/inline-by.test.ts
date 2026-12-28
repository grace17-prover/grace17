// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// (by tactics) as a proof in place: a component of ⟨…⟩, an entry of a with
// list, and a premise of a local fact.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

test("(by tactics) proves the proposition its position expects", () => {
  const result = checkWorkbenchFiles([{ name: "InlineBy.g17", source: `module InlineBy
import Grace.Cumulus.Int

theorem pair (a : Nat)
  requires big : 5 ≤ a
  shows 3 ≤ a ∧ a ≠ 0
proof
  exact ⟨(by omega), (by omega)⟩

theorem premise (a : Nat) (P : Set)
  requires close : ∀ n ∈ ℕ, 3 ≤ n → n ∈ P
  requires big : 5 ≤ a
  shows a ∈ P
proof
  exact close with (by omega)

theorem drinker (A D : Set)
  requires nonempty : ∃ a, a ∈ A
  shows ∃ x ∈ A, (x ∈ D → ∀ y ∈ A, y ∈ D)
proof
  by_cases everyone : ∀ y ∈ A, y ∈ D
  . obtain ⟨a, aIn⟩ := nonempty
    refine ⟨a, aIn, _⟩
    intro drinks
    exact everyone
  . by_contra none
    apply everyone
    intros y yIn
    by_contra sober
    exact none with ⟨y, yIn, (by contradiction)⟩
` }]);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});
