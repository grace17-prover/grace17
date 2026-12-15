// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// The full finite friendship theorem, restated through its public interface
// under ZF, with its printed statement pinned.

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

test("every finite nonempty friendship graph has a universal vertex under ZF", () => {
  const source = `module Top100Friendship
import Grace.Cumulus.GraphTheory.Friendship

theorem friendship (V E : Set)
  requires friendship : Friendship(V, E)
  requires finite : Finite(V)
  requires nonempty : V ≠ ∅
  shows ∃ u ∈ V, ∀ w ∈ V, w ≠ u → Adjacent(E, u, w)
proof
  exact Friendship.theorem with *
`;
  const result = checkWorkbenchFiles([{ name: "Top100Friendship.g17", source }], "ZF",
    ["Top100Friendship.g17"], { includeKernelDetails: false });
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 1200));
  assert.equal(result.sorries.length, 0);
  const theorem = result.theorems.find(item => item.name === "Top100Friendship.friendship");
  assert.ok(theorem);
  assert.equal(theorem.sorries.length, 0);
  assert.equal(theorem.statement,
    "∀ V, ∀ E, Friendship(V, E) → Finite(V) → V ≠ ∅ → ∃ u ∈ V, ∀ w ∈ V, w ≠ u → Adjacent(E, u, w)");
});
