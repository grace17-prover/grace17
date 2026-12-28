// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// exact, have, change, and rw meet a goal through the fields of structures and call2.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const header = `module Matching
import Grace.Cumulus.Lattice.CompleteLattice
import Grace.Cumulus.Algebra.Foundation
import Grace.Cumulus.Algebra.Algebras.Basic

def boxOrder (X : Set) : Set := Order.mk(𝒫(X), powersetOrder(X))
`;

const check = (source: string) => checkWorkbenchFiles([{ name: "Matching.g17", source: header + source }]);

test("exact and have meet a goal through projections of constructed and named values, field chains, and call2", () => {
  const result = check(`
theorem named_value (X Y : Set)
  requires h : Y ∈ 𝒫(X)
  shows Y ∈ points(boxOrder(X))
proof
  exact h

theorem constructed (A r Y : Set)
  requires h : Y ∈ A
  shows Y ∈ Order.points(Order.mk(A, r))
proof
  exact h

theorem backwards (X Y : Set)
  requires h : Y ∈ points(boxOrder(X))
  shows Y ∈ 𝒫(X)
proof
  have same : Y ∈ 𝒫(X) := h
  exact same

theorem through_carrier (A x : Set)
  requires h : x ∈ Ring.carrier(Algebra.ring(A))
  shows x ∈ algebraCarrier(A)
proof
  exact h

theorem call_form (f x y z : Set)
  requires h : call2(f, x, y) = z
  shows f((x, y)) = z
proof
  exact h
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("change restates the goal or a fact through the same bridges, and refuses a different statement", () => {
  const result = check(`
theorem goal_change (X Y : Set)
  requires h : Y ∈ 𝒫(X)
  shows Y ∈ points(boxOrder(X))
proof
  change Y ∈ 𝒫(X)
  exact h

theorem fact_change (X Y : Set)
  requires h : Y ∈ points(boxOrder(X))
  shows Y ∈ 𝒫(X)
proof
  change Y ∈ 𝒫(X) at h
  exact h
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
  assert.throws(() => check(`
theorem refused (X Y : Set)
  requires h : Y ∈ X
  shows Y ∈ points(boxOrder(X))
proof
  change Y ∈ X
  exact h
`), /change cannot replace the goal Y ∈ Order\.points\(boxOrder\(X\)\) by Y ∈ X/u);
});

test("rw matches a rule and its target through fields, on either side, under the rule's binders, and at a fact", () => {
  const result = check(`
theorem field_in_goal (X : Set)
  requires rule : ∀ Z, 𝒫(Z) = Z
  shows points(boxOrder(X)) = X
proof
  rw rule

theorem field_in_rule (X : Set)
  requires rule : ∀ Z, Order.points(boxOrder(Z)) = Z
  shows 𝒫(X) = X
proof
  rw rule

theorem call_in_rule (f x : Set)
  requires rule : ∀ a, call2(f, a, a) = a
  shows f((x, x)) = x
proof
  rw rule

theorem field_at_fact (X Y : Set)
  requires h : points(boxOrder(X)) = Y
  requires rule : ∀ Z, 𝒫(Z) = Z
  shows X = Y
proof
  rw rule at h
  exact h
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
  assert.throws(() => check(`
theorem unrelated (X Y : Set)
  requires rule : ∀ Z, 𝒫(𝒫(Z)) = Y
  shows points(boxOrder(X)) = X
proof
  rw rule
  sorry
`), /rewrite rule rule .* does not match the goal/u);
});
