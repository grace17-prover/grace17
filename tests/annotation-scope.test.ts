// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { createZfgKernel, loadModuleSourceGraph } from "../src/index.ts";

// An expression annotation such as (d0:R) on a variable belongs to the
// theorem that writes it. It never changes how a later theorem of the same
// module, or any theorem of an importing module, reads the same name.

type Source = { readonly file: string; readonly source: string };

function load(sources: readonly Source[]): void {
  loadModuleSourceGraph(createZfgKernel(), sources, ["lib"]);
}

const realSelfOrder = `module AnnotatedReals
import Grace.Cumulus.Real.Order

theorem refl0 (d0 : Real)
  shows (d0:R) ≤ d0
proof
  sorry

theorem refl1 (d : Real)
  shows (d:R) ≤ d
proof
  sorry
`;

const naturalTail = (imports: string): string => `module NaturalTail
import Grace.Cumulus.Cardinal.Enumeration
${imports}
theorem tail (P : Set)
  requires eventually : ∃ d0 ∈ ℕ, ∀ d ∈ ℕ, d0 ≤ d → d ∈ P
  shows ∃ d0 ∈ ℕ, ∀ d ∈ ℕ, d0 ≤ d → d ∈ P
proof
  exact eventually
`;

test("a real annotation on a variable does not reach an importing module", () => {
  load([{ file: "NaturalTail.g17", source: naturalTail("") }]);
  load([
    { file: "AnnotatedReals.g17", source: realSelfOrder },
    { file: "NaturalTail.g17", source: naturalTail("import AnnotatedReals") },
  ]);
});

const naturalSelfOrder = `module AnnotatedNaturals
import Grace.Cumulus.Cardinal.Enumeration

theorem self (J : Nat)
  shows J = J
proof
  have selfK : J ≤ (J:N)
    sorry
  rfl
`;

const realBound = (imports: string): string => `module RealBound
import Grace.Cumulus.Real.HarmonicSeries
${imports}
theorem below (J : Real) (K : Real)
  requires first : J + 1 ≤ K
  shows J ≤ K
proof
  linarith
`;

test("a natural annotation in an imported proof leaves a real variable real for linarith", () => {
  load([{ file: "RealBound.g17", source: realBound("") }]);
  load([
    { file: "AnnotatedNaturals.g17", source: naturalSelfOrder },
    { file: "RealBound.g17", source: realBound("import AnnotatedNaturals") },
  ]);
});

test("an annotation in one theorem does not reach a later theorem of the same module", () => {
  load([{ file: "SameModule.g17", source: `${realSelfOrder.replace("module AnnotatedReals", "module SameModule")}
${naturalTail("").split("\n").slice(3).join("\n")}` }]);
});

test("a refinement predicate in a requirement leaves a real annotation allowed", () => {
  load([{ file: "Refined.g17", source: `module Refined
import Grace.Cumulus.Real.Natural

predicate Whole (x : Set) :=
  ∃ m ∈ ℕ, x = (realNat(m):R)

theorem self (x : Set)
  requires whole : Whole(x)
  shows (x:R) ≤ (x:R) ∨ (x:R) = (x:R)
proof
  right
  rfl
` }]);
  assert.throws(() => load([{ file: "Conflict.g17", source: `module Conflict
import Grace.Cumulus.Real.Order

theorem bad (n : Nat)
  shows (n:R) = n
proof
  rfl
` }]), /already has type Nat/);
});
