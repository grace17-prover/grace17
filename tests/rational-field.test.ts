// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (files: { name: string; source: string }[]) => {
  const result = checkWorkbenchFiles(files) as { ok: boolean; error?: unknown; sorries?: unknown[] };
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
  assert.deepEqual(result.sorries ?? [], []);
  return result;
};

test("field arithmetic and the order over ℚ read as over ℝ", () => {
  check([{ name: "RationalField.g17", source: `module RationalField
import Grace.Cumulus.Rat

theorem half (q : Rational)
  shows q / 2 + q / 2 = q
proof
  ring

theorem mean_between (q r : Rational)
  requires less : q < r
  shows q < (q + r) / 2
proof
  have twice : (q + r) / 2 + (q + r) / 2 = q + r by ring
  linarith

theorem le_step (a b c : Rational)
  requires a ≤ b
  requires b ≤ c
  shows a ≤ c
proof
  exact rationalLe.transitive with *

theorem inv_mul (q : Rational)
  requires q ≠ 0
  shows q⁻¹ * q = 1
proof
  ring

theorem div_is_mul_inv (q r : Rational)
  shows q / r = q * r⁻¹
proof
  rw rationalDiv.eq_mul_inv

theorem inv_zero
  shows (0:Q)⁻¹ = 0
proof
  exact rationalInvValue.zero

theorem cancel (q r : Rational)
  requires r ≠ 0
  shows q / r * r = q
proof
  ring

theorem le_of_lt (q r : Rational)
  requires less : q < r
  shows q ≤ r ∧ q ≠ r
proof
  have iff := rationalLess.iff_le_ne at q, r
  exact iff.forward with less

theorem between (q r : Rational)
  requires less : q < r
  shows ∃ s ∈ ℚ, q < s ∧ s < r
proof
  have mean := rationalLess.dense_mean with less
  have meanRational : (q + r) / 2 ∈ ℚ by typecheck
  witness (q + r) / 2
  exact ⟨meanRational, mean⟩
` }]);
});

test("a ≥ b and a > b take the order of their operands' sort, and a lone order of another sort is never used", () => {
  // Over ℚ, ≥ is the flipped rational ≤, not the natural one.
  check([{ name: "Flipped.g17", source: `module Flipped
import Grace.Cumulus.Rat

theorem ge (a b : Rational)
  requires a ≥ b
  shows b ≤ a
proof
  exact requirement1

theorem gt (a b : Rational)
  requires a > b
  shows b < a
proof
  exact requirement1
` }]);
  // With only the natural ≤ in scope, a ≤ b between reals names the missing order.
  let message = "";
  try {
    const result = checkWorkbenchFiles([{ name: "Lone.g17", source: `module Lone
import Grace.Cumulus.Real.Core

theorem t (a b : Real)
  requires a ≤ b
  shows a ≤ b
proof
  exact requirement1
` }]) as { ok: boolean; error?: { message?: string } };
    message = result.ok ? "" : result.error?.message ?? "failed";
  } catch (error) { message = (error as Error).message; }
  assert.match(message, /no notation for ≤ on ℝ is in scope here; the only ≤ in scope is the one on ℕ/u);
});
