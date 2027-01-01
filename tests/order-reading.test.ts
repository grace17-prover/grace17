// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// a ≥ b and a > b take the order of their operands' sort, and a lone order
// notation of another sort is never used for operands of a known sort.

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const outcome = (name: string, source: string): string => {
  try {
    const result = checkWorkbenchFiles([{ name: `${name}.g17`, source }]) as { ok: boolean; error?: { message?: string } };
    return result.ok ? "" : result.error?.message ?? "failed";
  } catch (error) { return (error as Error).message; }
};

test("a ≥ b and a > b are the flipped ≤ and < of the operands' sort", () => {
  assert.equal(outcome("Flipped", `module Flipped
import Grace.Cumulus.Real.Order

theorem ge (a b : Real)
  requires a ≥ b
  shows b ≤ a
proof
  exact requirement1

theorem gt (a b : Real)
  requires a > b
  shows b < a
proof
  exact requirement1

theorem nat (m n : Nat)
  requires m ≥ n
  shows n ≤ m
proof
  exact requirement1
`), "");
});

test("a lone order of another sort is not used: a ≤ b between reals with only the natural ≤ in scope", () => {
  assert.match(outcome("Lone", `module Lone
import Grace.Cumulus.Real.Core

theorem t (a b : Real)
  requires a ≤ b
  shows a ≤ b
proof
  exact requirement1
`), /no notation for ≤ on ℝ is in scope here; the only ≤ in scope is the one on ℕ/u);
});
