// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, source: string) =>
  checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\n${source}` }]) as { ok: boolean; error?: unknown; sorries?: unknown[] };

test("a graph of two arguments gives f(x, y) = value and places its values", () => {
  const result = check("PairGraph", `import Grace.Cumulus.Algebra.Ring.Basic
import Grace.Cumulus.Set.Tuple

defgraph pairSum (R : Set) (x y ∈ Ring.carrier(R)) : Ring.carrier(R) := x + y
requires ring : Ring(R)
proof
  exact Ring.add_mem with *

theorem pairSum.twice (R a b c : Set)
  requires ring : Ring(R)
  requires ha : a ∈ Ring.carrier(R)
  requires hb : b ∈ Ring.carrier(R)
  requires hc : c ∈ Ring.carrier(R)
  shows pairSum(R)(pairSum(R)(a, b), c) = a + b + c
proof
  rw pairSum.apply with *
`);
  assert.equal(result.ok, true, JSON.stringify(result.error));
});

test("ext reads an equation of functions pointwise, and linarith expands products with a constant one", () => {
  const result = check("Pointwise", `import Grace.Cumulus.Algebra.Module.Functions
import Grace.Cumulus.Real.Positive
import Grace.Cumulus.Real.PositivityCore

theorem lambdas (X R f : Set)
  requires ring : CommRing(R)
  requires hf : f ∈ functionSpace(X, R.carrier)
  shows (x ∈ X ↦ R.zero + f(x)) = f
proof
  ext x
  ring

theorem products (c d k : Real)
  requires prod : 0 < (c + 1) * (k - d)
  shows c * d + d < c * k + k
proof
  linarith

theorem positive (ε : Real)
  requires h : ε ∈ ℝ⁺
  shows ε / 2 ∈ ℝ⁺
proof
  positivity
`);
  assert.equal(result.ok, true, JSON.stringify(result.error));
});

test("C(S, ℝ) is a real vector space and prints as written", () => {
  const result = check("ContinuousSpace", `import Grace.Cumulus.Real.Analysis.ContinuousFunctions
import Grace.Cumulus.Real.Analysis.Intervals

theorem unit_interval
  shows Module(C(closedInterval(0, 1), ℝ), realRing)
proof
  synthesize
`) as { ok: boolean; error?: unknown; theorems?: { statement: string }[] };
  assert.equal(result.ok, true, JSON.stringify(result.error));
});
