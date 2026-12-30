// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, source: string) =>
  checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\n${source}` }]) as { ok: boolean; error?: unknown };

test("intros takes a hypothesis apart with a pattern, and the step after a ; still runs", () => {
  const result = check("IntroPatterns", `import Grace.Cumulus.Set.Basic

theorem inter (A B C : Set)
  requires sub : A ⊆ C
  shows ∀ x, (x ∈ A ∧ x ∈ B) → (x ∈ C ∧ x ∈ B)
proof
  intros x ⟨inA, inB⟩; exact ⟨(sub with inA), inB⟩
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});

test("append's unit and associativity are simp rules, so reversal is simp with its definition", () => {
  const result = check("Reverse", `import Grace.Core.List

def rev {A : Set} (xs : List(A)) -> List(A)
  | [] => []
  | x :: tail => append([x], rev(tail))

theorem rev.append {A : Set} (ys xs : List(A))
  shows rev(append(ys, xs)) = append(rev(xs), rev(ys))
proof
  induction xs
  | [] => simp [append, rev]
  | x :: tail using ih => simp [append, rev, ih]
`);
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
});
