// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Names with primes, a bare intros, False and True, a direct contradiction,
// and failures that name their cause and the fix.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, source: string) => checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\n${source}` }]);

test("names carry primes, a bare intros names what it introduces, and False, True, and contradiction read as written", () => {
  const result = check("Plain", `import Grace.Cumulus.Nat

theorem symm' (x x' : Nat)
  requires h' : x = x'
  shows x' = x
proof
  have h'' : x' = x by rw h'
  exact h''

theorem chained (A : Set)
  shows ∀ y, y ∈ A → y ∈ A
proof
  intros
  exact h

theorem clash (x A : Set)
  requires inside : x ∈ A
  requires outside : x ∉ A
  shows False
proof
  contradiction

theorem trivial
  shows True
proof
  intro h
  exact h
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("failures name their cause: a reused variable, a missing operator, and the order of ℕ", () => {
  assert.throws(() => check("Reused", `import Grace.Cumulus.Nat

theorem reuse (q : Nat)
  shows ∀ k ∈ ℕ, k + q = q + k
proof
  intros q hq
  arith
`), /intros cannot name the new variable q: q is already a variable the goal mentions; choose another name, such as q'/u);
  assert.throws(() => check("NoPower", `import Grace.Cumulus.Algebra.Ring.Basic

theorem sq (R x : Set)
  requires ring : CommRing(R)
  shows x ^ 2 = x
proof
  sorry
`), /no notation for \^ is in scope here; import the module that declares it, such as Grace\.Cumulus\.Algebra\.Ring\.Pow/u);
  assert.throws(() => check("NoOrder", `import Grace.Cumulus.Nat.Core

theorem step (n : Nat)
  shows n + 1 = succ(n)
proof
  arith
`), /arithmetic on naturals needs the order of ℕ: add import Grace\.Cumulus\.Nat\.Order/u);
});
