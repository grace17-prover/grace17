// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { applicationSyntax, quantifierSyntax } from "../src/surface/formula-syntax.ts";

test("a quantifier's form is decided by the operator after its names", () => {
  assert.deepEqual(quantifierSyntax("∀ ε ∈ ℝ⁺, P(ε)"), { universal: true, keyword: "∀", form: "member", names: ["ε"], rest: "ℝ⁺, P(ε)" });
  assert.deepEqual(quantifierSyntax("∃ m n : ℕ, m < n")?.form, "typed");
  assert.deepEqual(quantifierSyntax("∀ k < n, P(k)"), { universal: true, keyword: "∀", form: "ordered", names: ["k"], relation: "<", rest: "n, P(k)" });
  assert.deepEqual(quantifierSyntax("∀ X Y ⊆ V, P")?.names, ["X", "Y"]);
  assert.deepEqual(quantifierSyntax("forall a in A, P(a)")?.form, "member");
  assert.deepEqual(quantifierSyntax("∀ (a b ∈ A) (f : a ⟶ b), P")?.rest, "(a b ∈ A) (f : a ⟶ b), P");
  assert.deepEqual(quantifierSyntax("∃x, P(x)")?.form, "plain");
  assert.equal(quantifierSyntax("existsUnique(x)"), undefined);
  assert.equal(quantifierSyntax("∀ x y, P"), undefined);
});

test("an application reads its name, implicit arguments, and arguments", () => {
  assert.deepEqual(applicationSyntax("Finite (ω)"), { name: "Finite", args: "ω" });
  assert.deepEqual(applicationSyntax("P{A := X}(a, (b, c))"), { name: "P", implicit: "A := X", args: "a, (b, c)" });
  assert.equal(applicationSyntax("P(a) ∧ Q(b)"), undefined);
});
