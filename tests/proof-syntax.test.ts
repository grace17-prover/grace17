// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { parseProofSyntax } from "../src/surface/proof-syntax.ts";

test("an application reads its reference, implicit arguments, direction, at terms, and with entries", () => {
  assert.deepEqual(parseProofSyntax("thm{x := f(a, b)}.forward at a, (b at c) with h, (lemma with k), *"), {
    kind: "application", reference: "thm{x := f(a, b)}.forward", direction: "forward", name: "thm",
    implicit: "x := f(a, b)", at: "a, (b at c)", with: "h, (lemma with k), *",
  });
  assert.deepEqual(parseProofSyntax("h.left"), { kind: "application", reference: "h.left", name: "h.left" });
});

test("scripts, projections, and anonymous constructors", () => {
  assert.deepEqual(parseProofSyntax("by ring : a * (b - c) = a * b - a * c"),
    { kind: "script", body: "ring : a * (b - c) = a * b - a * c", script: "ring", ascription: "a * (b - c) = a * b - a * c" });
  assert.deepEqual(parseProofSyntax("(thm with h).left.forward with u"),
    { kind: "projected", head: "(thm with h)", projections: ["left", "forward"], rest: " with u" });
  assert.equal(parseProofSyntax("⟨a, b⟩")?.kind, "anonymous");
});
