// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { afterHead, bracketed, leadingIdentifier, simpRules, splitAtFirstWord, splitAtToken, splitAtWord, tacticStep } from "../src/surface/tactic-syntax.ts";

test("a step reads as its head word and the rest", () => {
  assert.deepEqual(tacticStep("obtain ⟨k, hk⟩ := h"), { head: "obtain", rest: "⟨k, hk⟩ := h" });
  assert.deepEqual(splitAtToken("⟨k, hk⟩ := h", ":="), { before: "⟨k, hk⟩", after: "h" });
});

test("clause words split only at bracket depth zero", () => {
  assert.deepEqual(splitAtWord("f (x at y) at h", "at"), { before: "f (x at y)", after: "h" });
  assert.equal(splitAtWord("f (x at y)", "at"), undefined);
  assert.deepEqual(splitAtFirstWord("a with b with c", "with"), { before: "a", after: "b with c" });
});

test("simp rules read with or bracketed, before using or at", () => {
  assert.deepEqual(simpRules("[f, g [x]] at h"), { list: "f, g [x]", rest: "at h" });
  assert.deepEqual(simpRules("with f, g using h"), { with: "f, g", rest: "using h" });
  assert.deepEqual(simpRules("at h"), { rest: "at h" });
  assert.equal(afterHead("simp[f]", "simp"), "[f]");
  assert.equal(afterHead("simpa using h", "simp"), undefined);
});

test("brackets and leading identifiers", () => {
  assert.equal(bracketed("[a, [b]]", "["), "a, [b]");
  assert.equal(bracketed("[a] [b]", "["), undefined);
  assert.deepEqual(leadingIdentifier("h (x : G) : P"), { name: "h", rest: "(x : G) : P" });
});
