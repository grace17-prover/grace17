// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { parseDeclarationHeading, requiresClause, topLevelIndex } from "../src/surface/declaration-syntax.ts";

test("a heading reads as keyword, name, binder groups, result type, and value", () => {
  const heading = "defgraph matrixSum (R n M N : Set) (p ∈ n × n) : Ring.carrier(R) := M(p) + N(p)";
  const parsed = parseDeclarationHeading(heading);
  assert.equal(parsed.keyword, "defgraph");
  assert.equal(parsed.name?.text, "matrixSum");
  assert.deepEqual(parsed.groups.map(group => group.inner.text), ["R n M N : Set", "p ∈ n × n"]);
  assert.deepEqual(parsed.groups[0]!.typed?.names, ["R", "n", "M", "N"]);
  assert.equal(parsed.groups[1]!.member?.domain.text, "n × n");
  assert.equal(parsed.resultType?.text, "Ring.carrier(R)");
  assert.equal(parsed.value?.text, "M(p) + N(p)");
  // Offsets point into the heading.
  assert.equal(heading.slice(parsed.value!.start, parsed.value!.end), "M(p) + N(p)");
});

test("a domain with parentheses and a second index group are read whole", () => {
  const parsed = parseDeclarationHeading("defgraph pairSum (R : Set) (x ∈ Ring.carrier(R)) (y ∈ Ring.carrier(R)) : Ring.carrier(R) := x + y");
  assert.deepEqual(parsed.groups.map(group => group.member?.domain.text), [undefined, "Ring.carrier(R)", "Ring.carrier(R)"]);
  const two = parseDeclarationHeading("defgraph pairSum (x y ∈ A) : A := x");
  assert.deepEqual(two.groups[0]!.member?.names, ["x", "y"]);
});

test("modifiers, braces, and a missing value are read", () => {
  const parsed = parseDeclarationHeading("private noncomputable def f {A : Set} (x : A) : Set");
  assert.deepEqual(parsed.modifiers, ["private", "noncomputable"]);
  assert.equal(parsed.groups[0]!.open, "{");
  assert.equal(parsed.resultType?.text, "Set");
  assert.equal(parsed.value, undefined);
});

test("top-level search skips brackets, strings, and the colon of :=", () => {
  assert.equal(topLevelIndex("(a : b) := c", ":"), -1);
  assert.equal(topLevelIndex("x ∈ ⟨a, b⟩ : T", ":"), 11);
  assert.equal(topLevelIndex("\"a : b\" : T", ":"), 8);
});

test("a requires clause names its premise when an identifier and a colon lead", () => {
  assert.deepEqual(requiresClause("requires ring : CommRing(R)"), { name: "ring", formula: "CommRing(R)" });
  assert.deepEqual(requiresClause("requires CommRing(R)"), { formula: "CommRing(R)" });
  assert.equal(requiresClause("shows P"), undefined);
});
