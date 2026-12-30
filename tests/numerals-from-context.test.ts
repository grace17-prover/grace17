// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { canonical, createZfgKernel, loadModuleSourceGraph } from "../src/index.ts";
import type { Kernel } from "../src/index.ts";

// A bare numeral and ring notation take their sort from the operands the
// compositional pass places: a binder, a declared result sort, a datatype
// constructor, a typing rule found by the head of the function applied, a
// membership fact, or an annotation. The lexical ring scope decides only
// for numerals beside nothing placed, and an ambiguity stays an error.

const complexRing = "notation ring ℂ := (complexCarrier, complexAdd, complexZero, complexNeg, complexMul, complexOne)";
const realRing = "notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)";

const prefix = `import Grace.Cumulus.Complex.Field

def re (z : Set) : Set := fst(z)

theorem re.real (z : Set)
  requires member : z ∈ complexCarrier
  shows re(z) ∈ ℝ
proof
  obtain ⟨a, aReal, b, bReal, shape⟩ := complexCarrier.cases with member
  unfold re
  rw [shape, fst.pair]
  exact aReal

def count (z : Set) : Nat := zero
`;

function load(module: string, rings: readonly string[], body: string): Kernel {
  const kernel = createZfgKernel();
  const source = `module ${module}\n${prefix}\nsection Scope\n${rings.join("\n")}\n${body}\nend Scope\n`;
  loadModuleSourceGraph(kernel, [{ file: `${module}.g17`, source }], ["lib"]);
  return kernel;
}

function failure(module: string, rings: readonly string[], body: string): string {
  try {
    load(module, rings, body);
  } catch (error) {
    return error instanceof Error ? error.message : String(error);
  }
  throw new Error("expected a failure");
}

function statement(kernel: Kernel, name: string): string {
  return canonical(kernel.theorems.get(name)!);
}

const both = [complexRing, realRing];

test("a constructor's datatype places a numeral beside it in ℕ, with both rings or one in scope", () => {
  for (const [module, rings] of [["Both", both], ["Real", [realRing]]] as const) {
    const kernel = load(module, rings, `
theorem next (k : Nat)
  shows succ(k) + 1 = succ(succ(k))
proof
  sorry

theorem positive (k : Nat)
  shows 1 ≤ succ(k)
proof
  sorry
`);
    for (const name of ["next", "positive"]) {
      const text = statement(kernel, `${module}.${name}`);
      assert.doesNotMatch(text, /real|complex/i, `${module}.${name}`);
      assert.match(text, /Nat\.Rec\.add"|"fn":"succ"|LessEqual"/, `${module}.${name}`);
    }
  }
});

test("a typing rule concluding membership in ℝ places a numeral beside the value in ℝ", () => {
  for (const [module, rings] of [["Both", both], ["Real", [realRing]]] as const) {
    const kernel = load(module, rings, `
theorem order (z : Set)
  requires member : z ∈ complexCarrier
  shows 1 ≤ re(z)
proof
  sorry

theorem strict (z : Set)
  requires member : z ∈ complexCarrier
  shows 0 < re(z)
proof
  sorry

theorem sum (z : Set)
  requires member : z ∈ complexCarrier
  shows re(z) + 1 = re(z)
proof
  sorry
`);
    assert.match(statement(kernel, `${module}.order`), /\.realLe"/);
    assert.match(statement(kernel, `${module}.strict`), /\.realLess"/);
    assert.match(statement(kernel, `${module}.sum`), /\.realAdd"/);
    for (const name of ["order", "strict", "sum"]) {
      assert.doesNotMatch(statement(kernel, `${module}.${name}`), /complex(Add|One|Zero)|LessEqual"/, `${module}.${name}`);
    }
  }
});

test("a declared result sort places the numeral of an equation beside it among two rings", () => {
  const kernel = load("Result", both, `
theorem counted (z : Set)
  shows count(z) + 1 = 2
proof
  sorry
`);
  const text = statement(kernel, "Result.counted");
  assert.match(text, /Nat\.Rec\.add"|"fn":"succ"/);
  assert.doesNotMatch(text, /real|complex/i);
});

test("operands placed in one ring's sort select that ring's notation", () => {
  const kernel = load("Selected", both, `
theorem sum (x : Real)
  shows x + 1 = 1 + x
proof
  sorry

theorem complexSum (w : Set)
  requires member : w ∈ complexCarrier
  shows w + 1 = 1 + w
proof
  sorry
`);
  assert.match(statement(kernel, "Selected.sum"), /\.realAdd"/);
  assert.doesNotMatch(statement(kernel, "Selected.sum"), /complex/);
  assert.match(statement(kernel, "Selected.complexSum"), /\.complexAdd"/);
});

test("numerals beside nothing placed stay ambiguous among two rings", () => {
  assert.match(failure("Numerals", both, `
theorem numerals
  shows 1 + 1 = 2
proof
  sorry
`), /ambiguous ring notation in 2: the rings ℂ and R are in scope/);
  assert.match(failure("Unplaced", both, `
theorem unplaced (s : Set)
  shows s + 1 = s
proof
  sorry
`), /ambiguous ring notation in s \+ 1/);
});

test("a numeral beside an operand placed nowhere keeps the comparison error of a single ring", () => {
  assert.match(failure("Nowhere", [realRing], `
theorem nowhere (s : Set)
  shows 0 < fst(s)
proof
  sorry
`), /cannot read 0 < fst\(s\): 0 is the numeral of the ring R and fst\(s\) is placed in no ring/);
});

test("an annotation agreeing with the placement changes nothing, and a disagreeing one is an error", () => {
  const kernel = load("Agreeing", both, `
theorem plain (k : Nat)
  shows succ(k) + 1 = succ(succ(k))
proof
  sorry

theorem annotated (k : Nat)
  shows succ(k) + (1:N) = succ(succ(k))
proof
  sorry

theorem realPlain (z : Set)
  requires member : z ∈ complexCarrier
  shows 1 ≤ re(z)
proof
  sorry

theorem realAnnotated (z : Set)
  requires member : z ∈ complexCarrier
  shows (1:R) ≤ re(z)
proof
  sorry
`);
  assert.equal(statement(kernel, "Agreeing.plain").replace(/plain/g, ""), statement(kernel, "Agreeing.annotated").replace(/annotated/g, ""));
  assert.equal(statement(kernel, "Agreeing.realPlain"), statement(kernel, "Agreeing.realAnnotated"));
  assert.match(failure("Disagreeing", both, `
theorem disagreeing (k : Nat)
  shows (succ(k):R) + 1 = succ(succ(k))
proof
  sorry
`), /expression (?:succ\(k\)|k \+ 1) annotated R \(Real\) already has type Nat from its context/);
});
