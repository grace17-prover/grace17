// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// positivity proves 0 < e, 0 ≤ e, and e ≠ 0 along the shape of e.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

test("positivity follows sums, products, quotients, squares, absolute values, roots, and exp", () => {
  const result = checkWorkbenchFiles([{ name: "Signs.g17", source: `module Signs
import Grace.Cumulus.Real.Positivity

theorem sum (x y : Real)
  requires hx : 0 < x
  requires hy : 0 ≤ y
  shows 0 < x + y * y + abs(y)
proof
  positivity

theorem quotient (x y : Real)
  requires hx : 0 < x
  requires hy : 0 < y
  shows 0 < x / (y + 1)
proof
  positivity

theorem nonzero (x : Real)
  requires hx : 0 < x
  shows x * realExp(x) + 2 ≠ 0
proof
  positivity

theorem square (x : Real)
  shows 0 ≤ x * x + realSqrt(abs(x))
proof
  positivity
` }]);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("positivity says what it proves when the sign does not follow", () => {
  assert.throws(() => checkWorkbenchFiles([{ name: "NoSign.g17", source: `module NoSign
import Grace.Cumulus.Real.Positivity

theorem unknown (x : Real)
  shows 0 < x
proof
  positivity
` }]), /positivity could not prove/u);
});
