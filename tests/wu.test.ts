// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { checkWorkbenchFiles } from "../src/workbench.ts";
import { PolynomialRing, reduceByChain } from "../src/wu-ritt.ts";
import { parseWuOptions } from "../src/surface/tactics/wu.ts";

type Checked = { ok: boolean; error?: unknown; theorems: { name: string; steps: { command: string; after: { goals: { goal: string }[] } }[] }[] };

const check = (name: string, source: string): Checked =>
  checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\nimport Grace.Cumulus.Geometry.TriangleCenters\n${source}` }],
    "ZFG", [`${name}.g17`], { includeKernelDetails: false }) as unknown as Checked;

/** The message a failing check reports, whether it throws or returns it. */
const failure = (name: string, source: string): string => {
  try {
    const result = check(name, source);
    return result.ok ? "" : JSON.stringify(result.error ?? result);
  } catch (error) {
    return error instanceof Error ? error.message : String(error);
  }
};

test("the Wu–Ritt search finds c · g = Σ qᵢ · hᵢ with the initials as the multiplier", () => {
  // x₀ free; u · x₁ = v and u · x₂ = v give u · (x₁ − x₂) = h₁ − h₂.
  const ring = new PolynomialRing(4);
  const [u, v, first, second] = [0, 1, 2, 3].map(index => ring.variable(index));
  const h1 = ring.sub(ring.mul(u!, first!), v!);
  const h2 = ring.sub(ring.mul(u!, second!), v!);
  const reduction = reduceByChain(ring, [h1, h2], ring.sub(first!, second!));
  assert.equal(reduction.remainder.size, 0);
  assert.ok(ring.equal(reduction.multiplier, u!));
  const combination = ring.add(ring.mul(reduction.cofactors[0]!, h1), ring.mul(reduction.cofactors[1]!, h2));
  assert.ok(ring.equal(ring.mul(reduction.multiplier, ring.sub(first!, second!)), combination));
  // A non-consequence keeps a remainder.
  assert.ok(reduceByChain(ring, [h1], ring.sub(first!, second!)).remainder.size > 0);
});

test("wu options read in the option style of ring", () => {
  assert.deepEqual(parseWuOptions("(order := [x(o), y(o)]) (nondegenerate := [triangle]) (monomials := 8192)", 1),
    { order: ["x(o)", "y(o)"], nondegenerate: ["triangle"], monomials: 8192 });
  assert.deepEqual(parseWuOptions("", 1).order, undefined);
  assert.throws(() => parseWuOptions("(depth := 2)", 1), /unknown wu option depth/u);
});

test("wu proves equational geometry from the coordinate hypotheses in context", () => {
  const result = check("WuGeometry", `
-- The diagonals of a parallelogram bisect each other.
theorem diagonals (a b c d m : Point)
  requires horizontal : x(b) - x(a) = x(c) - x(d)
  requires vertical : y(b) - y(a) = y(c) - y(d)
  requires middle : Midpoint(m, a, c)
  shows Midpoint(m, b, d)
proof
  obtain ⟨mx, my⟩ := middle
  constructor
  . wu
  . wu

-- Thales: an angle in a semicircle is right.
theorem semicircle (a b p m : Point)
  requires middle : Midpoint(m, a, b)
  requires onCircle : OnCircle(p, m, a)
  shows RightAngle(a, p, b)
proof
  obtain ⟨horizontal, vertical⟩ := middle
  unfold OnCircle at onCircle
  have toP := distanceSquared.coordinates at p, m with *
  have toA := distanceSquared.coordinates at a, m with *
  have angle := angleDot.coordinates at a, p, b with *
  unfold RightAngle
  wu

-- A vertex, the centroid and the opposite midpoint are collinear.
theorem centroid_on_median (a b c g m : Point)
  requires center : Centroid(g, a, b, c)
  requires middle : Midpoint(m, b, c)
  shows Collinear(a, g, m)
proof
  obtain ⟨centerX, centerY⟩ := center
  obtain ⟨middleX, middleY⟩ := middle
  unfold Collinear
  wu

-- The Euler line: H = A + B + C − 2O, so H, G and O are collinear.
theorem euler_line (a b c o g h : Point)
  requires triangle : ¬Collinear(a, b, c)
  requires circle : Circumcenter(o, a, b, c)
  requires center : Centroid(g, a, b, c)
  requires first : PerpendicularDirections(a, h, b, c)
  requires second : PerpendicularDirections(b, h, c, a)
  shows Collinear(h, g, o)
proof
  obtain ⟨toB, toC⟩ := circle
  obtain ⟨centerX, centerY⟩ := center
  have oa := distanceSquared.coordinates at o, a with *
  have ob := distanceSquared.coordinates at o, b with *
  have oc := distanceSquared.coordinates at o, c with *
  have altitudeA := altitude.equation at a, h, b, c with *
  have altitudeB := altitude.equation at b, h, c, a with *
  have eulerX : x(h) = x(a) + x(b) + x(c) - (x(o) + x(o)) by wu (nondegenerate := [triangle])
  have eulerY : y(h) = y(a) + y(b) + y(c) - (y(o) + y(o)) by wu (nondegenerate := [triangle])
  unfold Collinear
  wu
`);
  assert.equal(result.ok, true, JSON.stringify(result.error));
});

test("wu returns the non-degeneracy conditions it cannot discharge as goals", () => {
  const result = check("WuConditions", `
theorem orthocenter_x (a b c o h : Point)
  requires circle : Circumcenter(o, a, b, c)
  requires first : PerpendicularDirections(a, h, b, c)
  requires second : PerpendicularDirections(b, h, c, a)
  requires triangle : ¬Collinear(a, b, c)
  shows x(h) = x(a) + x(b) + x(c) - (x(o) + x(o))
proof
  obtain ⟨toB, toC⟩ := circle
  have oa := distanceSquared.coordinates at o, a with *
  have ob := distanceSquared.coordinates at o, b with *
  have oc := distanceSquared.coordinates at o, c with *
  have altitudeA := altitude.equation at a, h, b, c with *
  have altitudeB := altitude.equation at b, h, c, a with *
  wu
  intro same
  apply triangle
  unfold Collinear
  unfold directionCross
  linear_combination -same

theorem closed_by_linarith (u v p q : Real)
  requires positive : 0 < u
  requires first : u * p = v
  requires second : u * q = v
  shows p = q
proof
  wu
`);
  assert.equal(result.ok, true, JSON.stringify(result.error));
  const steps = result.theorems.find(item => item.name.endsWith("orthocenter_x"))!.steps;
  const after = steps.find(step => step.command === "wu")!.after.goals.map(item => item.goal);
  assert.deepEqual(after, ["x(a) * y(c) + y(a) * x(b) + y(b) * x(c) ≠ x(a) * y(b) + y(a) * x(c) + x(b) * y(c)"]);
});

test("wu reports a non-theorem with its remainder and a missing non-degeneracy condition", () => {
  assert.match(failure("WuNotATheorem", `
theorem wrong (a b m : Point)
  requires middle : Midpoint(m, a, b)
  shows x(m) + x(m) = x(a) + x(b) + x(b)
proof
  obtain ⟨horizontal, vertical⟩ := middle
  wu
`), /wu: the goal is not a consequence of horizontal by Wu's method: in the order .*, the goal reduces to .* = .*, which is not an identity/u);
  assert.match(failure("WuDegenerate", `
theorem needs_condition (u v p q : Real)
  requires first : u * p = v
  requires second : u * q = v
  shows p = q
proof
  wu (nondegenerate := [])
`), /wu needs a non-degeneracy condition: u ≠ 0 is not implied by the listed facts/u);
});
