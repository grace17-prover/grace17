// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import {
  andElimLeft, app, axiom, callNative, callNativeNat, compileProofMachine, createZfgKernel, elaborateModule,
  exportTheorem, loadModuleGraph, proveRefinement, verifyProofMachine,
} from "../src/index.ts";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const root = fileURLToPath(new URL("../lib", import.meta.url));
const data = fileURLToPath(new URL("../lib/Grace/Core/Data.g17", import.meta.url));

test("declares set-encoded ADTs and executes generic structural recursion", () => {
  const kernel = createZfgKernel();
  loadModuleGraph(kernel, [data], [root]);
  const list = kernel.datatypes.get("Grace.Core.Data.List.inductive")!;
  assert.equal(list.predicate, "Grace.Core.Data.List");
  assert.deepEqual(list.parameters, ["A"]);
  assert.equal(list.setTheoreticEncoding, true);
  assert.deepEqual(list.constructors.map(item => [item.name, item.recursiveFields]), [
    ["Grace.Core.Data.List.nil", []],
    ["Grace.Core.Data.List.cons", [1]],
  ]);
  const declaration = kernel.definitions.get("Grace.Core.Data.List.inductive")!;
  assert.equal(declaration.properties.has("representation.nil"), true);
  assert.equal(declaration.properties.has("representation.cons"), true);
  assert.equal(declaration.properties.has("constructor.cons"), true);
  assert.equal(declaration.properties.has("injective.cons"), true);
  assert.equal(declaration.properties.has("disjoint.nil.cons"), true);
  assert.equal(declaration.properties.has("cases"), true);

  const xs = app("Grace.Core.Data.List.cons", app("empty"),
    app("Grace.Core.Data.List.cons", app("empty"), app("Grace.Core.Data.List.nil")));
  const omega = app("omega");
  const typing = proveRefinement(kernel, xs, "Grace.Core.Data.List", [omega], [], [andElimLeft(axiom("set.infinity"))]);
  assert.ok(typing);
  kernel.checkProof(typing!);
  assert.equal(callNativeNat(kernel, "Grace.Core.Data.ListOps.length", [omega, xs]), 2n);
  const mirrored = callNative(kernel, "Grace.Core.Data.TreeOps.mirror", [
    omega,
    { tag: "app", fn: "Grace.Core.Data.Tree.node", args: [
      { tag: "app", fn: "Grace.Core.Data.Tree.leaf", args: [1n] },
      { tag: "app", fn: "Grace.Core.Data.Tree.leaf", args: [2n] },
    ] },
  ]).value;
  assert.deepEqual(mirrored, { tag: "app", fn: "Grace.Core.Data.Tree.node", args: [
    { tag: "app", fn: "Grace.Core.Data.Tree.leaf", args: [2n] },
    { tag: "app", fn: "Grace.Core.Data.Tree.leaf", args: [1n] },
  ] });
  kernel.checkProof(kernel.theoremProofs.get("Grace.Core.Data.TreeOps.mirror.involutive")!);
  verifyProofMachine(kernel, compileProofMachine(exportTheorem(kernel, "Grace.Core.Data.TreeOps.mirror.involutive")));
  const computation = exportTheorem(kernel, "Grace.Core.Data.ListOps.length.two");
  assert.equal(computation.proof.nodes.length, 1);
  assert.equal(computation.proof.nodes[0]!.payload.rule, "compute");

  const principles = elaborateModule(kernel, `
module DataPrinciples
namespace DataPrinciples
import Grace.Core.Data
open Grace.Core.Data.List

lemma cons.injective (x xs y ys : Set)
  requires h : cons(x, xs) = cons(y, ys)
  shows x = y and xs = ys
proof
  settle with inductive.injective.cons

lemma nil.not_cons (x xs : Set)
  shows not (nil = cons(x, xs))
proof
  settle with inductive.disjoint.nil.cons

lemma exhaust (A : Set, xs : Grace.Core.Data.List(A))
  shows xs = nil or exists head, exists tail, (head in A and Grace.Core.Data.List(A, tail)) and xs = cons(head, tail)
proof
  settle with inductive.cases

end DataPrinciples
`);
  assert.deepEqual(principles.theorems, [
    "DataPrinciples.cons.injective", "DataPrinciples.nil.not_cons", "DataPrinciples.exhaust",
  ]);
});

test("rejects non-decreasing recursion over a user datatype", () => {
  const kernel = createZfgKernel();
  assert.throws(() => elaborateModule(kernel, `
datatype Chain
  | done
  | next(rest : self)

define loop (xs : Chain) -> Chain
  | Chain.done => Chain.done
  | Chain.next(rest) => loop(Chain.next(rest))
`), /not on a structurally smaller value/);
});

test("every constructor field has a projection, and simp refutes an equation of different constructors", () => {
  const result = checkWorkbenchFiles([{ name: "Shapes.g17", source: `module Shapes
import Grace.Core.List

datatype Shape(A : Set)
  | circle(radius : A)
  | rect(width : A, inner : self)

theorem rect.width_value (w s : Set)
  shows Shape.rect.width(Shape.rect(w, s)) = w
proof
  simp [Shape.rect.width]

theorem circle.width_value (r : Set)
  shows Shape.rect.width(Shape.circle(r)) = ∅
proof
  simp [Shape.rect.width]

theorem tail_value (x : Set) (xs : List(ℕ))
  shows List.cons.tail(x :: xs) = xs
proof
  simp [List.cons.tail]

theorem width.member (A : Set) (p : Shape(A))
  requires built : p = Shape.rect(Shape.rect.width(p), Shape.rect.inner(p))
  shows Shape.rect.width(p) ∈ A
proof
  induction p
  | Shape.circle(r) =>
    intros built
    simp at built
  | Shape.rect(w, q) using ih =>
    intros built
    simp [Shape.rect.width]

theorem distinct (x : Set) (xs : List(ℕ))
  shows ¬(x :: xs = [])
proof
  simp
` }]);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 2000));
});
