// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

import test from "node:test";
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import {
  app, createZfgKernel, forallIntro, formatTerm, liftLambda, loadModuleGraph, refl, v,
} from "../src/index.ts";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const root = fileURLToPath(new URL("../lib", import.meta.url));
const lambdaModule = fileURLToPath(new URL("../lib/Grace/Cumulus/Set/Lambda.g17", import.meta.url));

const check = (files: { name: string; source: string }[]) => {
  const result = checkWorkbenchFiles(files) as { ok: boolean; error?: unknown; sorries?: unknown[] };
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 2000));
  assert.deepEqual(result.sorries ?? [], []);
  return result;
};

test("a lambda lifts to a content-named Replacement definition with checked laws", () => {
  const kernel = createZfgKernel();
  loadModuleGraph(kernel, [lambdaModule], [root]);
  const lifted = liftLambda(kernel, "k", app("omega"), app("orderedPair", v("k"), v("c")));
  assert.match(lifted.name, /^λ[0-9a-f]{16}$/u);
  assert.equal(kernel.definitions.get(lifted.name)?.kind, "replacement");
  for (const law of ["member", "lambda", "value", "function_between"]) {
    assert.equal(kernel.theorems.has(`${lifted.name}.${law}`), true, law);
  }
  // The same lambda, its variable renamed, is the same term.
  const again = liftLambda(kernel, "j", app("omega"), app("orderedPair", v("j"), v("c")));
  assert.equal(again.name, lifted.name);
  assert.equal(formatTerm(lifted.term), "(k ∈ ℕ ↦ (k, c))");
});

test("the kernel admits a lifted lambda again only identically", () => {
  const kernel = createZfgKernel();
  loadModuleGraph(kernel, [lambdaModule], [root]);
  const checkpoint = kernel.admissionCheckpoint();
  const lifted = liftLambda(kernel, "k", app("omega"), app("orderedPair", v("k"), v("c")));
  const options = kernel.admissionEventsSince(checkpoint)
    .find(event => event.operation === "defineReplacement")!.payload.options as never;
  const before = kernel.digest();
  // The same definition again: a no-op.
  kernel.defineReplacement(options);
  assert.equal(kernel.digest(), before);
  // The same name with other content: rejected.
  const other = { ...(options as Record<string, unknown>), domain: app("empty") };
  assert.throws(() => kernel.defineReplacement(other as never), /already declared|wrong conclusion/u);
  // A law proved again with its statement: a no-op; an ordinary name: a duplicate.
  const law = `${lifted.name}.value`;
  const statement = kernel.theorems.get(law)!;
  kernel.addTheorem(law, statement, { rule: "theorem", name: law });
  assert.equal(kernel.digest(), before);
  const ordinary = forallIntro("x", refl(v("x")));
  kernel.addTheorem("plain", kernel.checkProof(ordinary), ordinary);
  assert.throws(() => kernel.addTheorem("plain", kernel.checkProof(ordinary), ordinary), /Duplicate/u);
});

test("lambdas are equal up to their variable, reduce in simp, and are typed by typecheck", () => {
  check([{ name: "Lambdas.g17", source: `module Lambdas
import Grace.Cumulus.Set.Lambda
import Grace.Cumulus.Real.FiniteSum
import Grace.Cumulus.Real.Power

theorem same (c : Set)
  shows (k ∈ ℕ ↦ (k, c)) = (j ∈ ℕ ↦ (j, c))
proof
  rfl

theorem beta (c : Set) (n : Nat)
  shows (k ∈ ℕ ↦ (k, c))(n) = (n, c)
proof
  simp

theorem typed (X : Real)
  shows RealSequence((k ∈ ℕ ↦ X ^ k))
proof
  typecheck

theorem bounded (X : Real) (n : Nat)
  shows ∀ k ∈ n, (i ∈ ℕ ↦ X ^ i)(k) ∈ ℝ
proof
  typecheck

theorem step (X : Real) (n : Nat)
  shows ∑ i < succ(n), X ^ i = (∑ i < n, X ^ i) + X ^ n
proof
  rw realPartialSum.succ
  simp
  have sequence : RealSequence((k ∈ ℕ ↦ X ^ k)) by typecheck
  have real := realPartialSum.real with sequence
  linarith
` }]);
});

test("λ x ∈ A, e and fun x ∈ A => e are the same lambda, and a sequence's domain may be left to its position", () => {
  check([{ name: "Spellings.g17", source: `module Spellings
import Grace.Cumulus.Real.Analysis.Sequences
import Grace.Cumulus.Real.Power

theorem same
  shows (k ∈ ℕ ↦ k + 1) = (λ k ∈ ℕ, k + 1) ∧ (λ k ∈ ℕ, k + 1) = (fun j ∈ ℕ => j + 1)
proof
  exact ⟨rfl, rfl⟩

theorem arrow
  shows (fun k ∈ ℕ ↦ k + 1) = (fun k ∈ ℕ => k + 1)
proof
  rfl

theorem sequence (L : Real)
  requires ConvergesTo(fun n => (1 + 1 / n) ^ n, L)
  shows ConvergesTo((λ n, (1 + 1 / n) ^ n), L) ∧ ConvergesTo((n ∈ ℕ ↦ (1 + 1 / n) ^ n), L)
proof
  exact ⟨requirement1, requirement1⟩
` }]);
  const failure = (source: string): string => {
    try {
      const result = checkWorkbenchFiles([{ name: "Bad.g17", source: `module Bad
import Grace.Cumulus.Real.Analysis.Sequences

${source}` }]) as { ok: boolean; error?: { message?: string } };
      assert.equal(result.ok, false);
      return result.error?.message ?? "";
    } catch (error) { return (error as Error).message; }
  };
  assert.match(failure(`theorem bare (L : Real)
  requires ConvergesTo(λ n, n, L)
  shows ConvergesTo(λ n, n, L)
proof
  exact requirement1
`), /write the lambda in parentheses, \(λ x, e\), or as fun x => e/u);
  assert.match(failure(`theorem nowhere
  shows (fun x => x) = (fun x => x)
proof
  rfl
`), /the lambda over x needs a domain/u);
});

test("two modules that do not import each other lift the same lambda, and a third uses both", () => {
  const module = (name: string) => ({ name: `${name}.g17`, source: `module ${name}
import Grace.Cumulus.Set.Lambda

theorem ${name}.same (c : Set)
  shows (k ∈ ℕ ↦ (k, c)) = (j ∈ ℕ ↦ (j, c))
proof
  rfl
` });
  check([module("B"), module("C"), { name: "D.g17", source: `module D
import B
import C

theorem D.both (c : Set) (n : Nat)
  shows (k ∈ ℕ ↦ (k, c))(n) = (n, c)
proof
  simp
` }]);
});

test("a sum in a commutative ring reads with its body, and R[n] casts a natural", () => {
  check([{ name: "RingSum.g17", source: `module RingSum
import Grace.Cumulus.Algebra.Ring.Binomial

section Rings
variable (R : Set)
hypothesis ring : CommRing(R)

theorem expansion (x y : R) (n : Nat)
  shows (x + y) ^ n = ∑ k ≤ n, R[n choose k] * x ^ k * y ^ (n - k)
proof
  exact binomial at R, x, y, n with *
end Rings
` }]);
});
