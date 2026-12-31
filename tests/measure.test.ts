// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Recursion justified by a measure: `measure μ by tactic` after the body,
// `measure μ` with a proof of one bullet per recursive call, lexicographic
// pairs, a measure inferred when none is written, and the failures.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (body: string) => checkWorkbenchFiles([{ name: "Measured.g17", source: `module Measured
import Grace.Cumulus.Set.Ordinal.Recursion
${body}` }]);
const messages = (result: ReturnType<typeof check>): string => JSON.stringify(result).slice(0, 2000);

test("measure μ by tactic defines the function, states its equation, and types its result", () => {
  const result = check(`
def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd(b, a % b)
measure b by omega

theorem gcd.zero_right (a : Nat)
  shows gcd(a, 0) = a
proof
  unfold gcd
  simp

theorem gcd.step (a b : Nat)
  requires nonzero : b ≠ 0
  shows gcd(a, b) = gcd(b, a % b)
proof
  rw gcd.equation
  simp [nonzero]

theorem gcd.typed (a b : Nat)
  shows Nat(gcd(a, b))
proof
  typecheck
`);
  assert.equal(result.ok, true, messages(result));
});

test("measure μ with a proof takes one bullet per recursive call, under the conditions of its branches", () => {
  const result = check(`
def halving (n : Nat) : Nat :=
  if n < 2 then 0 else halving(n - 2) + 1
measure n
proof
. omega

def countdown (m n : Nat) : Nat :=
  if n = 0 then (if m = 0 then 0 else countdown(m - 1, 5)) else countdown(m, n - 1)
measure 6 * m + n
proof
. omega
. omega

theorem countdown.zero
  shows countdown(0, 0) = 0
proof
  unfold countdown
  simp
`);
  assert.equal(result.ok, true, messages(result));
});

test("a pair of naturals measures lexicographically, so the second argument may grow", () => {
  const result = check(`
def drain (m n : Nat) : Nat :=
  if n = 0 then (if m = 0 then 0 else drain(m - 1, m * m)) else drain(m, n - 1)
measure (m, n) by omega
`);
  assert.equal(result.ok, true, messages(result));
});

test("without a measure, a parameter or a pair that decreases at every call is found", () => {
  const result = check(`
def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd(b, a % b)

def drain (m n : Nat) : Nat :=
  if n = 0 then (if m = 0 then 0 else drain(m - 1, m * m)) else drain(m, n - 1)

theorem gcd.zero_right (a : Nat)
  shows gcd(a, 0) = a
proof
  rw gcd
  simp
`);
  assert.equal(result.ok, true, messages(result));
});

test("a decrease that fails names the call, its conditions, and the goal", () => {
  assert.throws(() => check(`
def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd(b, a % b)
measure a by omega
`), /the recursive call gcd\(b, a % b\), where ¬\(b = 0\), must have a smaller measure than gcd\(a, b\): omega could not prove b < a/);
});

test("the proof has one bullet per recursive call", () => {
  assert.throws(() => check(`
def countdown (m n : Nat) : Nat :=
  if n = 0 then (if m = 0 then 0 else countdown(m - 1, 5)) else countdown(m, n - 1)
measure 6 * m + n
proof
. omega
`), /countdown makes 2 recursive calls, so the proof needs 2 bullets, one per call in order; it has 1/);
});

test("a definition that never decreases is refused", () => {
  assert.throws(() => check(`
def loop (n : Nat) : Nat :=
  if n = 0 then 0 else loop(n + 1)
`), /loop calls itself, and no parameter decreases at every call by omega/);
});

test("Ackermann's function, with a call inside a call, is found its lexicographic measure", () => {
  const result = check(`
def ack (m n : Nat) : Nat :=
  if m = 0 then n + 1
  else if n = 0 then ack(m - 1, 1)
  else ack(m - 1, ack(m, n - 1))

theorem ack.zero (n : Nat)
  shows ack(0, n) = n + 1
proof
  unfold ack
  simp

theorem ack.typed (m n : Nat)
  shows Nat(ack(ack(m, n), n))
proof
  typecheck
`);
  assert.equal(result.ok, true, messages(result));
});

test("McCarthy's 91 function terminates by what its results ensure, proved along the same induction", () => {
  const result = check(`
def f91 (n : Nat) : Nat :=
  if 100 < n then n - 10 else f91(f91(n + 11))
measure 101 - n
ensures n < f91(n) + 11

theorem f91.large (n : Nat)
  requires big : 100 < n
  shows f91(n) = n - 10
proof
  rw f91
  simp [big]

theorem f91.above (n : Nat)
  shows n < f91(n) + 11
proof
  exact f91.ensures at n
`);
  assert.equal(result.ok, true, messages(result));
});

test("omega relates a truncated difference whose operand is a sum", () => {
  const result = check(`
theorem shrink (n : Nat)
  requires small : n ≤ 100
  shows 101 - (n + 11) < 101 - n
proof
  omega
`);
  assert.equal(result.ok, true, messages(result));
});

test("a measure may be any ordinal, its decreases proved as memberships", () => {
  const result = check(`
def drain (m n : Nat) : Nat :=
  if n = 0 then (if m = 0 then 0 else drain(m - 1, m * m)) else drain(m, n - 1)
measure ordinalAdd(ordinalMul(ω, m), n)
proof
. have order : m - 1 < m ∨ (m - 1 = m ∧ m * m < n) by omega
  have smaller := lexMeasure.less with order
  unfold lexMeasure at smaller
  exact smaller
. have order : m < m ∨ (m = m ∧ n - 1 < n) by omega
  have smaller := lexMeasure.less with order
  unfold lexMeasure at smaller
  exact smaller
`);
  assert.equal(result.ok, true, messages(result));
});

test("parameters that change range over ℤ or ℝ, and a parameter passed along unchanged may have any type", () => {
  const result = check(`
def climb (z : Integer) (n : Nat) : Integer :=
  if n = 0 then z else climb(z + 1, n - 1)

def tower (A : Set) (n : Nat) : Set :=
  if n = 0 then A else 𝒫(tower(A, n - 1))

def times (k : Nat) (n : Nat) : Nat :=
  if n = 0 then 0 else k + times(k, n - 1)

theorem tower.zero (A : Set)
  shows tower(A, 0) = A
proof
  unfold tower
  simp

theorem climb.typed (z : Integer) (n : Nat)
  shows Integer(climb(z, n))
proof
  typecheck
`);
  assert.equal(result.ok, true, messages(result));
});

test("a parameter that changes must range over a set", () => {
  assert.throws(() => check(`
def wander (x : Set) (n : Nat) : Set :=
  if n = 0 then x else wander(𝒫(x), n - 1)
measure n by omega
`), /x changes from call to call, so it ranges over a set/);
});

test("definitions by a measure over different types stand side by side in one module", () => {
  const result = check(`
def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd(b, a % b)

def climb (z : Integer) (n : Nat) : Integer :=
  if n = 0 then z else climb(z + 1, n - 1)
`);
  assert.equal(result.ok, true, messages(result));
});

test("merge sort: merge by the sum of the lengths, and msort by the length, splitting the list in half", () => {
  const result = check(`import Grace.Cumulus.List.Lists
import Grace.Cumulus.List.TakeDrop
import Grace.Cumulus.Nat.Division

def merge (xs ys : List(ℕ)) : List(ℕ) :=
  if xs = [] then ys
  else if ys = [] then xs
  else if listHeadOr(0, xs) ≤ listHeadOr(0, ys) then listHeadOr(0, xs) :: merge(listTail(xs), ys)
  else listHeadOr(0, ys) :: merge(xs, listTail(ys))
measure length(xs) + length(ys)
proof
. have shorter := listTail.length at ℕ, xs with h1
  omega
. have shorter := listTail.length at ℕ, ys with h2
  omega

def msort (xs : List(ℕ)) : List(ℕ) :=
  if length(xs) < 2 then xs
  else merge(msort(listTake(quotientNat(length(xs), 2), xs)), msort(listDrop(quotientNat(length(xs), 2), xs)))
measure length(xs)
proof
. have bound : quotientNat(length(xs), 2) ≤ length(xs)
    have half := quotientNat.equation at 2, length(xs)
    omega
  have taken := listTake.length at ℕ, xs, quotientNat(length(xs), 2) with bound
  rw taken
  have half := quotientNat.equation at 2, length(xs)
  omega
. have bound : quotientNat(length(xs), 2) ≤ length(xs)
    have half := quotientNat.equation at 2, length(xs)
    omega
  have positive : 1 ≤ quotientNat(length(xs), 2)
    have half := quotientNat.equation at 2, length(xs)
    omega
  have dropped := listDrop.length at ℕ, xs, quotientNat(length(xs), 2) with bound
  omega

theorem msort.typed (xs : List(ℕ))
  shows List(ℕ, msort(xs))
proof
  typecheck

theorem merge.nil_left (ys : List(ℕ))
  shows merge([], ys) = ys
proof
  have empty : List(ℕ, []) by typecheck
  unfold merge
  simp
`);
  assert.equal(result.ok, true, messages(result));
});

test("merge sort by clauses and /, with its measures and decreases found", () => {
  const result = checkWorkbenchFiles([{ name: "Sorting.g17", source: `module Sorting
import Grace.Cumulus.List.Halves

def merge (xs ys : List(ℕ)) : List(ℕ)
  | [], ys => ys
  | x :: xt, [] => x :: xt
  | x :: xt, y :: yt => if x ≤ y then x :: merge(xt, y :: yt) else y :: merge(x :: xt, yt)

def msort (xs : List(ℕ)) : List(ℕ) :=
  if length(xs) < 2 then xs
  else merge(msort(listTake(length(xs) / 2, xs)), msort(listDrop(length(xs) / 2, xs)))

theorem merge.nil_left (ys : List(ℕ))
  shows merge([], ys) = ys
proof
  simp [merge]

theorem merge.cons_cons (x y : Nat) (xt yt : List(ℕ))
  requires le : x ≤ y
  shows merge(x :: xt, y :: yt) = x :: merge(xt, y :: yt)
proof
  simp [merge, le]

theorem msort.typed (xs : List(ℕ))
  shows List(ℕ, msort(xs))
proof
  typecheck
` }]);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 2000));
});

test("clauses must cover every case", () => {
  assert.throws(() => check(`import Grace.Cumulus.List.Lists

def firsts (xs ys : List(ℕ)) : List(ℕ)
  | [], ys => ys
  | x :: xt, y :: yt => x :: firsts(xt, yt)
measure length(xs)
`), /the clauses do not cover the case xs = _ :: _, ys = \[\]/);
});

test("simp [f] unfolds a definition by well-founded recursion once per call", () => {
  const result = check(`
def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd(b, a % b)

theorem gcd.zero_right (a : Nat)
  shows gcd(a, 0) = a
proof
  simp [gcd]
`);
  assert.equal(result.ok, true, messages(result));
});

test("a quotient beside a real is real division, and between naturals the natural quotient", () => {
  const result = checkWorkbenchFiles([{ name: "Quotient.g17", source: `module Quotient
import Grace.Cumulus.Real.Exp
import Grace.Cumulus.Nat.Division

theorem real (n : Nat) (x : Real)
  requires same : x = 1 / n
  shows x = realDiv(realOne, realNat(n))
proof
  exact same

theorem natural (n m : Nat)
  requires same : m = n / 2
  shows m = quotientNat(n, 2)
proof
  exact same
` }]);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 2000));
});

test("merge sort computes: clauses test constructors by their recognizers, and eval runs the proved equations", () => {
  const result = checkWorkbenchFiles([{ name: "Running.g17", source: `module Running
import Grace.Cumulus.List.Halves
import Grace.Cumulus.List.IfThenElse

def merge (xs ys : List(ℕ)) : List(ℕ)
  | [], ys => ys
  | x :: xt, [] => x :: xt
  | x :: xt, y :: yt => if x ≤ y then x :: merge(xt, y :: yt) else y :: merge(x :: xt, yt)

def msort (xs : List(ℕ)) : List(ℕ) :=
  if length(xs) < 2 then xs
  else merge(msort(listTake(length(xs) / 2, xs)), msort(listDrop(length(xs) / 2, xs)))

def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd(b, a % b)

eval msort([5, 3, 9, 1, 4, 1, 8])
eval gcd(1071, 462)

theorem gcd.example
  shows gcd(12, 18) = 6
proof
  compute
` }]);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 2000));
  const values = (result as unknown as { evaluations: { value: string }[] }).evaluations.map(item => item.value);
  assert.deepEqual(values, ["[1, 1, 3, 4, 5, 8, 9]", "21"]);
});

test("merge sort over any set with a Boolean comparison le : A × A → 𝔹, the clauses leaving A and le out", () => {
  const result = checkWorkbenchFiles([{ name: "Generic.g17", source: `module Generic
import Grace.Cumulus.List.Halves
import Grace.Cumulus.List.IfThenElse
import Grace.Cumulus.Set.Booleans

def merge (A : Set) (le : A × A → 𝔹) (xs ys : List(A)) : List(A)
  | [], ys => ys
  | x :: xt, [] => x :: xt
  | x :: xt, y :: yt => if le((x, y)) then x :: merge(A, le, xt, y :: yt) else y :: merge(A, le, x :: xt, yt)

def msort (A : Set) (le : A × A → 𝔹) (xs : List(A)) : List(A) :=
  if length(xs) < 2 then xs
  else merge(A, le, msort(A, le, listTake(length(xs) / 2, xs)), msort(A, le, listDrop(length(xs) / 2, xs)))

theorem msort.typed (A : Set) (le : A × A → 𝔹) (xs : List(A))
  shows List(A, msort(A, le, xs))
proof
  typecheck

-- Instantiated with a comparison whose value law and function law are
-- registered, the generic sort computes.
defgraph natLe (p ∈ ℕ × ℕ) : 𝔹 := memberTest(succ(snd(p)), fst(p))
proof
  typecheck

register computation natLe.value
register computation natLe.function

eval msort(ℕ, natLe, [5, 3, 9, 1, 4, 1, 8])
` }]);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 2000));
  const values = (result as unknown as { evaluations: { value: string }[] }).evaluations.map(item => item.value);
  assert.deepEqual(values, ["[1, 1, 3, 4, 5, 8, 9]"]);
});
