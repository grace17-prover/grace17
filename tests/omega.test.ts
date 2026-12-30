// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// linarith over ℤ and omega over ℤ and ℕ: the discreteness of the integers,
// case splits, truncated subtraction, and remainders by literals.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";

const check = (name: string, body: string) =>
  checkWorkbenchFiles([{ name: `${name}.g17`, source: `module ${name}\nimport Grace.Cumulus.Int\n${body}` }]);

test("linarith decides linear arithmetic over ℤ, using that the integers are discrete", () => {
  const result = check("IntegerLinarith", `
theorem solve (x y : Integer)
  requires first : 3 * x + 2 * y = 7
  requires second : x - y = 4
  shows x = 3
proof
  linarith

theorem between (x : Integer)
  requires low : 1 < x
  requires high : x < 3
  shows x = 2
proof
  linarith

theorem rounding (x : Integer)
  requires h : 0 < 2 * x
  shows 1 ≤ x
proof
  linarith
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("omega splits cases and moves facts about naturals to ℤ", () => {
  const result = check("Omega", `
theorem split (x : Integer)
  requires a : x ≠ 0
  requires b : 0 ≤ x
  shows 1 ≤ x
proof
  omega

theorem either (x : Integer)
  requires h : x = 1 ∨ x = 2
  shows 0 < x ∧ x < 3
proof
  omega

theorem naturals (a b c : Nat)
  requires sum : a + b = 10
  requires small : b ≤ 3
  requires double : c = 2 * a
  shows 14 ≤ c
proof
  omega

theorem successor (n : Nat)
  shows n + 1 ≠ 0 ∧ n + 1 = succ(n)
proof
  omega

theorem truncated (a b : Nat)
  shows a - b ≤ a
proof
  omega

theorem remainder (n : Nat)
  shows n % 2 = 0 ∨ n % 2 = 1
proof
  omega

theorem literal_difference (a : Nat)
  requires big : 3 ≤ a
  shows a - 3 + 3 = a ∧ a - 1 ≤ a
proof
  omega
`);
  assert.equal(result.ok, true, JSON.stringify(result.diagnostics));
});

test("omega says what it could not prove", () => {
  assert.throws(() => check("OmegaFails", `
theorem wrong (x : Integer)
  requires h : 0 ≤ x
  shows 1 ≤ x
proof
  omega
`), /omega could not prove 1 ≤ x from the linear facts about integers in context/u);
});

test("omega opens a remainder's existential under a name no fact's proof uses", () => {
  // bound is proved by omega, which opened the same existential inside its
  // proof; dropped's proof carries that opening. The witness of the final
  // call must differ from it, whatever the order of the facts.
  const result = checkWorkbenchFiles([{ name: "Witness.g17", source: `module Witness
import Grace.Cumulus.List.Lists
import Grace.Cumulus.List.TakeDrop
import Grace.Cumulus.Nat.Division

theorem drop.half_shorter (xs : List(ℕ))
  requires big : ¬(length(xs) < 2)
  shows length(listDrop(quotientNat(length(xs), 2), xs)) < length(xs)
proof
  have half := quotientNat.equation at 2, length(xs)
  have positive : 1 ≤ quotientNat(length(xs), 2) by omega
  have bound : quotientNat(length(xs), 2) ≤ length(xs) by omega
  have dropped := listDrop.length at ℕ, xs, quotientNat(length(xs), 2) with bound
  omega
` }]);
  assert.equal(result.ok, true);
});

test("omega knows a quotient by a literal, proves a case split of three, and closes ∃ from contradictory facts", () => {
  const result = checkWorkbenchFiles([{ name: "Quotients.g17", source: `module Quotients
import Grace.Cumulus.Int
import Grace.Cumulus.Nat.Division

theorem split (n : Nat)
  shows n = 3 * (n / 3) + n % 3
proof
  omega

theorem three (n : Nat)
  shows n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2
proof
  omega

theorem coins (n : Nat)
  requires big : 8 ≤ n
  shows ∃ a ∈ ℕ, ∃ b ∈ ℕ, n = 3 * a + 5 * b
proof
  induction n
  | 0 => omega
  | k + 1 using ih =>
    intro h
    by_cases small : k < 8
    . exact ⟨1, 1, (by omega)⟩
    . obtain ⟨a, aNat, b, bNat, eq⟩ := ih with (by omega)
      by_cases bZero : b = 0
      . exact ⟨a - 3, 2, (by omega)⟩
      . exact ⟨a + 2, b - 1, (by omega)⟩
` }]);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 2000));
});

test("omega is exact over ℤ: divisibility of equations and tightened inequalities", () => {
  const result = checkWorkbenchFiles([{ name: "Exact.g17", source: `module Exact
import Grace.Cumulus.Int

theorem parity_int (a b : Integer)
  shows ¬(2 * a = 2 * b + 1)
proof
  omega

theorem parity_nat (a b : Nat)
  shows 2 * a ≠ 2 * b + 1
proof
  omega

theorem three (x y : Integer)
  requires h : 3 * x + 6 * y = 7
  shows False
proof
  omega

theorem two_equations (a k m : Integer)
  requires even : a = 2 * k
  requires odd : a = 2 * m + 1
  shows False
proof
  omega

theorem mod_three (x y : Nat)
  requires h : x = 3 * y + 1
  shows x ≠ 3 * y + 2 ∧ x ≠ 6
proof
  omega

theorem bounded (x : Integer)
  requires low : 0 < 2 * x
  requires high : 2 * x < 2
  shows False
proof
  omega
` }]);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 2000));
});

test("omega relates a remainder to a quotient of a difference, as in the coin problem by cases", () => {
  const result = checkWorkbenchFiles([{ name: "Coins.g17", source: `module Coins
import Grace.Cumulus.Int
import Grace.Cumulus.Nat.Division

theorem coins (n : Nat)
  requires big : 8 ≤ n
  shows ∃ a ∈ ℕ, ∃ b ∈ ℕ, n = 3 * a + 5 * b
proof
  have cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega
  rcases cases with r | r | r
  . exact ⟨n / 3, 0, (by omega)⟩
  . exact ⟨(n - 10) / 3, 2, (by omega)⟩
  . exact ⟨(n - 5) / 3, 1, (by omega)⟩

theorem pure_nat (n q p r : Nat)
  requires big : 10 ≤ n
  requires e1 : n = 3 * q + 1
  requires e2 : n - 10 = 3 * p + r
  requires high : r < 3
  shows n = 3 * p + 10
proof
  omega
` }]);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 2000));
});
