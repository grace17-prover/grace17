// Part of the Grace17 proof assistant for mathematics based on set theory.
// Copyright (c) 2026 Grant Passmore.
// Released under the Apache License 2.0. See LICENSE in the repository root.
// Authors: Grant Passmore

// Mixfix patterns with word and bracket literals, `_ ≡ _ (mod _)`: the
// declaration forms, the argument order a target names, the choice between
// the declarations for ℕ and for ℤ by the operands' sorts, a name `mod`
// elsewhere, and printing back as written.

import assert from "node:assert/strict";
import test from "node:test";
import { checkWorkbenchFiles } from "../src/workbench.ts";
import { formatMixfixPattern, parseMixfixPattern, type MixfixPattern } from "../src/mixfix-pattern.ts";

const header = "module MixfixWords\nimport Grace.Cumulus.NumberTheory.ModularMore\nimport Grace.Cumulus.NumberTheory.ChineseRemainder\n";

const check = (source: string) => checkWorkbenchFiles([{ name: "MixfixWords.g17", source }]);
const failure = (source: string): string => {
  try {
    const result = check(source);
    return result.ok ? "" : JSON.stringify(result);
  } catch (error) {
    return error instanceof Error ? error.message : String(error);
  }
};

test("a pattern reads words and brackets as literal tokens and may end with one", () => {
  const pattern = parseMixfixPattern("_ ≡ _ (mod _)") as MixfixPattern;
  assert.equal(pattern.arity, 3);
  assert.deepEqual(pattern.runs.map(run => run.map(token => `${token.kind}:${token.text}`)),
    [["symbol:≡"], ["open:(", "word:mod"], ["close:)"]]);
  assert.equal(formatMixfixPattern(pattern, ["a", "b", "m"]), "a ≡ b (mod m)");
  assert.equal(formatMixfixPattern(parseMixfixPattern("_ ≡ _ mod _") as MixfixPattern, ["a", "b", "m"]), "a ≡ b mod m");
  assert.equal(formatMixfixPattern(parseMixfixPattern("_ : _ →ₗ[_] _") as MixfixPattern, ["T", "V", "K", "W"]), "T : V →ₗ[K] W");
  assert.equal(formatMixfixPattern(parseMixfixPattern("_ : _ → _") as MixfixPattern, ["f", "A", "B"]), "f : A → B");
  for (const [malformed, reason] of [
    ["≡ _ (mod _)", /starts with a placeholder/],
    ["_ ≡ _ _", /need a literal between them/],
    ["_ ≡ _ (mod _", /brackets of a mixfix pattern must balance/],
    ["_ ≡ _ mod) _", /brackets of a mixfix pattern must balance/],
    ["_ and _", /belongs to the formula grammar/],
    ["_ ≡ _ (mod, _)", /is not a mixfix literal/],
    ["_", /at least one literal/],
  ] as const) {
    const parsed = parseMixfixPattern(malformed);
    assert.equal(typeof parsed, "string", malformed);
    assert.match(parsed as string, reason, malformed);
  }
});

test("the declaration forms are accepted and malformed ones rejected with a clear message", () => {
  for (const declaration of [
    'notation mixfix "_ ≡ _ [mod _]" => CongruentMod for Nat',
    'notation mixfix "_ ≡ _ mod _" => CongruentMod',
    'notation mixfix "_ ≡ _ (mod _)" => IntegerCongruent($3, $1, $2) for Integer',
    'notation mixfix "_ ≡ _ (mod _)" => CongruentMod($1, $2, $3)',
  ]) {
    assert.equal(failure(header + `\n${declaration}\n`), "", declaration);
  }
  for (const [declaration, message] of [
    ['notation mixfix "_ ≡ _ (mod _" => CongruentMod', /brackets of a mixfix pattern must balance; a mixfix pattern puts literal tokens/],
    ['notation mixfix "_ ≡ _ (mod _)" => IntegerCongruent($3, $1, $1) for Integer', /name each of the 3 placeholders once, \$1 to \$3/],
    ['notation mixfix "_ ≡ _ (mod _)" => IntegerCongruent($4, $1, $2) for Integer', /name each of the 3 placeholders once/],
    ['notation mixfix "_ ≡ _ (mod _)" => IntegerCongruent(m, $1, $2) for Integer', /name each of the 3 placeholders once/],
    ['notation mixfix "_ ≡ _ (mod _)" => CongruentMod for Nat', /already declared in this module for Nat/],
    ['notation mixfix "_ ≡ _ (mod _)" => CongruentMod for NoSuchSort', /NoSuchSort/],
  ] as const) {
    // The duplicate is declared twice; the others once.
    const twice = declaration.endsWith("CongruentMod for Nat");
    const text = failure(header + `\n${declaration}\n${twice ? `${declaration}\n` : ""}`);
    assert.match(text, message, declaration);
  }
});

test("a ≡ b (mod m) over ℕ and over ℤ is the right predicate with the modulus where it belongs", () => {
  const result = check(header + `
theorem nat_form (a b n : Nat)
  requires h : a ≡ b (mod n)
  shows CongruentMod(a, b, n)
proof
  exact h

theorem nat_back (a b n : Nat)
  requires h : CongruentMod(a, b, n)
  shows b ≡ a (mod n)
proof
  exact CongruentMod.symmetric with h

theorem int_form (a b m : Integer)
  requires h : a ≡ b (mod m)
  shows IntegerCongruent(m, a, b)
proof
  exact h

theorem int_numerals (a : Integer)
  requires h : a ≡ 1 (mod 4)
  shows IntegerCongruent((4:Z), a, (1:Z))
proof
  exact h

theorem crt (m n a b : Integer)
  requires coprime : IntegerCoprime(m, n)
  shows ∃ x, Integer(x) ∧ x ≡ a (mod m) ∧ x ≡ b (mod n)
proof
  exact ChineseRemainder.exists with *
`);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 600));
});

test("a natural congruence is never read as an integer one, nor the reverse", () => {
  // The integer statement does not follow from the natural hypothesis: the
  // two readings are different predicates.
  assert.notEqual(failure(header + `
theorem crossed (a b m : Integer)
  requires h : CongruentMod(a, b, m)
  shows a ≡ b (mod m)
proof
  exact h
`), "");
  // Operands of no known sort are not guessed into ℕ.
  assert.match(failure(header + `
theorem unplaced (a b m : Set)
  requires h : a ≡ b (mod m)
  shows a = a
proof
  rfl
`), /cannot read a ≡ b \(mod m\): its operands are placed in no sort, so the declaration of _ ≡ _ \(mod _\) for Integer or Nat is not chosen; annotate an operand, as in \(a:Z\) or \(a:N\)/);
  // Operands of another sort name the declarations in scope.
  assert.match(failure(header + `
import Grace.Cumulus.Real
theorem real (a b m : Real)
  requires h : a ≡ b (mod m)
  shows a = a
proof
  rfl
`), /no notation _ ≡ _ \(mod _\) on ℝ is in scope here; the ones in scope are for Integer or Nat/);
  // With only the natural declaration in scope, integers are an error, not
  // a natural reading.
  assert.match(failure(`module MixfixWords
import Grace.Cumulus.Nat.Mod
import Grace.Cumulus.Int.Ring
predicate NatCongruent (a b n : Nat) := a % n = b % n
notation mixfix "_ ≡ _ (mod _)" => NatCongruent for Nat
theorem integers (a b m : Integer)
  requires h : a ≡ b (mod m)
  shows a = a
proof
  rfl
`), /no notation _ ≡ _ \(mod _\) on ℤ is in scope here; the ones in scope are for Nat/);
  // A numeral is placed in ℕ, so with nothing else to go by the natural
  // declaration is read.
  assert.equal(failure(header + `
theorem numerals
  shows 7 ≡ 2 (mod 5)
proof
  unfold CongruentMod
  compute
`), "");
});

test("a name mod elsewhere keeps its meaning", () => {
  const result = check(header + `
theorem variable_named_mod (mod b : Nat)
  requires h : mod ≡ b (mod mod)
  shows CongruentMod(mod, b, mod)
proof
  exact h

theorem remainder (a n : Nat)
  requires nonzero : n ≠ 0
  shows mod(a, n) < n
proof
  exact mod.less with nonzero

theorem remainder_operand (a b n : Nat)
  requires h : mod(a, n) ≡ b (mod n)
  shows CongruentMod(a % n, b, n)
proof
  exact h

theorem parenthesized (a b n : Nat)
  requires h : (a + b) ≡ (b + a) (mod n)
  shows CongruentMod(a + b, b + a, n)
proof
  exact h
`);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 600));
});

test("congruences print back as a ≡ b (mod m), parenthesized inside a larger formula", () => {
  const result = check(header + `
theorem nat_print (a b n : Nat)
  requires h : CongruentMod(a, b, n)
  shows CongruentMod(a, b, n)
proof
  exact h

theorem int_print (a b m : Integer)
  requires h : IntegerCongruent(m, a, b)
  shows IntegerCongruent(m, a, b)
proof
  exact h

theorem both (a b c m : Integer)
  requires h : IntegerCongruent(m, a, b) ∧ IntegerCongruent(m, b, c)
  shows IntegerCongruent(m, a, b)
proof
  exact h.left
`);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 600));
  const statement = (name: string): string =>
    result.theorems.find((item: { readonly name: string }) => item.name === `MixfixWords.${name}`)!.statement;
  assert.equal(statement("nat_print"), "∀ a b n : ℕ, (a ≡ b (mod n)) → (a ≡ b (mod n))");
  assert.equal(statement("int_print"), "∀ a b m : ℤ, (a ≡ b (mod m)) → (a ≡ b (mod m))");
  assert.equal(statement("both"), "∀ a b c m : ℤ, (a ≡ b (mod m)) ∧ (b ≡ c (mod m)) → (a ≡ b (mod m))");
});

test("the printed form reads back as the same predicate", () => {
  const result = check(header + `
theorem round_trip (a b c m : Integer)
  requires h : (a ≡ b (mod m)) ∧ (b ≡ c (mod m))
  shows IntegerCongruent(m, a, b) ∧ IntegerCongruent(m, b, c)
proof
  exact h
`);
  assert.equal(result.ok, true, JSON.stringify(result).slice(0, 600));
});

test("the longer of two patterns sharing a token wins, and a literal written against its placeholder prints there", () => {
  const source = `module Satisfaction
import Grace.Cumulus.Set

predicate Holds (M σ : Set) := M = σ
predicate HoldsAt (M φ s : Set) := M = φ ∧ s ∈ M
notation mixfix "_ ⊨ _" => Holds
notation mixfix "_ ⊨ _[_]" => HoldsAt

theorem at_point (M φ s : Set)
  requires holds : M ⊨ φ[s]
  shows M ⊨ φ
proof
  obtain ⟨same, _⟩ := holds
  exact same
`;
  const result = checkWorkbenchFiles([{ name: "Satisfaction.g17", source }]) as { ok: boolean; error?: unknown };
  assert.equal(result.ok, true, JSON.stringify(result.error ?? result).slice(0, 1500));
  assert.equal(formatMixfixPattern(parseMixfixPattern("_ ⊨ _[_]") as MixfixPattern, ["M", "φ", "s"]), "M ⊨ φ[s]");
  assert.equal(formatMixfixPattern(parseMixfixPattern("_ ≡ _ (mod _)") as MixfixPattern, ["a", "b", "m"]), "a ≡ b (mod m)");
});
