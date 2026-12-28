# Arithmetic

Most proofs end in a calculation: an identity in a ring, an inequality that
follows from others, or a fact about integers that holds by cases. In
Grace17 these steps are one tactic each. This page shows which tactic does
which job, what each one needs from the context, and what it cannot do
yet. Every example below is checked.

| You want to prove | Over | Use |
|---|---|---|
| an identity, `(x + 1)(x − 1) = x² − 1` | any commutative ring | `ring` |
| an equation that is a sum of multiples of hypotheses | any commutative ring | `linear_combination` |
| a linear inequality or equation from others | ℝ, ℚ, ℤ | `linarith` |
| a linear fact over the integers or naturals, with cases | ℤ, ℕ | `omega` |

Import `Grace.Cumulus.Int` for the integer tactics and the integer
numerals. The reals need `Grace.Cumulus.Real.Natural` for their numerals.

## Numbers mean what they say

A literal takes the sort of the place it stands in. Beside an integer, `3`
is the integer three; beside a real it is the real three; as an exponent it
is a natural number. In

```g17
theorem solve (x y : Integer)
  requires first : 3 * x + 2 * y = 7
  requires second : x - y = 4
  shows x = 3
proof
  linarith
```

every literal is an integer, and so is the `3` in the conclusion. I made a
literal that has no numeral in its sort an error rather than a guess: without
the real numerals imported, `4 * x` for a real `x` is rejected with

```text
the literal 4 stands where a Real is expected, but no Real numeral notation
for 4 is in scope: import Grace.Cumulus.Real.Natural, which declares the
Real numerals; it is not read as the natural number 4
```

It is never quietly the natural number 4 multiplied by a real, which would
make a later step fail for a reason you cannot see. When the place does not
decide the sort, annotate the literal: `(2:R)` is the real two and `(2:N)`
the natural two. A function defined over ℝ reads its argument in ℝ, so
`realExp(1)` is the exponential at the real one.

## `ring`: identities

`ring` proves an equation that holds in every commutative ring by
normalizing both sides to polynomials.

```g17
theorem difference_of_squares (x : Integer)
  shows (x + 1) * (x - 1) = x * x - 1
proof
  ring
```

It reads numerals as coefficients in their ring, so `2 * x` and `x + x`
normalize alike. It proves equalities only; for an equation that depends on
hypotheses, use `linear_combination`.

## `linear_combination`: equations from equations

When the goal is a sum of multiples of hypotheses, name the combination and
`linear_combination` checks it with `ring`:

```g17
theorem scaled (x y : Integer)
  requires first : 3 * x + 2 * y = 7
  requires second : x - y = 4
  shows 5 * x = 15
proof
  linear_combination first + 2 * second
```

The goal minus the combination must be an identity. The coefficients may be
any terms of the ring, not only numerals.

## `linarith`: linear inequalities

`linarith` proves a linear comparison or equation from the linear facts in
context, or finds them contradictory. It works over the reals, the
rationals, and the integers.

```g17
theorem chain (a b c : Real)
  requires ab : a ≤ b
  requires bc : b < c
  shows a < c + 1
proof
  linarith
```

The proof it builds is a certificate: a nonnegative combination of the
hypotheses that gives a contradiction with the negated goal, checked with
the order laws of the carrier. Products of two variables are atoms to it,
so `x * y` is one unknown; it does not multiply hypotheses together.

Over the integers it also knows that there is nothing strictly between `n`
and `n + 1`. A strict fact `a < b` is used as `a + 1 ≤ b`, and a goal that
does not follow over the rationals is argued by contradiction with that
strengthening. So it proves facts that are false for fractions:

```g17
theorem between (x : Integer)
  requires low : 1 < x
  requires high : x < 3
  shows x = 2
proof
  linarith
```

## `omega`: integers and naturals, by cases

`omega` decides linear arithmetic over ℤ and ℕ, including the case analysis
that a human does without thinking. It takes the goal and the local facts
apart:

- a disjunction among the facts is split into its cases;
- a fact `a ≠ b` is split into `a < b` and `b < a`;
- a conjunction is taken apart, and a conjunction in the goal proved side
  by side;
- a goal `P → Q`, `¬P`, or `a ≠ b` assumes its premise, and a goal `P ∨ Q`
  is argued by contradiction.

Each case is then decided as `linarith` decides integer problems.

```g17
theorem cases (x : Integer)
  requires h : x = 1 ∨ x = 2
  shows 0 < x ∧ x < 3
proof
  omega
```

Natural numbers are moved to the integers, as Lean's `omega` does: each
natural becomes an integer that is at least 0, sums and products of
naturals become sums and products of integers, and the goal is proved over
ℤ and moved back.

```g17
theorem budget (a b c : Nat)
  requires total : a + b = 10
  requires small : b ≤ 3
  requires double : c = 2 * a
  shows 14 ≤ c
proof
  omega

theorem away_from_zero (n : Nat)
  requires positive : n ≠ 0
  shows 1 ≤ n
proof
  omega
```

Subtraction of naturals stops at zero, `3 − 5 = 0`, and `omega` handles it
by cases: when `b ≤ a`, `a − b` is the integer difference, and otherwise it
is 0.

```g17
theorem truncated (a b : Nat)
  shows a - b ≤ a ∧ (b ≤ a → a - b + b = a)
proof
  omega
```

A remainder by a literal, `n % k`, brings `0 ≤ n % k < k` and
`n = k * q + n % k` for a new quotient `q`:

```g17
theorem parity (n : Nat)
  shows n % 2 = 0 ∨ n % 2 = 1
proof
  omega
```

When `omega` fails, it says which goal it could not prove:

```text
omega could not prove ⊥ from the linear facts about integers in context
```

## What these tactics do not do yet

- **Divisibility.** `2x = 2y + 1` has no integer solutions, because the left
  side is even and the right side odd. Seeing that needs the gcd of the
  coefficients, which `omega` does not use yet; it fails on this goal.
- **Products of hypotheses.** `0 ≤ x` and `0 ≤ y` give `0 ≤ x * y`, but
  `linarith` treats `x * y` as an unknown. Prove the product fact first, with
  the ordered-ring lemmas, and give it to `linarith`. A `nlinarith` that
  tries such products is planned.
- **Fields.** Clearing denominators, as Lean's `field_simp` does, is
  planned; today `ring` handles division by a literal only.

## Every step is checked

None of these tactics is trusted. Each one builds a proof from the axioms,
from the order laws of ℤ and ℝ, the ring laws, and natural deduction for
the case splits, and the kernel checks it like any other proof. A bug in a
tactic can make it fail; it cannot make a false theorem check.
