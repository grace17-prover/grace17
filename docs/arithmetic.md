# Arithmetic

Most proofs end in a calculation: an identity in a ring, an inequality that
follows from others, or a fact about integers that holds by cases. In
Grace17 each of these is one step. This page is my guide to choosing the
tactic for the job, what each one needs from the context, and what none of
them does yet. Every example on the page is checked.

| You want to prove | Over | Use |
|---|---|---|
| an identity, `(x + 1)(x − 1) = x² − 1` | any commutative ring | `ring` |
| an equation that is a sum of multiples of hypotheses | any commutative ring | `linear_combination` |
| an equation that follows from hypotheses where some quantity is nonzero, with the multiples to be found | ℝ, or a field in scope | `wu` |
| a linear inequality or equation from others | ℝ, ℚ, ℤ | `linarith` |
| a linear fact over the integers or naturals, with cases | ℤ, ℕ | `omega` |
| that a real expression is positive, nonnegative, or nonzero | ℝ | `positivity` |

Import `Grace.Cumulus.Int` for the integer tactics and numerals, and
`Grace.Cumulus.Real.Natural` for the real numerals.

## Numbers mean what they say

A literal takes its sort from where it stands. Next to an integer, `3` is
the integer three; next to a real it is the real three; as an exponent it is
a natural number. In

```g17
theorem solve (x y : Integer)
  requires first : 3 * x + 2 * y = 7
  requires second : x - y = 4
  shows x = 3
proof
  linarith
```

every literal is an integer, including the `3` in the conclusion. When a
literal has no numeral in its sort, I made that an error rather than a
guess. Without the real numerals imported, `4 * x` for a real `x` is
rejected with

```text
the literal 4 stands where a Real is expected, but no Real numeral notation
for 4 is in scope: import Grace.Cumulus.Real.Natural, which declares the
Real numerals; it is not read as the natural number 4
```

It is never quietly the natural number 4 times a real, which would only
make some later step fail for a reason you cannot see. Where the context
does not decide the sort, annotate the literal: `(2:R)` is the real two and
`(2:N)` the natural two. A function defined over ℝ reads its argument in ℝ,
so `realExp(1)` is the exponential of the real one.

## `ring`: identities

`ring` proves an equation that holds in every commutative ring. It
normalizes both sides as polynomials and compares them.

```g17
theorem difference_of_squares (x : Integer)
  shows (x + 1) * (x - 1) = x * x - 1
proof
  ring
```

Numerals are coefficients, so `2 * x` and `x + x` are the same
polynomial. `ring` uses no hypotheses; when the equation depends on them,
use `linear_combination`.

## `linear_combination`: equations from equations

When the goal is a sum of multiples of hypotheses, write the combination
down and `linear_combination` checks it with `ring`:

```g17
theorem scaled (x y : Integer)
  requires first : 3 * x + 2 * y = 7
  requires second : x - y = 4
  shows 5 * x = 15
proof
  linear_combination first + 2 * second
```

What is left after subtracting the combination from the goal must be an
identity. The coefficients can be any terms of the ring, not only numerals.

## `wu`: finding the combination

When the multiples are polynomials you would rather not work out, or the
equation follows only where some quantity is nonzero, `wu` finds them. It
is Wu's method, from the geometry theorem proving of Wen-Tsün Wu, who
built on J. F. Ritt's characteristic sets: it triangulates the equations in
context by pseudo-division, as Gaussian elimination does, and pseudo-divides
the goal by the result. Here u · (p − q) is `first` minus `second`, and
`nonzero` cancels u:

```g17 import=Grace.Cumulus.Real
theorem cancel (u v p q : Real)
  requires first : u * p = v
  requires second : u * q = v
  requires nonzero : u ≠ 0
  shows p = q
proof
  wu
```

The identity is checked by `ring`, as a `linear_combination` is; only the
search is new. The quantities cancelled along the way are the
*non-degeneracy conditions*. A local fact `a ≠ b` discharges one; without
`nonzero` above, `wu` leaves the goal `u ≠ 0` for you to prove. In
geometry the conditions are the side conditions a paper statement leaves
implicit, such as the three vertices of a triangle not being collinear,
and `wu (nondegenerate := [triangle])` names the fact that meets them. The
tactic reference describes the options.

## `linarith`: linear inequalities

`linarith` proves a linear comparison or equation from the linear facts in
context, or shows that those facts contradict each other. It works over the
reals, the rationals, and the integers.

```g17
theorem chain (a b c : Real)
  requires ab : a ≤ b
  requires bc : b < c
  shows a < c + 1
proof
  linarith
```

The proof it builds is a certificate: a nonnegative combination of the
hypotheses that contradicts the negation of the goal, checked with the
order laws of ℝ, ℚ, or ℤ. A product of two variables is a single unknown to
`linarith`, and it never multiplies hypotheses together.

Over the integers it also knows that nothing lies strictly between `n`
and `n + 1`. It uses a strict fact `a < b` as `a + 1 ≤ b`, and when a goal
does not follow over the rationals, it argues by contradiction with that
strengthening. So it proves facts that fail for fractions:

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
we usually do in our heads. It takes the goal and the local facts apart:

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

For natural numbers, `omega` works in the integers, as Lean's `omega`
does. Each natural becomes an integer that is at least 0, sums and products
of naturals become sums and products of integers, and the goal is proved in
ℤ and carried back.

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

Subtraction of naturals stops at zero, so `3 − 5 = 0`. `omega` handles it
by cases: when `b ≤ a`, `a − b` is the integer difference, and otherwise it
is 0.

```g17
theorem truncated (a b : Nat)
  shows a - b ≤ a ∧ (b ≤ a → a - b + b = a)
proof
  omega
```

A remainder by a literal, `n % k`, comes with `0 ≤ n % k < k` and
`n = k * q + n % k` for a new quotient `q`:

```g17
theorem parity (n : Nat)
  shows n % 2 = 0 ∨ n % 2 = 1
proof
  omega
```

When `omega` cannot finish, it says which goal it was left with:

```text
omega could not prove ⊥ from the linear facts about integers in context
```

## `positivity`: signs from the shape of an expression

`positivity` proves `0 < e`, `0 ≤ e`, or `e ≠ 0` for a real `e` by reading its
shape: a sum is positive when one side is and the other is nonnegative, a
product or a quotient of positives is positive, squares, absolute values,
even powers, and square roots are nonnegative, and `exp` is positive. A
variable or a numeral takes its sign from a fact in context, or from
`linarith`.

```g17
theorem quotient (x y : Real)
  requires hx : 0 < x
  requires hy : 0 < y
  shows 0 < x / (y + 1)
proof
  positivity
```

Import `Grace.Cumulus.Real.Positivity` for it.

## What these tactics do not do yet

- **Divisibility.** `2x = 2y + 1` has no integer solutions, since the left
  side is even and the right side odd. Seeing that takes the gcd of the
  coefficients, which `omega` does not use yet, so it fails on this goal.
  This is the next thing I am adding to it.
- **Products of hypotheses.** From `0 ≤ x` and `0 ≤ y` follows
  `0 ≤ x * y`, but `linarith` treats `x * y` as an unknown. Prove the
  product fact first with the ordered-ring lemmas and pass it along. I plan
  an `nlinarith` that tries such products itself.
- **Fields.** `ring` divides only by literals. I plan a `field_simp` that
  clears denominators, as Lean's does.

## Every step is checked

None of these tactics is trusted. Each builds a proof from the order laws
of ℤ and ℝ, the ring laws, and natural deduction for the case splits, all
proved from the axioms, and the kernel checks it like any other proof. A bug
in a tactic can make it fail. It cannot make a false theorem check.

The [tactic reference](tactics.md#arithmetic) lists every option of these
tactics, and [Proving theorems](proving.md#arithmetic-automation) covers
`ring_nf`, `ring at h`, and arithmetic in ideals and quotients.
