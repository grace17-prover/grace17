# The natural numbers

*Chapter 3 of [Mathematics in Grace17](mathematics.md).*

In Grace17 the natural numbers are the finite von Neumann ordinals: `0` is
the empty set, and `n + 1` is `n ∪ {n}`. You rarely need to know this. The
library gives the naturals their arithmetic, order, and induction, and this
chapter uses them as a number theorist would.

## Arithmetic and order

`arith` decides linear arithmetic over the naturals: sums, multiples by
numerals, `≤`, `<`, and `≠`, from the facts in context.

```g17 import=Grace.Cumulus.Nat
theorem order.step (a b c : Nat)
  requires a ≤ b
  requires b < c
  shows a + 1 ≤ c
proof
  arith
```

It treats a product of variables as a single unknown, evaluates closed
arithmetic such as `2 ^ 3`, and when a fact or the goal multiplies sums,
`(m + 1) * (m + 1)`, it expands it first, so the induction steps below close
with `arith` once the sums are in place.

## Induction

`induction n` splits a goal about a natural `n` into the case `0` and the
case `m + 1`, where the hypothesis `ih` holds for `m`:

```g17 import=Grace.Cumulus.Nat
theorem below.power (n : Nat)
  shows n < 2 ^ n
proof
  induction n
  | zero =>
    arith
  | succ(m) using ih =>
    rw pow.succ
    arith
```

In the base case `arith` evaluates `2 ^ 0` and sees `0 < 1`. In the step, `pow.succ`
rewrites `2 ^ (m + 1)` as `2 * 2 ^ m`, and `arith` concludes from
`ih : m < 2 ^ m`, treating `2 ^ m` as one unknown.

*Try it.* Put the cursor on `arith` in the step and read the goal and `ih`
in the goal pane. Then delete `rw pow.succ`: `arith` fails, and says it
treated `2 ^ m` and `2 ^ (m + 1)` as unknowns unrelated to the rest. The law
that relates them is exactly the one the rewrite supplied.

## Sums

`∑ k ≤ n, f(k)` is the sum `f(0) + f(1) + … + f(n)`, and `∑ k < n, f(k)`
stops before `n`. Gauss's formula, proved by induction:

```g17 import=Grace.Cumulus.Nat,Grace.Cumulus.Nat.BigSum
theorem gauss (n : Nat)
  shows 2 * (∑ k ≤ n, k) = n * (n + 1)
proof
  induction n
  | zero =>
    rw [bigSum.nat_succ, bigSum.zero]
    arith
  | succ(m) using ih =>
    rw bigSum.nat_succ
    arith
```

`bigSum.nat_succ` splits off the last term of a sum of naturals,
`∑ k < n + 1, f(k) = (∑ k < n, f(k)) + f(n)`, and `bigSum.zero` says the
empty sum is `0`. After the rewrite the step's goal is
`2 * (∑ k ≤ m, k + (m + 1)) = (m + 1) * (m + 1 + 1)`, and `arith` finishes
from `ih`.

*Try it.* Put the cursor on `arith` in the step and compare the goal with
`ih`: the sum `∑ k ≤ m, k` occurs in both, and `arith` treats it as one
unknown. Then state and prove the formula for `∑ k ≤ n, k * k` the same way.

## Strong induction

Sometimes the step needs the statement for every smaller number, not just
the one before. `induction n using strong` gives the hypothesis `ih` for
every `m < n`, and `generalizing q` lets `ih` hold for every `q` too. Here is
the classical descent behind the irrationality of √2: no square is twice a
nonzero square.

```g17 import=Grace.Cumulus.NumberTheory.RootTwo,Grace.Cumulus.Nat.OrderLemmas
theorem root_two (p q : Nat)
  requires q ≠ 0
  shows p * p ≠ 2 * (q * q)
proof
  induction p using strong generalizing q
  intro equation
  have evenSquare : Even(p * p) := ⟨q * q, by arith⟩
  obtain ⟨j, jNat, rfl⟩ := Even.of_square with evenSquare
  have smaller : q < j + j by nlinarith
  have halved : q * q = 2 * (j * j) by arith
  have jPositive : j ≠ 0 by nlinarith
  exact ih with q, smaller, j, jPositive, halved
```

The goal pane shows `ih : ∀ m < p, ∀ q : ℕ, q ≠ 0 → m * m ≠ 2 * (q * q)`.
The proof is the argument from the textbook: `p * p` is even, so `p` is even,
`p = j + j`; then `q < p` and `q * q = 2 * (j * j)`, a smaller counterexample.
`obtain ⟨j, jNat, rfl⟩` replaces `p` by `j + j` everywhere. `nlinarith` is
`arith` with the products of the comparisons in context: it proves `q < j + j`
from `p * p = 2 * (q * q)` and `q ≠ 0`, which is not linear.

*Try it.* Replace `nlinarith` in `smaller` by `arith` and see that the linear
procedure alone cannot do it. Then step to the last line and read `ih`: which
`m` and which `q` does the proof use it at?

## Primes

A prime is a natural above one whose only divisor below it is one:

```g17 fragment
predicate Prime (p : Nat) := 1 < p ∧ (∀ d < p, d ∣ p → d = 1)
```

Euclid's proof that there is a prime above every `n` looks at a prime factor
`p` of `n! + 1`: if `p ≤ n`, then `p` divides `n!`, so it divides `1`.

```g17 import=Grace.Cumulus.NumberTheory.Prime,Grace.Cumulus.NumberTheory.DivisibilityMore,Grace.Cumulus.Combinatorics.Binomial
theorem euclid (n : Nat)
  shows ∃ p, Prime(p) ∧ n < p
proof
  have big : 1 < n! + 1 by arith
  obtain ⟨p, prime, divides⟩ := natural.exists_prime_divisor with big
  refine ⟨p, prime, ?_⟩
  by_contra small
  have factorialDivides := divides.factorial_of_le at p, n with (by arith), (by arith)
  have one := divides.add_cancel_left with factorialDivides, divides
  have pOne := divides.one_only with one
  arith
```

`arith` knows that `n!` is positive and that a prime is above one: the
library registers these facts for it, so `1 < n! + 1` and the two premises
`0 < p` and `p ≤ n` are each one `arith`. `refine ⟨p, prime, ?_⟩` gives the
witness and leaves `n < p`; `by_contra small` assumes `¬(n < p)` and asks for
a contradiction, which `arith` finds once `p = 1` is known.

## Exercises

```g17 import=Grace.Cumulus.Nat,Grace.Cumulus.Nat.BigSum exercise
theorem exercise.odd_sum (n : Nat)
  shows ∑ k < n, (2 * k + 1) = n * n
proof
  sorry
```

```g17 import=Grace.Cumulus.Nat exercise
theorem exercise.power_positive (n : Nat)
  shows 1 ≤ 2 ^ n
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Nat,Grace.Cumulus.Nat.BigSum
theorem solution.odd_sum (n : Nat)
  shows ∑ k < n, (2 * k + 1) = n * n
proof
  induction n
  | zero =>
    rw bigSum.zero
    arith
  | succ(m) using ih =>
    rw bigSum.nat_succ
    arith
```

```g17 import=Grace.Cumulus.Nat
theorem solution.power_positive (n : Nat)
  shows 1 ≤ 2 ^ n
proof
  induction n
  | zero =>
    arith
  | succ(m) using ih =>
    rw pow.succ
    arith
```

Previous: [Sets](math-sets.md). Next: [Integers and rationals](math-int.md).
