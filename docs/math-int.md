# Integers and rationals

*Chapter 4 of [Mathematics in Grace17](mathematics.md).*

The integers are built from pairs of naturals, the pair `(a, b)` standing
for `a - b`, and the rationals from triples of naturals, `((a, b), m)`
standing for `(a - b) / m` with `m ≠ 0`, each as a set of equivalence
classes. As with the naturals, you rarely need the construction, and the
last section of the chapter says how the number systems fit together. The library gives ℤ its ring arithmetic,
order, and absolute value, and gives ℚ its arithmetic, order, and density.
A binder `(a : Integer)` places `a` in ℤ, and `+`, `*`, `-`, `<`, and `≤`
then read as the integer operations.

## Ring arithmetic

`ring` proves an identity that holds in every commutative ring, by bringing
both sides to a normal form:

```g17 import=Grace.Cumulus.Int
theorem difference_of_squares (a b : Integer)
  shows (a + b) * (a - b) = a * a - b * b
proof
  ring
```

*Try it.* Change the right side to `a * a + b * b` and step onto `ring`. It
answers that the two ring polynomials have different normal forms: `ring`
decides identities, so a false one is reported, never left half-proved.

## Order

`linarith` proves a linear inequality from the inequalities in context. Over
the integers, `a < b` and `a + 1 ≤ b` say the same thing, and `linarith`
uses that:

```g17 import=Grace.Cumulus.Int
theorem order_step (a b c : Integer)
  requires a < b
  requires b ≤ c
  shows a + 1 ≤ c
proof
  linarith
```

*Try it.* Change the binders to `(a b c : Rational)`. Is the theorem still
true? Then go back to the integers and prove `a - 1 < b` from `a ≤ b` the
same way.

## Absolute value

`|a|` is the absolute value, written as on paper. The triangle inequality is
in the library, and `exact?` finds it:

```g17 import=Grace.Cumulus.Int
theorem triangle (a b : Integer)
  shows |a + b| ≤ |a| + |b|
proof
  exact integerAbs.triangle
```

*Try it.* Replace the proof with `exact?` and read the suggestion: it names
`integerAbs.triangle`. Every argument is determined by the goal, so the name
alone is the proof. The same bars mean the real absolute value when the
operand is a real number. The library names the laws of each after its own
construction, so the real triangle inequality of chapter 5 is
`abs.triangle`, and the integer one is `integerAbs.triangle`; `exact?`
finds either, and you rarely need to remember which.

## The rationals are dense

Between two rationals there is a third. The library proves it as
`rationalLess.dense`, and applying it twice gives two:

```g17 import=Grace.Cumulus.Rat
theorem dense_twice (q r : Rational)
  requires less : q < r
  shows ∃ s ∈ ℚ, ∃ t ∈ ℚ, q < s ∧ s < t ∧ t < r
proof
  obtain ⟨s, sQ, qs, sr⟩ := rationalLess.dense with less
  obtain ⟨t, tQ, st, tr⟩ := rationalLess.dense with sr
  exact ⟨s, sQ, t, tQ, qs, st, tr⟩
```

Each `obtain` names the new point, its membership in ℚ, and its two
comparisons. The second use of density starts from `sr : s < r`, the fact
the first one produced.

![A tree of fractions above a number line from 0 to 1: 0/1 and 1/1 at the top, then 1/2, then 1/3 and 2/3, then 1/4, 2/5, 3/5, 3/4, then eight fractions from 1/5 to 4/5; each fraction is joined to the two neighbours it was formed from, the triangle 1/3, 1/2, 2/5 is filled in yellow, and dotted lines drop each fraction to its place on the line](images/book/ch4-int.svg "Rationals between 0 and 1 by mediants. Between neighbours a/b and c/d the fraction (a + c)/(b + d) lies strictly between them, so there is always another rational in between.")

*Try it.* Step through the proof and watch the context grow. Then extend the
statement to three points between `q` and `r`.

## Where the numbers live

Each number system of this book is its own set, built from the one before:

- ℕ is ω, the finite von Neumann ordinals of chapter 3, so `0` is `∅`.
- ℤ is a set of equivalence classes of pairs `(a, b)` of naturals.
- ℚ is a set of equivalence classes of triples `((a, b), m)` of naturals.
- ℝ, in chapter 5, is the set of Dedekind cuts, which are sets of rationals.

So ℕ is not a subset of ℤ, ℚ, or ℝ: the natural number `0` is the empty
set, and no integer, rational, or real is empty. The natural number 3 and
the integer 3 are different sets. The library connects the number systems
by embeddings, functions it proves injective and compatible with the
arithmetic:

| Embedding | From | To | Some of its laws |
|---|---|---|---|
| `integerOfNat(n)` | ℕ | ℤ | `integerOfNat.injective`, `integerOfNat.add`, `integerOfNat.mul` |
| `realNat(n)` | ℕ | ℝ | `realNat.injective`, `realNat.add`, `realNat.mul`, `realNat.monotone` |
| `realInt(z)` | ℤ | ℝ | `realInt.injective`, `realInt.add`, `realInt.mul`, and `realInt.nat`: `realInt(integerOfNat(n)) = realNat(n)` |
| `rationalCut(q)` | ℚ | ℝ | `rationalCut.injective`, `rationalCut.add` |

This is what the unity of the one universe amounts to for numbers. The
integers of this chapter are the same objects wherever they appear, in the
number theory of chapter 11 as here. The naturals among them are the images
`integerOfNat(n)`, reached by a named function, not the naturals
themselves.

**Reading the operators.** `+`, `*`, `-`, `<`, `≤`, `|…|`, `∣`, and `≡` are
defined separately for each number system, and Grace17 chooses the reading
from the sort of the operands: a binder such as `(a : Integer)`, a
`requires` line, a fact in context, or a typing theorem about a function
that appears. That is why `a < b` in this chapter is the integer order, and
why `d ∣ a` in chapter 11 is divisibility in ℕ or in ℤ according to `d` and
`a`.

**Numerals.** A numeral takes the sort its position expects: in `a + 1`
with `a` an integer, `1` is the integer one. Where nothing decides, a
numeral is a natural number. To choose, write the sort: `(1:R)`, `(3:Z)`,
`(2:Q)`, or `(2:N)`, where the letters abbreviate `Real`, `Integer`,
`Rational`, and `Nat`; `(1:ℝ)` means the same as `(1:R)`. The annotation
checks a sort and selects a reading; it never changes what a term means.
The real numeral `(7:R)` is `realNat(7)` and the integer `(7:Z)` is
`integerOfNat(7)`, each under a name of its own, `realNumeral(7)` and
`integerNumeral(7)`, so that a rewrite of `realNat` never reaches inside a
numeral.

**Casts.** Where a natural number stands beside a real in an equation, a
comparison, or an operation, Grace17 inserts the embedding: in chapter 6,
the denominator of `1 / (n + 1)`, with `n` natural, is `realNat(n + 1)`.
Nowhere else is a cast inserted. A natural number passed to a function that
expects a real is an error, and so is a numeral where a real is expected
when no real numerals are imported; it is never quietly the natural number.

**Division by zero.** Division is total. The inverse on ℝ is a function on
all of ℝ that sends `0` to `0` (`realInvValue.zero`), and `x / y` is
`x * y⁻¹` (`realDiv.eq_mul_inv`), so `x / 0 = 0` for every real `x`. The
rationals follow the same convention, as do Lean's Mathlib and
Isabelle/HOL. A law that holds only for a nonzero divisor, such as
`x / x = 1`, carries the hypothesis `x ≠ 0` (`realDiv.self`), and the
`field` tactic of chapter 5 asks for the nonzero facts it needs rather than
relying on the convention.

## Exercises

```g17 import=Grace.Cumulus.Int exercise
theorem exercise.double_below (a b : Integer)
  requires a < b
  shows 2 * a < a + b
proof
  sorry
```

```g17 import=Grace.Cumulus.Int exercise
theorem exercise.abs_square (a : Integer)
  shows |a| * |a| = a * a
proof
  sorry
```

For the second, the library's `integerAbs.cases` says that `|a| = a` or
`|a| = -a`.

## Solutions

```g17 import=Grace.Cumulus.Int
theorem solution.double_below (a b : Integer)
  requires a < b
  shows 2 * a < a + b
proof
  linarith
```

On paper: add `a` to both sides of `a < b`. `linarith` reads `2 * a` as a
numeral times an unknown, so the goal is linear.

```g17 import=Grace.Cumulus.Int
theorem solution.abs_square (a : Integer)
  shows |a| * |a| = a * a
proof
  have split := integerAbs.cases at a
  rcases split with positive | negative
  . rw positive
  . rw negative
    ring
```

In the first case the rewrite leaves `a * a = a * a`, which closes at once;
in the second it leaves the square of `-a` equal to `a * a`, which is
`ring`. The library has
this theorem as `integerAbs.square`, and `exact?` finds it; its proof is
the same case split.

The *Try it* in the section on order asked whether `order_step` still holds
over the rationals. It does not: over ℚ, `a < b` no longer gives
`a + 1 ≤ b`, and `a = 0`, `b = c = 1/2` is a counterexample.

Previous: [The natural numbers](math-nat.md). Next: [The real numbers and inequalities](math-reals.md).
