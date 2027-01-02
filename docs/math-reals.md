# The real numbers and inequalities

*Chapter 5 of [Mathematics in Grace17](mathematics.md).*

The real numbers are Dedekind cuts of the rationals, and the library proves
that they form a complete ordered field. As with the naturals and the
integers, you rarely need the construction. A binder `(x : Real)` places `x`
in ℝ, and then `+`, `-`, `*`, `/`, `^`, `<`, and `≤` read as the real
operations and a numeral such as `2` as the real number two. This chapter is
about using that field: proving identities, proving inequalities, and the
handful of tactics that do the bookkeeping so a proof can follow the
argument on paper. Every example imports `Grace.Cumulus.Real`, the whole
real library.

## Identities

`ring` proves an identity that holds in every commutative ring, and over ℝ
it expands powers with a literal exponent:

```g17 import=Grace.Cumulus.Real
theorem square_of_sum (x y : Real)
  shows (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2
proof
  ring
```

ℝ is a field, so `ring` also clears a division by a number it can prove
nonzero. A numeral is nonzero by itself:

```g17 import=Grace.Cumulus.Real
theorem halves (x : Real)
  shows x / 2 + x / 2 = x
proof
  ring
```

and a variable is nonzero when a fact says so. `field` is the same tactic,
under a name that Lean users know from `field_simp`:

```g17 import=Grace.Cumulus.Real
theorem square_plus_inverse (x : Real)
  requires x ≠ 0
  shows (x + 1 / x) ^ 2 = x ^ 2 + 2 + 1 / x ^ 2
proof
  field
```

Division in Cumulus is total, and `x / 0` is `0`, as chapter 4 explains
under *Where the numbers live*. No tactic relies on that convention to
clear a denominator.

*Try it.* Delete the line `requires x ≠ 0` and step onto `field`. The error
says:

```text
ring could not prove x ^ 2 ≠ 0, x ≠ 0, so it does not clear that division
```

`field` never assumes a denominator is nonzero; it asks for the fact. Then
change the first example's right side to `x ^ 2 + y ^ 2`: `ring` reports
that the two sides have different normal forms.

## Linear inequalities

`linarith` proves a linear inequality from the comparisons in context: it
adds up the hypotheses with nonnegative coefficients until it reaches a
contradiction with the negated goal.

```g17 import=Grace.Cumulus.Real
theorem average_between (a b : Real)
  requires a < b
  shows a < (a + b) / 2 ∧ (a + b) / 2 < b
proof
  constructor
  . linarith
  . linarith
```

Division by a numeral is linear: `(a + b) / 2` is `a / 2 + b / 2`. A product
of two variables is not, and `linarith` treats `x * y` as an unknown of its
own. That is where the next tactics come in.

*Try it.* Change the hypothesis to `a ≤ b`. Both steps now fail, and
rightly: when `a = b` the average is not strictly between. Change the two
`<` of the conclusion to `≤` as well, and the proof checks again.

## Squares and nonlinear inequalities

The most useful nonlinear fact about the reals is that a square is
nonnegative. `positivity` proves that an expression is positive or
nonnegative from its shape: a square, an absolute value, a sum of
nonnegatives, a product or quotient of positives, and a variable whose sign
is a fact in context.

```g17 import=Grace.Cumulus.Real
theorem square_plus_one (x ε : Real)
  requires 0 < ε
  shows 0 < x * x + 1 ∧ 0 < ε / 2
proof
  constructor
  . positivity
  . positivity
```

With the right square in hand, a nonlinear inequality becomes linear.
Twice a product is at most the sum of the squares, because the square of
the difference is nonnegative:

```g17 import=Grace.Cumulus.Real
theorem two_products (x y : Real)
  shows 2 * x * y ≤ x ^ 2 + y ^ 2
proof
  have square : 0 ≤ (x - y) * (x - y) by positivity
  linarith
```

`linarith` multiplies out `(x - y) * (x - y)` and `x ^ 2` into monomials
before it compares them, so `square` says `0 ≤ x ^ 2 - 2 * x * y + y ^ 2`,
which is the goal rearranged. The idea of the proof is the choice of the
square; the algebra is the tactic's.

`nlinarith`, met in chapter 3, is `linarith` with the products of the
comparisons in context, taken in pairs, the negated goal among them. It
proves that the product of two nonnegative bounds is bounded by the product
of the bounds, and that a number strictly between 0 and 1 exceeds its
square:

```g17 import=Grace.Cumulus.Real
theorem product_bound (a b c d : Real)
  requires 0 ≤ a
  requires a ≤ b
  requires 0 ≤ c
  requires c ≤ d
  shows a * c ≤ b * d
proof
  nlinarith
```

```g17 import=Grace.Cumulus.Real
theorem square_below (x : Real)
  requires 0 < x
  requires x < 1
  shows x * x < x
proof
  nlinarith
```

*Try it.* In `two_products`, delete the line `have square …`: `linarith`
answers that it found no derivation, because nothing in context relates
`x * y` to `x ^ 2` and `y ^ 2`. Try `nlinarith` there too: it fails as
well, since the square of `x - y` is not among the products it forms. The
square has to come from you, and
`nlinarith [realMulValue.square_nonnegative at x - y]` passes it in one
line. `realMulValue` is the library's name for real multiplication, and
`realMulValue.square_nonnegative` is its law `0 ≤ t * t`; a library search
such as `g17 search 'name:square_nonnegative'` finds it.

## Calculations

A chain of equalities and inequalities is written with `calc`, as on paper.
Each line proves one step, and `_` stands for the right side of the previous
line. Here is the inequality between the arithmetic and geometric means in
the form `4xy ≤ (x + y)²`:

```g17 import=Grace.Cumulus.Real
theorem four_products (x y : Real)
  shows 4 * x * y ≤ (x + y) ^ 2
proof
  have square : 0 ≤ (x - y) * (x - y) by positivity
  calc
    4 * x * y = (x + y) ^ 2 - (x - y) * (x - y) := by ring
    _ ≤ (x + y) ^ 2 := by linarith
```

The first step is an identity, proved by `ring`; the second drops a
nonnegative term, proved by `linarith` from `square`.

*Try it.* Put the cursor after the first line of the `calc`: the goal pane
shows the relation that remains, `(x + y) ^ 2 - (x - y) * (x - y) ≤ (x + y) ^ 2`.
Then make the identity wrong, say `(x + y) * (x - y)` in place of
`(x - y) * (x - y)`. The error is reported at that line, where the mistake
is.

## Absolute value

`|x|` is the absolute value, written as on paper. `linarith` knows what it
means: it reads `|t|` through the bounds `t ≤ |t|`, `-t ≤ |t|`, and
`0 ≤ |t|`, and by cases on the sign of `t` when those do not suffice. So
the triangle inequality and its consequences are one line:

```g17 import=Grace.Cumulus.Real
theorem triangle (x y : Real)
  shows |x + y| ≤ |x| + |y|
proof
  linarith
```

```g17 import=Grace.Cumulus.Real
theorem reverse_triangle (x y : Real)
  shows |x| - |y| ≤ |x - y|
proof
  linarith
```

The library proves the triangle inequality as `abs.triangle`, and
`exact abs.triangle` is also a proof. A bound on the distance to a point
bounds the size:

```g17 import=Grace.Cumulus.Real
theorem near_point (x a : Real)
  requires |x - a| < 1
  shows |x| < |a| + 1
proof
  linarith
```

This is the estimate behind every proof that a convergent sequence is
bounded, and it returns in the next chapter. Products are not linear, and
there the library's law `abs.mul`, `|x * y| = |x| * |y|`, is the step to
name.

*Try it.* Replace `linarith` in `triangle` by `exact?`. It finds the
library's theorem, `abs.triangle`. Then use `exact?` to find the law for
`|x * y|`.

## Minimum and maximum

`min(a, b)` and `max(a, b)` are in the library, and `linarith` reads them
as it reads `|t|`: through `min(a, b) ≤ a`, `min(a, b) ≤ b`, and the two
cases `a ≤ b` or not. The usual way to satisfy two bounds at once in
analysis is to take the smaller of two radii, and that takes no work:

```g17 import=Grace.Cumulus.Real
theorem smaller_radius (x a d : Real)
  requires 0 < d
  requires |x - a| < min(1, d)
  shows 0 < min(1, d) ∧ |x - a| < 1 ∧ |x - a| < d
proof
  refine ⟨?_, ?_, ?_⟩
  . positivity
  . linarith
  . linarith
```

`refine ⟨?_, ?_, ?_⟩` splits the goal into its three conjuncts, and each
line proves one.

## Square roots

`√x` is the square root of a nonnegative real `x`. It is characterized by
two facts: it is nonnegative, and its square is `x`. The library proves
them as `sqrt.nonnegative` and `sqrt.square`; each needs `0 ≤ x` in
context:

```g17 import=Grace.Cumulus.Real
theorem root_squared (x : Real)
  requires 0 ≤ x
  shows √x * √x = x
proof
  exact sqrt.square
```

The characterization is also how to compute with roots. `sqrt.unique` says
that a nonnegative `t` with `t * t = x` is `√x`, so to show that
`√(4x) = 2√x` you show that `2√x` is nonnegative and squares to `4x`:

```g17 import=Grace.Cumulus.Real
theorem root_of_four_times (x : Real)
  requires 0 ≤ x
  shows √(4 * x) = 2 * √x
proof
  have square : √x * √x = x by exact sqrt.square
  have nonnegative : 0 ≤ √x by exact sqrt.nonnegative
  have product : 2 * √x * (2 * √x) = 4 * x by linear_combination 4 * square
  have positive : 0 ≤ 2 * √x by linarith
  have fourX : 0 ≤ 4 * x by linarith
  have inDomain := NonnegativeReal.of_le with fourX
  have equal := sqrt.unique with positive, product
  symm
  exact equal
```

`linear_combination 4 * square` proves the equation `product` by checking
that it is four times `square` rearranged, the way one says "multiply by
four". The line `inDomain` states that `4 * x` is in the domain of `√`,
which `sqrt.unique` asks for. It is not passed by name: a premise not
listed after `with` is taken from the facts in context, and `inDomain` puts
it there. This is the one step that a paper proof leaves silent.

The inequality between the arithmetic and geometric means is in the
library in its original form, and `exact?` finds it:

```g17 import=Grace.Cumulus.Real
theorem am_gm (x y : Real)
  requires 0 ≤ x
  requires 0 ≤ y
  shows √(x * y) ≤ (x + y) / 2
proof
  exact sqrt.le_mean
```

![A semicircle on a diameter split into a teal part x and a blue part y; a red perpendicular rises from the split point to the arc, labelled √(xy), and a yellow radius rises from the centre, labelled (x + y)/2, taller than the red segment](images/book/ch5-reals.svg "The inequality between the means in a semicircle. The half-chord over the split point has length √(xy), and it is never longer than the radius (x + y)/2.")

*Try it.* Replace the proof by `exact?` and read the suggestion. Then open
the library's proof of `sqrt.le_mean` (in `Grace.Cumulus.Real.MeanInequality`)
and compare it with `four_products`, in the section on calculations: the
square of the mean exceeds the product by the square of half the
difference.

## A look ahead: the complex numbers

The complex numbers are built on ℝ in the same spirit: in
`Grace.Cumulus.Complex`, ℂ is the set ℝ × ℝ of pairs of reals, with complex
addition and multiplication defined on the pairs, and the library proves
that it is a field. It also proves the fundamental theorem of algebra,
`complexes.fundamental_theorem_of_algebra`: every nonconstant monic
polynomial with complex coefficients has a root in ℂ, so ℂ is algebraically
closed, `complexes.algebraically_closed`.
[Complex Analysis](math-complex.md) (17) develops ℂ and proves that theorem,
and the book uses it again at the very end: chapter 22 carries a theorem about
finite fields to ℂ, and algebraic closure is what lets it arrive.

## Exercises

```g17 import=Grace.Cumulus.Real exercise
theorem exercise.product_in_unit (x y : Real)
  requires |x| ≤ 1
  requires |y| ≤ 1
  shows |x * y| ≤ 1
proof
  sorry
```

```g17 import=Grace.Cumulus.Real exercise
theorem exercise.plus_inverse (x : Real)
  requires 0 < x
  shows 2 ≤ x + 1 / x
proof
  sorry
```

```g17 import=Grace.Cumulus.Real exercise
theorem exercise.max_plus_min (a b : Real)
  shows max(a, b) + min(a, b) = a + b
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Real
theorem solution.product_in_unit (x y : Real)
  requires |x| ≤ 1
  requires |y| ≤ 1
  shows |x * y| ≤ 1
proof
  rw abs.mul
  nlinarith
```

After `abs.mul` the goal is `|x| * |y| ≤ 1`, a product of two numbers
between 0 and 1, which is the pattern of `product_bound`.

```g17 import=Grace.Cumulus.Real
theorem solution.plus_inverse (x : Real)
  requires 0 < x
  shows 2 ≤ x + 1 / x
proof
  have square : 0 ≤ (x - 1) * (x - 1) by positivity
  have cancel : x * (1 / x) = 1 by field
  nlinarith
```

On paper: multiply by `x > 0`, and `x² + 1 ≥ 2x` is `(x - 1)² ≥ 0`.
`nlinarith` does the multiplying, given the square and the fact that
`x * (1 / x) = 1`.

```g17 import=Grace.Cumulus.Real
theorem solution.max_plus_min (a b : Real)
  shows max(a, b) + min(a, b) = a + b
proof
  linarith
```

`linarith` splits on `a ≤ b`; in each case the two sides agree.

Previous: [Integers and rationals](math-int.md). Next: [Sequences and limits](math-limits.md).
