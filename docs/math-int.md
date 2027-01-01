# Integers and rationals

*Chapter 4 of [Mathematics in Grace17](mathematics.md).*

The integers are built from pairs of naturals, and the rationals from
triples, each as a set of equivalence classes. As with the naturals, you
rarely need the construction. The library gives ℤ its ring arithmetic,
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
operand is a real number.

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

*Try it.* Step through the proof and watch the context grow. Then extend the
statement to three points between `q` and `r`.

## Exercises

```g17 import=Grace.Cumulus.Int exercise
theorem exercise.abs_neg (a : Integer)
  shows |-a| = |a|
proof
  sorry
```

```g17 import=Grace.Cumulus.Int exercise
theorem exercise.square_nonneg (a : Integer)
  shows 0 ≤ a * a
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Int
theorem solution.abs_neg (a : Integer)
  shows |-a| = |a|
proof
  exact integerAbs.neg
```

```g17 import=Grace.Cumulus.Int
theorem solution.square_nonneg (a : Integer)
  shows 0 ≤ a * a
proof
  exact integerLe.square_nonneg
```

`exact?` finds both.

Previous: [The natural numbers](math-nat.md). Next: [The real numbers and inequalities](math-reals.md).
