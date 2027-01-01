# Sequences and limits

*Chapter 6 of [Mathematics in Grace17](mathematics.md).*

A sequence of reals is a function from ℕ to ℝ, and it converges to `L` when
its terms are eventually within every positive distance of `L`. This
chapter states that definition as the library does, proves the first
theorems of analysis from it with the ε–N arguments of a first course, and
then shows where the library already has them. Every example imports
`Grace.Cumulus.Real`.

## Sequences

A sequence is written as a function of its index:

```g17 import=Grace.Cumulus.Real
theorem reciprocals
  shows RealSequence(fun n => 1 / (n + 1))
proof
  typecheck
```

`fun n => 1 / (n + 1)` is the sequence 1, 1/2, 1/3, …. It is a lambda, as
in chapter 2, written without its domain. `RealSequence(u)` says that `u`
is a function from ℕ to ℝ, so because `RealSequence` expects a function on
ℕ, Grace17 reads `n` as a natural number, and the body is read in ℝ:
`n + 1` is the natural number cast to a real (chapter 4, *Where the numbers
live*). The same sequence can be written `(λ n, 1 / (n + 1))`, with
parentheses because the comma would otherwise separate arguments, or with
its domain, `(n ∈ ℕ ↦ 1 / (n + 1))`; all three are the same term. A
sequence is a set of pairs like any function, and `typecheck` proves that
this one takes its values in ℝ.

The `n`-th term of a sequence `u` is `u(n)`, which Grace17 prints as `uₙ`.
A binder `(u : RealSequence)` introduces a sequence of reals by name, as
"let u be a real sequence" does on paper, and then `u(n)` is a real.

## The definition of a limit

Here is convergence as Cumulus defines it, in
`Grace.Cumulus.Real.Analysis.Sequences`:

```g17 fragment
predicate ConvergesTo (u : Set) (L : Real) :=
  RealSequence(u) ∧
  (∀ E ∈ ℝ, 0 < E →
    ∃ N ∈ ℕ, ∀ n ∈ ℕ, N ≤ n →
      uₙ ∈ openBall(L, E))
```

It is the definition from the textbook, with the distance written as a
ball: `openBall(L, E)` is the set of reals within distance `E` of `L`. The
library states the same definition with the absolute value, as on paper,
in `ConvergesTo.iff_abs`, which `g17 declaration ConvergesTo.iff_abs`
prints as

```text
theorem ConvergesTo.iff_abs (u : Set) (L : Real)
shows ConvergesTo(u, L) ↔ RealSequence(u) ∧
(∀ E ∈ ℝ, 0 < E → ∃ N ∈ ℕ, ∀ n ∈ ℕ, N ≤ n → |(uₙ:R) - L| < E)
```

Here `u` is any set, so the statement marks its term `(uₙ:R)`: the
subtraction is the real one. For a binder `(u : RealSequence)` the goal
pane writes the term plainly, `|uₙ - L|`.

A proof uses its two directions. `ConvergesTo.of_abs` proves convergence
from the right-hand side, and `ConvergesTo.eventually_abs` gives, for a
convergent sequence and an ε > 0, an `N` beyond which `|uₙ - L| < ε`. A
proof of convergence therefore has the shape of the paper proof: take
ε > 0, choose N, let n ≥ N, and bound `|uₙ - L|`.

![Points of a sequence plotted against n, oscillating above and below a dashed line at height L with shrinking swings; a band between L − ε and L + ε is outlined in yellow, a dotted vertical line marks the index N, and every point from N onward, drawn in teal, lies inside the band](images/book/ch6-limits.svg "A sequence converging to L. For this ε, every term from the index N on lies within ε of L.")

## Constant sequences

The first example is the sequence that never moves. Every term is already
at the limit, so any `N` will do:

```g17 import=Grace.Cumulus.Real
theorem constant_converges (c : Real)
  shows ConvergesTo(fun n => c, c)
proof
  apply ConvergesTo.of_abs
  . typecheck
  . intros ε real positive
    witness 0
    constructor
    . typecheck
    . intros n natural after
      simp
      linarith
```

`apply ConvergesTo.of_abs` leaves two goals: the sequence is a real
sequence, which `typecheck` proves, and the ε–N condition.
`intros ε real positive` takes ε, its membership in ℝ, and `0 < ε`;
`witness 0` chooses `N = 0`, and `typecheck` proves `0 ∈ ℕ`. For `n ≥ 0`
the goal is `|(k ∈ ℕ ↦ c)(n) - c| < ε`: the goal pane prints the lambda
with its domain. `simp` applies the lambda, and what remains,
`|c - c| < ε`, is `linarith` from `0 < ε`.

*Try it.* Put the cursor on `simp` and then on `linarith`, and watch the
goal change. Then delete `simp`: `linarith` fails, because it does not
apply the lambda, and `(k ∈ ℕ ↦ c)(n)` is an unknown to it.

## The reciprocals tend to zero

The sequence 1/(n + 1) tends to 0 because the reals are Archimedean: for
every ε > 0 there is a natural number `N` above 1/ε, and then every term
from the `N`-th on is below ε. On paper: given ε > 0, choose a natural
number `N > 1/ε`. For `n ≥ N`, `n + 1 > N > 1/ε`, so
`0 < 1/(n + 1) < ε`. The library states the Archimedean property as
`Real.below_natural`: every real `M` has a natural number `N` with
`M < N`. It also has the whole theorem, as `ConvergesTo.reciprocals`, in the
section *Using the library*; the proof here shows why it is true, and on a
first reading you can skip to the next section.

```g17 import=Grace.Cumulus.Real
theorem reciprocals_converge
  shows ConvergesTo(fun n => 1 / (n + 1), 0)
proof
  apply ConvergesTo.of_abs
  . typecheck
  . intros ε real positive
    obtain ⟨N, natural, above⟩ := Real.below_natural at 1 / ε
    witness N
    constructor
    . typecheck
    . intros n naturalN after
      simp
      have grow : realNat(N) ≤ realNat(n + 1) by
        exact realNat.monotone with (by arith)
      have inverse : 0 < 1 / ε by positivity
      have denominator : 0 < realNat(n + 1) by linarith
      have cancel : ε * (1 / ε) = 1 by field
      have back : 1 / realNat(n + 1) * realNat(n + 1) = 1 by field
      have small : 1 / realNat(n + 1) < ε by nlinarith
      have termPositive : 0 < 1 / realNat(n + 1) by positivity
      linarith
```

`realNat(n + 1)` is the natural number `n + 1` as a real, the cast that
`(n + 1)` in the statement denotes. The argument, after `simp`, is the one
on paper. The denominator is at least `N`, which is above 1/ε, so it is
positive (`grow`, `inverse`, `denominator`). Then 1/(n + 1) < ε: multiply
through by ε(n + 1), which is what `nlinarith` does with the two
cancellation facts `cancel` and `back`. Finally the term is positive, so
its absolute value is itself, and `linarith` closes
`|1 / realNat(n + 1) - 0| < ε`. The limit `0` is the real zero, because
`ConvergesTo` takes a real limit.

*Try it.* Delete the line `have back …` and step onto `nlinarith`: it fails,
because it no longer knows that `1 / realNat(n + 1)` is the inverse of the
denominator. Then delete `with (by arith)` in `grow`: Grace17 answers that
`realNat.monotone needs evidence for N ≤ n + 1`, the premise that `arith`
proved from `N ≤ n`.

## The limit of a sum

If `u` tends to `L` and `v` tends to `M`, then `u + v` tends to `L + M`.
The proof splits ε in half: from some point on `u` is within ε/2 of `L`, from
some point on `v` is within ε/2 of `M`, and from the later of the two
points on the sum is within ε of `L + M`.

```g17 import=Grace.Cumulus.Real
theorem sum_converges (u v : RealSequence) (L M : Real)
  requires hu : ConvergesTo(u, L)
  requires hv : ConvergesTo(v, M)
  shows ConvergesTo(fun n => u(n) + v(n), L + M)
proof
  apply ConvergesTo.of_abs
  . typecheck
  . intros ε real positive
    have half : 0 < ε / 2 by positivity
    obtain ⟨N₁, natural₁, closeU⟩ := ConvergesTo.eventually_abs with hu, half
    obtain ⟨N₂, natural₂, closeV⟩ := ConvergesTo.eventually_abs with hv, half
    witness N₁ + N₂
    constructor
    . typecheck
    . intros n natural after
      have boundU := closeU with n, natural, (by arith)
      have boundV := closeV with n, natural, (by arith)
      simp
      linarith
```

The binder `(u v : RealSequence)` says that `u` and `v` are real
sequences, so their terms are reals wherever a step needs it.
`ConvergesTo.eventually_abs with hu, half` is the ε–N condition for `u` at
ε/2: it gives `N₁` and the fact `closeU` that every later term is within
ε/2 of `L`. The two `(by arith)` prove `N₁ ≤ n` and `N₂ ≤ n` from
`N₁ + N₂ ≤ n`: taking `N₁ + N₂` in place of the larger of the two saves a
case split and works just as well. At the end the goal is
`|uₙ + vₙ - (L + M)| < ε`, and `linarith` proves it from
`boundU : |uₙ - L| < ε / 2` and `boundV : |vₙ - M| < ε / 2`; the triangle
inequality is inside `linarith`, as in the previous chapter.

*Try it.* Replace `half` with `positive` in the two `obtain` lines. Every
step still checks except the last: `linarith` cannot get below ε from two
bounds of ε. Then adapt the proof to show that
`fun n => u(n) - v(n)` tends to `L - M`.

## Limits are unique

A sequence cannot converge to two different limits. If `L ≠ M`, take ε to
be half the distance between them: from some point on the terms are within
ε of both, and the triangle inequality puts `L` and `M` closer than they
are.

```g17 import=Grace.Cumulus.Real
theorem limit_unique (u : RealSequence) (L M : Real)
  requires hL : ConvergesTo(u, L)
  requires hM : ConvergesTo(u, M)
  shows L = M
proof
  by_contra different
  have gap : 0 < |L - M| / 2 by positivity
  obtain ⟨N₁, natural₁, closeL⟩ := ConvergesTo.eventually_abs with hL, gap
  obtain ⟨N₂, natural₂, closeM⟩ := ConvergesTo.eventually_abs with hM, gap
  have boundL := closeL with N₁ + N₂, (by typecheck), (by arith)
  have boundM := closeM with N₁ + N₂, (by typecheck), (by arith)
  linarith
```

`by_contra different` assumes `L ≠ M` and asks for a contradiction.
`positivity` proves the radius positive from that assumption: an absolute
value is positive when its argument is not zero. The rest is the sum
proof's pattern at the single index `N₁ + N₂`. `linarith` finds the
contradiction in
`|L - M| ≤ |u(N₁ + N₂) - L| + |u(N₁ + N₂) - M| < |L - M|`.

## Using the library

The library proves these theorems and many more: products, quotients,
powers, the squeeze theorem, and that a convergent sequence is bounded from
some point on. `exact?` finds them when the statement matches:

```g17 import=Grace.Cumulus.Real
theorem limit_unique_again (u : RealSequence) (L M : Real)
  requires hL : ConvergesTo(u, L)
  requires hM : ConvergesTo(u, M)
  shows L = M
proof
  exact ConvergesTo.unique with hL, hM
```

The limit laws are stated for sequences written as lambdas, so they apply
to the sequences of this chapter as written: `ConvergesTo.add_terms` for
`fun n => u(n) + v(n)`, with `sub_terms`, `neg_terms`, and `mul_terms`
beside it, `ConvergesTo.const_mul` for `fun n => c * u(n)`,
`ConvergesTo.constant` for `fun n => c`, and `ConvergesTo.reciprocals`
for `fun n => 1 / (n + 1)`:

```g17 import=Grace.Cumulus.Real
theorem sum_converges_again (u v : RealSequence) (L M : Real)
  requires hu : ConvergesTo(u, L)
  requires hv : ConvergesTo(v, M)
  shows ConvergesTo(fun n => u(n) + v(n), L + M)
proof
  exact ConvergesTo.add_terms with hu, hv

theorem reciprocals_converge_again
  shows ConvergesTo(fun n => 1 / (n + 1), 0)
proof
  exact ConvergesTo.reciprocals
```

*Try it.* Replace the proof of `limit_unique_again` with `exact?` and read
the suggestion: `exact ConvergesTo.unique with hL, hM`. The theorem also
needs `L` and `M` to be reals; the binders say so, and Grace17 supplies
those premises itself. Then look up `ConvergesTo.mul` with
`g17 search 'name:ConvergesTo'` or in the Workbench's library search, and
state the law for the product of two sequences.

## Exercises

```g17 import=Grace.Cumulus.Real exercise
theorem exercise.eventually_bounded (u : RealSequence) (L : Real)
  requires hu : ConvergesTo(u, L)
  shows ∃ N ∈ ℕ, ∀ n ∈ ℕ, N ≤ n → |u(n)| < |L| + 1
proof
  sorry
```

```g17 import=Grace.Cumulus.Real exercise
theorem exercise.twice (u : RealSequence) (L : Real)
  requires hu : ConvergesTo(u, L)
  shows ConvergesTo(fun n => 2 * u(n), 2 * L)
proof
  sorry
```

```g17 import=Grace.Cumulus.Real exercise
theorem exercise.absolute (u : RealSequence) (L : Real)
  requires hu : ConvergesTo(u, L)
  shows ConvergesTo(fun n => |u(n)|, |L|)
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Real
theorem solution.eventually_bounded (u : RealSequence) (L : Real)
  requires hu : ConvergesTo(u, L)
  shows ∃ N ∈ ℕ, ∀ n ∈ ℕ, N ≤ n → |u(n)| < |L| + 1
proof
  obtain ⟨N, natural, close⟩ := ConvergesTo.eventually_abs at u, L, (1:R) with hu, (by linarith)
  witness N
  constructor
  . exact natural
  . intros n naturalN later
    have bound := close with n, naturalN, later
    linarith
```

ε = 1 gives `|uₙ - L| < 1`, and the estimate `near_point` of the previous
chapter does the rest. Nothing else in the statement names ε, so the
`at` list gives it, and there a numeral is read as a natural number unless
it is written with its ring, `(1:R)`.

```g17 import=Grace.Cumulus.Real
theorem solution.twice (u : RealSequence) (L : Real)
  requires hu : ConvergesTo(u, L)
  shows ConvergesTo(fun n => 2 * u(n), 2 * L)
proof
  apply ConvergesTo.of_abs
  . typecheck
  . intros ε real positive
    have half : 0 < ε / 2 by positivity
    obtain ⟨N, natural, close⟩ := ConvergesTo.eventually_abs with hu, half
    witness N
    constructor
    . exact natural
    . intros n naturalN later
      have bound := close with n, naturalN, later
      simp
      linarith
```

The library's law for a constant multiple proves it in one line,
`exact ConvergesTo.const_mul at (2:R) with hu`.

```g17 import=Grace.Cumulus.Real
theorem solution.absolute (u : RealSequence) (L : Real)
  requires hu : ConvergesTo(u, L)
  shows ConvergesTo(fun n => |u(n)|, |L|)
proof
  apply ConvergesTo.of_abs
  . typecheck
  . intros ε real positive
    obtain ⟨N, natural, close⟩ := ConvergesTo.eventually_abs with hu, positive
    witness N
    constructor
    . exact natural
    . intros n naturalN later
      have bound := close with n, naturalN, later
      simp
      linarith
```

The same `N` works, because `||uₙ| - |L|| ≤ |uₙ - L|`: the reverse
triangle inequality, which `linarith` knows.

Previous: [The real numbers and inequalities](math-reals.md). Next: [Calculus](math-calculus.md).
