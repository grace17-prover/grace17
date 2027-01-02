# Calculus

*Chapter 7 of [Mathematics in Grace17](mathematics.md).*

The previous chapter made "the terms get close to L" precise with ε and N.
Continuity and the derivative are limits of the same kind, with a radius δ
in place of the index N, and on them rest the theorems of a first course:
the intermediate value theorem, the mean value theorem, Taylor's theorem,
the Riemann integral, and the fundamental theorem of calculus, which
connects the integral to the derivative. Each is in Cumulus, under
`Grace.Cumulus.Real.Analysis`, and the examples import
`Grace.Cumulus.Real`, which includes it.

## Continuity

A function f : ℝ → ℝ is continuous at A when f(x) is as close to f(A) as
you like for every x close enough to A. Cumulus states it with open balls,
as it stated convergence (`Grace.Cumulus.Real.Analysis.Continuity`):

```g17 fragment
predicate ContinuousAt (f : Set) (A : Real) :=
  FunctionBetween(f, ℝ, ℝ) ∧
  (∀ e ∈ ℝ, 0 < e →
    ∃ d ∈ ℝ, 0 < d ∧
      ∀ x ∈ ℝ, (x ∈ openBall(A, d) →
        f(x) ∈ openBall(f(A), e)))
```

`Continuous(f)` says that f is continuous at every real. Two lemmas
translate the balls: `openBall.abs` reads `x ∈ openBall(C, E)` as
`|x - C| < E`, and `openBall.of_abs` goes back. `openBall.iff_abs` states
both directions as one equivalence, `x ∈ openBall(C, E) ↔ |x - C| < E`,
for `rw`.

The first example is the square. On paper: given ε > 0, take δ at most 1
and at most ε/(2|A| + 1). If |x − A| < δ, then |x + A| ≤ |x − A| + 2|A| <
2|A| + 1, so |x² − A²| = |x − A| · |x + A| < δ(2|A| + 1) ≤ ε.

The block first defines the square with `defgraph`, which builds the graph
{(x, x · x) | x ∈ ℝ} as a set of pairs and proves its laws
`square.function` (a function ℝ → ℝ) and `square.value` (its value at x is
x · x). Each block is checked on its own, so the blocks that need the
square repeat these three lines.

```g17 import=Grace.Cumulus.Real
defgraph square (x ∈ ℝ) : ℝ := x * x
proof
  typecheck

theorem square.continuous_at (A : Real)
  shows ContinuousAt(square, A)
proof
  constructor
  . exact square.function
  . intros ε real positive
    have scale : 0 < 2 * |A| + 1 by positivity
    have radius : 0 < ε / (2 * |A| + 1) by positivity
    obtain ⟨δ, realδ, positiveδ, belowOne, belowε⟩ :=
      positiveRadius.common at (1:R), ε / (2 * |A| + 1) with (by linarith), radius
    witness δ
    constructor
    . exact realδ
    . constructor
      . exact positiveδ
      . intros x realx near
        rw openBall.iff_abs at near
        rw [(square.value at x with realx), (square.value at A with (by typecheck))]
        rw openBall.iff_abs
        have factor : x * x - A * A = (x - A) * (x + A) by ring
        rw [factor, abs.mul]
        have cancel : ε / (2 * |A| + 1) * (2 * |A| + 1) = ε by field
        have budget : δ * (2 * |A| + 1) ≤ ε by nlinarith
        have sum : |x + A| < 2 * |A| + 1 by linarith
        have first : |x - A| * |x + A| ≤ |x - A| * (2 * |A| + 1) by nlinarith
        have second : |x - A| * (2 * |A| + 1) < δ * (2 * |A| + 1) by nlinarith
        linarith
```

`positiveRadius.common` takes a minimum without naming it: a positive δ
below both 1 and ε/(2|A| + 1). After the rewrites by `square.value`,
`rw openBall.iff_abs` leaves `|x * x - A * A| < ε`, and the rest is the
paper estimate, one inequality per line. `sum` is the triangle inequality,
which `linarith` knows; each `nlinarith` multiplies an inequality by a
nonnegative factor. The block rewrites by `openBall.iff_abs` rather than
applying `openBall.abs` and `openBall.of_abs`, because those two state the
difference as a sum with a negation, `|x + (-C)| < E`, and
`rw [factor, …]` matches `x * x - A * A` only when it is written as a
difference.

*Try it.* Step onto `rw openBall.iff_abs` and read the goal before and
after. Then delete the line `have cancel …` and see which later step fails.

Usually the library's rules save this work: sums, differences, products,
quotients, and composites of continuous functions are continuous
(`ContinuousAt.add`, `.sub`, `.mul`, `.div`, `.comp`, and `Continuous.add`
and so on), built as `pointwiseAdd(f, g)`, `pointwiseSub(f, g)`, … and
`compose(g, f, ℝ, ℝ, ℝ)`, with value laws such as `pointwiseSub.value`.

## The intermediate value theorem

On a closed interval [A, B], `closedInterval(A, B)`, the natural notion is
continuity *within* the interval: `ContinuousOn(f, S)` asks the ε–δ
condition at each point of S for the points x of S only. A function
continuous everywhere is continuous on every set of reals
(`Continuous.continuous_on`).

The intermediate value theorem says that a function continuous on [A, B]
takes every value between f(A) and f(B). On paper, suppose
f(A) < V < f(B), and let C be the supremum of the points of [A, B] where
f < V. If f(C) < V, continuity keeps f below V a little to the right of C,
so C is not an upper bound; if f(C) > V, it keeps f above V a little to the
left of C, so C is not the least one. Hence f(C) = V. The library proves
it as `closedInterval.intermediate_value`, and
`closedInterval.intermediate_value_le` allows f(A) ≤ V ≤ f(B).

A continuous function that maps [0, 1] into itself has a fixed point. This
is Brouwer's fixed point theorem in dimension one; the chapter
[Topology](math-topology.md) proves it in the plane. On paper, let
g(x) = x − f(x). Then g(0) = −f(0) ≤ 0 ≤ 1 − f(1) = g(1), so g has a zero c
in [0, 1], and f(c) = c.

```g17 import=Grace.Cumulus.Real
theorem fixed_point (f : Set)
  requires continuous : Continuous(f)
  requires maps : ∀ x ∈ closedInterval((0:R), (1:R)), f(x) ∈ closedInterval((0:R), (1:R))
  shows ∃ c ∈ closedInterval((0:R), (1:R)), f(c) = c
proof
  have function := Continuous.function with continuous
  have gap := Continuous.sub with identity.continuous, continuous
  have interval := closedInterval.subset_reals at (0:R), (1:R)
  have onInterval := Continuous.continuous_on with gap, interval
  have ordered : (0:R) ≤ (1:R) by linarith
  have zeroIn := closedInterval.left_mem at (0:R), (1:R) with ordered
  have oneIn := closedInterval.right_mem at (0:R), (1:R) with ordered
  obtain ⟨_, low, _⟩ := closedInterval.membership.forward with (maps with (0:R), zeroIn)
  obtain ⟨_, _, high⟩ := closedInterval.membership.forward with (maps with (1:R), oneIn)
  have atZero := pointwiseSub.value at identity(ℝ), f, (0:R) with *
  have atOne := pointwiseSub.value at identity(ℝ), f, (1:R) with *
  rw (identity.apply at (0:R), ℝ with (by typecheck)) at atZero
  rw (identity.apply at (1:R), ℝ with (by typecheck)) at atOne
  have start : (pointwiseSub(identity(ℝ), f)((0:R)):R) ≤ (0:R) by linarith
  have finish : (0:R) ≤ (pointwiseSub(identity(ℝ), f)((1:R)):R) by linarith
  obtain ⟨c, member, root⟩ :=
    closedInterval.intermediate_value_le with ordered, onInterval, start, finish
  obtain ⟨realC, _, _⟩ := closedInterval.membership.forward with member
  have atC := pointwiseSub.value at identity(ℝ), f, c with *
  rw (identity.apply at c, ℝ with realC) at atC
  witness c
  constructor
  . exact member
  . linarith
```

g is `pointwiseSub(identity(ℝ), f)`, continuous by `Continuous.sub`.
`pointwiseSub.value` and `identity.apply` compute it at 0, at 1, and at
the point c that the theorem returns, and the two `obtain` lines take
0 ≤ f(0) and f(1) ≤ 1 out of `maps`.

*Try it.* Swap the arguments of `pointwiseSub`, so that g is f − x, and
read which of `start` and `finish` fails.

## The derivative

The derivative of f at A is the limit of the quotients
(f(A + h) − f(A))/h as h tends to 0 with h ≠ 0. `TendsToAt(f, L, A)` is
that kind of limit, the ε–δ condition for the points x ≠ A, and Cumulus
builds the quotient as a function of h
(`Grace.Cumulus.Real.Analysis.Differentiation`):

```g17 fragment
predicate HasDerivativeAt (f : Set) (D A : Real) :=
  FunctionBetween(f, ℝ, ℝ) ∧
  TendsToAt(differenceQuotient(f, A), D, (0:R))
```

`differenceQuotient.value` says that `differenceQuotient(f, A)(H)` is
`(f(A + H) - f(A)) / H`. `DifferentiableAt(f, A)` says that some D works,
and then `f′(A)` is that D (`derivative.of_has_derivative`).

The derivative of x² at A is 2A, and the definition proves it. For h ≠ 0,
((A + h)² − A²)/h = 2A + h, which is within ε of 2A as soon as |h| < ε. So
δ = ε works.

```g17 import=Grace.Cumulus.Real
defgraph square (x ∈ ℝ) : ℝ := x * x
proof
  typecheck

theorem square.derivative (A : Real)
  shows HasDerivativeAt(square, A + A, A)
proof
  have function := square.function
  unfold HasDerivativeAt
  refine ⟨function, ?_⟩
  unfold TendsToAt
  refine ⟨differenceQuotient.function with function, ?_⟩
  intros ε real positive
  witness ε
  constructor
  . exact real
  . constructor
    . exact positive
    . intros H realH nonzero near
      have small := openBall.abs with near
      have quotient := differenceQuotient.value at square, A, H with function
      have shifted := square.value at A + H with (by typecheck)
      have center := square.value at A with (by typecheck)
      have simplify : ((A + H) * (A + H) - A * A) / H = A + A + H by field
      rw [quotient, shifted, center, simplify]
      apply openBall.of_abs
      linarith

theorem exp_square.derivative (X : Real)
  shows HasDerivativeAt(compose(realExp, square, ℝ, ℝ, ℝ), realExp(X * X) * (X + X), X)
proof
  have function := square.function
  have inner := square.derivative at X
  have outer := realExp.has_derivative at square(X)
  have chain := HasDerivativeAt.comp with inner, outer
  rwa (square.value at X with (by typecheck)) at chain
```

`nonzero : H ≠ 0` is what lets `field` cancel H, and `small : |H - 0| < ε`
is all `linarith` needs for `|A + A + H - (A + A)| < ε`. The library writes
2A as `A + A`, so no numeral needs a cast.

The second theorem is the chain rule, `HasDerivativeAt.comp`: from
f′(A) = D and g′(f(A)) = K it concludes
`HasDerivativeAt(compose(g, f, ℝ, ℝ, ℝ), K * D, A)`. With
`realExp.has_derivative` taken at x², it gives (e<sup>x²</sup>)′ = e<sup>x²</sup> · 2x. The
library's proof is the textbook one, with the case where the increment
f(A + h) − f(A) is 0 handled apart. The product rule is
`HasDerivativeAt.mul_value`, with derivative D · g(A) + f(A) · E, and
[Trigonometry](math-trig.md) uses it for sin x cos x; the sum, difference,
and constant-multiple rules are `HasDerivativeAt.add`, `.sub`, and
`.scale`; and `HasDerivativeAt.continuous_at` says that a differentiable
function is continuous.

*Try it.* In `square.derivative`, replace `witness ε` with
`witness ε / 2`, and repair the two steps that proved ε real and positive.
Then try `witness 2 * ε` and read which step fails. In `exp_square.derivative`, step onto the `rwa` and read `chain`: the
derivative is written at `square(X)`.

## The mean value theorem

Four theorems carry the derivative from a point to an interval.

1. *Extreme values.* A function continuous on [A, B] attains a maximum and
   a minimum there (`ContinuousOn.closed_interval_maximum` and `_minimum`).
2. *Fermat.* At an interior maximum the derivative is 0: the quotients
   are ≤ 0 to the right and ≥ 0 to the left
   (`HasDerivativeAt.zero_at_interval_max`).
3. *Rolle.* If f(A) = f(B), then f′(C) = 0 for some C strictly between:
   an extremum is interior unless f is constant (`Rolle.theorem`).
4. *Mean value.* Some C strictly between A and B has
   f′(C)(B − A) = f(B) − f(A). Apply Rolle to
   x ↦ (B − A) f(x) − (f(B) − f(A)) x, which takes the same value at A and
   B (`meanValueCorrection`; this form never divides by B − A).

![On the left, a teal curve f with points above a and b joined by a red chord, and at an intermediate point ξ a cream tangent line parallel to the chord, above the formula f′(ξ) = (f(b) − f(a)) / (b − a); on the right, an increasing curve f over [a, b] with six teal lower rectangles under it and yellow strips on top of them reaching the upper rectangles, labelled with the integral of f from a to b and the note upper sum − lower sum → 0](images/book/calculus.svg "The mean value theorem and the Riemann integral. Somewhere between a and b the tangent is parallel to the chord, and the gap between lower and upper sums shrinks to zero, leaving the integral.")

The library's `MeanValue.theorem` asks for continuity on [A, B] and a
derivative at each C with A < C < B, and returns C and a derivative D there
with `D * (B - A) = F(B) - F(A)`; `MeanValue.derivative` states the same
with `f′(C)`. Its first consequence, `HasDerivativeAt.constant_of_zero`,
says that a function with derivative 0 everywhere takes equal values at
any A < B. The second is that a positive derivative makes a function
increasing. On paper, F(B) − F(A) = F′(C)(B − A) is a product of two
positive numbers.

```g17 import=Grace.Cumulus.Real
theorem increasing_of_positive_derivative (F f : ℝ → ℝ) (A B : Real)
  requires ordered : A < B
  requires derivative : ∀ C ∈ ℝ, HasDerivativeAt(F, f(C), C)
  requires positive : ∀ C ∈ ℝ, 0 < f(C)
  shows F(A) < F(B)
proof
  have function : F : ℝ → ℝ by assumption
  have continuous : Continuous(F)
    refine ⟨function, ?_⟩
    intros C member
    exact HasDerivativeAt.continuous_at with (derivative with C, member)
  have interval := closedInterval.subset_reals at A, B
  have continuousOn := Continuous.continuous_on with continuous, interval
  have differentiable : ∀ C ∈ ℝ, A < C → C < B → ∃ D ∈ ℝ, HasDerivativeAt(F, D, C)
    intros C member left right
    exact ⟨f(C), (by typecheck), (derivative with C, member)⟩
  obtain ⟨C, member, left, right, D, realD, atC, change⟩ :=
    MeanValue.theorem with ordered, continuousOn, differentiable
  have same := HasDerivativeAt.unique with atC, (derivative with C, member)
  rw same at change
  have slope := positive with C, member
  have width : 0 < B - A by linarith
  have rise : 0 < f(C) * (B - A) by nlinarith
  linarith
```

The binder `(F f : ℝ → ℝ)` makes the values of both functions reals. The
mean value theorem returns some derivative D at C, which
`HasDerivativeAt.unique` identifies with f(C). The library's proof of
`HasDerivativeAt.constant_of_zero` has the same shape.

*Try it.* Weaken `positive` to `0 ≤ f(C)` and the conclusion to
`F(A) ≤ F(B)`, and repair the last two lines.

## Taylor's theorem and L'Hôpital's rule

Cauchy's mean value theorem (`CauchyMeanValue.theorem`) gives, for two
functions, a C between A and B with f′(C)(g(B) − g(A)) = g′(C)(f(B) − f(A));
the proof applies Rolle to (g(B) − g(A)) f − (f(B) − f(A)) g. Applied to the
right pair, it gives Taylor's theorem with the Lagrange remainder,
`Taylor.theorem`: if f can be differentiated n + 1 times on [A, B], then

f(B) = Σ<sub>k ≤ n</sub> f⁽ᵏ⁾(A)(B − A)ᵏ/k! + f⁽ⁿ⁺¹⁾(C)(B − A)ⁿ⁺¹/(n + 1)!

for some C strictly between A and B. The library states it in those
symbols, with `f⁽ᵏ⁾` the k-th derivative and the sum written
`∑ k ≤ n, f⁽ᵏ⁾(A) * (B - A) ^ k / k!`. The pair of functions is the
approximant x ↦ Σ<sub>k ≤ n</sub> f⁽ᵏ⁾(x)(B − x)ᵏ/k!, whose derivative telescopes
to its last term, and x ↦ (B − x)ⁿ⁺¹.

With n = 0 the sum is f(A) and the remainder f′(C)(B − A). The library
proves this case as `Taylor.mean_value`, and it is the form for estimates:
if |f′| ≤ M, then |f(B) − f(A)| = |f′(C)|(B − A) ≤ M(B − A).

```g17 import=Grace.Cumulus.Real
theorem slope_bound (f : ℝ → ℝ) (A B M : Real)
  requires ordered : A < B
  requires differentiable : ∀ X ∈ closedInterval(A, B), DifferentiableAt(f, X)
  requires bounded : ∀ X ∈ ℝ, |f′(X)| ≤ M
  shows |f(B) - f(A)| ≤ M * (B - A)
proof
  obtain ⟨C, realC, left, right, expansion⟩ := Taylor.mean_value with ordered, differentiable
  have slope := bounded with C, realC
  have width : 0 < B - A by linarith
  have change : f(B) - f(A) = f′(C) * (B - A) by linarith
  rw [change, abs.mul, (abs.of_nonnegative at B - A with (by linarith))]
  nlinarith
```

`abs.mul` and `abs.of_nonnegative` leave |f′(C)|(B − A) ≤ M(B − A), the
slope bound times the width.

Cauchy's theorem has one more classical consequence, L'Hôpital's rule.
If f(A) = g(A) = 0 and g′ does not vanish near A, then for x near A there
is a c between A and x with f(x)/g(x) = f′(c)/g′(c), and c tends to A with
x. So if f′/g′ tends to L at A, so does f/g. The library's
`LHopital.theorem` states it as: from
`TendsToAt(pointwiseDiv(f′, g′), L, A)`, with differentiability on a ball
around A and g′ ≠ 0 there away from A, conclude
`TendsToAt(pointwiseDiv(f, g), L, A)`.

## The Riemann integral

A partition of [A, B] into N cells is a real sequence p with p₀ = A,
p<sub>N</sub> = B, and pᵢ < pᵢ₊₁ (`IntervalPartition(p, A, B, N)`). It is *tagged*
by a sequence t with each tᵢ in [pᵢ, pᵢ₊₁] (`TaggedPartition`), and
*δ-fine* when every cell is shorter than δ (`FinePartition`). The Riemann
sum `riemannSum(f, p, t, N)` is Σ<sub>i<N</sub> f(tᵢ)(pᵢ₊₁ − pᵢ), and the integral
is the number the fine sums approach
(`Grace.Cumulus.Real.Analysis.Integration.RiemannSums`):

```g17 fragment
predicate HasRiemannIntegral (f : Set) (A B I : Real) :=
  FunctionBetween(f, ℝ, ℝ) ∧ A ≤ B ∧
  (∀ E ∈ ℝ, (0:R) < E →
    ∃ D ∈ ℝ, (0:R) < D ∧
      ∀ p, ∀ t, ∀ N ∈ ℕ,
        (TaggedPartition(p, t, A, B, N) →
          FinePartition(p, A, B, N, D) →
            dist(riemannSum(f, p, t, N), I) < E))
```

The definition would say nothing if there were no fine partitions, so the
library proves that there are, with cells of equal width
(`FineTaggedPartitionsExist.ordered_interval`); then the integral is
unique (`HasRiemannIntegral.unique`), and `riemannIntegral(f, A, B)` names
it. Like division in [Integers and rationals](math-int.md),
`riemannIntegral` is total: it is 0 when f is not integrable.

Every continuous function on [A, B] is integrable
(`ContinuousOn.integrable_interval`). On paper: f is uniformly continuous
on [A, B] (Heine–Cantor, `ContinuousOn.uniform_of_sequentially_compact`),
so on cells shorter than some δ it varies by less than ε, and any two
δ-fine sums differ by at most ε(B − A). The sums over 2ⁿ equal cells
therefore form a Cauchy sequence (`ContinuousOn.dyadic_sums_cauchy`), and
its limit is the integral, since every fine sum is near a dyadic one
(`ContinuousOn.dyadic_limit_integral`).

An integral is bounded by its integrand. On paper: if f ≤ M on [A, B],
each Riemann sum of f is at most the same sum for the constant M, which is
exactly M(B − A).

```g17 import=Grace.Cumulus.Real
theorem integral_at_most (f : ℝ → ℝ) (A B M : Real)
  requires ordered : A ≤ B
  requires continuous : ContinuousOn(f, closedInterval(A, B))
  requires bounded : ∀ X ∈ closedInterval(A, B), f(X) ≤ M
  shows riemannIntegral(f, A, B) ≤ M * (B - A)
proof
  have integral := riemannIntegral.continuous with ordered, continuous
  have constant := HasRiemannIntegral.constant at A, B, M with ordered
  have below : ∀ X ∈ closedInterval(A, B), f(X) ≤ constantFunction(ℝ, ℝ, M)(X)
    intros X member
    obtain ⟨realX, _, _⟩ := closedInterval.membership.forward with member
    rw (constantFunction.apply at ℝ, ℝ, X, M with realX, (by typecheck))
    exact bounded with X, member
  exact HasRiemannIntegral.mono with integral, constant, below
```

`HasRiemannIntegral.constant` integrates the constant and
`HasRiemannIntegral.mono` compares integrals through their integrands.

## The fundamental theorem of calculus

The first part differentiates an integral. For f continuous on [A, B], let
F(x) = ∫<sub>A</sub><sup>x</sup> f, in Cumulus `integralFrom(f, A, B)`. On paper: for small
h > 0, F(x + h) − F(x) is the integral over [x, x + h], which lies between
h times the least and h times the greatest value of f there, and both are
near f(x) by continuity; the same holds from the left. The library's
`FTC.derivative_of_integral` concludes
`HasDerivativeAt(integralFrom(f, A, B), f(X), X)` for A < X < B. The area
under eˣ from 0, for instance, grows at the rate eˣ:

```g17 import=Grace.Cumulus.Real
theorem exp_area.derivative (B X : Real)
  requires left : (0:R) < X
  requires right : X < B
  shows HasDerivativeAt(integralFrom(realExp, (0:R), B), realExp(X), X)
proof
  have interval := closedInterval.subset_reals at (0:R), B
  have continuous := Continuous.continuous_on with realExp.continuous, interval
  exact FTC.derivative_of_integral with continuous, left, right
```

The second part evaluates an integral: if F′ = f inside [A, B], with F and
f continuous on [A, B], then ∫<sub>A</sub><sup>B</sup> f = F(B) − F(A). On paper: on each cell
of a partition the mean value theorem gives cᵢ with
F(pᵢ₊₁) − F(pᵢ) = f(cᵢ)(pᵢ₊₁ − pᵢ), and summing telescopes to
F(B) − F(A) = Σ<sub>i<N</sub> f(cᵢ)(pᵢ₊₁ − pᵢ). So every partition, however fine,
has *some* tags, the points cᵢ, whose Riemann sum is exactly F(B) − F(A).
Since f is continuous on [A, B], it is integrable, and on a fine enough
partition every choice of tags gives nearly the same sum, so the integral
is F(B) − F(A). The library
states it as `FTC.continuous_derivative`, and, with the same hypotheses,
as `riemannIntegral.of_continuous_derivative`:
`riemannIntegral(f, A, B) = F(B) - F(A)`.

Here is the integral Archimedes computed, ∫₀¹ x² dx = 1/3. By hand, n equal
cells with right endpoints as tags give the Riemann sum
Σ<sub>i=1</sub><sup>n</sup> (i/n)²(1/n) = n(n + 1)(2n + 1)/(6n³), which tends to 1/3. The
library has no lemma that carries out this sum, and the fundamental
theorem does it with the antiderivative x³/3 instead. The power x ↦ xⁿ is
`realPowFunction(n)`, with derivative n xⁿ⁻¹ (`realPowFunction.derivative`,
in `Grace.Cumulus.Real.Analysis.PowerFunction`).

```g17 import=Grace.Cumulus.Real
theorem integral_of_square
  shows riemannIntegral(realPowFunction(2), (0:R), (1:R)) = (1:R) / 3
proof
  have primitive : ∀ X ∈ ℝ, HasDerivativeAt(
      pointwiseMul(constantRealFunction((1:R) / 3), realPowFunction(3)),
      realPowFunction(2)(X), X)
    intros X member
    have power := realPowFunction.derivative at 3, X
    have scaled := HasDerivativeAt.scale at realPowFunction(3), (1:R) / 3
      with power
    have three : realNat(3) = (3:R)
      have step := realNat.succ_add at 2
      rw [realNat.two] at step
      rw step
      ring
    have coefficient : (1:R) / 3 * (realNat(3) * X ^ 2) = X ^ 2
      rw three
      field
    rw [(realPowFunction.value at 2, X with member), ← coefficient]
    exact scaled
  have cubeFunction := pointwiseMul.function with
    (constantRealFunction.function at (1:R) / 3), (realPowFunction.function at 3)
  have cubeContinuous : Continuous(pointwiseMul(constantRealFunction((1:R) / 3), realPowFunction(3)))
    refine ⟨cubeFunction, ?_⟩
    intros C member
    exact HasDerivativeAt.continuous_at with (primitive with C, member)
  have squareContinuous : Continuous(realPowFunction(2))
    refine ⟨realPowFunction.function at 2, ?_⟩
    intros C member
    exact HasDerivativeAt.continuous_at with (realPowFunction.derivative at 2, C)
  have interval := closedInterval.subset_reals at (0:R), (1:R)
  have ordered : (0:R) ≤ (1:R) by linarith
  have inside : ∀ X ∈ ℝ, (0:R) < X → X < (1:R) → HasDerivativeAt(
      pointwiseMul(constantRealFunction((1:R) / 3), realPowFunction(3)),
      realPowFunction(2)(X), X)
    intros X member left right
    exact primitive with X, member
  have value := riemannIntegral.of_continuous_derivative with ordered,
    (realPowFunction.function at 2),
    (Continuous.continuous_on with cubeContinuous, interval), inside,
    (Continuous.continuous_on with squareContinuous, interval)
  rw [value,
    (pointwiseMul.value at constantRealFunction((1:R) / 3), realPowFunction(3), (1:R) with *),
    (pointwiseMul.value at constantRealFunction((1:R) / 3), realPowFunction(3), (0:R) with *),
    (realPowFunction.value at 3, (1:R) with (by typecheck)),
    (realPowFunction.value at 3, (0:R) with (by typecheck)),
    (constantRealFunction.value at (1:R) / 3, (1:R)),
    (constantRealFunction.value at (1:R) / 3, (0:R))]
  ring
```

F is the constant 1/3 times x³. `primitive` computes
F′(x) = (1/3) · 3x² = x² by the power rule and `HasDerivativeAt.scale`.
Applied at 3, the power rule's exponent 3 − 1 computes to 2, so `power`
already says 3x², and the bookkeeping left is that `realNat(3)` is 3 as a
real. Both functions are continuous because they are
differentiable, and the last step evaluates F(1) − F(0) = 1/3.

*Try it.* Change the upper limit to 2 and the value to `(8:R) / 3`, and
repair the last step. Then ask `exact?` for the integral of the constant 1
over [A, B], which the library has as `FTC.integral_one`.

## What the proofs used

[Ordinals, Cardinals, and Choice](math-settheory.md) shows how to ask
which axioms a proof used. The definitions here are bounded formulas,
`riemannIntegral` is a `defunique`, which uses no Choice, and the
intermediate value theorem and the rules of differentiation rest on the
completeness of ℝ alone, so I expect them to audit as ZF. The extreme value
theorem is different: its proof goes through sequential compactness and
picks points with a choice function on the subsets of ℝ
(`SubsetChoice.exists`, from the axiom `set.choice`), and Heine–Cantor
picks its witnesses the same way. Rolle's theorem uses the extreme value
theorem, so everything after it inherits the use: the mean value theorem,
Taylor, L'Hôpital, the integrability of continuous functions, and both
parts of the fundamental theorem. As in [Logic and Model
Theory](math-logic.md), the audit reports what the recorded proof used,
not what is necessary: each of these is a theorem of ZF, since the extreme
value theorem has a supremum proof like the one for intermediate values.

## Exercises

```g17 import=Grace.Cumulus.Real exercise
theorem exercise.positive_near (f : Set) (A : Real)
  requires continuous : ContinuousAt(f, A)
  requires positive : 0 < f(A)
  shows ∃ δ ∈ ℝ, 0 < δ ∧ ∀ x ∈ ℝ, x ∈ openBall(A, δ) → 0 < f(x)
proof
  sorry
```

```g17 import=Grace.Cumulus.Real exercise
theorem exercise.same_derivative (F G f : ℝ → ℝ) (A B : Real)
  requires ordered : A < B
  requires derivativeF : ∀ C ∈ ℝ, HasDerivativeAt(F, f(C), C)
  requires derivativeG : ∀ C ∈ ℝ, HasDerivativeAt(G, f(C), C)
  shows F(B) - G(B) = F(A) - G(A)
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Real
theorem solution.positive_near (f : Set) (A : Real)
  requires continuous : ContinuousAt(f, A)
  requires positive : 0 < f(A)
  shows ∃ δ ∈ ℝ, 0 < δ ∧ ∀ x ∈ ℝ, x ∈ openBall(A, δ) → 0 < f(x)
proof
  have function := ContinuousAt.function with continuous
  have half : 0 < f(A) / 2 by positivity
  obtain ⟨δ, realδ, positiveδ, maps⟩ := ContinuousAt.maps_ball with continuous, half
  witness δ
  constructor
  . exact realδ
  . constructor
    . exact positiveδ
    . intros x realx near
      have close := openBall.abs with (maps with x, realx, near)
      linarith
```

Take ε = f(A)/2: near A, f(x) is within f(A)/2 of f(A), so above f(A)/2.
The library has this as `ContinuousAt.eventually_positive`.

```g17 import=Grace.Cumulus.Real
theorem solution.same_derivative (F G f : ℝ → ℝ) (A B : Real)
  requires ordered : A < B
  requires derivativeF : ∀ C ∈ ℝ, HasDerivativeAt(F, f(C), C)
  requires derivativeG : ∀ C ∈ ℝ, HasDerivativeAt(G, f(C), C)
  shows F(B) - G(B) = F(A) - G(A)
proof
  have flat : ∀ C ∈ ℝ, HasDerivativeAt(pointwiseSub(F, G), (0:R), C)
    intros C member
    have difference := HasDerivativeAt.sub with (derivativeF with C, member),
      (derivativeG with C, member)
    have zero : (f(C):R) - f(C) = (0:R) by ring
    rwa zero at difference
  have same := HasDerivativeAt.constant_of_zero with ordered, flat
  rw [(pointwiseSub.value at F, G, A with *), (pointwiseSub.value at F, G, B with *)] at same
  linarith
```

F − G has derivative 0 everywhere, so it is constant: two antiderivatives
of one function differ by a constant, which is why the fundamental theorem
may use any of them.

Previous: [Sequences and limits](math-limits.md). Next: [Trigonometry](math-trig.md).
