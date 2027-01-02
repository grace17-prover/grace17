# Calculus with Infinitesimals

*Chapter 21 of [Mathematics in Grace17](mathematics.md).*

Leibniz computed with infinitely small quantities, and for two centuries
calculus was done that way before Cauchy and Weierstrass replaced
infinitesimals by ε and δ. In 1960 Abraham Robinson showed that the old
method can be made rigorous: there is an ordered field *ℝ extending ℝ, with
infinitesimals in it, in which every first-order statement about the reals
remains true. H. Jerome Keisler then wrote a first-year calculus textbook,
*Elementary Calculus: An Infinitesimal Approach*, that teaches the subject
this way. The derivative is the standard part of Δy/Δx for an infinitesimal
Δx, the integral is the standard part of a sum of infinitely many
infinitely thin rectangles, and a limit is what a function is infinitely
close to at points infinitely close to a given one.

This chapter does calculus in Keisler's style in Grace17. The hyperreals
come from the ultrapower of the previous chapter, the notation is Keisler's,
and each nonstandard definition is proved equivalent to the ε–δ one already
in Cumulus, so that the two styles can be read side by side.

## The hyperreals

*ℝ is the ultrapower ℝ<sup>ℕ</sup>/U by a nonprincipal ultrafilter U on ℕ: sequences
of reals, identified when they agree at almost every index. To transfer
every statement about functions and sets of reals at once, the library takes
the ultrapower of the *full structure* on ℝ, with a symbol for every
operation and relation on ℝ of every arity (`Grace.Cumulus.Real.Hyperreal`):

```g17 fragment
def hyperStructure (U : Set) : Set := ultrapower(fullSignature(ℝ), ℕ, U, fullStructure(ℝ))
def hyperreals (U : Set) : Set := Structure.universe(hyperStructure(U))
def star (U : Set) : Set := diagonal(ℕ, U, fullStructure(ℝ))
```

`star(U)` embeds ℝ in *ℝ, sending r to the class of the constant sequence
(r, r, r, …), and `starFun(U, f)` is the extension *f of a function
f : ℝ → ℝ. Transfer is then one theorem, `transfer`: the embedding is
elementary, so a first-order statement holds of reals exactly when it holds
of hyperreals. It is Łoś's theorem for this ultrapower.

Every hyperreal is the class `hyperClass(U, g)` of a sequence g
(`hyperreals.classes`), and the extension of a function acts on
representatives index by index, *f([g]) = [f ∘ g]. Almost every proof in the
library reduces to that rule, `starFun.class`. Every example in this chapter
sits in a section that fixes the ultrafilter, as the library's own modules
do. The hypothesis `Nonprincipal(ℕ, U)` in scope turns on Keisler's
notation, declared in `Grace.Cumulus.Real.InfinitesimalCalculus`: `+`, `-`,
`*`, and `/` between hyperreals are the operations of *ℝ, `*f` is the
extension of f, `x ≈ y` says x and y are infinitely close, `st(x)` is the
standard part, and `Δ(f, x, dx)` is the increment *f(x + dx) − f(x).

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem star_square.class (g : Set)
  requires sequence : g ∈ functionSpace(ℕ, ℝ)
  shows (*square)(hyperClass(U, g)) = hyperClass(U, compose(square, g, ℕ, ℝ, ℝ))
proof
  obtain ⟨function, _⟩ := square.function
  exact starFun.class with free, function, sequence

end Keisler
```

`square` is the function x ↦ x² of the library's worked examples, and
`square.function` says it is a function ℝ → ℝ with `square(x) = x * x`.
The extension squares a hyperreal by squaring its sequence term by term.

*Try it.* Replace `(*square)` with `starFun(U, square)`: it is the same
term, and the proof does not change. Then step onto the `exact` and look up
`starFun.extends`, which says that *f agrees with f on the reals.

## Infinitesimals, limited and unlimited numbers

A hyperreal x is *infinitesimal* when −r < x < r for every standard r > 0,
*limited* when −r < x < r for some standard r, and *unlimited* otherwise
(`Grace.Cumulus.Real.Nonstandard`):

```g17 fragment
predicate Infinitesimal (U x : Set) :=
  x ∈ hyperreals(U) ∧ (∀ r ∈ ℝ, relates(realLess, realZero, r) → WithinStandard(U, x, r))
predicate Limited (U x : Set) := x ∈ hyperreals(U) ∧ (∃ r ∈ ℝ, WithinStandard(U, x, r))
predicate Unlimited (U x : Set) := x ∈ hyperreals(U) ∧ ¬Limited(U, x)
predicate InfinitelyClose (U x y : Set) := Infinitesimal(U, hyperSub(U, x, y))
```

`x ≈ y` is `InfinitelyClose(U, x, y)`. Keisler says "finite" and
"infinite" for limited and unlimited; the library uses the words that do
not collide with the finite sets of set theory.

There is a nonzero infinitesimal, the class of (1, 1/2, 1/3, …): at each
standard r > 0, its terms are below r from some index on, a cofinite set,
which is in U.

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem infinitesimal.exists
  shows ∃ ε, Infinitesimal(U, ε) ∧ ε ≠ star(U)(realZero)
proof
  exact Infinitesimal.exists with free

end Keisler
```

The library's proof of `Infinitesimal.exists` witnesses
`hyperClass(U, recipSeq)` and checks both properties index by index. The
class of (0, 1, 2, …) is an unlimited hypernatural (`natSeq.infinite`),
above every standard natural number, and the reciprocal of an unlimited
hyperreal is infinitesimal (`Unlimited.inverse_infinitesimal`). The
arithmetic of orders of magnitude is a list of small theorems:
infinitesimals add to infinitesimals (`Infinitesimal.add`), a limited
multiple of an infinitesimal is infinitesimal
(`Infinitesimal.mul_limited`), and limited numbers are closed under sum and
product (`Limited.add`).

## The standard part

Every limited hyperreal is infinitely close to exactly one real, its
*standard part*. Existence is the completeness of ℝ, the supremum of the
reals below x; uniqueness holds because two distinct reals are not
infinitely close. The library states it as a unique description:

```g17 fragment
defunique standardPart (U x : Set) (r ∈ ℝ) := InfinitelyClose(U, x, star(U)(r))
requires free : Nonprincipal(ℕ, U)
requires limited : Limited(U, x)
```

`st(x)` is `standardPart(U, x)`. Its laws are the rules Keisler's students
learn first: the standard part of a real is itself (`standardPart.star`),
of an infinitesimal is 0 (`standardPart.infinitesimal`), and of a sum or
product of limited numbers is the sum or product of the standard parts
(`standardPart.add`, `standardPart.mul`). Each is proved on
representatives, without transfer.

## The derivative as a standard part

Keisler defines the derivative of f at x as st(Δy/Δx), where Δx is a nonzero
infinitesimal and Δy = *f(x + Δx) − f(x), provided the standard part exists
and does not depend on Δx. The library proves that this is the derivative
of Cumulus, `HasDerivativeAt` from `Real/Analysis/Differentiation`, in both
directions:

```text
theorem derivative.standard_part (f : Set) (D X : Real)
  requires function : f : ℝ → ℝ
  requires derivative : HasDerivativeAt(f, D, X)
  shows ∀ dx, Infinitesimal(U, dx) → dx ≠ star(U)(realZero) →
    Limited(U, Δ(f, X, dx) / dx) ∧ st(Δ(f, X, dx) / dx) = D
```

and `derivative.of_standard_part` is the converse. Both rest on
`HasDerivativeAt.iff_nonstandard`, which states the derivative without
division: f′(A) = D when, for every nonzero infinitesimal h, the increment
is h times D plus an infinitesimal,
*f(A + h) − f(A) = h · (D + ε).

![The graph of y = x² with a small circle on the curve above the point x, and lines from it opening out to a large lens; inside the lens the curve looks straight, the points x and x + dx are clearly apart, and a right triangle with horizontal side dx and yellow vertical side Δy sits under the curve, above the label st(Δy / dx) = 2x](images/book/ch12-infinitesimals.svg "The derivative through an infinitesimal microscope. Under infinite magnification the graph of y = x² near x is a straight line, and the standard part of Δy / dx is its slope 2x.")

The derivative of x² is Keisler's first computation. The increment is

Δ(x²) = (x + dx)² − x² = dx · (2x + dx),

and 2x + dx is 2x plus an infinitesimal. The library proves the identity
as `increment.square`, `Δ(square, X, dx) = dx * (star(U)(X + X) + dx)`, by
checking it index by index with `ring`. The derivative is then the
characterization with ε = dx:

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem square.derivative (X : Real)
  shows HasDerivativeAt(square, X + X, X)
proof
  obtain ⟨function, _⟩ := square.function
  apply (HasDerivativeAt.iff_nonstandard at U, square, X + X, X with free, function).backward
  intros dx small nonzero
  have step := increment.square with free, small.left
  unfold increment at step
  exact ⟨dx, small, step⟩

theorem square.standard_part (X : Real) (dx : Set)
  requires small : Infinitesimal(U, dx)
  requires nonzero : dx ≠ star(U)(realZero)
  shows st(Δ(square, X, dx) / dx) = X + X
proof
  obtain ⟨function, _⟩ := square.function
  have derivative := square.derivative at U, X with free
  have slopes := derivative.standard_part at U, square, X + X, X with free, function, derivative
  exact (slopes with dx, small, nonzero).right

end Keisler
```

The second theorem is Keisler's statement of the result: the standard part
of Δy/Δx is 2x. The library writes 2x as `X + X`, a real sum, so the
numeral 2 never needs a cast. In `star(U)(X + X) + dx`, the inner `+` is
real addition, because both operands are reals, and the outer `+` is the
addition of *ℝ.

*Try it.* Step onto `exact ⟨dx, small, step⟩` and read the goal: an
infinitesimal ε with the increment equation. Then replace `dx` in the
witness with `star(U)(realZero)` and see which part of the goal fails.

The cube goes the same way, with a longer increment:
Δ(x³) = dx · (3x² + (3x + dx) · dx). The error term (3x + dx) · dx is a
limited number times an infinitesimal, so it is infinitesimal:

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem cube.derivative (X : Real)
  shows HasDerivativeAt(cube, X * X + X * X + X * X, X)
proof
  obtain ⟨function, _⟩ := cube.function
  have tripleReal : X + X + X ∈ ℝ by typecheck
  apply (HasDerivativeAt.iff_nonstandard at U, cube, X * X + X * X + X * X, X with free, function).backward
  intros dx small nonzero
  have step := increment.cube with free, small.left
  unfold increment at step
  have slope := (Limited.add with free, (Limited.star with free, tripleReal),
    (infinitesimal.limited with free, small)).left
  have error := Infinitesimal.limited_mul with free, slope, small
  exact ⟨hyperMul(U, hyperAdd(U, star(U)(X + X + X), dx), dx), error, step⟩

end Keisler
```

`slope` says that 3x + dx is limited, a real plus an infinitesimal, and
`error` that its product with dx is infinitesimal. The library also has
`derivative.reciprocal`, the derivative −1/x² of 1/x, and
`derivative.sqrt`, the derivative 1/(2√x) of √x for x > 0. Each takes a few
more lines, because the error must be bounded index by index.

## The rules of differentiation

The sum, product, and chain rules become algebra on infinitesimals. If
*f(A + h) − f(A) = h(D + ε) and *g(A + h) − g(A) = h(E + δ), then the
increment of f + g is h((D + E) + (ε + δ)), and ε + δ is infinitesimal. The
library proves the three rules this way:

```text
theorem nonstandard.sum_rule (f g : Set) (D E A : Real)
  requires derivativeF : HasDerivativeAt(f, D, A)
  requires derivativeG : HasDerivativeAt(g, E, A)
  shows HasDerivativeAt(pointwiseAdd(f, g), D + E, A)

theorem nonstandard.chain_rule (g f : Set) (D K A : Real)
  requires derivativeF : HasDerivativeAt(f, D, A)
  requires derivativeG : HasDerivativeAt(g, K, f(A))
  shows HasDerivativeAt(compose(g, f, ℝ, ℝ, ℝ), K * D, A)
```

`nonstandard.product_rule` gives D · g(A) + f(A) · E. The chain rule shows
the method best. Set k = h(D + ε), the increment of f. Then the increment
of g at f(A) over k is k(K + δ) = h(KD + Dδ + εK + εδ), and the last three
terms are infinitesimal. When k is 0 the derivative of g says nothing, and
the library's proof of `nonstandard.chain_rule` handles that case
separately: then D is 0 and the error is 0. The ε–δ proof in Cumulus,
`HasDerivativeAt.comp`, needs two radii and the same case split.

The conclusions are the Cumulus predicates, so the rules apply directly to the
worked derivatives:

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem square_plus_cube.derivative (X : Real)
  shows HasDerivativeAt(pointwiseAdd(square, cube), X + X + (X * X + X * X + X * X), X)
proof
  have first := derivative.square at U, X with free
  have second := derivative.cube at U, X with free
  exact nonstandard.sum_rule at U, square, cube, X + X, X * X + X * X + X * X, X with
    free, first, second

end Keisler
```

## Limits and continuity, side by side

Keisler's definition of continuity is one line: f is continuous at A when
*f(x) ≈ f(A) for every x ≈ A. The library proves it equivalent to the ε–δ
definition of Cumulus, `ContinuousAt.iff_nonstandard`:

```text
theorem ContinuousAt.iff_nonstandard (f : Set) (A : Real)
  requires function : f : ℝ → ℝ
  shows ContinuousAt(f, A) ↔
    (∀ x ∈ hyperreals(U), InfinitelyClose(U, x, star(U)(A)) →
      InfinitelyClose(U, starFun(U, f)(x), star(U)(f(A))))
```

The forward direction goes index by index from the ε–δ condition. The
backward direction is by contradiction: if the condition fails at some
standard ε, choose for each n a point within 1/(n + 1) of A where f is
ε away from f(A); the class of those points is infinitely close to A, and
its image is not close to f(A).

Here is the composite of continuous functions, first as Cumulus proves it
with ε and δ:

```g17 import=Grace.Cumulus.Real.Analysis.Continuity
theorem composite.continuous_epsilon (g f : Set) (A : Real)
  requires continuousF : ContinuousAt(f, A)
  requires continuousG : ContinuousAt(g, f(A))
  shows ContinuousAt(compose(g, f, ℝ, ℝ, ℝ), A)
proof
  have fFunction := ContinuousAt.function with continuousF
  have realA : A ∈ ℝ by simp [Real]
  have gFunction := ContinuousAt.function with continuousG
  constructor
  . exact compose.function at g, f, ℝ, ℝ, ℝ with fFunction, gFunction
  . intros E realE positive
    obtain ⟨D, realD, positiveD, gMaps⟩ := ContinuousAt.maps_ball with continuousG, positive
    obtain ⟨R, realR, positiveR, fMaps⟩ := ContinuousAt.maps_ball with continuousF, positiveD
    witness R
    constructor
    . exact realR
    . constructor
      . exact positiveR
      . intros X realX near
        have fXReal := FunctionBetween.apply_closed with fFunction, realX
        have mappedF := fMaps with X, realX, near
        have mappedG := gMaps with f(X), fXReal, mappedF
        have atX := compose.apply with fFunction, gFunction, realX
        have atA := compose.apply with fFunction, gFunction, realA
        rwa [atX, atA]
```

and then with infinitesimals:

```g17 import=Grace.Cumulus.Real.Nonstandard
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem composite.continuous_infinitesimal (g f : Set) (A : Real)
  requires continuousF : ContinuousAt(f, A)
  requires continuousG : ContinuousAt(g, f(A))
  shows ContinuousAt(compose(g, f, ℝ, ℝ, ℝ), A)
proof
  have fFunction := continuousF.left
  have gFunction := continuousG.left
  have composite := compose.function with fFunction, gFunction
  have aReal : A ∈ ℝ by typecheck
  have nearF := (ContinuousAt.iff_nonstandard at U, f, A with free, fFunction).forward with continuousF
  have nearG := (ContinuousAt.iff_nonstandard at U, g, f(A) with free, gFunction).forward with continuousG
  apply (ContinuousAt.iff_nonstandard at U, compose(g, f, ℝ, ℝ, ℝ), A with free, composite).backward
  intros x hx close
  have image := nearF with x, hx, close
  have imageMember := FunctionBetween.apply_closed with (starFun.function with free, fFunction), hx
  have twice := nearG with starFun(U, f)(x), imageMember, image
  rw [(starFun.compose with free, fFunction, gFunction, hx), (compose.apply with fFunction, gFunction, aReal)]
  exact twice

end Keisler
```

The ε–δ proof chooses radii in the right order: δ for g first, then a radius
for f that lands inside δ. The nonstandard proof has no radii. If x ≈ A
then *f(x) ≈ f(A), so *g(*f(x)) ≈ g(f(A)), and the extension of g ∘ f is
*g ∘ *f (`starFun.compose`). The two proofs are about the same length in
Grace17, but the second has one idea where the first has two quantifier
alternations. The price was paid once, in `ContinuousAt.iff_nonstandard`.

Limits go the same way. `TendsToAt.iff_infinitesimal` is Keisler's
definition of lim<sub>x→A</sub> f(x) = L, written in the chapter's notation:

```text
theorem TendsToAt.iff_infinitesimal (f : Set) (L A : Real)
  requires function : f : ℝ → ℝ
  shows TendsToAt(f, L, A) ↔
    (∀ x ∈ hyperreals(U), x ≈ star(U)(A) → x ≠ star(U)(A) → (*f)(x) ≈ star(U)(L))
```

For sequences, `ConvergesTo.iff_nonstandard` says that u tends to L
exactly when *u(N) ≈ L at every unlimited hypernatural N. Compare the proof
of `sum_converges` in [chapter 6](math-limits.md): there the proof split ε in half
and took N₁ + N₂. With infinitesimals the argument is that
*u(N) + *v(N) differs from L + M by the sum of two infinitesimals, which is
infinitesimal. The ε/2 is hidden inside `Infinitesimal.add`, proved once.

*Try it.* In `composite.continuous_infinitesimal`, put the cursor after
`intros x hx close` and read the goal: it is the nonstandard condition for
the composite at one x. Then replace `starFun.compose` by `starFun.class`
and read why the rewrite no longer applies.

## The integral as an infinite sum

For a hypernatural N, the hyperfinite sum Σ<sub>k<N</sub> u(k) is the extension of
the sequence of partial sums, evaluated at N (`hyperfiniteSum(U, u, N)`).
Transfer gives it the recursion of finite sums, `hyperfiniteSum.succ`. The
left Riemann sum of f on [A, B] with n equal steps is a sequence in n,
`leftRiemannSums(f, A, B)`; at an unlimited N it is a sum of N rectangles
of infinitesimal width, and its standard part is the integral:

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem integral.infinite_riemann_sum (f : Set) (A B I : Real) (N : Set)
  requires less : A < B
  requires continuous : ContinuousOn(f, closedInterval(A, B))
  requires integral : HasRiemannIntegral(f, A, B, I)
  requires infinite : InfiniteHypernatural(U, N)
  shows st(starSequence(U, leftRiemannSums(f, A, B))(N)) = I
proof
  have sums := integral.standard_part at U, f, A, B, I with free, less, continuous, integral
  exact (sums with N, infinite).right

end Keisler
```

`HasRiemannIntegral` is the Riemann integral of Cumulus, defined with ε, δ,
and tagged partitions. The library's proof of `integral.standard_part`
reads the left sums as Cumulus Riemann sums over the equal partition, so
they converge to the integral, and then applies
`ConvergesTo.iff_nonstandard`.

Keisler's *infinite sum theorem* goes the other way. An additive interval
function B(u, w), whose increment over each infinitesimal [x, x + dx] is
*f(x)·dx up to an infinitesimal times dx, is the integral of f
(`infinite_sum.theorem`). It is how Keisler justifies the formulas for area,
volume, and arc length. The fundamental theorem of calculus, both parts
(`fundamental_theorem.derivative`, `fundamental_theorem.antiderivative`),
and the extreme and mean value theorems are in the module too, read from
their Cumulus proofs.

## *ℝ is a non-Archimedean real closed field

The hyperreals are an ordered field (`hyperField.ordered_field`): each
ordered field axiom is a sentence true in ℝ, so true in *ℝ by Łoś. The same
argument gives more. A real closed field is an ordered field in which every
nonnegative element is a square and every polynomial of odd degree has a
root; ℝ is one (`reals.real_closed`), and these axioms are first-order
sentences too. And *ℝ is not Archimedean, since the class of (0, 1, 2, …)
lies above every n · 1. Cumulus's logic library, in
`Grace.Cumulus.Logic.RealClosed`, proves both that ℝ is real closed and
that *ℝ is a non-Archimedean real closed field:

<!-- AFTER #108: import Grace.Cumulus.Logic.RealClosed.Hyperreals and make this a checked block again -->
```g17 fragment
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem hyperreals.real_closed_not_archimedean
  shows RealClosedField(hyperField(U), hyperLess(U)) ∧
    ¬Archimedean(hyperField(U), hyperLess(U))
proof
  exact hyperreals.non_archimedean_real_closed with free

end Keisler
```

So the first-order properties of the real line do not include the
Archimedean property, the one the ε–N proofs of chapter 6 leaned on
through `Real.below_natural`. What fails in *ℝ is the statement "for every
x there is a natural number above x" when "natural number" means a standard
one. The transferred statement, with *ℕ in place of ℕ, holds.

## Exercises

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus exercise
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem exercise.standard_plus (r : Real) (ε : Set)
  requires small : Infinitesimal(U, ε)
  shows st(star(U)(r) + ε) = r
proof
  sorry

end Keisler
```

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus exercise
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem exercise.cube_standard_part (X : Real) (dx : Set)
  requires small : Infinitesimal(U, dx)
  requires nonzero : dx ≠ star(U)(realZero)
  shows st(Δ(cube, X, dx) / dx) = X * X + X * X + X * X
proof
  sorry

end Keisler
```

```g17 import=Grace.Cumulus.Real.Nonstandard exercise
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem exercise.three_composite (h g f : Set) (A : Real)
  requires cf : ContinuousAt(f, A)
  requires cg : ContinuousAt(g, f(A))
  requires ch : ContinuousAt(h, g(f(A)))
  shows ContinuousAt(compose(h, compose(g, f, ℝ, ℝ, ℝ), ℝ, ℝ, ℝ), A)
proof
  sorry

end Keisler
```

## Solutions

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem solution.standard_plus (r : Real) (ε : Set)
  requires small : Infinitesimal(U, ε)
  shows st(star(U)(r) + ε) = r
proof
  have real : r ∈ ℝ by typecheck
  have limitedR := Limited.star with free, real
  have limitedE := infinitesimal.limited with free, small
  rw [(standardPart.add with free, limitedR, limitedE), (standardPart.star with free, real),
    (standardPart.infinitesimal with free, small)]
  ring

end Keisler
```

The standard part is additive on limited numbers; a real is its own
standard part and an infinitesimal has standard part 0, leaving r + 0 = r.
The same three rewrites end the library's proof of
`derivative.standard_part`.

```g17 import=Grace.Cumulus.Real.InfinitesimalCalculus
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem solution.cube_standard_part (X : Real) (dx : Set)
  requires small : Infinitesimal(U, dx)
  requires nonzero : dx ≠ star(U)(realZero)
  shows st(Δ(cube, X, dx) / dx) = X * X + X * X + X * X
proof
  obtain ⟨function, _⟩ := cube.function
  have derivative := derivative.cube at U, X with free
  have slopes := derivative.standard_part at U, cube, X * X + X * X + X * X, X with
    free, function, derivative
  exact (slopes with dx, small, nonzero).right

end Keisler
```

```g17 import=Grace.Cumulus.Real.Nonstandard
section Keisler
variable (U : Set)
hypothesis free : Nonprincipal(ℕ, U)

theorem solution.three_composite (h g f : Set) (A : Real)
  requires cf : ContinuousAt(f, A)
  requires cg : ContinuousAt(g, f(A))
  requires ch : ContinuousAt(h, g(f(A)))
  shows ContinuousAt(compose(h, compose(g, f, ℝ, ℝ, ℝ), ℝ, ℝ, ℝ), A)
proof
  have inner := nonstandard.continuous_comp at U, g, f, A with free, cf, cg
  have aReal : A ∈ ℝ by typecheck
  have same : compose(g, f, ℝ, ℝ, ℝ)(A) = g(f(A)) := compose.apply with cf.left, cg.left, aReal
  rw ← same at ch
  exact nonstandard.continuous_comp at U, h, compose(g, f, ℝ, ℝ, ℝ), A with free, inner, ch

end Keisler
```

The composite g ∘ f is continuous at A, and h is continuous at its value
there, once `same` rewrites g(f(A)) as (g ∘ f)(A). The ε–δ theorem
`ContinuousAt.comp` would do as well; both conclude the same predicate.

Previous: [Logic and Model Theory](math-logic.md). Next: [Finite Fields and Ax–Grothendieck](math-fields.md).
