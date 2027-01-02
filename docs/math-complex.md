# Complex Analysis

*Chapter 17 of [Mathematics in Grace17](mathematics.md).*

A real function can be differentiable once and nowhere twice. A complex
function differentiable once on an open set is differentiable infinitely
often, equals its Taylor series on every disk inside the set, and is
determined by its values on any small disk. Nothing in real analysis
prepares you for this, and all of it follows from one integral formula.
This chapter follows the path Cumulus takes to that formula: complex
derivatives, integrals around rectangles and circles, Cauchy's theorem and
integral formula for a disk, and from them power series and the identity
theorem. Then come two destinations: the fundamental theorem of algebra,
which Cumulus proves by the older minimum-modulus argument rather than by
Liouville's theorem, and Euler's Gamma function.

[Trigonometry](math-trig.md) built the exponential, sine, cosine, and π on
ℂ, and this chapter uses them freely. Each example names the module it
imports, and declares the rings ℂ and ℝ in a section, as the library does:
`ℂ[e]` reads `e` with complex arithmetic, `R[e]` with real arithmetic.

## The plane as a field

In `Grace.Cumulus.Complex.Core`, ℂ is `ℝ × ℝ`, and complex multiplication
is a set of pairs of pairs, as functions are in
[Sets and Functions](math-sets.md): it sends ((a, b), (c, d)) to
(ac − bd, ad + bc). `complexes.is_field` proves that ℂ is a field, with
inverses from the squared modulus a² + b², so no square root is needed
until the modulus `complexAbs(z)` itself. The ring of
[Finite Fields and Ax–Grothendieck](math-fields.md) is the same field
packaged as `complexRing`.

`Grace.Cumulus.Complex.Topology` gives ℂ the topology you expect.
`complexDisk(a, r)` is the set of z ∈ ℂ with `complexAbs(ℂ[z - a]) < r`,
and `ComplexOpen(U)` says that every point of U has a disk about it inside
U. `complexTopology.eq_plane` proves that this is the product topology on
ℝ × ℝ from [Topology](math-topology.md), whose connectedness is
`ComplexConnected(U)`. Disks are connected (`complexDisk.connected`), and
so is ℂ (`ComplexConnected.whole`), by the intermediate value theorem
along segments.

## Complex derivatives

The derivative has the ε–δ form of [Calculus](math-calculus.md), with z
ranging over a disk instead of an interval.
`Grace.Cumulus.Complex.Derivative` states it without division:

```g17 fragment
predicate HasComplexDerivativeAt (f U D a : Set) :=
  ComplexOpen(U) ∧ a ∈ U ∧ D ∈ ℂ ∧ ComplexValuedOn(f, U) ∧
  (∀ e ∈ ℝ, realZero < e → ∃ d ∈ ℝ, realZero < d ∧
    (∀ z ∈ U, complexAbs(ℂ[z - a]) < d →
      complexAbs(ℂ[f(z) - f(a) - D * (z - a)]) ≤
        R[e * complexAbs(ℂ[z - a])]))

predicate HolomorphicOn (f U : Set) :=
  ComplexOpen(U) ∧ ComplexValuedOn(f, U) ∧
  (∀ a ∈ U, ComplexDifferentiableAt(f, U, a))
```

`ComplexValuedOn(f, U)` asks only that f(z) be complex for z in U; what
the set f does off U is never read. `HasComplexDerivativeAt.iff_quotient`
gives the familiar form, (f(z) − f(a))/(z − a) → D, and
`complexDeriv(f, U)` names the derivative of a holomorphic function.

The definition looks like the real one but asks much more: the quotient
must tend to D from every direction. Conjugation, x + iy ↦ x − iy, has
quotient h/h = 1 along the real axis and −ih/ih = −1 along the imaginary
axis, so it has no complex derivative anywhere, although it is linear as a
map of ℝ². Asking the directions to agree for f = u + iv gives the
Cauchy–Riemann equations uₓ = v<sub>y</sub>, u<sub>y</sub> = −vₓ. In Cumulus they are
`HasComplexDerivativeAt.cauchy_riemann`: if f has complex derivative D at
a, then along the horizontal line through a the real and imaginary parts
of f have derivatives Re D and Im D, and along the vertical line −Im D and
Re D. Most proofs in this chapter still work with the complex quotient
directly.

The rules are the real ones, `HasComplexDerivativeAt.add`, `.mul`, `.div`,
`.comp`, for functions on U such as `complexFunctionMul(f, g, U)`, the
product, and `complexFunctionId(U)`, z ↦ z. The product rule gives the
derivative of z² as 1 · z + z · 1:

```g17 import=Grace.Cumulus.Complex.Derivative
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)

theorem square.derivative (U a : Set)
  requires isOpen : ComplexOpen(U)
  requires ha : a ∈ U
  shows HasComplexDerivativeAt(complexFunctionMul(complexFunctionId(U),
    complexFunctionId(U), U), U, ℂ[2 * a], a)
proof
  have identity := HasComplexDerivativeAt.id with isOpen, ha
  have product := HasComplexDerivativeAt.mul with identity, identity
  have sub := ComplexOpen.subset with isOpen
  have aMember := sub with a, ha
  rw (complexFunctionId.value with sub, ha) at product
  have same : ℂ[1 * a + a * 1] = ℂ[2 * a] by ring
  rwa same at product

end Complexes
```

`product` arrives with the derivative
`ℂ[1 * complexFunctionId(U)(a) + complexFunctionId(U)(a) * 1]`; the value
lemma of the `defgraph` turns `complexFunctionId(U)(a)` into `a`, and
`ring` does the rest. The functions of [Trigonometry](math-trig.md) are
entire: `complexExp.has_derivative` gives e<sup>a</sup> at a,
`complexSin.has_derivative` gives cos a, and `complexExp.holomorphic` is
`HolomorphicOn(complexExp, ℂ)`. The logarithm is holomorphic on the plane
slit along the negative reals, `complexLog.holomorphic`.

*Try it.* Change `ℂ[2 * a]` to `ℂ[a + a]` and repair the proof. Then
prove the derivative of z³ with a second `HasComplexDerivativeAt.mul`, and
read the form the product rule gives before you simplify it.

## Integrals around rectangles

A complex integral is two real integrals. In
`Grace.Cumulus.Complex.PathIntegral`, `HasPathIntegral(g, A, B, I)` says
that the real and imaginary parts of g, a complex function of a real
variable, have Riemann integrals over [A, B] (in the sense of
[Calculus](math-calculus.md)) equal to the parts of I, and
`pathIntegral(g, A, B)` is the pair of the two integrals. The fundamental
theorem carries over as `HasPathIntegral.of_derivative`: if φ has
derivative ψ along [A, B], then ψ integrates to φ(B) − φ(A).

The first contour is the boundary of a rectangle [X₀, X₁] × [Y₀, Y₁],
counterclockwise: in `Grace.Cumulus.Complex.Rectangle`, the bottom and
right sides minus the top and left.

```g17 fragment
def rectIntegral (f : Set, X0 X1 Y0 Y1 : Real) : Set :=
  ℂ[(horizontalIntegral(f, X0, X1, Y0) + verticalIntegral(f, X1, Y0, Y1)) -
    (horizontalIntegral(f, X0, X1, Y1) + verticalIntegral(f, X0, Y0, Y1))]
```

Goursat's lemma says that this vanishes when f is holomorphic near the
rectangle. On paper: cut the rectangle into quarters. The inner edges
cancel, so one quarter carries at least a quarter of the integral. Repeat,
and the rectangles shrink to a point p, the n-th carrying at least 4⁻ⁿ of
the original. Near p, f(z) = f(p) + f′(p)(z − p) + o(|z − p|). The linear
part has a primitive, so it integrates to 0 around any rectangle
(`rectIntegral.affine`), and the error around the n-th rectangle is
o(4⁻ⁿ), since its perimeter and its distance from p are O(2⁻ⁿ). So the
integral is 0.

"One quarter carries at least a quarter" is where a proof could choose.
The library does not: `goursatChild` takes the *first* such quarter in a
fixed order (lower left, lower right, upper left, upper right), so it is a
`defunique`, and the nested rectangles `goursatStage` are a recursion on
ℕ. The result is `rectIntegral.goursat`, and
`rectIntegral.goursat_except` allows one point p where f is only
continuous. That exception will carry Cauchy's integral formula.

## Cauchy's theorem for a disk

On a disk, Goursat's lemma gives f a primitive. Fix the center a, and let
F(w) be the integral of f along the L-shaped path from a that runs
horizontally to the real part of w, then vertically to w:
`diskPrimitive(f, a)`. On paper, F(w + h) − F(w) is the difference of two
L-paths; with the short segments from w to w + h they bound rectangles,
whose integrals vanish by Goursat, so the difference is an integral of f
along a path of length at most 2|h| near w, which is f(w)h + o(|h|).
`diskPrimitive.has_derivative` concludes F′ = f on the disk, for f
continuous there and holomorphic off one point p.

A function with a primitive integrates to 0 around a closed path, because
the integral is F(end) − F(start). The closed path is the circle
θ ↦ a + ρe<sup>iθ</sup> on [0, 2π], `circlePath(a, ρ)` in
`Grace.Cumulus.Complex.CauchyDisk`, and `circleIntegral(g, a, ρ)` is the
path integral of g(γ(θ))γ′(θ), with γ′(θ) = i(γ(θ) − a). The library's
`circleIntegral.cauchy` is Cauchy's theorem with the exceptional point p.
For a function holomorphic on the whole disk, any point will do as p, and
the center is at hand:

```g17 import=Grace.Cumulus.Complex.CauchyDisk
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)

theorem cauchy.disk (g a s ρ : Set)
  requires values : ComplexValuedOn(g, ℂ)
  requires ha : a ∈ ℂ
  requires hs : s ∈ ℝ
  requires holomorphic : HolomorphicOn(g, complexDisk(a, s))
  requires hρ : ρ ∈ ℝ
  requires small : abs(ρ) < s
  shows circleIntegral(g, a, ρ) = ℂ[0]
proof
  have continuous := HolomorphicOn.continuous with holomorphic
  have differentiable : ∀ w ∈ complexDisk(a, s), w ≠ a →
      ComplexDifferentiableAt(g, complexDisk(a, s), w)
    intros w hw distinct
    exact HolomorphicOn.differentiable with holomorphic, hw
  exact circleIntegral.cauchy with values, ha, hs, continuous, ha,
    differentiable, hρ, small

end Complexes
```

`ComplexValuedOn(g, ℂ)` asks for values everywhere, because the integrands
are functions on all of ℝ; later in the chapter the library extends a
function from U to ℂ when it needs to.

*Try it.* Prove Cauchy's theorem for an entire function and any circle:
from `HolomorphicOn(g, ℂ)`, restrict g to the disk of radius
`R[abs(ρ) + 1]` about a with `HolomorphicOn.mono`, `complexDisk.open`,
and `complexDisk.subset`, and finish as `cauchy.disk` does.

## Cauchy's integral formula

A holomorphic function on a disk is determined inside a circle by its
values on the circle:

```g17 fragment
theorem circleIntegral.cauchy_formula (f a s ρ z : Set)
  requires values : ComplexValuedOn(f, ℂ)
  requires ha : a ∈ ℂ
  requires hs : s ∈ ℝ
  requires holomorphic : HolomorphicOn(f, complexDisk(a, s))
  requires hρ : ρ ∈ ℝ
  requires positive : R[0] < ρ
  requires less : relates(realLess, ρ, s)
  requires hz : z ∈ ℂ
  requires near : complexAbs(ℂ[z - a]) < ρ
  shows circleIntegral(cauchyKernel(f, z), a, ρ) =
    ℂ[(complexImaginaryUnit * complexOfReal(R[2 * realPi])) * f(z)]
```

`cauchyKernel(f, z)` is w ↦ f(w)/(w − z), so this is
∮ f(w)/(w − z) dw = 2πi f(z). On paper: the slope function
w ↦ (f(w) − f(z))/(w − z), with the value f′(z) at z (`slopeFunction`),
is continuous at z and holomorphic elsewhere on the disk. Cauchy's theorem
with the exceptional point z makes its circle integral 0, and on the
circle it is f(w)/(w − z) − f(z)/(w − z). So
∮ f(w)/(w − z) dw = f(z) ∮ dw/(w − z) = 2πi f(z), the last integral being
`circleIntegral.winding`. That is why Cauchy's theorem in Cumulus carries
one exceptional point: the formula needs exactly that much.

![A shaded disk of radius s about a, holding a blue circle of radius ρ with arrows running counterclockwise; a red segment joins a point z inside the circle to a point w on it, and a lighter teal path labelled diskPrimitive runs from a first horizontally and then vertically to z; beneath it reads ∮ f(w) / (w − z) dw = 2πi f(z); beside it, a rectangle cut into quarters, one quarter kept and quartered again, nesting down to a red point, labelled Goursat: quarter, keep one, and nest down to a point](images/book/complex.svg "Cauchy's integral formula: for f differentiable on the disk, the integral of f(w)/(w − z) once counterclockwise around the circle is 2πi f(z) at every z inside it.")

## The miracle: holomorphic functions are analytic

For |z − a| < ρ = |w − a|, the Cauchy kernel is a geometric series,

1/(w − z) = 1/((w − a) − (z − a)) = Σₙ (z − a)ⁿ/(w − a)ⁿ⁺¹,

uniformly on the circle. Put it into Cauchy's formula and integrate term
by term: f(z) = Σₙ cₙ(z − a)ⁿ, with cₙ = (1/2πi) ∮ f(w)/(w − a)ⁿ⁺¹ dw,
`cauchyCoefficients(f, a, ρ)` in `Grace.Cumulus.Complex.CauchyPowerSeries`.
The library bounds the remainder on the circle (`remainderKernel.bound`),
sums the integrated terms (`cauchyTerms.sums`), and concludes
`HolomorphicOn.cauchy_series`. `HolomorphicOn.power_series` frees it from
disks: for f holomorphic on an open U and a ∈ U, some power series about a
sums to f on every disk about a inside U. Its proof meets the hypothesis
`ComplexValuedOn(f, ℂ)` by extending f by 0 outside U,
`complexExtension(f, U)`, a `defunique` by cases on z ∈ U, with no choice.

A power series is holomorphic inside its radius, with the termwise
derivative (`powerSeriesSum.has_derivative`). So the derivative of a
holomorphic function is holomorphic, `HolomorphicOn.deriv`, and the
miracle takes two lines:

```g17 import=Grace.Cumulus.Complex.IdentityTheorem
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)

theorem second_derivative.holomorphic (f U : Set)
  requires holomorphic : HolomorphicOn(f, U)
  shows HolomorphicOn(complexDeriv(complexDeriv(f, U), U), U)
proof
  have first := HolomorphicOn.deriv with holomorphic
  exact HolomorphicOn.deriv with first

end Complexes
```

In [Calculus](math-calculus.md) every higher derivative of a real function
had to be assumed; here each one comes free.

*Try it.* Prove that the third derivative is holomorphic. Then prove that
an entire function is a power series on every disk, from
`HolomorphicOn.power_series` and `complexDisk.subset`.

The same expansion proves the **identity theorem**. On paper: let h = f −
g on a connected open U vanish at points accumulating at a ∈ U. If h were
not 0 near a, its series at a would have a first nonzero coefficient c<sub>k</sub>,
and h(z) = (z − a)<sup>k</sup>(c<sub>k</sub> + …) would have no zeros near a but a. So h
vanishes on a disk about a (`HolomorphicOn.zero_near`). The points near
which h vanishes form an open set, `zeroInterior(h, U)`. So do the points
with a disk around them missing that set, `zeroExterior(h, U)`, and by
`HolomorphicOn.zero_near` every point of U is in one of the two. U is
connected and the first set contains a, so it is all of U
(`HolomorphicOn.zero_everywhere`, through `ComplexConnected.clopen`). The
library states it for agreement on any set with an accumulation point in U
(`HolomorphicOn.identity_accumulation`), and as `HolomorphicOn.identity`:
two functions holomorphic on a connected open U that agree on a nonempty
open V ⊆ U agree on all of U. The first exercise uses it.

Cauchy's formula also gives Weierstrass's theorem: a locally uniform limit
of holomorphic functions is holomorphic (`HolomorphicOn.uniform_limit`),
and so is the sum of a series of them dominated on compact sets by a
convergent series of constants (`HolomorphicOn.series`). The Gamma
function is built that way.

**Liouville's theorem**, that a bounded entire function is constant, is
`complex.liouville`. It follows from Cauchy's estimate |f′(z)| ≤ M/ρ
(`HolomorphicOn.deriv_estimate`): `HolomorphicOn.deriv_coefficient` says
f′(z) is the first Cauchy coefficient, and
`coefficientKernel.integral_bound` bounds the coefficient integrals by the
maximum M on the circle of radius ρ. For a bounded entire function, let ρ
grow: f′ vanishes everywhere, so f is constant. The **maximum modulus
principle** is not in Cumulus yet.

## The fundamental theorem of algebra

Every nonconstant complex polynomial has a root. The route through
Liouville: if p had no root, 1/p would be bounded and entire, hence
constant. Cumulus takes the older route of d'Alembert and Argand, the
minimum of |p|, with no integrals at all. On paper, for p monic of degree
n ≥ 1:

1. **|p| has a minimum.** |p(z)| → ∞ as |z| → ∞, so outside some disk
   |p(z)| > |p(0)|, and on the closed disk, a compact set, the continuous
   |p| attains a minimum, at a say.
2. **At the minimum, the first term pairs nonnegatively.** Expand:
   p(a + t) = p(a) + t<sup>k</sup> w + (higher terms), with w ≠ 0. For small real
   s > 0 and any u, |p(a + su)|² = |p(a)|² + 2s<sup>k</sup> Re(p(a)‾ u<sup>k</sup> w) +
   O(s<sup>k+1</sup>), so minimality forces Re(p(a)‾ u<sup>k</sup> w) ≥ 0 for every u.
3. **If p(a) ≠ 0, some direction makes it negative.** This is
   d'Alembert's lemma: for nonzero z, w there is u with Re(z‾ u<sup>k</sup> w) < 0.
   So p(a) = 0.

Step 3 is usually proved with a k-th root of −z/w, and the library avoids
roots it does not yet have. For odd k one of u = 1, −1, i, −i works,
because u<sup>k</sup> runs through the same four units
(`complexDot.odd_power_direction`). For k ≤ 2 four explicit directions
work (`complexDot.small_power_direction`). That case already gives every
quadratic a root (`complexPolynomial.quadratic_root`), hence square roots
(`complex.square_root`), and an even k = 2m reduces to m through a square
root. Induction finishes it (`complexDot.power_direction`).

In the library, `Euclidean.dot(z, v)` is the dot product in ℝ², which is
Re(z‾ v), and `monicValue(ℂ, identity(ℂ), ℂ, a, cs)` evaluates at a the
monic polynomial whose lower coefficients are the list `cs`, ascending, so
a nonempty `cs` means degree at least 1. Steps 1 and 2 are
`complexPolynomial.global_minimum` and
`complexPolynomial.minimum_power_pairing`, brought together in
`complexPolynomial.root_of_power_directions`, and step 3 is
`complexDot.power_direction`:

```g17 import=Grace.Cumulus.Complex.FundamentalTheorem
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)

theorem algebra.fundamental (cs : List(ℂ))
  requires nonconstant : cs ≠ []
  shows ∃ a ∈ ℂ, monicValue(ℂ, identity(ℂ), ℂ, a, cs) = ℂ[0]
proof
  have directions : ∀ n ∈ ℕ, ∀ z ∈ ℂ, ∀ w ∈ ℂ, z ≠ ℂ[0] → w ≠ ℂ[0] →
      ∃ u ∈ ℂ, Euclidean.dot(z, ℂ[u ^ succ(n) * w]) < realZero
    intros n nIn z zIn w wIn nonzeroZ nonzeroW
    have nNat := nat.omega.backward at n with *
    exact complexDot.power_direction with *
  exact complexPolynomial.root_of_power_directions with *

end Complexes
```

This is the library's own proof of
`complexes.fundamental_theorem_of_algebra`: `directions` is d'Alembert's
lemma for every exponent n + 1.

*Try it.* Open `complexPolynomial.root_of_power_directions` in
`Grace.Cumulus.Complex.FTAReduction` and find its `by_contra`: the
minimum, the pairing, and the direction meet in 0 ≤ x < 0.

`complexPolynomial.has_root` is the same theorem for the polynomial as a
function on ℂ, `complexPolynomial(cs)`. Applied to the list
`[-w, 0, 0]`, which is X³ − w, it gives every complex number a cube root
(`complex.cube_root`), on the way to Cardano's formula
(`cubic.cardano_root`). Other forms are
`complexes.fundamental_theorem_of_algebra_general`, for any nonzero
leading coefficient, and `complexes.exists_root`, for a polynomial of
positive degree in `polynomialRing(complexRing, 1)`. Together they make ℂ
algebraically closed, `complexes.algebraically_closed`, which is what
carries Ax–Grothendieck to ℂ.

*Try it.* Read the proof of `complex.cube_root` in
`Grace.Cumulus.Complex.Cubic` and adapt it to fifth roots: the list for
X⁵ − w is `[ℂ[-w], ℂ[0], ℂ[0], ℂ[0], ℂ[0]]`, and `hornerAt.cons` is
rewritten once per coefficient.

Step 1 deserves an axiom check. A textbook proof finds the minimum on a
closed disk with a sequence: pick points whose values approach the
infimum, then a convergent subsequence. Picking those points is a use of
Choice. `ComplexContinuousOn.abs_minimum` in
`Grace.Cumulus.Complex.ExtremeValue` argues by finite subcovers instead:
if |f| never reached its infimum, the sets where |f| stays above it by a
little would cover the disk, and finitely many of them would already do
so, which is impossible. No point is ever chosen, so the fundamental
theorem of algebra is a theorem of ZF, and the axiom audit of
`complexes.fundamental_theorem_of_algebra` says so (see
[Ordinals, Cardinals, and Choice](math-settheory.md) for reading an
audit). Steps 2 and 3 are algebra and limits.
<!-- VERIFY: audit shows ZF (book-gaps PR #101) -->

## The Gamma function

Euler's Γ extends the factorial, Γ(n + 1) = n!, to ℂ without the poles
0, −1, −2, …. Its integral Γ(s) = ∫₀<sup>∞</sup> t<sup>s−1</sup>e<sup>−t</sup> dt converges only for
Re s > 0, so Cumulus starts from Gauss's product, defined everywhere: the
terms n<sup>−s</sup> s(s + 1)⋯(s + n)/n!, `reciprocalGammaTerms(s)` in
`Grace.Cumulus.Complex.Gamma.GaussSequence` (indexed from n + 1), tend to
1/Γ(s).

```g17 fragment
def gammaPoles : Set :=
  { z ∈ ℂ | ∃ n ∈ ℕ, z = ℂ[-complexOfReal(realNat(n))] }
def gammaDomain : Set := ℂ ∖ gammaPoles

defunique reciprocalGamma (s : Set) (w ∈ ℂ) :=
  ComplexConvergesTo(reciprocalGammaTerms(s), w) ∨
  (¬(∃ v ∈ ℂ, ComplexConvergesTo(reciprocalGammaTerms(s), v)) ∧
    w = complexZero)

def Gamma (s : Set) : Set := complexInv(reciprocalGamma(s))
```

The second alternative makes `reciprocalGamma` total before convergence is
proved, as `riemannIntegral` is total in [Calculus](math-calculus.md);
`reciprocalGamma.converges` shows that the first always holds. At a pole,
where 1/Γ vanishes, Γ is 0⁻¹ = 0, a value no theorem reads.

Why start from the reciprocal? The terms are entire, and their
differences are dominated on compact sets by a convergent series, so by
Weierstrass's theorem 1/Γ is entire (`reciprocalGamma.holomorphic`). Its
zeros are exactly the poles (`reciprocalGamma.zero_iff`), so Γ is
holomorphic on `gammaDomain` (`Gamma.holomorphic`) and never 0
(`Gamma.nonzero`). The ratio of consecutive terms gives Γ(s + 1) = sΓ(s)
(`Gamma.succ`); with Γ(1) = 1 (`Gamma.one`), induction gives
Γ(n + 1) = n! (`Gamma.nat`). Euler's integral returns as a theorem:
`Gamma.euler_integral` says that for Re s > 0 the improper integral of
t<sup>s−1</sup>e<sup>−t</sup> from A to ∞ tends to Γ(s) as A → 0⁺. At s = 1/2, Gauss's
product is Wallis's product for π, and `Gamma.half` proves
Γ(1/2) = √π from Wallis's integrals.

The crown is Euler's reflection formula, Γ(s)Γ(1 − s) = π/sin(πs),
`Gamma.reflection`, whose proof tours this chapter. On paper:
h(s) = π/(Γ(s)Γ(1 − s)) and S(s) = sin(πs) are entire with the same
zeros, the integers, so q = h/S is entire and never 0. Both satisfy
f(s + 1) = −f(s) and f(2s) = 2f(s)f(s + 1/2), h by Legendre's duplication
formula (`Gamma.duplication`). So q is periodic and even, and
q(2s) = q(s)q(s + 1/2), first on (0, 1/2), then everywhere by the identity
theorem. Its logarithmic derivative g = q′/q satisfies
4g′(2s) = g′(s) + g′(s + 1/2), and Herglotz's trick finishes: the closed
disk K about 1/2 of radius 1/2 contains s/2 and s/2 + 1/2 with s, so a
bound B for |g′| on K improves to B/2, then B/4, and so on
(`reflectionLogDeriv.deriv_shrink`). So g′ = 0, g is constant, evenness
makes it 0, and q is constant, q(0) = 1 (`reflectionQuotient.zero`).

At s = 1/2 the reflection formula gives Γ(1/2)² = π/sin(π/2) = π, a
second proof by a different road:

```g17 import=Grace.Cumulus.Complex.Gamma.Reflection
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)
notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)

theorem gamma_half.by_reflection
  shows ℂ[Gamma(complexOfReal(R[1 / 2])) * Gamma(complexOfReal(R[1 / 2]))] =
    complexOfReal(realPi)
proof
  have hf : complexOfReal(R[1 / 2]) ∈ ℂ by typecheck
  have positive : realZero < complexRe(complexOfReal(R[1 / 2]))
    rw complexOfReal.re
    linarith
  have inDomain := gammaDomain.of_re_positive with hf, positive
  have double := complexHalf.double
  have reflected : ℂ[1 - complexOfReal(R[1 / 2])] = complexOfReal(R[1 / 2]) by
    linear_combination (-1) * double
  have inReflected : ℂ[1 - complexOfReal(R[1 / 2])] ∈ gammaDomain
    rw reflected
    exact inDomain
  have reflection := Gamma.reflection with inDomain, inReflected
  obtain ⟨_, _, sinHalf, _⟩ := complexSin.pi_values
  rw [reflected, sinHalf] at reflection
  rw reflection
  have one : ℂ[1] ∈ ℂ by typecheck
  have oneNonzero := complexOne.ne_zero
  have cancel := complexInv.mul_cancel with one, oneNonzero
  have inverse := complexInv.member with one
  have piMember : complexOfReal(realPi) ∈ ℂ by typecheck
  unfold complexDiv
  linear_combination complexOfReal(realPi) * cancel

end Complexes
```

`complexHalf.double` is 2 · (1/2) = 1 in ℂ, so 1 − 1/2 = 1/2 is a linear
combination of it. After `Gamma.reflection` and sin(π/2) = 1 from
`complexSin.pi_values`, the goal is π/1 = π, a quotient that unfolds to π
times the inverse of 1. The library's `Gamma.half_square` is the same
identity, proved from Wallis.

*Try it.* Replace 1/2 by a real s in (0, 1) as far as `Gamma.reflection`:
what does 1 − s need from `gammaDomain.of_re_positive`? Then read
`Gamma.duplication` at s = 1/2: it says Γ(1/2)Γ(1) = √π Γ(1), a third
road to Γ(1/2) = √π.

## Exercises

```g17 import=Grace.Cumulus.Complex.IdentityTheorem exercise
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)
notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)

theorem exercise.vanish_on_disk (f : Set)
  requires holomorphic : HolomorphicOn(f, ℂ)
  requires vanish : ∀ z ∈ complexDisk(ℂ[0], R[1]), f(z) = ℂ[0]
  shows ∀ z ∈ ℂ, f(z) = ℂ[0]
proof
  sorry

end Complexes
```

```g17 import=Grace.Cumulus.Complex.Gamma exercise
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)
notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)

theorem exercise.gamma_three_halves
  shows Gamma(ℂ[complexOfReal(R[1 / 2]) + 1]) =
    ℂ[complexOfReal(R[1 / 2]) * complexOfReal(realSqrt(realPi))]
proof
  sorry

end Complexes
```

## Solutions

Compare f with the constant 0 on ℂ: they agree on the unit disk, ℂ is
connected, and the identity theorem does the rest. An entire function is
determined by its values on any disk, however small, which no smooth real
function can promise.

```g17 import=Grace.Cumulus.Complex.IdentityTheorem
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)
notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)

theorem solution.vanish_on_disk (f : Set)
  requires holomorphic : HolomorphicOn(f, ℂ)
  requires vanish : ∀ z ∈ complexDisk(ℂ[0], R[1]), f(z) = ℂ[0]
  shows ∀ z ∈ ℂ, f(z) = ℂ[0]
proof
  have whole := ComplexOpen.whole
  have connected := ComplexConnected.whole
  have zero : ℂ[0] ∈ ℂ by typecheck
  have constant := HolomorphicOn.const with whole, zero
  have oneReal : R[1] ∈ ℝ by typecheck
  have onePositive : R[0] < R[1] by linarith
  have diskOpen := complexDisk.open with zero, oneReal
  have center := complexDisk.center with zero, oneReal, onePositive
  have inside := complexDisk.subset at ℂ[0], R[1]
  have nonempty : ∃ v, v ∈ complexDisk(ℂ[0], R[1])
    witness ℂ[0]
    exact center
  have agree : ∀ z ∈ complexDisk(ℂ[0], R[1]),
      f(z) = complexFunctionConst(ℂ[0], ℂ)(z)
    intros z hz
    have zMember := inside with z, hz
    rw (complexFunctionConst.value with zero, zMember)
    exact vanish with z, hz
  have same := HolomorphicOn.identity with holomorphic, constant, connected,
    diskOpen, nonempty, inside, agree
  intros z hz
  rw (same with z, hz)
  exact complexFunctionConst.value with zero, hz

end Complexes
```

Γ(3/2) = (1/2)Γ(1/2) = √π/2: 1/2 has positive real part, so it is not a
pole, and the functional equation and `Gamma.half` finish.

```g17 import=Grace.Cumulus.Complex.Gamma
section Complexes
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)
notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)

theorem solution.gamma_three_halves
  shows Gamma(ℂ[complexOfReal(R[1 / 2]) + 1]) =
    ℂ[complexOfReal(R[1 / 2]) * complexOfReal(realSqrt(realPi))]
proof
  have hf : complexOfReal(R[1 / 2]) ∈ ℂ by typecheck
  have positive : realZero < complexRe(complexOfReal(R[1 / 2]))
    rw complexOfReal.re
    linarith
  have inDomain := gammaDomain.of_re_positive with hf, positive
  rw [(Gamma.succ with inDomain), Gamma.half]

end Complexes
```

Previous: [Topology](math-topology.md). Next: [Games](math-games.md).
