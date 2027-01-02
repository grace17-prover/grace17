# Trigonometry

*Chapter 8 of [Mathematics in Grace17](mathematics.md).*

A first course defines sine and cosine by a right triangle, or by walking
around a circle, and then spends a long time proving that the two pictures
agree. Cumulus takes the route analysts take: it defines the exponential
by its power series, sine and cosine from the exponential, and π as a
number pinned down by a property of the cosine. Everything in school
trigonometry then comes out as a theorem: sin² + cos² = 1, the addition
formulas, e<sup>iπ</sup> = −1, periodicity, the zeros of the sine, the unit
circle, and the derivatives. This chapter follows that route, proves a
few of those theorems the way you would on paper, and ends with the law of
cosines from the geometry library.

Every example imports `Grace.Cumulus.Real` and
`Grace.Cumulus.Complex.TrigZeros`, the last module of the trigonometry
library, which imports the others.

## Why trigonometry starts with a series

Chapter 5 glimpsed the complex numbers: ℂ is the set ℝ × ℝ of pairs of
reals, with the arithmetic of pairs. In `Grace.Cumulus.Complex.ExpSeries`
the exponential is the sum of the series Σ zⁿ/n!. The library first names
the terms, then proves that the series converges absolutely for every
complex `z` (`expTerms.summable_abs`), and then defines `complexExp(z)` as
its sum:

```g17 fragment
defgraph expTerms (z : Set) (n ∈ ℕ) : ℂ :=
    ℂ[complexOfReal(R[1 / n!]) * z ^ n]
requires hz : z ∈ ℂ

defunique complexExpValue (z : Set) (w ∈ ℂ) :=
  ComplexSumsTo(expTerms(z), w)
requires hz : z ∈ ℂ

defgraph complexExp (z ∈ ℂ) : ℂ :=
    complexExpValue(z)
```

The library states its complex theorems inside a section that declares
two rings, ℝ under the name `R` and ℂ under the name `ℂ`: `R[e]` reads the
expression `e` in ℝ, and `ℂ[e]` reads it in ℂ. `complexOfReal(a)` is the pair `(a, 0)`, the real
number `a` seen as a complex one. And `defgraph` defines a function by its
graph, a set of pairs with a stated domain and codomain, as in chapter 2,
while `defunique` names the one value with a property, after a proof that
there is exactly one. Here the property is "the series sums to `w`", and
the proof of uniqueness is that a series has at most one sum, because
limits are unique, as `limit_unique` showed in chapter 6 for real
sequences.

The real exponential `realExp` is defined the same way by the real series
Σ xⁿ/n!, and `complexExp.of_real` says that the two agree on the reals.

The law that makes the exponential what it is, e<sup>z+w</sup> = e<sup>z</sup> e<sup>w</sup>, is
`complexExp.add`. Its proof multiplies the two series term by term (the
Cauchy product) and uses the binomial theorem on each diagonal,
`cauchyDiagonal.exp_binomial`. Once it is there, the algebra of
exponentials is algebra in the field ℂ. On paper:
e<sup>z+w</sup> · e<sup>−w</sup> = e<sup>z</sup> · (e<sup>w</sup> · e<sup>−w</sup>) = e<sup>z</sup>, because
e<sup>−w</sup> · e<sup>w</sup> = e<sup>0</sup> = 1.

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
section Exponentials
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)

theorem exp_shift (z w : Set)
  requires hz : z ∈ ℂ
  requires hw : w ∈ ℂ
  shows ℂ[complexExp(z + w) * complexExp(-w)] = complexExp(z)
proof
  have sum := complexExp.add with hz, hw
  have inverse := complexExp.neg with hw
  have ez := complexExp.member with hz
  have ew := complexExp.member with hw
  have negW : ℂ[-w] ∈ ℂ by typecheck
  have eNegW := complexExp.member with negW
  rw sum
  have regroup : ℂ[complexExp(z) * complexExp(w) * complexExp(-w)] =
    ℂ[complexExp(z) * (complexExp(-w) * complexExp(w))] by ring
  rw [regroup, inverse]
  ring

end Exponentials
```

The section declares the ring ℂ as the library does, so `ℂ[…]` is read
with complex addition, negation, and multiplication. `complexExp.neg` is
the law e<sup>−w</sup> · e<sup>w</sup> = 1; `sum` and `regroup` bring the left side to that
shape, and `ring` finishes in the field ℂ. The `member` facts record that
the three exponentials are complex numbers.

*Try it.* Delete `rw [regroup, inverse]` and step onto `ring`: what is left
is not a ring identity, since nothing says that e<sup>−w</sup> is the inverse of
e<sup>w</sup>.

## Sine and cosine

`Grace.Cumulus.Complex.Trig` defines the sine and cosine of a complex
number from the exponential, and the real ones as their real parts at real
arguments:

```g17 fragment
defgraph complexSin (z ∈ ℂ) : ℂ :=
    complexDiv(ℂ[complexExp(complexImaginaryUnit * z) -
      complexExp(-(complexImaginaryUnit * z))], ℂ[2 * complexImaginaryUnit])
defgraph complexCos (z ∈ ℂ) : ℂ :=
    complexDiv(ℂ[complexExp(complexImaginaryUnit * z) +
      complexExp(-(complexImaginaryUnit * z))], ℂ[2])

defgraph realSin (X ∈ ℝ) : ℝ := complexRe(complexSin(complexOfReal(X)))
defgraph realCos (X ∈ ℝ) : ℝ := complexRe(complexCos(complexOfReal(X)))
```

These are sin z = (e<sup>iz</sup> − e<sup>−iz</sup>) / 2i and cos z = (e<sup>iz</sup> + e<sup>−iz</sup>) / 2,
with `complexImaginaryUnit` the pair `(0, 1)`. Taking the real part loses
nothing: at a real argument the complex sine and cosine are already real,
`realSin.of_real` and `realCos.of_real`, because each equals its own
complex conjugate there.

Because `realSin` and `realCos` are declared with codomain ℝ, a term such
as `realSin(x)` is a real for the notation around it: `realSin(x) * realCos(x)`
is a real product, and `linarith` and `ring` treat `realSin(x)` as an
unknown real, as they treat `x`.

## Euler's formula

With the definitions in hand, Euler's formula is algebra:
e<sup>iz</sup> = cos z + i sin z for every complex `z`, `complexExp.i_mul`. At a
real θ, the right side is the complex number with real part cos θ and
imaginary part sin θ, and in Cumulus a complex number *is* the pair of its
parts. So the library states Euler's formula with a pair on the right:

```g17 fragment
theorem complexExp.euler (θ : Real)
  shows complexExp(ℂ[complexImaginaryUnit * complexOfReal(θ)]) =
    (realCos(θ), realSin(θ))
```

No coordinate map stands between the exponential and the point
(cos θ, sin θ) of the plane: they are equal as sets. The companion
`complexExp.abs_i_mul` says that |e<sup>iθ</sup>| = 1, so e<sup>iθ</sup> lies on the unit
circle, and `complexExp.polar` is the general form
e<sup>x+iy</sup> = (e<sup>x</sup> cos y, e<sup>x</sup> sin y).

![On the left, the unit circle in the complex plane with the point e^(iθ) on it, a red arc of length θ from 1 to that point, the radius in cream, a blue segment cos θ along the real axis and a yellow segment sin θ up to the point, and the point −1 labelled e^(iπ) = −1, above the formula e^(iθ) = cos θ + i sin θ; on the right, the graph of cos from 0 past π, crossing zero at a red point labelled π/2, with the note π = 2 · (least positive zero of cos)](images/book/trig.svg "Euler's formula on the unit circle. The point e^(iθ) has coordinates cos θ and sin θ, and π is twice the first positive zero of cos, so e^(iπ) = −1.")

## The Pythagorean identity and the addition formulas

From e<sup>iz</sup> · e<sup>−iz</sup> = 1 the library derives sin² z + cos² z = 1,
`complexSin.square_add_cos_square`, and from e<sup>i(z+w)</sup> = e<sup>iz</sup> e<sup>iw</sup> the
addition formulas `complexSin.add` and `complexCos.add`. The real forms
follow by taking real parts:

```g17 fragment
theorem realSin.square_add_cos_square (X : Real)
  shows R[realSin(X) * realSin(X) + realCos(X) * realCos(X)] = R[1]

theorem realSin.add (X Y : Real)
  shows realSin(R[X + Y]) =
    R[realSin(X) * realCos(Y) + realCos(X) * realSin(Y)]

theorem realCos.add (X Y : Real)
  shows realCos(R[X + Y]) =
    R[realCos(X) * realCos(Y) - realSin(X) * realSin(Y)]
```

The first consequence is that sine and cosine are bounded by 1. The square
of the cosine is nonnegative, so the square of the sine is at most 1:

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem sin_square_le_one (x : Real)
  shows realSin(x) * realSin(x) ≤ 1
proof
  have pythagoras := realSin.square_add_cos_square at x
  have square : 0 ≤ realCos(x) * realCos(x) by positivity
  linarith
```

Outside the library's section the statement is written with the ordinary
operators: the binder `(x : Real)` and the codomain of `realSin` make `*`
and `≤` the real ones, and `pythagoras` is the library's identity at `x`.
The library goes on to |sin x| ≤ 1 as `realSin.abs_le_one`.

The double-angle formulas are the addition formulas at `x + x`. On paper:
sin 2x = sin(x + x) = sin x cos x + cos x sin x = 2 sin x cos x, and
cos 2x = cos² x − sin² x, which is 2 cos² x − 1 once sin² x is replaced by
1 − cos² x.

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem sin_double (x : Real)
  shows realSin(2 * x) = 2 * realSin(x) * realCos(x)
proof
  have double : 2 * x = x + x by ring
  rw [double, realSin.add]
  ring

theorem cos_double (x : Real)
  shows realCos(2 * x) = 2 * realCos(x) * realCos(x) - 1
proof
  have double : 2 * x = x + x by ring
  have pythagoras := realSin.square_add_cos_square at x
  rw [double, realCos.add]
  linarith
```

`rw double` turns `2 * x` into `x + x` inside the sine, and then
`realSin.add` matches `realSin(x + x)` and rewrites it by the addition
formula. What is left, `realSin(x) * realCos(x) + realCos(x) * realSin(x) = 2 * realSin(x) * realCos(x)`,
is a ring identity. In the cosine the last step needs the Pythagorean
identity: `linarith` reads the products as monomials, and the goal
cos² x − sin² x = 2 cos² x − 1 is `pythagoras` rearranged.

*Try it.* In `cos_double`, delete the line `have pythagoras …` and step
onto `linarith`: it fails, because without the identity the two sides are
different polynomials in sin x and cos x. Then prove
cos 2x = 1 − 2 sin² x the same way.

## π

π is not a primitive of Cumulus. It is a set like every real (a Dedekind
cut, chapter 5), and it is pinned down by a property: π/2 is the least
positive zero of the cosine. `Grace.Cumulus.Complex.Pi` says exactly that:

```g17 fragment
predicate LeastPositiveZero (f H : Set) :=
  H ∈ ℝ ∧ (0:R) < H ∧ f(H) = (0:R) ∧
  (∀ X ∈ ℝ, (0:R) < X → f(X) = (0:R) → H ≤ X)

defunique leastPositiveZero (f : Set) (H ∈ ℝ) := LeastPositiveZero(f, H)
requires exists : ∃ H ∈ ℝ, LeastPositiveZero(f, H)

def realHalfPi : Real := leastPositiveZero(realCos)
def realPi : Real := R[2 * realHalfPi]
```

A least element is unique, so `defunique` applies, and what has to be
proved is that the cosine has a least positive zero at all,
`realCos.least_positive_zero`. The paper argument uses two polynomial
bounds from Taylor's theorem. The derivatives of sin and cos cycle through
cos, −sin, −cos, sin, and each is at most 1 in absolute value, so Taylor's
theorem with its remainder gives, for x > 0,

- sin x ≥ x − x³/6 (`realSin.taylor_lower`), and
- cos x ≤ 1 − x²/2 + x⁴/24 (`realCos.taylor_upper`).

The first makes sin x positive for 0 < x ≤ 2, since there x² ≤ 4 < 6
(`realSin.positive_small`). The cosine has derivative −sin, so by the mean
value theorem it is strictly decreasing on [0, 2]
(`realCos.decreasing_small`). The second bound at x = 2 gives
cos 2 ≤ 1 − 2 + 16/24 = −1/3 < 0 (`realCos.two_negative`), while
cos 0 = 1. The intermediate value theorem then gives a zero H strictly
between 0 and 2 (`realCos.zero_below_two`), and H is the least positive
zero: a positive zero X < H would lie in (0, 2) with
cos X > cos H = 0.

The library records what the definition delivers as `realHalfPi.cos`, that
cos(π/2) = 0, and `realHalfPi.least`, that π/2 is at most every positive
zero. Those two facts are all a proof about π needs. For example, π < 4,
because the zero H of `realCos.zero_below_two` is below 2 and π/2 is at
most H:

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem pi_below_four
  shows realPi < 4
proof
  obtain ⟨H, realH, positive, below, zero⟩ := realCos.zero_below_two
  have typedH : Real(H) by typecheck
  have least := realHalfPi.least at H with positive, zero
  unfold realPi
  linarith
```

`obtain` takes apart the existential: `H`, its membership in ℝ, and the
three facts 0 < H, H < 2, and cos H = 0. `realHalfPi.least at H` asks for
the evidence that `H` is a real, which `typedH` puts in context, and for
the two facts passed after `with`; it answers `realHalfPi ≤ H`. `unfold
realPi` opens the definition, leaving `2 * realHalfPi < 4`, which
`linarith` proves from `least` and `below`.

*Try it.* The library's `realPi.bounds` proves 3 < π < 4. Open its proof:
the lower bound shows cos(3/2) > 0 from the six-term lower Taylor bound of
the cosine (`realCos.positive_of_double`), so the first zero lies beyond
3/2. Then delete `unfold realPi` above and read what `linarith` says.

## e<sup>iπ</sup> = −1

At π the cosine is −1. On paper, cos π = cos(π/2 + π/2) = cos²(π/2) −
sin²(π/2) = 0 − 1, using cos(π/2) = 0 and sin(π/2) = 1. The second fact is
`realSin.half_pi`; it comes from the Pythagorean identity and the
positivity of the sine on (0, 2], and the first exercise asks you to
prove it.

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem cos_pi
  shows realCos(realPi) = -(1:R)
proof
  have double : 2 * realHalfPi = realHalfPi + realHalfPi by ring
  unfold realPi
  rw [double, realCos.add, realHalfPi.cos, realSin.half_pi]
  ring
```

The same computation gives sin π = 0 (`realSin.pi`), and Euler's formula
at θ = π turns the pair into (−1, 0), the complex number −1. The library
states it as `complexExp.i_pi`, and Euler's identity is one rewrite away:

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
section Euler
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)

theorem euler_identity
  shows ℂ[complexExp(complexImaginaryUnit * complexOfReal(realPi)) + 1] = ℂ[0]
proof
  rw complexExp.i_pi
  ring

end Euler
```

After the rewrite the goal is −1 + 1 = 0 in ℂ, which is `ring`. The five
constants of the identity are five sets: 0 and 1 are the pairs `(0, 0)`
and `(1, 0)` of reals, i is `(0, 1)`, π is a Dedekind cut, and e, if you
want it by name, is `realExp(1)`.

## Periodicity and the zeros of the sine

The addition formula with sin π = 0 and cos π = −1 gives
sin(x + π) = sin x · (−1) + cos x · 0 = −sin x, and applying that twice
gives the period 2π. Here is the paper proof as two theorems:

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem sin_add_pi (x : Real)
  shows realSin(x + realPi) = -realSin(x)
proof
  rw [realSin.add, realSin.pi, realCos.pi]
  ring

theorem sin_periodic (x : Real)
  shows realSin(x + 2 * realPi) = realSin(x)
proof
  have regroup : x + 2 * realPi = x + realPi + realPi by ring
  have once := sin_add_pi at x
  have twice := sin_add_pi at x + realPi
  rw [regroup, twice, once]
  ring
```

`twice` is the first theorem at the point x + π: it rewrites
sin(x + π + π) to −sin(x + π), and `once` rewrites that to −(−sin x). The
library's names for these are `realSin.add_pi` and `realSin.periodic`,
with `realCos.add_pi`, `realCos.periodic`, and the complex
`complexSin.periodic` and `complexCos.periodic` beside them. Behind all of
them is `complexExp.periodic`, e<sup>z + 2πi</sup> = e<sup>z</sup>, from e<sup>2πi</sup> = 1.

Periodicity says that sin vanishes at every integer multiple of π. The
converse is the harder half: sin x = 0 only there. The library's
`realSin.zero_iff` states both:

```g17 fragment
theorem realSin.zero_iff (X : Real)
  shows realSin(X) = R[0] ↔ (∃ k ∈ ℤ, X = R[realPi * realInt(k)])
```

where `realInt(k)` is the integer `k` as a real. The proof of the hard
half is the paper one. The sine is positive on (0, π)
(`realSin.positive_below_pi`: on (0, 2] by the Taylor bound, and beyond 2
by sin(π − x) = sin x, since π < 4 puts π − x in (0, 2]). A zero X ≥ 0 lies in some interval [nπ, (n + 1)π), and
sin(X − nπ) = ±sin X = 0 with 0 ≤ X − nπ < π forces X = nπ
(`realSin.zero_nonnegative`). A negative zero is handled by sin(−x) = −sin x.
The same theorem in ℂ is `complexExp.eq_one_iff`: e<sup>z</sup> = 1 exactly when z
is 2πik for an integer k.

*Try it.* Prove `realSin(realNat(3) * realPi) = 0` with `exact?`, and read
which of `realSin.nat_pi` and `realSin.int_pi` it finds. Then state and
prove `realCos(x + 2 * realPi) = realCos(x)` the way `sin_periodic` does,
with `realCos.add_pi` in place of `sin_add_pi`.

## The unit circle

Every point of the unit circle is (cos θ, sin θ) for an angle θ in the
interval (−π, π]:

```g17 fragment
theorem realCos.unit_circle (a b : Real)
  requires unit : R[a * a + b * b] = R[1]
  shows ∃ θ ∈ ℝ, R[-realPi] < θ ∧ θ ≤ realPi ∧ realCos(θ) = a ∧
    realSin(θ) = b
```

and `realCos.unit_circle_unique` says that two angles in (−π, π] with the
same cosine and the same sine are equal.

On paper, existence goes like this. Since a² ≤ 1, a lies between
cos π = −1 and cos 0 = 1, so the intermediate value theorem gives a θ₀ in
[0, π] with cos θ₀ = a. Then sin² θ₀ = 1 − a² = b²,
so sin θ₀ = ±b, and since sin θ₀ ≥ 0 the angle is θ₀ when b ≥ 0 and −θ₀
when b < 0. Uniqueness is the injectivity of the cosine on [0, π]
(`realCos.injective_upto_pi`, because it is strictly decreasing there,
`realCos.strictly_decreasing`) together with the sign of the sine.

With Euler's formula this says that every complex number of modulus 1 is
e<sup>iθ</sup>. The proof is short, because the point `(a, b)` and the value of the
exponential are the same kind of object:

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
section Circle
notation ring ℂ := (ℂ, complexAdd, complexZero, complexNeg,
  complexMul, complexOne)
notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)

theorem circle_point (a b : Real)
  requires unit : a * a + b * b = 1
  shows ∃ θ ∈ ℝ, complexExp(ℂ[complexImaginaryUnit * complexOfReal(θ)]) = (a, b)
proof
  obtain ⟨θ, realθ, lower, upper, cosine, sine⟩ := realCos.unit_circle with unit
  have typedθ : Real(θ) by typecheck
  witness θ
  constructor
  . exact realθ
  . rw [complexExp.euler, cosine, sine]

end Circle
```

After `complexExp.euler` the goal is `(realCos(θ), realSin(θ)) = (a, b)`,
and the two rewrites by `cosine` and `sine` make the sides identical.
The section names both rings, the complex numbers for `ℂ[…]` and the reals
for the rest, so the premise `a * a + b * b = 1` about the real `a` and `b`
reads in ℝ.

*Try it.* Add the bounds to the statement, `-realPi < θ ∧ θ ≤ realPi ∧ …`,
and extend the proof with `lower` and `upper`. Then use
`realCos.unit_circle_unique` to prove that two angles in (−π, π] with the
same e<sup>iθ</sup> are equal; `complexExp.i_mul_re` and `complexExp.i_mul_im`
give back the cosine and the sine.

## Derivatives

[Calculus](math-calculus.md) introduced the derivative in its section
"The derivative"; this section recalls it and applies it to sine and cosine.
Chapter 6 defined a limit of a sequence by ε and N. The derivative is a
limit of the same kind, with δ in place of N:
`HasDerivativeAt(f, D, a)` says that f is a function from ℝ to ℝ and that
the difference quotient (f(a + h) − f(a))/h tends to D as h tends to 0.
`Grace.Cumulus.Complex.TrigDerivative` proves

```g17 fragment
theorem realSin.derivative (X : Real)
  shows HasDerivativeAt(realSin, realCos(X), X)

theorem realCos.derivative (X : Real)
  shows HasDerivativeAt(realCos, R[-realSin(X)], X)
```

The paper proof is the one in every calculus book, with explicit error
bounds in place of the limits sin h / h → 1 and (cos h − 1)/h → 0. By the
addition formula,

sin(x + h) − sin x = sin x (cos h − 1) + cos x sin h,

and for |h| ≤ 1 the library proves |cos h − 1| ≤ h² and |sin h − h| ≤ h²
(`trig.small_bounds`), from the estimate |e<sup>z</sup> − 1 − z| ≤ |z|² for
|z| ≤ 1 (`complexExp.quadratic_bound`) at z = ih. So the difference
quotient differs from cos x by at most 2|h|, which tends to 0.

The derivative at 0 is the slope 1, the fact behind sin h ≈ h:

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem sin_slope_at_zero
  shows HasDerivativeAt(realSin, 1, 0)
proof
  have derivative := realSin.derivative at (0:R)
  rw realCos.zero at derivative
  exact derivative
```

In the `at` list a numeral is read as a natural number unless it is
written with its ring, as in chapter 6, so the point is `(0:R)`. The rules
of differentiation combine the two derivatives. By the product rule, the
derivative of sin x cos x is cos x · cos x + sin x · (−sin x), which is
cos² x − sin² x:

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem sin_cos_derivative (x : Real)
  shows HasDerivativeAt(pointwiseMul(realSin, realCos),
    realCos(x) * realCos(x) - realSin(x) * realSin(x), x)
proof
  have sine := realSin.derivative at x
  have cosine := realCos.derivative at x
  have product := HasDerivativeAt.mul_value with sine, cosine,
    (by typecheck), (by typecheck)
  apply HasDerivativeAt.congr_value with product
  ring
```

`pointwiseMul(realSin, realCos)` is the function x ↦ sin x cos x.
`HasDerivativeAt.mul_value` is the product rule: it asks for the two
derivatives and for the values sin x and cos x to be reals, which the two
`typecheck`s prove, and gives the derivative in the form
`realCos(x) * realCos(x) + realSin(x) * -realSin(x)`.
`HasDerivativeAt.congr_value` replaces a derivative by an equal real, and
leaves the equality, which `ring` proves.

*Try it.* By `sin_double`, sin x cos x is half of sin 2x, so this
derivative is also cos 2x. Copy `cos_double` into the same file and use
it with `HasDerivativeAt.congr_value` to prove
`HasDerivativeAt(pointwiseMul(realSin, realCos), realCos(2 * x), x)`.
The library also proves that both functions are continuous,
`realSin.continuous` and `realCos.continuous`, and Taylor's theorem above
used their derivatives of every order.

## The law of cosines

The geometry library, `Grace.Cumulus.Geometry`, works in the plane ℝ × ℝ,
where a `Point` is a pair of reals. It measures the angle at `b` between
the rays to `a` and `c` by its cosine, `cosAngle(a, b, c)`: the dot product
of the two rays divided by the product of their lengths. An angle in
[0, π] is determined by its cosine, so equal cosines are equal angles, and
no inverse cosine is needed. The law of cosines, `law_of_cosines`, says
that for `a ≠ b` and `c ≠ b`, |ac|² = |ab|² + |bc|² − 2 |ab| |bc| cos∠abc,
with the squared distance written `distanceSquared` and the distance
`distance`. When the angle at `b` is right its cosine is 0, and the law is
Pythagoras's theorem:

```g17 import=Grace.Cumulus.Geometry.Angle
theorem pythagoras_from_cosines (a b c : Point)
  requires firstRay : a ≠ b
  requires secondRay : c ≠ b
  requires right : cosAngle(a, b, c) = 0
  shows distanceSquared(a, c) = distanceSquared(a, b) + distanceSquared(b, c)
proof
  have cosines := law_of_cosines at a, b, c with *
  rw right at cosines
  linarith
```

After the rewrite the last term of `cosines` is a product with a factor 0,
which `linarith` reads as 0 when it multiplies out.

*Try it.* The example file `examples/EuclideanDistance.g17` proves that a
right angle, `RightAngle(a, b, c)`, has cosine 0. Combine it with
`pythagoras_from_cosines`. Then compare with the coordinate form
`Plane.pythagoras` in `Grace.Cumulus.Geometry.Pythagoras`.

## Where Choice stands

The definitions in this chapter choose nothing. The two values named by a
property, the sum of the exponential series and the least positive zero of
the cosine, are `defunique`s, which is ZF reasoning (Appendix B); the rest
are `def`s and `defgraph`s of explicit terms, and no `defchoose` appears.
The theorems rest on the completeness of ℝ, the intermediate value
theorem, and Taylor's theorem, which rests on Rolle's theorem and the
extreme value theorem. All of these are theorems of ZF, and in Cumulus the
maximum that Rolle's theorem uses is found from a least upper bound. The
import graph does reach Choice, though: `Real.Analysis.ExtremeValue` also
holds lemmas that take a choice function on the subsets of ℝ from
`Set.ChoiceFunctions`. So I expect the audits of `realPi.bounds`,
`complexExp.i_pi`, and `realCos.unit_circle` to report ZF, and the axiom
audit of [Ordinals, Cardinals, and Choice](math-settheory.md) is what
decides it.
<!-- AUDIT TO CONFIRM: run `g17 check --json --audit` on Pi.g17 and
     TrigZeros.g17 and replace this paragraph with the observed result. -->

## Exercises

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros exercise
theorem exercise.sin_half_pi
  shows realSin(realHalfPi) = 1
proof
  sorry
```

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros exercise
theorem exercise.sin_shift (x : Real)
  shows realSin(x + realHalfPi) = realCos(x)
proof
  sorry
```

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros exercise
theorem exercise.cos_triple (x : Real)
  shows realCos(3 * x) = 4 * realCos(x) * realCos(x) * realCos(x) - 3 * realCos(x)
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem solution.sin_half_pi
  shows realSin(realHalfPi) = 1
proof
  have identity := realSin.square_add_cos_square at realHalfPi
  rw realHalfPi.cos at identity
  obtain ⟨_, upper⟩ := realPi.bounds
  have positive := realHalfPi.positive
  have small : realHalfPi ≤ 2
    unfold realPi at upper
    linarith
  have sinPositive := realSin.positive_small with positive, small
  have nonnegative : 0 ≤ realSin(realHalfPi) by linarith
  have oneNonnegative : (0:R) ≤ 1 by linarith
  have squares : realSin(realHalfPi) * realSin(realHalfPi) = (1:R) * 1 by
    linear_combination identity
  exact realMulValue.eq_of_square_eq with nonnegative, oneNonnegative, squares
```

On paper: sin²(π/2) = 1 − cos²(π/2) = 1, and sin(π/2) > 0 because
0 < π/2 ≤ 2, so sin(π/2) = 1. `realMulValue.eq_of_square_eq` is the last
step: two nonnegative reals with equal squares are equal.

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem solution.sin_shift (x : Real)
  shows realSin(x + realHalfPi) = realCos(x)
proof
  rw [realSin.add, realHalfPi.cos, realSin.half_pi]
  ring
```

sin(x + π/2) = sin x · 0 + cos x · 1.

```g17 import=Grace.Cumulus.Real,Grace.Cumulus.Complex.TrigZeros
theorem solution.cos_triple (x : Real)
  shows realCos(3 * x) = 4 * realCos(x) * realCos(x) * realCos(x) - 3 * realCos(x)
proof
  have split : 3 * x = 2 * x + x by ring
  have double : 2 * x = x + x by ring
  have pythagoras := realSin.square_add_cos_square at x
  rw [split, realCos.add, double, realCos.add, realSin.add]
  linear_combination (-3 * realCos(x)) * pythagoras
```

Write 3x = 2x + x and expand twice: cos 3x = cos³ x − 3 sin² x cos x. The
difference from 4 cos³ x − 3 cos x is −3 cos x (sin² x + cos² x − 1), so
the goal is −3 cos x times the Pythagorean identity, which is what
`linear_combination` checks.

Previous: [Calculus](math-calculus.md). Next: [Geometry](math-geometry.md).
