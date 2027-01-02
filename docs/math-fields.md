# Finite Fields and Ax–Grothendieck

*Chapter 22 of [Mathematics in Grace17](mathematics.md).*

This chapter proves a theorem about the complex numbers by counting. The
Ax–Grothendieck theorem says that a polynomial map ℂⁿ → ℂⁿ that is
injective is surjective. Over a finite field the same statement is the
pigeonhole principle, since an injection from a finite set to itself is a
bijection. James Ax's proof carries it from finite fields to ℂ by logic: it
passes to the algebraic closures of the prime fields 𝔽ₚ, which are unions of
finite fields; then, by Łoś's theorem, to an ultraproduct of those closures,
which is an algebraically closed field of characteristic 0; and then, by the
completeness of that theory, to ℂ.

The chapter builds the pieces in order: the Frobenius map, the adjunction of
a root, the fields with pⁿ elements, the algebraic closure of 𝔽ₚ,
pseudofinite fields, and then the theorem in three steps. It uses the
ultraproducts of [chapter 20](math-logic.md) and the fields of
[chapter 13](math-groups.md).

## Frobenius and the freshman's dream

In a commutative ring where p · 1 = 0 for a prime p, the binomial theorem
collapses: (x + y)ᵖ = xᵖ + yᵖ, because p divides every middle binomial
coefficient C(p, j), 0 < j < p. This is the freshman's dream, true in
characteristic p. The library proves it as `frobenius.add` in
`Grace.Cumulus.Algebra.Ring.Frobenius`, in a section with the ring, the
prime, and the characteristic as hypotheses. Iterating it gives the same law
for the power pⁿ, by induction on n:

```g17 import=Grace.Cumulus.Algebra.Ring.Frobenius
section Dream
variable (R : Set)
variable (p : Nat)
hypothesis ring : CommRing(R)
hypothesis prime : Prime(p)
hypothesis char : R[p] = R[0]

theorem dream (x y : R)
  shows (x + y) ^ p = x ^ p + y ^ p
proof
  exact frobenius.add at R, p, x, y with *

theorem dream.iterated (x y : R) (n : Nat)
  shows (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n)
proof
  induction n
  | zero =>
    rw [pow.zero, Ring.pow_one, Ring.pow_one, Ring.pow_one]
  | succ(k) using ih =>
    have shape : p ^ succ(k) = p ^ k * p
      rw pow.succ
      exact mul.commutative at p ^ k, p with *
    rw [shape, Ring.pow_mul, Ring.pow_mul, Ring.pow_mul, ih]
    exact dream at R, p, x ^ (p ^ k), y ^ (p ^ k) with *

end Dream
```

The binder `(x y : R)` says that x and y are elements of the ring R, and
inside the section `x + y` and `x ^ p` are read in R; `R[p]` is the numeral
p · 1 of R. `with *` asks Grace17 to supply every hypothesis of the lemma
from the section and the binders. In the inductive step, x<sup>p<sup>k+1</sup></sup> is
(x<sup>p<sup>k</sup></sup>)ᵖ by `Ring.pow_mul`, and the freshman's dream for x<sup>p<sup>k</sup></sup> and y<sup>p<sup>k</sup></sup>
finishes it.

*Try it.* Delete `hypothesis char` and step onto the first `exact`: the
dream needs the characteristic, and Grace17 says which hypothesis it cannot
supply. Then read `frobenius.neg_pow`, the companion law
(−x)<sup>pⁿ</sup> = −(x<sup>pⁿ</sup>).

Multiplicativity is free, (xy)<sup>q</sup> = x<sup>q</sup> y<sup>q</sup> for any q (`Ring.mul_pow`), so
x ↦ x<sup>pⁿ</sup> is a ring homomorphism, the Frobenius map. Its fixed points are
therefore closed under the ring operations (`frobenius.fixed_subring`), and
under inverses (`frobenius.fixed_inverse`). In a field they form a subfield.
That is the whole idea of the finite fields to come: the field with pⁿ
elements is the fixed field of x ↦ x<sup>pⁿ</sup>.

## Adjoining a root

Every monic polynomial of positive degree over a field K has a root in some
field extending K. The classical construction is K[X]/M for a maximal ideal
M containing the polynomial g: the class of X is a root. Cumulus writes a
monic polynomial as its list of lower coefficients `cs`, and the library
proves the construction as `IsField.adjoin_root`, in
`Grace.Cumulus.Algebra.Field.RootAdjunction`:

```text
theorem IsField.adjoin_root (A add zero neg mul one : Set) (cs : List(A))
  requires field : IsField(A, add, zero, neg, mul, one)
  requires nonconstant : cs ≠ []
  shows ∃ B, ∃ plus, ∃ o, ∃ minus, ∃ times, ∃ unit, ∃ f, ∃ x,
    IsField(B, plus, o, minus, times, unit) ∧
    IsRingHom(f, A, add, zero, neg, mul, one, B, plus, o, minus, times, unit) ∧
    x ∈ B ∧ monicValue{A}(f, plus, times, unit, x, cs) = o
```

The field is given by its pieces, carrier and operations, and the extension
is a field B with a homomorphism f from K, not a superset of K. The work in
the proof is that the ideal (g) is proper. The library reads it off leading
coefficients: g·h has the top coefficient of h in degree deg g + deg h, and 1
has nothing there. A maximal ideal above (g) then comes from Zorn's lemma.

## Splitting fields and the fields with pⁿ elements

Adjoining roots one at a time splits a polynomial completely.
`IsField.splitting_field` (in `Grace.Cumulus.Algebra.Field.FiniteFieldExistence`)
gives, for a monic g over a field K, a field L over K and a list of roots
r₁, …, r<sub>d</sub> with g = (X − r₁)⋯(X − r<sub>d</sub>), read at every point of every
commutative ring over L. The library proves it by synthetic division:
divide out a root, adjoin a root of the quotient, and repeat.

Over a field of characteristic p, take g = X<sup>q</sup> − X with q = pⁿ. Its roots
are distinct: a double root r would make (X − r)² divide g, so r would be a
root of the derivative g′ = q·X<sup>q−1</sup> − 1 = −1, which has none. So g has
exactly q roots in its splitting field, and by the last section they form a
subfield, the fixed field of x ↦ x<sup>q</sup>. That is a field with pⁿ elements:

```g17 import=Grace.Cumulus.Algebra.Field.Finite,Grace.Cumulus.NumberTheory.Divisors
theorem field.of_order_eight
  shows ∃ K, FiniteField(K) ∧ Ring.carrier(K) ≃ 2 ^ 3
proof
  exact FiniteField.exists_of_order at 2, 3 with Prime.two, (by arith)

theorem field.of_order_twenty_seven
  shows ∃ K, FiniteField(K) ∧ Ring.carrier(K) ≃ 3 ^ 3
proof
  exact FiniteField.exists_of_order at 3, 3 with Prime.three, (by arith)
```

`FiniteField(K)` says that K is a field with a finite carrier, and
`A ≃ n` that A has exactly n elements. The `(by arith)` proves that the
exponent is not zero. The prime fields themselves are the residue rings
𝔽ₚ = ℤ/pℤ, `primeField(p)`, and `primeField.field` says that 𝔽ₚ is a finite
field of characteristic p. Conversely every finite field has a prime
characteristic (`FiniteField.characteristic`): n ↦ n · 1 cannot be injective
on ℕ when the field is finite.

*Try it.* Replace `Prime.two` with `Prime.three` in the first theorem and
read the message: the prime fact no longer matches the 2 in the statement.
Then state the existence of a field with 2⁵ elements and prove it the same way.

## The algebraic closure of 𝔽ₚ

The fields with pⁿ elements fit together into one field, the algebraic
closure of 𝔽ₚ. The library builds it inside a field Ω of characteristic p in
which every X<sup>pᵐ</sup> − X has pᵐ distinct roots. Ω is a quotient of a
polynomial ring in infinitely many variables by a maximal ideal, and the
ideal is proper because each finite stage of the relations has a solution in
a splitting field. The closure is the set of elements of Ω fixed by
x ↦ x<sup>pᵐ</sup> for some m ≥ 1. It is a subfield by the Frobenius laws, and it is
countable, a countable union of finite sets. It is *locally finite*: every
finite set of elements lies in a finite subfield, since finitely many
elements are fixed by one common power. And it is algebraically closed: the
root of a polynomial over it, adjoined to Ω, generates a finite ring, so
some Frobenius power fixes it and it was in the closure already. The result
is `primeField.algebraic_closure`:

```text
theorem primeField.algebraic_closure (p : Nat)
  requires prime : Prime(p)
  shows ∃ K, IsAlgebraicallyClosed(Ring.carrier(K), Ring.add(K), Ring.zero(K),
      Ring.neg(K), Ring.mul(K), Ring.one(K)) ∧
    HasCharacteristic(K, p) ∧ LocallyFinite(K) ∧ Countable(Ring.carrier(K))
```

A locally finite field is a union of finite fields, but an algebraically
closed field is never finite. So the closure is infinite:

```g17 import=Grace.Cumulus.Algebra.Field.Finite
theorem closure.infinite (p : Nat)
  requires prime : Prime(p)
  shows ∃ K, LocallyFinite(K) ∧ ¬Finite(Ring.carrier(K))
proof
  obtain ⟨K, closed, characteristic, local, countable⟩ := primeField.algebraic_closure with prime
  exact ⟨K, local, (LocallyFinite.infinite_of_closed with local, closed)⟩
```

The `obtain` takes apart the four conjuncts of the closure theorem.
`LocallyFinite.infinite_of_closed` is Cumulus's theorem that an
algebraically closed field is infinite, read for this K. The classical
argument is that for a finite field {a₁, …, aₖ}, the polynomial
(X − a₁)⋯(X − aₖ) + 1 has no root.

## Pseudofinite fields

An ultraproduct of fields is a field, because the field axioms are sentences
true in every factor, and Łoś carries them over. The library makes the
ultraproduct of a family of rings `Ks` into a ring of Cumulus,
`ultraRing(I, U, Ks)`, in `Grace.Cumulus.Logic.Pseudofinite`, and proves
that its ring structure is the ultraproduct of the ring structures
(`ultraRing.structure`). Then:

- a sentence holds in the ultraproduct exactly when it holds in almost every
  factor (`ultraRing.transfer`), and, with a nonprincipal ultrafilter, when
  it fails in only finitely many (`ultraRing.almost_all`);
- finite fields of unbounded size have an infinite ultraproduct
  (`ultraRing.infinite`), since "at least n elements" holds in all but
  finitely many factors;
- that ultraproduct is *pseudofinite* (`ultraRing.pseudofinite`): an
  infinite field satisfying every sentence true in all finite fields.

Over the primes, with 𝔽ₚ as the factor at p, the sentence p · 1 = 0 holds in
one factor only, so its negation holds almost everywhere, and the
ultraproduct has characteristic 0 (`primeFields.ultraproduct`). A
pseudofinite field of characteristic 0 exists:

```g17 import=Grace.Cumulus.Logic.Pseudofinite
theorem pseudofinite.characteristic_zero
  shows ∃ K, Pseudofinite(K) ∧ CharacteristicZero(K)
proof
  have infinite : Infinite(primes)
    unfold Infinite
    exact primes.infinite
  obtain ⟨U, free⟩ := Nonprincipal.exists at primes with infinite
  exact ⟨ultraRing(primes, U, primeFields), (primeFields.ultraproduct at U with free)⟩
```

Every sentence true in all the 𝔽ₚ is true in this field of characteristic
0. That is the principle the rest of the chapter exploits.

## Ax–Grothendieck over finite fields

A system of n polynomials in n variables over a ring K,
`PolynomialSystem(K, P, n)`, defines a map Kⁿ → Kⁿ, `polyMap(K, P, n)`, on
the points `points(K, n)`. The property to transfer, for systems of degree
at most d, is defined in `Grace.Cumulus.Logic.AxGrothendieck`:

```g17 fragment
predicate AxGrothendieckProperty (K : Set) (n d : Nat) :=
  ∀ P, PolynomialSystem(K, P, n) → (∀ i ∈ n, DegreeAtMost(K, P(i), n, d)) →
    InjectiveBetween(polyMap(K, P, n), points(K, n), points(K, n)) →
    SurjectiveBetween(polyMap(K, P, n), points(K, n), points(K, n))
```

Over a finite field it is the pigeonhole principle. Kⁿ is finite, and an
injection from a finite set to itself is a surjection,
`Finite.injective_surjective`:

```g17 import=Grace.Cumulus.Logic.AxGrothendieck
theorem ax_grothendieck.finite (K : Set) (n d : Nat)
  requires finite : FiniteField(K)
  shows AxGrothendieckProperty(K, n, d)
proof
  obtain ⟨field, finiteK⟩ := finite
  unfold AxGrothendieckProperty
  intros P system bounded injective
  have finitePoints : Finite(points(K, n))
    unfold points
    exact functionSpace.finite with (Finite.natural at n), finiteK
  exact Finite.injective_surjective with finitePoints, injective
```

The points of Kⁿ are the functions from n to the carrier of K, and
`functionSpace.finite` says there are finitely many. No property of
polynomials is used: over a finite field every injective self-map is
surjective.

![On the left, nine points in a three by three grid labelled 𝔽ₚⁿ, with teal arrows of a map f forming a four-cycle, two two-cycles and a fixed point; on the right, a blue plane labelled ℂⁿ with an arrow f from one point to another; a yellow arrow between them is labelled 𝔽ₚ ⊆ 𝔽ₚ^alg above and ∏ 𝔽ₚ^alg / U ≡ ℂ below, over the statement f injective ⇒ f surjective](images/book/ch13-fields.svg "Ax–Grothendieck from finite fields. On the finite set 𝔽ₚⁿ an injective map only permutes the points, so it is surjective, and the property passes through the ultraproduct of the algebraic closures of the 𝔽ₚ to ℂ.")

## Over locally finite fields

The closure of 𝔽ₚ is infinite, so pigeonhole does not apply to it directly.
Its local finiteness does the work. Given an injective polynomial map and a
target point y, the coefficients of the polynomials and the coordinates of y
are finitely many elements, so they lie in a finite subfield F. The map
sends Fⁿ into itself, because polynomials with coefficients in F take
values in F at points of F (`polynomialAt.in_subring`). It is injective
there, so surjective on the finite set Fⁿ by pigeonhole, and y has a
preimage. The library's theorem is `LocallyFinite.ax_grothendieck`:

```text
theorem LocallyFinite.ax_grothendieck (K : Set) (n d : Nat)
  requires local : LocallyFinite(K)
  shows AxGrothendieckProperty(K, n, d)
```

A finite field is locally finite, taking the field itself as the finite
subfield (`FiniteField.locally_finite`), so this theorem contains the
previous one.

## Over ℂ

<!-- PENDING: ACF0.transfer -->

For fixed n and d, the Ax–Grothendieck property is one first-order sentence
of the ring signature: quantify over the coefficients of the finitely many
monomials of degree at most d (`AxGrothendieckProperty.definable`). It holds
in the closure of 𝔽ₚ for every p, by the last section. By Łoś it holds in a
nonprincipal ultraproduct of those closures, and that ultraproduct is an
algebraically closed field of characteristic 0
(`algebraicClosures.ultraproduct_acf0`): each axiom of algebraically closed
fields holds in every factor, and each sentence ¬(p · 1 = 0) fails only at
p.

The last step moves the sentence from the ultraproduct to ℂ. Both are
models of ACF₀, the theory of algebraically closed fields of characteristic
0, and ℂ is one by the fundamental theorem of algebra (`complexRing.acf0`).
ACF₀ is complete, so its models satisfy the same sentences. This is
`ACF0.transfer`:

```text
theorem ACF0.transfer (σ K K' : Set)
  requires sentence : σ ∈ sentences(ringSignature)
  requires closed : ACF0(K)
  requires closed' : ACF0(K')
  shows ringStructure(K) ⊨ σ ↔ ringStructure(K') ⊨ σ
```

The library proves the transfer with the Muchnik method (Passmore variant),
the method behind quantifier elimination for these fields. It follows my PhD thesis,
[*Combined Decision Procedures for Nonlinear Arithmetics, Real and Complex*](https://www.cl.cam.ac.uk/~gp351/passmore-phd-thesis.pdf)
(University of Edinburgh, 2011), §2.1.3, which worked out details that
Muchnik's paper left open. A quantifier-free formula in one variable x
speaks about the roots of finitely many polynomials in x. The Muchnik method
closes these polynomials under derivative, tail, and pseudo-remainder, and
records, in a *root diagram*, which of them vanish at each root and at one
point that is a root of none. The diagram of the closure is computed from
the diagram of its lower-degree part, by counting the new roots of each
polynomial with the fundamental theorem of algebra and their multiplicities
with derivatives. So whether ∃x φ holds depends only on which of finitely
many terms in the parameters vanish: the coefficients of the constant
members of the closure. Read this way, by induction on the formula, every
formula is decided by finitely many terms, and in a sentence those terms
have no variables left: they are integers n·1 − m·1, which vanish alike in
every field of characteristic 0. That is `ACF0.transfer`. The proof uses no
Choice.

With that, the theorem for ℂ is a degree bound and one application:

```g17 import=Grace.Cumulus.Logic.AxGrothendieck
theorem ax_grothendieck.complex (P : Set) (n : Nat)
  requires system : PolynomialSystem(complexRing, P, n)
  requires injective : InjectiveBetween(polyMap(complexRing, P, n),
    points(complexRing, n), points(complexRing, n))
  shows SurjectiveBetween(polyMap(complexRing, P, n),
    points(complexRing, n), points(complexRing, n))
proof
  have ring := CommRing.to_ring with complexRing.comm_ring
  obtain ⟨d, dIn, bounded⟩ := PolynomialSystem.degree_bound at complexRing, P, n with ring, system
  have property := AxGrothendieckProperty.complex at n, d
  exact property with P, system, bounded, injective
```

Each polynomial has finitely many monomials, so the system has some degree
bound d (`PolynomialSystem.degree_bound`), and
`AxGrothendieckProperty.complex` is the chain of this chapter:
pigeonhole, local finiteness, Łoś, and `ACF0.transfer`. An older route
identified the ultraproduct with ℂ by Steinitz's theorem, since both are
algebraically closed of characteristic 0 and of size continuum. It needs
transcendence bases and Choice. The completeness route needs neither, and
the audit of `ACF0.transfer` shows it.

*Try it.* Open the axiom audit of `ax_grothendieck.complex`. Choice should
appear, and its paths should lead to the nonprincipal ultrafilter, the
root adjunction of the closures, Łoś's theorem, and the choice of one
closure for each p (`closures.family`, by Scott's trick), not to the
transfer. Then audit `ax_grothendieck.finite`, which should be ZF.

## Exercises

```g17 import=Grace.Cumulus.Algebra.Ring.Frobenius exercise
section Dream
variable (R : Set)
variable (p : Nat)
hypothesis ring : CommRing(R)
hypothesis prime : Prime(p)
hypothesis char : R[p] = R[0]

theorem exercise.dream_three (x y z : R)
  shows (x + y + z) ^ p = x ^ p + y ^ p + z ^ p
proof
  sorry

end Dream
```

```g17 import=Grace.Cumulus.Logic.AxGrothendieck exercise
theorem exercise.finite_by_local (K : Set) (n d : Nat)
  requires finite : FiniteField(K)
  shows AxGrothendieckProperty(K, n, d)
proof
  sorry
```

```g17 import=Grace.Cumulus.Algebra.Field.Finite,Grace.Cumulus.NumberTheory.Divisors exercise
theorem exercise.order_nine
  shows ∃ K, FiniteField(K) ∧ Ring.carrier(K) ≃ 3 ^ 2
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Algebra.Ring.Frobenius
section Dream
variable (R : Set)
variable (p : Nat)
hypothesis ring : CommRing(R)
hypothesis prime : Prime(p)
hypothesis char : R[p] = R[0]

theorem solution.dream_three (x y z : R)
  shows (x + y + z) ^ p = x ^ p + y ^ p + z ^ p
proof
  rw (frobenius.add at R, p, x + y, z with *)
  rw (frobenius.add at R, p, x, y with *)

end Dream
```

`x + y + z` is `(x + y) + z`, so the first rewrite splits off z and the
second splits x + y.

```g17 import=Grace.Cumulus.Logic.AxGrothendieck
theorem solution.finite_by_local (K : Set) (n d : Nat)
  requires finite : FiniteField(K)
  shows AxGrothendieckProperty(K, n, d)
proof
  have local := FiniteField.locally_finite with finite
  exact LocallyFinite.ax_grothendieck with local
```

```g17 import=Grace.Cumulus.Algebra.Field.Finite,Grace.Cumulus.NumberTheory.Divisors
theorem solution.order_nine
  shows ∃ K, FiniteField(K) ∧ Ring.carrier(K) ≃ 3 ^ 2
proof
  exact FiniteField.exists_of_order at 3, 2 with Prime.three, (by arith)
```

The field with nine elements is 𝔽₃(i), where i² = −1; the theorem builds it
as the roots of X⁹ − X in a splitting field.

Previous: [Calculus with Infinitesimals](math-infinitesimals.md). Next: [Finding Your Way in Cumulus](math-library.md).
