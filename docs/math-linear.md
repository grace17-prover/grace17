# Linear Algebra

*Chapter 14 of [Mathematics in Grace17](mathematics.md).*

A vector space is a set with structure: an abelian group of vectors and an
action of a field on it. It is the next bundled structure after those of
[Groups and Rings](math-groups.md), and Cumulus builds it the same way,
with notation read off a hypothesis. This chapter goes from that definition
through linear maps, spans, and bases, to matrices as functions on pairs of
indices, the determinant and its product theorem, and the inner product of
ℝⁿ with the Cauchy–Schwarz inequality and orthogonal projection. On the way
there is a question of foundations: whether every vector space has a basis
is not a question of linear algebra at all, but the axiom of Choice in
disguise.

## A vector space is a module over a field

`Grace.Cumulus.Algebra.Module.Basic` declares a module over a ring as an
extension of the abelian group of its vectors:

```g17 fragment
structure Module (R : Ring) extends
    AbelianGroup as additive (mul := add, one := zero, inv := neg)
  | smul : R.carrier × carrier → carrier
  where
    smul_add : ∀ r ∈ R.carrier, ∀ v w ∈ carrier,
      smul(r, add(v, w)) = add(smul(r, v), smul(r, w))
    add_smul : ∀ r s ∈ R.carrier, ∀ v ∈ carrier,
      smul(r + s, v) = add(smul(r, v), smul(s, v))
    mul_smul : ∀ r s ∈ R.carrier, ∀ v ∈ carrier,
      smul(r * s, v) = smul(r, smul(s, v))
    one_smul : ∀ v ∈ carrier, smul(R.one, v) = v
```

`Module(V, K)` says that K is a ring, that V has this shape with
`AbelianGroup(V.additive)`, and that the four laws hold. A *vector space*
over a field K is a module over K, so there is no separate predicate for
it: `Field(K)` beside `Module(V, K)` is the whole definition. As for
groups, a `via hypothesis` notation makes a module read as on paper. Under
`Module(V, K)`, `v + w` is the addition of V, `-v` its negation, `r • v`
the action, and a binder `(v : V)` says `v ∈ V.carrier`. The four laws
have the names above, and the additive laws are `Module.add_comm`,
`Module.add_assoc`, `Module.zero_add`, `Module.add_zero`, and
`Module.neg_add`. The library's examples include a ring as a module over
itself (`Ring.to_module`), the functions from a set into a commutative
ring, added and scaled pointwise (`functionModule.module`), and the
continuous real functions on a set S of reals, the real vector space
`C(S, ℝ)` (`continuousFunctions.module`).

A first law that is not an axiom: scaling commutes with negation. On paper,
−v = (−1)v, so r(−v) = (r · −1)v = (−1 · r)v = (−1)(rv) = −(rv). The
library's `neg_one_smul` gives the first step, and commutativity of K the
middle one:

```g17 import=Grace.Cumulus.Algebra.Module.Submodule
section Vectors
variable (K V : Set)
hypothesis field : Field(K)
hypothesis module : Module(V, K)

theorem smul_neg (r : K) (v : V)
  shows r • (-v) = -(r • v)
proof
  have swap : r * -K.one = -K.one * r by ring
  calc
    r • (-v) = r • ((-K.one) • v) := by rw neg_one_smul
    _ = (r * -K.one) • v := by rw mul_smul
    _ = (-K.one * r) • v := by rw swap
    _ = (-K.one) • (r • v) := by rw mul_smul
    _ = -(r • v) := by rw neg_one_smul

end Vectors
```

Two readings of `-` meet here. In `r * -K.one` the operand lies in K, so
it is the field's negation; in `-(r • v)` it lies in V, so it is the
negation of V.

*Try it.* Replace `hypothesis field : Field(K)` by
`hypothesis ring : Ring(K)` and read which step fails first: `ring` needs
r and −1 to commute, and `neg_one_smul` asks for a commutative ring.

## Linear maps and their kernels

A linear map is a function between the carriers that preserves both
operations. `Grace.Cumulus.Algebra.Module.Linear` declares it as a
predicate and writes it as a guard:

```g17 fragment
predicate LinearMap (T V K W : Set) :=
  Module(V, K) ∧ Module(W, K) ∧ (T : V.carrier → W.carrier) ∧
  (∀ u v ∈ V.carrier, T(V.add(u, v)) = W.add(T(u), T(v))) ∧
  (∀ a ∈ Ring.carrier(K), ∀ v ∈ V.carrier, T(V.smul(a, v)) = W.smul(a, T(v)))

notation guard "_ : _ →ₗ[_] _" => LinearMap
```

So `T : V →ₗ[K] W` is `LinearMap(T, V, K, W)`, and, as with `f : G →* H`,
one hypothesis supplies the notation of both modules. The kernel `ker(T)` is the set of vectors sent to the zero of W,
and `im(T)` is the image. A *submodule* (over a field, a *subspace*) is a
subset holding 0 and closed under both operations:

```g17 fragment
predicate Submodule (K V S : Set) :=
  S ⊆ V.carrier ∧ V.zero ∈ S ∧ (∀ u v ∈ S, V.add(u, v) ∈ S) ∧
  (∀ a ∈ Ring.carrier(K), ∀ v ∈ S, V.smul(a, v) ∈ S)
```

Every subspace test starts from T(0) = 0. On paper:
T(0) = T(0 + 0) = T(0) + T(0), and the only vector equal to its own double
is 0. In Grace17 that last step is `Module.eq_zero_of_add_self`:

```g17 import=Grace.Cumulus.Algebra.Module.Linear
section LinearMaps
variable (T V K W : Set)
hypothesis linear : T : V →ₗ[K] W

theorem linear.map_zero
  shows T(V.zero) = W.zero
proof
  obtain ⟨moduleV, moduleW, function, additive, homogeneous⟩ := linear
  have ringK : Ring(K) := Module.ring with moduleV
  have zeroIn : V.zero ∈ V := Module.zero_mem with *
  have image : T(V.zero) ∈ W := FunctionBetween.apply_closed with function, zeroIn
  have sum : V.zero + V.zero = V.zero := Module.add_zero with *
  have split := additive with V.zero, zeroIn, V.zero, zeroIn
  have doubled : T(V.zero) + T(V.zero) = T(V.zero)
    rw [← split, sum]
  exact Module.eq_zero_of_add_self with *

end LinearMaps
```

`obtain` opens the guard into its five parts. `split` is additivity at 0
and 0, T(0 + 0) = T(0) + T(0); the rewrite `← split` turns the left side of
`doubled` back into T(0 + 0), and `sum` removes the 0 + 0. The last line
finds `doubled`, the membership `image`, and the module W in context.

With this, the kernel is a subspace: 0 ∈ ker T, and if T(u) = T(v) = 0 then
T(u + v) = 0 + 0 = 0 and T(av) = a · 0 = 0 (`smul_zero`).

*Try it.* Prove `Submodule(K, V, ker(T))`. After `unfold Submodule` and
`refine ⟨_, _, _, _⟩` there is one goal per conjunct; in each,
`simp [linearKernel] at hv` turns a membership `hv : v ∈ ker(T)` into the
conjunction `v ∈ V.carrier ∧ T(v) = W.zero`. Then prove the companion,
`Submodule(K, W, im(T))`.

## Span, independence, and bases

The span of a set G of vectors is the least subspace containing it, and
the library defines it that way, as the vectors in every subspace that
contains G. Bases and dimension are defined from the span:

```g17 fragment
def span (K V G : Set) : Set := { x ∈ V.carrier | ∀ S, Submodule(K, V, S) → G ⊆ S → x ∈ S }

predicate Basis (K V S B : Set) :=
  B ⊆ S ∧ span(K, V, B) = S ∧ (∀ b ∈ B, b ∉ span(K, V, B ∖ {b}))

predicate HasDim (K V S n : Set) := ∃ B, Basis(K, V, S, B) ∧ Finite(B) ∧ cardinality(B) = n

predicate FiniteDimensional (K V : Set) := ∃ n ∈ ℕ, HasDim(K, V, V.carrier, n)

def dim (K V S : Set) : Nat := leastNatural({n ∈ ℕ | HasDim(K, V, S, n)})
```

The third conjunct of `Basis` is *linear independence*: no member of B lies
in the span of the others. Over a field it is equivalent to the familiar
form, that a vanishing finite linear combination of members of B has all
coefficients zero, and it needs no finite sums of vectors to state.
`HasDim(K, V, S, n)` says that S has a basis of n elements, and `dim` is the
least such n, or 0 if there is none. That definition chooses no basis and
needs no proof that all finite bases have the same size.

A subspace is its own span. On paper: S contains itself, so the span of S,
the intersection of all subspaces containing S, lies in S; and every
element of S lies in every subspace containing S, so S lies in its span:

```g17 import=Grace.Cumulus.Algebra.Module.Linear
section Spans
variable (K V : Set)
hypothesis module : Module(V, K)

theorem span.of_submodule (S : Set)
  requires sub : Submodule(K, V, S)
  shows span(K, V, S) = S
proof
  have bounded : S ⊆ V.carrier
    unfold Submodule at sub
    exact sub.left
  have below : span(K, V, S) ⊆ S
    intros x hx
    simp [span] at hx
    have reflexive : S ⊆ S
      intros y hy
      exact hy
    exact hx.right with S, sub, reflexive
  have above : S ⊆ span(K, V, S)
    intros x hx
    unfold span
    constructor
    . exact bounded with x, hx
    . intros T submodule included
      exact included with x, hx
  exact Subset.antisymmetric with below, above

end Spans
```

The theorems that make finite-dimensional linear algebra work are in
`Grace.Cumulus.Algebra.Module.Dimension`, in a section over a field K and a
K-module V. The first is the *exchange lemma*, in the form it is used:
independent vectors in the span of finitely many vectors are no more
numerous than they.

```g17 fragment
theorem LinearIndependent.card_le (I G : Set)
  requires finiteI : Finite(I)
  requires independent : LinearIndependent(K, V, I)
  requires boundedG : G ⊆ V.carrier
  requires finiteG : Finite(G)
  requires inside : I ⊆ span(K, V, G)
  shows cardinality(I) ≤ cardinality(G)

theorem Basis.card_eq (S B C : Set)
  requires basisB : Basis(K, V, S, B)
  requires basisC : Basis(K, V, S, C)
  requires finiteB : Finite(B)
  requires finiteC : Finite(C)
  shows cardinality(B) = cardinality(C)
```

On paper, the exchange lemma is Steinitz's argument: take the independent
vectors one at a time, and each time trade one of the spanning vectors for
it, keeping the span (`span.exchange_finite`, `span.replace`). Independence
guarantees that some spanning vector not yet traded can go, so each trade
uses up a different spanning vector, and |I| ≤ |G|. It is an induction on a natural number, with
no Choice. Invariance of dimension, `Basis.card_eq`, is the lemma applied
twice: each basis is independent and spans what the other spans. So `dim`
is the size of *every* finite basis (`Basis.dim_eq`), and a finite
spanning set contains a basis (`span.exists_basis`), found by removing
redundant vectors one at a time.

## Bases and the axiom of Choice

Every vector space has a basis: the textbook proof applies Zorn's lemma to
the independent subsets of V, ordered by inclusion. The union of a chain of
independent sets is independent, because a dependence involves finitely
many vectors, and these lie in one member of the chain. So there is a
maximal independent set, and it spans V, since a vector outside its span
could be added to it.

That proof uses Choice, and no proof can avoid it. Blass proved in ZF that
if every vector space has a basis, then the axiom of multiple choice holds,
and over ZF that is equivalent to Choice (A. Blass, "Existence of bases
implies the axiom of choice", *Contemporary Mathematics* 31, 1984). So over
ZF, "every vector space has a basis" *is* the axiom of Choice. One space
can already fail: ℝ is a vector space over ℚ, a basis of it (a *Hamel
basis*) yields a set of reals that is not Lebesgue measurable, and in
Solovay's model of ZF with dependent choice every set of reals is
measurable. There ℝ has no basis over ℚ.

Finite-dimensional linear algebra needs none of this. If finitely many
vectors span a space, removing redundant ones from that finite set, one at
a time, ends in a basis; and the exchange lemma shows that all finite bases
have the same size. Both arguments are inductions on a natural number, and
both are theorems of ZF. This is why `HasDim` and `FiniteDimensional` ask
for a finite basis outright, and why `dim` is a least natural number and
not a cardinal chosen from a basis.

The general theorem is in Cumulus too, in its own module
`Grace.Cumulus.Algebra.Module.BasisChoice`, so that it stays out of the
finite-dimensional theory: `Basis.exists` says that every vector space has
a basis, and `Basis.exists_extending` that every independent set extends to
one. Its proof is the textbook one: `independentSets.chain_union` shows
that the union of a chain of independent sets is independent, and Zorn's
lemma gives a maximal one. The axiom audit of `Basis.exists` shows Choice,
as Blass's theorem says it must; the audit of `Basis.card_eq` does not.

The determinant, matrix ring, Cramer, and Cayley–Hamilton modules used
below declare themselves ZF in their headers, and the rest of the chapter
is expected to be ZF too (audit to confirm: this chapter's theorems and the
library theorems they cite, among them `Matrix.det_mul`,
`Matrix.cayley_hamilton`, and `dotProduct.cauchy_schwarz`, are expected to
use no Choice). The audit reports what a recorded proof used; the chapter
[Ordinals, Cardinals, and Choice](math-settheory.md) shows how to run one.

## Matrices as functions on pairs

In set theory a matrix is a function on pairs of indices, and Cumulus takes
this literally. `RingMatrix(I, A, M)` says that M is a function from I × I
into A, and its entry in row i and column j is `M[i, j]`, which is
`apply(M, (i, j))`. Over ℝ, `RealMatrix(M)` is a function from ℕ × ℕ to ℝ,
a total array of which a computation reads only the first n rows and
columns, so that one array serves at several sizes.

For matrix algebra the bundled layer is the pleasant one. Under
`CommRing(R)`, `matrixRing(R, n)` is the ring of n × n matrices over R
(`matrixRing.ring`), and the binder `(M N : R ^ n × n)` makes M and N its
elements. Then `M + N`, `M * N`, and `-M` are the matrix operations,
`matrixRing(R, n)[0]` and `matrixRing(R, n)[1]` the zero and identity
matrices, and `det(M)` and `adj(M)` the determinant and adjugate. The
entries of the operations are `matrixRing.add_entry`,
`matrixRing.mul_entry`, and their companions, and matrices with the same
entries are equal (`Matrix.ext`). So a matrix identity is proved entry by
entry, as on paper. Addition commutes because each entry is a sum in the
commutative ring R:

```g17 import=Grace.Cumulus.Algebra.Ring.MatrixEntries
section Matrices
variable (R : Set) (n : Nat)
hypothesis comm : CommRing(R)

theorem matrix.add_comm (M N : R ^ n × n)
  shows M + N = N + M
proof
  have sumMN := Matrix.of_mem at M + N, R, n with (Ring.add_mem with *)
  have sumNM := Matrix.of_mem at N + M, R, n with (Ring.add_mem with *)
  apply Matrix.ext with sumMN, sumNM
  intros i hi j hj
  have left := matrixRing.add_entry at R, n, M, N, i, j with *
  have right := matrixRing.add_entry at R, n, N, M, i, j with *
  have entryM := Matrix.entry at M, R, n, i, j with *
  have entryN := Matrix.entry at N, R, n, i, j with *
  rw [left, right]
  ring

end Matrices
```

The first two lines give `Matrix.ext` what it needs: the sums are matrices
again (`Ring.add_mem` in the matrix ring, read as the guard by
`Matrix.of_mem`).

*Try it.* Attempt `M * N = N * M` the same way and see where it stops: the
(i, j) entry of `M * N` is `matrixProductEntry(...)`, the sum over k of
M[i, k] · N[k, j], and no rewrite turns it into the entry of `N * M`.

## Determinants

The determinant of an n × n matrix is the Leibniz sum, over the
permutations p of {0, …, n − 1}, of sign(p) · M[0, p(0)] ⋯ M[n−1, p(n−1)],
where the sign is −1 raised to the number of inversions of p, the pairs
i < j with p(i) > p(j). `Grace.Cumulus.Algebra.Ring.Determinant` defines
`determinant` exactly so, and `det(M)` is its value at the pieces of R.

Its laws are proved in an unbundled layer. A section there names the six
pieces of a ring at once, `notation ring R := (A, add, zero, neg, mul, one)`,
and assumes `IsCommRing(R)`, the ring laws for those pieces; inside it,
`x + y`, `x * y`, `R[0]`, and `R[1]` read in R, and `RingMatrix(n, R, M)`
means `RingMatrix(n, A, M)`. A bundled `CommRing(R)` yields its pieces by
`CommRing.parts`. Two laws characterize the determinant. It is *linear in
each row*: `determinant.row_linear` says that if P agrees with M and N off
row i, and row i of P is a times row i of M plus b times row i of N, then
det P = a det M + b det N. And it is *alternating*:
`determinant.equal_rows` says that two equal rows a ≠ b make it `R[0]`.
The proof pairs each permutation p with p followed by the exchange of a
and b; the two terms have the same product of entries, since rows a and b
agree, and opposite signs (`permutationSign.exchange`), so the sum cancels
in pairs. The other laws follow: permuting the rows by σ multiplies the
determinant by the sign of σ (`determinant.row_permutation`), adding a
multiple of one row to another leaves it unchanged
(`determinant.row_add_multiple`), a zero row makes it zero
(`determinant.zero_row`), and the identity has determinant one
(`determinant.identity`).

Additivity in a row is linearity with both coefficients one. On paper, if
row i of P is the sum of rows i of M and N, then
P[i, j] = 1 · M[i, j] + 1 · N[i, j], and `row_linear` gives
det P = 1 · det M + 1 · det N:

```g17 import=Grace.Cumulus.Algebra.Ring.DeterminantLinearity
section Rows
variable (A add zero neg mul one : Set)
notation ring R := (A, add, zero, neg, mul, one)
hypothesis ring : IsCommRing(R)

theorem determinant.row_add (n : Nat) (M N P i : Set)
  requires matrixM : RingMatrix(n, R, M)
  requires matrixN : RingMatrix(n, R, N)
  requires matrixP : RingMatrix(n, R, P)
  requires row : i ∈ n
  requires outsideN : ∀ k ∈ n, ¬(k = i) → ∀ j ∈ n, N[k, j] = M[k, j]
  requires outsideP : ∀ k ∈ n, ¬(k = i) → ∀ j ∈ n, P[k, j] = M[k, j]
  requires sum : ∀ j ∈ n, P[i, j] = M[i, j] + N[i, j]
  shows determinant(n, R, P) = determinant(n, R, M) + determinant(n, R, N)
proof
  have oneIn : R[1] ∈ R by typecheck
  have entries : ∀ j ∈ n, P[i, j] = R[1] * M[i, j] + R[1] * N[i, j]
    intros j hj
    have entryM := RingMatrix.entry at n, A, M, i, j with *
    have entryN := RingMatrix.entry at n, A, N, i, j with *
    have value := sum with j, hj
    rw value
    ring
  have linear := determinant.row_linear at A, add, zero, neg, mul, one, n,
    M, N, P, i, R[1], R[1] with *
  have detM := determinant.closed at A, add, zero, neg, mul, one, M, n with *
  have detN := determinant.closed at A, add, zero, neg, mul, one, N, n with *
  rw linear
  ring

end Rows
```

![Two panels on a grid of points. On the left, a yellow parallelogram spanned by a red arrow (a, b) and a blue arrow (c, d), labelled area = ad − bc; on the right, the same red arrow with the blue arrow moved along by + t(a, b), spanning a leaning yellow parallelogram drawn over the dashed outline of the original, labelled same area](images/book/linear-algebra.svg "Adding a multiple of one row to the other slides the parallelogram along a side, so its area ad − bc, the determinant, stays the same.")

For the 2 × 2 matrix with rows (a, b) and (c, d), the determinant is
ad − bc, the signed area of the parallelogram the two rows span, and the
laws are facts about area. Linearity in a row says that areas add when one
side is split; adding a multiple of one row to the other is a shear, which
keeps the area; exchanging the rows reverses orientation and sign.

*Try it.* Use `exact?` on the statement that scaling row i by a multiplies
the determinant by a, and compare with `determinant.row_scale`. Then read
`determinant.three`, the six-term formula for 3 × 3 matrices, and match its
terms to the six permutations of three rows.

## The product theorem

The determinant is multiplicative: det(MN) = det M · det N. On paper, each
entry of MN is a sum, MN[i, j] = Σₖ M[i, k] N[k, j], so each Leibniz term of
MN is a product of sums, which expands into a sum over all functions
f : n → n. Interchanging the two sums, the coefficient of the product of the
M[i, f(i)] is the determinant of the matrix whose rows are rows
f(0), …, f(n − 1) of N. If f is not injective, two of those rows are equal
and the alternating law kills the term; if f is a permutation, reordering
the rows gives sign(f) · det N. What remains is
Σ<sub>f</sub> sign(f) ∏ᵢ M[i, f(i)] · det N = det M · det N. The library follows
this argument in `determinant.product`, and states it for the matrix ring as

```g17 fragment
theorem Matrix.det_mul (M N : R ^ n × n)
  shows det(M * N) = det(M) * det(N)
```

Its first corollary: if M has a right inverse N, then det M is a unit. On
paper, det M · det N = det(MN) = det 1 = 1:

```g17 import=Grace.Cumulus.Algebra.Ring.MatrixDeterminant
section Inverses
variable (R : Set) (n : Nat)
hypothesis comm : CommRing(R)

theorem det.unit_of_right_inverse (M N : R ^ n × n)
  requires inverse : M * N = matrixRing(R, n)[1]
  shows det(M) * det(N) = R[1]
proof
  have identity := Matrix.one_matrix at R, n with comm
  rw [← Matrix.det_mul, inverse]
  exact Matrix.det_one with comm, identity

end Inverses
```

The proof is the paper proof: rewrite det M · det N back to det(MN) with
`Matrix.det_mul`, replace MN by the identity, and finish with
`Matrix.det_one`. The identity needs one fact first: `det` reads its
argument as an n × n matrix over R, and `Matrix.one_matrix` says that the
identity of the matrix ring is one. The converse has an
explicit inverse: `Matrix.mul_adj` says that M · adj(M) is det M times the
identity, and when u · det M = 1, `Matrix.mul_inverse` makes u · adj(M) a
right inverse of M. Cramer's rule is `Matrix.cramer`. And the
characteristic polynomial `charpoly(M)`, defined by a determinant, is
annihilated by M: `Matrix.cayley_hamilton` proves
`evalAt(M)(charpoly(M)) = matrixRing(R, n)[0]` over every commutative ring.

*Try it.* Delete the line `have identity := …` and the argument
`identity` of the last step, and read what that step reports: it proves
only an implication, `Matrix(…, R, n, n) → det(…) = …`, whose premise,
that the identity is an n × n matrix over R, nothing supplies. Then write
`exact Matrix.det_one with *`: `with *` looks for that premise itself, and
the step checks.

## Inner products, projection, and Gram–Schmidt

For the geometry of ℝⁿ, a vector is a real sequence u, `RealSequence(u)`,
read only at the coordinates below n. The dot product
`dotProduct(u, v, n)` is the sum of u[k] · v[k] for k < n, the squared
length is `squaredNorm(u, n)`, and `Orthogonal(u, v, n)` says the dot
product is zero. Sums and differences are the pointwise sequences
`addSequence(u, v)` and `subSequence(u, v)`.
`Grace.Cumulus.LinearAlgebra.FiniteDimensional` proves symmetry,
linearity in each argument, `squaredNorm.nonnegative`, the parallelogram
law, and Pythagoras, `squaredNorm.pythagorean`.

The Cauchy–Schwarz inequality, ⟨u, v⟩² ≤ ‖u‖² ‖v‖², is
`dotProduct.cauchy_schwarz`, stated for the first n coordinates of two real
sequences. Its proof is the classical one. If ‖v‖² = 0, every coordinate of v below n
is zero, and so is ⟨u, v⟩. Otherwise put w = ‖v‖² u − ⟨u, v⟩ v; then
0 ≤ ‖w‖² = ‖v‖² (‖u‖² ‖v‖² − ⟨u, v⟩²), and dividing by ‖v‖² > 0 gives the
inequality. In the library these steps are `squaredNorm.scaled_difference`,
the expansion of ‖w‖², and `realLe.mul_right_cancel_positive`, the
division. `dotProduct.cauchy_schwarz_equality_iff` adds the equality case:
equality holds exactly when ‖v‖² = 0 or u is a multiple of v on the first
n coordinates.

The projection of u onto the line through v is c · v with
c = ⟨u, v⟩ / ‖v‖². `Grace.Cumulus.LinearAlgebra.Projection` calls these
`projectionCoefficient(u, v, n)` and `lineProjection(u, v, n)`, and the
residual u − c · v is `orthogonalResidual(u, v, n)`. When ‖v‖² ≠ 0, the
residual is orthogonal to v (`orthogonalResidual.orthogonal`), and
Pythagoras splits the squared length (`orthogonalResidual.pythagorean`).
The projection is the best approximation: `lineProjection.minimum` says
that no multiple of v is closer to u. A projection is never longer than the
vector projected. On paper, ‖u‖² = ‖proj u‖² + ‖residual‖², and the last
term is at least 0:

```g17 import=Grace.Cumulus.LinearAlgebra.Orthogonalization
theorem projection.shorter (u v : RealSequence, n : Nat)
  requires nonzero : squaredNorm(v, n) ≠ (0:R)
  shows squaredNorm(lineProjection(u, v, n), n) ≤ squaredNorm(u, n)
proof
  have decomposition := orthogonalResidual.pythagorean at u, v, n with *
  have remainder := squaredNorm.nonnegative at orthogonalResidual(u, v, n), n with *
  rw decomposition
  linarith
```

The binder `(u v : RealSequence, n : Nat)` puts `RealSequence(u)` and
`RealSequence(v)` in context for `with *`.

*Gram–Schmidt* orthogonalizes a list of vectors by removing from each its
projections onto those already treated. Its invariant is that removing a
component along v does not disturb orthogonality to a w already
perpendicular to v (`orthogonalResidual.preserve_orthogonal`). So after two
steps along perpendicular v and w, what remains is perpendicular to both
(`orthogonalResidual.orthogonal_pair`), the steps commute
(`orthogonalResidual.commute`), and the captured lengths obey Bessel's
inequality (`lineProjection.bessel_pair`). Cumulus on main proves these
two-step laws; the process on a list of n vectors, and the orthonormal
basis it produces, are not in the library yet.

*Try it.* Prove Bessel's inequality for two directions from
`orthogonalResidual.two_step_pythagorean`, as `projection.shorter` is
proved from the one-step version, and compare with the library's proof of
`lineProjection.bessel_pair`.

## Exercises

```g17 import=Grace.Cumulus.Algebra.Ring.DeterminantProduct exercise
section Determinants
variable (R : Set) (n : Nat)
hypothesis comm : CommRing(R)

theorem exercise.det_swap (M N : R ^ n × n)
  shows det(M * N) = det(N * M)
proof
  sorry

end Determinants
```

```g17 import=Grace.Cumulus.LinearAlgebra.FiniteDimensional exercise
theorem exercise.longer (u v : RealSequence, n : Nat)
  requires orthogonal : Orthogonal(u, v, n)
  shows squaredNorm(u, n) ≤ squaredNorm(addSequence(u, v), n)
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Algebra.Ring.DeterminantProduct
section Determinants
variable (R : Set) (n : Nat)
hypothesis comm : CommRing(R)

theorem solution.det_swap (M N : R ^ n × n)
  shows det(M * N) = det(N * M)
proof
  rw [Matrix.det_mul, Matrix.det_mul]
  have detM := Matrix.det_mem at R, n, M with *
  have detN := Matrix.det_mem at R, n, N with *
  ring

end Determinants
```

MN and NM differ in general, but their determinants are det M · det N and
det N · det M, which agree because R is commutative.

```g17 import=Grace.Cumulus.LinearAlgebra.FiniteDimensional
theorem solution.longer (u v : RealSequence, n : Nat)
  requires orthogonal : Orthogonal(u, v, n)
  shows squaredNorm(u, n) ≤ squaredNorm(addSequence(u, v), n)
proof
  have sum := squaredNorm.pythagorean at u, v, n with *
  have nonnegative := squaredNorm.nonnegative at v, n with *
  rw sum
  linarith
```

By Pythagoras, ‖u + v‖² = ‖u‖² + ‖v‖², and ‖v‖² ≥ 0.

Previous: [Groups and Rings](math-groups.md). Next: [Ordinals, Cardinals, and Choice](math-settheory.md).
