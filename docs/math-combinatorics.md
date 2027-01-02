# Counting and Combinatorics

*Chapter 12 of [Mathematics in Grace17](mathematics.md).*

Combinatorics counts finite sets, and in set theory a count is a bijection:
a set has n elements when it can be matched with the natural number n,
which is itself the set {0, 1, …, n − 1}. This chapter starts from that
definition and proves the classics of a first course with it: the
pigeonhole principle, binomial coefficients and their identities,
inclusion–exclusion and derangements, graphs and the bridges of Königsberg,
and Ramsey's theorem, finite and infinite. The infinite Ramsey theorem is
the point where counting turns into an argument about infinite sets.
Most examples import
`Grace.Cumulus.Combinatorics` or one of its modules.

## What "has n elements" means

Chapter 10 compared the sizes of sets by injections and bijections: `A ≼ B`
says that `A` injects into `B`, and `A ≃ B` that there is a bijection
between them. A finite set is one that is equipotent to a natural number,
as Cumulus defines it in `Grace.Cumulus.Cardinal.Finite`:

```g17 fragment
predicate Equipotent (A B : Set) := ∃ f, BijectiveBetween(f, A, B)
predicate HasCardinality (A n : Set) := Nat(n) ∧ A ≃ n
predicate Finite (A : Set) := ∃ n, HasCardinality(A, n)
```

A von Neumann natural is the set of the naturals below it, so
`HasCardinality(A, 3)` says that `A` can be listed as a bijection from
{0, 1, 2}. That n is unique (two naturals are equipotent only when they
are equal, `natural.equipotent_iff`), so a finite set has a well-defined
size, `cardinality(A)`: the library defines it with `defunique`, which
selects the one natural with `HasCardinality(A, n)`. Its law holds only for
finite sets, and `cardinality.correct` states it:
`Finite(A) → HasCardinality(A, cardinality(A))`. For a finite `A`,
`cardinality.nat` says that `cardinality(A)` is a natural number; `arith`
and `ring` need that fact in the context before they treat a count as a
natural, as the proofs below show.

Counting then proceeds by adding one point at a time. The basic law is
`cardinality.insert`: if `A` is finite and `a ∉ A`, then
`cardinality(insert(a, A)) = succ(cardinality(A))`. A set of two distinct
elements has two elements, and the proof is the way you would say it:
{x, y} is y with x added, x is not already there, and {y} has one element.

```g17 import=Grace.Cumulus.Combinatorics
theorem pair.count (x y : Set)
  requires different : x ≠ y
  shows cardinality({x, y}) = 2
proof
  have shape : {x, y} = insert(x, {y})
    ext z
    simp [insert.membership]
  have fresh : x ∉ {y}
    intro member
    have equal := singleton.membership.forward with member
    exact different with equal
  have inserted := cardinality.insert at {y}, x with
    (Finite.singleton at y), fresh
  have one := cardinality.singleton at y
  rw [shape, inserted, one]
  compute
```

`shape` is extensionality: `ext z` asks for the same members on both
sides, and `simp [insert.membership]` reads z ∈ insert(x, {y}) as
z = x ∨ z ∈ {y}. After the rewrites the goal is `succ(1) = 2`, and
`compute` evaluates it.
This is `cardinality.pair` in the library.

*Try it.* Delete the `fresh` argument of `cardinality.insert` and read the
message: the insertion law needs to know that `x` is new. Then put the
cursor after `rw [shape, inserted, one]` and look at the goal `compute`
closes.

## The pigeonhole principle

If more pigeons than holes fly into the holes, two share a hole. As a
theorem about sets: a function from `A` to a finite set `B` with
`cardinality(B) < cardinality(A)` is not injective. The library proves this
as `pigeonhole.not_injective`, from the fact that an injection never
shrinks a set (`Injective.cardinality_le`). The form a reader uses most
names the collision. On paper: suppose no two distinct points of `A` have
the same value; then `f` is injective, which the first form forbids.

```g17 import=Grace.Cumulus.Combinatorics.Pigeonhole
theorem pigeons.collide (f A B : Set)
  requires function : f : A → B
  requires finite : Finite(B)
  requires more : cardinality(B) < cardinality(A)
  shows ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f(x) = f(y)
proof
  by_contra none
  have cancel : ∀ x ∈ A, ∀ y ∈ A, f(x) = f(y) → x = y
    intros x hx y hy same
    by_contra different
    apply none
    exact ⟨x, hx, y, hy, different, same⟩
  have injective := Injective.of_pointwise with function, cancel
  exact pigeonhole.not_injective with function, finite, more, injective
```

`by_contra none` assumes that there is no collision. Inside `cancel`, a
second `by_contra` assumes `x ≠ y`, and then `⟨x, hx, y, hy, different,
same⟩` is exactly a collision, which `none` rules out. This is
`pigeonhole.collision` in the library. Applied to five pigeons and four
holes, with the count of a natural number `cardinality.natural`
(`cardinality(n) = n`):

```g17 import=Grace.Cumulus.Combinatorics.Pigeonhole
theorem five_into_four (f : Set)
  requires function : f : 5 → 4
  shows ∃ x ∈ 5, ∃ y ∈ 5, x ≠ y ∧ f(x) = f(y)
proof
  have four := cardinality.natural at 4
  have five := cardinality.natural at 5
  have more : cardinality(4) < cardinality(5)
    rw [four, five]
    arith
  exact pigeonhole.collision with function, (Finite.natural at 4), more
```

*Try it.* Change the statement to five pigeons in five holes,
`f : 5 → 5`, with `4` replaced by `5` in the proof: the step `more` now
asks for `5 < 5`; read what `arith` says. Then use `exact?` on the goal
`¬InjectiveBetween(f, 5, 4)` to find the library's direct form.

Between two finite sets of the same size, the principle turns around: an
injection is a surjection, `Finite.self_injective_bijective` for a map of a
finite set into itself. This is the form that returns in chapter 22, where
it proves the Ax–Grothendieck theorem over a finite field: a polynomial map
of Kⁿ to itself that is injective is surjective because Kⁿ is finite.

## Binomial coefficients

`n choose k` is defined by Pascal's rule from `n choose 0 = 1` and
`0 choose (k + 1) = 0`, so `compute` evaluates it, and the library states
the rule as `choose.pascal`:
`(n + 1) choose (k + 1) = (n choose k) + (n choose (k + 1))`. Identities of
the triangle are proved by induction with it. Here is the count of pairs,
2 · C(n + 1, 2) = (n + 1)n. On paper: for n = 0 both sides are 0; for the
step, Pascal's rule gives C(k + 2, 2) = C(k + 1, 1) + C(k + 1, 2)
= (k + 1) + C(k + 1, 2), and twice the last term is (k + 1)k by the
induction hypothesis.

```g17 import=Grace.Cumulus.Combinatorics
theorem ten_pairs
  shows 5 choose 2 = 10
proof
  compute

theorem pairs.twice (n : Nat)
  shows 2 * ((n + 1) choose 2) = (n + 1) * n
proof
  induction n
  | zero => compute
  | k + 1 using ih =>
    have step := choose.pascal at k + 1, 1
    have two : 1 + 1 = 2 by compute
    rw two at step
    rw [step, choose.one_right]
    have chooseNat := choose.natural at k + 1, 2
    ring [ih]
```

`choose.pascal at k + 1, 1` is stated with `1 + 1` where the goal has `2`,
so `two` rewrites it first. `ring [ih]` closes the goal with the induction
hypothesis as an equation, and `chooseNat` tells `ring` that the
coefficient is a natural number.

*Try it.* Step to `ring [ih]` and read the goal. Then replace `ring [ih]`
by `ring` alone and see what is left unproved.

The definition is arithmetic; the combinatorial meaning is a theorem.
`subsetsOfSize(A, k)` is `{ S ∈ 𝒫(A) | HasCardinality(S, k) }`, and
`cardinality.subsets_count` says that for finite `A` it has `cardinality(A)
choose k` elements. Its proof is the combinatorialist's proof of Pascal's
rule: the (k + 1)-subsets of A with a point a added split into those that
avoid a and those that contain it. Vandermonde's identity counts the
r-subsets of a union of an m-set and a disjoint n-set by how many points
come from the first; the library writes the sum of the first k terms C(m, i)
· C(n, r − i) as `chooseConvolution(m, n, r, k)` and proves
`choose.vandermonde_at`: `chooseConvolution(m, n, r, r + 1) = (m + n) choose
r`. With m = n = r it gives `choose.central_square_sum`, the sum of the
squares of a row.

*Try it.* Check the instance m = 2, n = 3, r = 2 with `compute`: state
`chooseConvolution(2, 3, 2, 3) = 5 choose 2`, which is 3 + 6 + 1 = 10.

![Two complete graphs with edges in teal and blue. On the left, K5 on five points with a teal pentagon and a blue pentagram, labelled no one-coloured triangle; on the right, K6 on six points with a teal hexagram and a blue hexagon and diameters, one triangle of the hexagram filled in red, labelled a one-coloured triangle is forced; below both, R(3, 3) = 6](images/book/ch9-combinatorics.svg "R(3, 3) = 6. The edges of K₅ can be coloured in two colours with no one-coloured triangle, but every two-colouring of K₆ has one.")

## Inclusion and exclusion

Counting a union counts the overlap twice, so for finite `A` and `B`,
|A ∪ B| + |A ∩ B| = |A| + |B|. The library states it in that form, without
subtraction, as `cardinality.inclusion_exclusion`, and for three sets as
`cardinality.union_three`. The subtraction form `cardinality.union_sub`
follows, since the overlap is never larger than either set. A bound for
three sets follows from two uses of the bound for two: |A ∪ B ∪ C| ≤
|A ∪ B| + |C| ≤ |A| + |B| + |C|.

```g17 import=Grace.Cumulus.Combinatorics.InclusionExclusion
theorem three_sets.bound (A B C : Set)
  requires finiteA : Finite(A)
  requires finiteB : Finite(B)
  requires finiteC : Finite(C)
  shows
    cardinality(A ∪ B ∪ C) ≤ cardinality(A) + cardinality(B) + cardinality(C)
proof
  have finiteAB := Finite.union with finiteA, finiteB
  have first := cardinality.union_le with finiteAB, finiteC
  have second := cardinality.union_le with finiteA, finiteB
  have natABC := cardinality.nat with (Finite.union with finiteAB, finiteC)
  have natAB := cardinality.nat with finiteAB
  have natA := cardinality.nat with finiteA
  have natB := cardinality.nat with finiteB
  have natC := cardinality.nat with finiteC
  arith
```

The five `cardinality.nat` lines tell `arith` that each count is a natural
number; with them, `first` and `second` chain into the goal. A count is a
natural number only for a finite set, and no hypothesis says that `A ∪ B`
is finite, so `finiteAB` derives it first.

*Try it.* Delete the line `natAB` and read what `arith` reports. Then
delete `natA` instead, and see whether `arith` still finds the bound.

A derangement of a set is a permutation with no fixed point. With
`permutations(I)` the bijections of `I` onto itself, the library defines

```g17 fragment
def derangements (I : Set) : Set :=
  { p ∈ permutations(I) | ∀ x ∈ I, p(x) ≠ x }
```

Inclusion–exclusion over the n events "p fixes i" gives the classical
d(n) = Σ (−1)ᵏ C(n, k)(n − k)!. Cumulus states inclusion–exclusion for two
and three sets, not for n, and counts derangements by a bijection instead.
A derangement p of n + 2 points sends a chosen point a to some b ≠ a. If p
also sends b to a, removing a and b leaves a derangement of n points;
otherwise, composing with the transposition (a b) and forgetting a leaves
one of n + 1 points. The n + 1 choices of b give
d(n + 2) = (n + 1)(d(n + 1) + d(n)). The numbers `derangement(n)` are
computed by iterating this recurrence from d(0) = 1 and d(1) = 0 (with a
helper, `derangementAux`, that carries two consecutive terms), the
recurrence itself is the theorem `derangement.recurrence`,
`derangements.count` proves that they count
`derangements(S)` for every finite S, and `derangements.formula` derives
the alternating sum from the recurrence. With the count in hand, the
recurrence for the sets themselves is three rewrites:

```g17 import=Grace.Cumulus.Combinatorics.DerangementCount
theorem deranged_five
  shows derangement(5) = 44
proof
  compute

theorem deranged.recurrence (n : Nat)
  shows cardinality(derangements(n + 2)) =
    (n + 1) * (cardinality(derangements(n + 1)) + cardinality(derangements(n)))
proof
  rw [derangements.natural_count, derangements.natural_count,
    derangements.natural_count]
  exact derangement.recurrence at n
```

`derangements.natural_count` says that the derangements of the natural
number n, as a set of n points, number `derangement(n)`.

## Graphs as sets

A simple graph is a set of vertices `V` with a set of edges `E`, and an
edge is an ordered pair. The library asks that `E` be a relation on `V`
that is symmetric and irreflexive, in `Grace.Cumulus.GraphTheory.Basic`:

```g17 fragment
predicate SimpleGraph (V E : Set) :=
  RelationOn(E, V) ∧ SymmetricOn(V, E) ∧ IrreflexiveOn(V, E)
predicate Adjacent (E x y : Set) := relates(E, x, y)
```

Symmetry makes the orientation of a pair immaterial, and irreflexivity
forbids loops. The first theorem reads irreflexivity back as a statement
about edges: the two ends of an edge differ. On paper: if x = y, the edge
is a loop at x, which irreflexivity forbids.

```g17 import=Grace.Cumulus.GraphTheory.Basic
theorem edge.distinct_ends (V E x y : Set)
  requires graph : SimpleGraph(V, E)
  requires edge : Adjacent(E, x, y)
  shows x ≠ y
proof
  intro equal
  obtain ⟨hx, hy⟩ := Adjacent.bounds with graph, edge
  have noLoop := SimpleGraph.irreflexive with graph
  have contradiction := noLoop with x, hx
  rw ← equal at edge
  apply contradiction
  exact edge
```

`Adjacent.bounds` says that both ends are vertices, which irreflexivity
needs, since it is stated for points of `V`. `rw ← equal at edge` turns
`edge` into a loop at `x`. The neighbours of `x` are
`neighbors(V, E, x)`, the set `{ y ∈ V | Adjacent(E, x, y) }`.

The handshaking lemma, that the degrees add up to twice the number of edges,
is `SimpleGraph.handshaking`; it counts along an enumeration of the
vertices. Its idea, counting one set of pairs in two ways, works for any
finite relation. Picture a house of rooms `R` and doors `D`, a door joining
one or two rooms and a room having at most two doors. If an odd number of
doors lead outside, an odd number of rooms have exactly one door. Counting
the pairs (room, door) once by rooms and once by doors proves it, and it is
`handshake` in `Grace.Cumulus.Cardinal.Handshake`. `fiber(I, D, r)` is the
set of doors of room `r`, and `cofiber(I, R, d)` the set of rooms of door
`d`:

```g17 import=Grace.Cumulus.Cardinal.Handshake
theorem rooms_and_doors (I R D : Set)
  requires finiteR : Finite(R)
  requires finiteD : Finite(D)
  requires inside : I ⊆ R × D
  requires rooms : ∀ r ∈ R, cardinality(fiber(I, D, r)) = 0 ∨ cardinality(fiber(I, D, r)) = 1 ∨ cardinality(fiber(I, D, r)) = 2
  requires doors : ∀ d ∈ D, cardinality(cofiber(I, R, d)) = 1 ∨ cardinality(cofiber(I, R, d)) = 2
  requires boundary : Odd(cardinality(boundaryDoors(I, R, D)))
  shows Odd(cardinality(completeRooms(I, R, D)))
proof
  exact handshake with finiteR, finiteD, inside, rooms, doors, boundary
```

Remember this house. In chapter 16 its rooms are the small simplices of a
triangulated cube, and it proves Brouwer's fixed point theorem.

Euler's bridges of Königsberg need a multigraph, since two land masses
are joined by two bridges each: in `Grace.Cumulus.GraphTheory.Multigraph`
a graph is a set of named edges with two end maps, and an Euler trail
crosses every edge exactly once. Königsberg has four regions, 0 to 3, and
seven bridges, 0 to 6. The regions have 3, 3, 5, and 3 bridge ends. A
trail can start or end at a region with an odd number of ends but cannot
pass through one, since each visit in the middle uses two ends; four odd
regions are too many. The library's proof computes three of the degrees
and applies `Multigraph.EulerTrail.three_odd_obstruction`:

```g17 import=Grace.Cumulus.GraphTheory.Konigsberg
theorem bridges.no_trail
  shows ¬(∃ n ∈ ℕ, ∃ edges, ∃ vertices,
    Multigraph.EulerTrail(4, 7, Konigsberg.bridgeLeft, Konigsberg.bridgeRight, edges, vertices, n))
proof
  exact Konigsberg.no_euler_trail_exists
```

The names carry their module, `Konigsberg.`, as in the library's own
example file: the module's short names, such as `graph`, are too generic
to stand alone.

*Try it.* Region 2 is the island with five bridge ends. State
`Odd(Multigraph.incidences(Konigsberg.bridgeLeft, Konigsberg.bridgeRight,
identity(7), 2, 7))` and prove it in two steps: rewrite with
`Konigsberg.degree_island1`, then `exact Odd.five`.

## Ramsey's theorem

Among any six people, three know each other or three are strangers. As a
graph: colour each pair of the six vertices by whether it is an edge, and
a triangle of one colour appears. The library defines the two kinds of
triangle together:

```g17 fragment
predicate MonochromaticTriangle (E a b c : Set) :=
  (Adjacent(E, a, b) ∧ Adjacent(E, a, c) ∧ Adjacent(E, b, c)) ∨
  (¬Adjacent(E, a, b) ∧ ¬Adjacent(E, a, c) ∧ ¬Adjacent(E, b, c))
```

The paper proof has two steps. First, pick a vertex v; the other five are
its neighbours or its strangers, so by pigeonhole one group has three
members. Second, if v has three neighbours a, b, c, then either some pair
among them is an edge, closing a triangle with v, or none is, and a, b, c
are three strangers. The library proves the second step as
`ramsey.of_neighbors`, three case splits on the pairs ab, ac, and bc, and
puts the two steps together as `ramsey.three_three`:

```g17 import=Grace.Cumulus.GraphTheory.Ramsey
theorem ramsey.six (V E : Set)
  requires graph : SimpleGraph(V, E)
  requires six : HasCardinality(V, 6)
  shows ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ MonochromaticTriangle(E, x, y, z)
proof
  exact ramsey.three_three with graph, six
```

This is R(3, 3) ≤ 6. Equality needs the other half, that five vertices are
not enough: the pentagon, with its diagonals as the strangers, has no
monochromatic triangle. Cumulus proves that half too, as
`ramsey.three_three_sharp`: some simple graph on five vertices has no
monochromatic triangle. So R(3, 3) = 6.

*Try it.* Change `6` to `5` in the hypothesis `six` and read what Grace17
says about the last line. Then open `ramsey.of_neighbors` and follow its
three case splits against the paper proof.

Ramsey's theorem in general colours the n-element subsets of a set, not
only the pairs, with finitely many colours, and asks for a large subset all
of whose n-subsets have one colour. Its infinite form is a theorem about
infinite sets. The library states the property it proves for each n and
each set of colours `K`:

```g17 fragment
predicate RamseyProperty (n K : Set) :=
  ∀ S, ∀ C, Infinite(S) → FunctionBetween(C, subsetsOfSize(S, n), K) →
    ∃ H, H ⊆ S ∧ Infinite(H) ∧
      ∃ c ∈ K, ∀ U ∈ subsetsOfSize(H, n), C(U) = c
```

`Infinite(S)` is `¬Finite(S)`. The proof is by induction on n. For n = 0
there is one 0-subset, the empty set, and S itself is homogeneous. For the
step from n to n + 1, build a chain. Pick a point a₀ of S₀ = S. Colour
each n-subset T of S₀ ∖ {a₀} by the colour of T ∪ {a₀}; the property for n
gives an infinite homogeneous S₁, with some colour c₀. Pick a₁ in S₁ and
repeat. The points a₀, a₁, … are distinct, and each colour cᵢ is one of
finitely many, so by the infinite pigeonhole principle
(`pigeonhole.infinite_fiber`: a map from an infinite set to a finite one
has an infinite fibre) one colour c occurs for infinitely many i. The
points aᵢ with cᵢ = c form H. An (n + 1)-subset of H, with least index j,
is aⱼ together with an n-subset of Sⱼ₊₁, so its colour is cⱼ = c.

The library builds the chain in `Combinatorics.RamseyChain` by recursion on
ℕ, and the step is short once the chain exists:

```g17 import=Grace.Cumulus.Combinatorics.RamseyInfinite
theorem ramsey.step (K : Set) (n : Nat)
  requires finite : Finite(K)
  requires ramsey : RamseyProperty(n, K)
  shows RamseyProperty(n + 1, K)
proof
  intros S C infinite colouring
  have colourGraph := ramseyColourMap.function at C, S, K, n with *
  have omegaInfinite : Infinite(ℕ) := omega.infinite
  obtain ⟨c, hc, indicesInfinite⟩ :=
    pigeonhole.infinite_fiber with colourGraph, omegaInfinite, finite
  rw ← ramseyIndices.value at indicesInfinite
  have subset := ramseyHomogeneous.subset at C, S, K, n, c with *
  have hInfinite := ramseyHomogeneous.infinite at C, S, K, n, c with *
  refine ⟨ramseyHomogeneous(C, S, K, c, n), subset, hInfinite, c, hc, ?_⟩
  intros U hU
  exact ramseyHomogeneous.homogeneous at C, S, K, n, c, U with *

theorem ramsey.all_sizes (K : Set) (n : Nat)
  requires finite : Finite(K)
  shows RamseyProperty(n, K)
proof
  induction n
  | zero => exact RamseyProperty.zero at K
  | k + 1 using ih => exact ramsey.step at K, k with finite, ih
```

`ramseyColourMap(C, S, K, n)` is the map i ↦ cᵢ on ℕ, and the infinite
pigeonhole principle gives a colour `c` whose set of indices is infinite.
`ramseyHomogeneous(C, S, K, c, n)` is the set of the points aᵢ of that
colour. The lemmas about the chain are stated in a section whose
hypotheses are the induction hypothesis, the colouring, and the
infiniteness of S; `with *` finds them in the context. The library's
final forms are `ramsey.infinite_colours`, for any finite set of colours,
and `ramsey.infinite`, for two.

**Where Choice enters.** The chain picks a point aᵢ from each infinite
stage and an infinite homogeneous subset at each step, and the library
makes these picks with global choice, `choose` from `Grace.Cumulus.Set.Choice`.
The axiom audit of `ramsey.infinite_colours` therefore lists Choice
(audit to confirm). Chapter 15 explains how to run an audit. For S = ℕ the
picks need no Choice, since each can take the least element. For an
arbitrary infinite set some Choice is needed: the infinite Ramsey theorem
is not provable in ZF alone (Kleinberg, 1969).

*Try it.* Run the axiom audit of `ramsey.infinite_colours`, and of
`ramsey.three_three`, and compare the two.

The same pigeonhole proves the Erdős–Szekeres theorem, `erdos_szekeres`:
a sequence of mn + 1 distinct terms of a linear order has an increasing
subsequence of length m + 1 or a decreasing one of length n + 1. Label
index i by (r, s), the lengths of the longest increasing and decreasing
runs ending at i. Two indices never share a label, since a later larger
term lengthens r and a later smaller one lengthens s. Without the long
subsequences the labels lie in a set of mn pairs, and the library's proof
ends with `pigeonhole.not_injective` applied to the labelling.

## Exercises

```g17 import=Grace.Cumulus.Combinatorics.Binomial exercise
theorem exercise.choose_one (n : Nat)
  shows n choose 1 = n
proof
  sorry
```

```g17 import=Grace.Cumulus.Combinatorics.InclusionExclusion exercise
theorem exercise.union_bound (A B : Set)
  requires finiteA : Finite(A)
  requires finiteB : Finite(B)
  shows cardinality(A ∪ B) ≤ cardinality(A) + cardinality(B)
proof
  sorry
```

## Solutions

By induction, with Pascal's rule: C(k + 1, 1) = C(k, 0) + C(k, 1) = 1 + k.

```g17 import=Grace.Cumulus.Combinatorics.Binomial
theorem solution.choose_one (n : Nat)
  shows n choose 1 = n
proof
  induction n
  | zero => compute
  | k + 1 using ih =>
    have step := choose.pascal at k, 0
    have one : 0 + 1 = 1 by compute
    rw one at step
    rw [step, choose.zero_right, ih]
    ring
```

From inclusion–exclusion: |A ∪ B| = |A| + |B| − |A ∩ B| and the overlap
is a natural number. `arith` needs to know that every count is one.

```g17 import=Grace.Cumulus.Combinatorics.InclusionExclusion
theorem solution.union_bound (A B : Set)
  requires finiteA : Finite(A)
  requires finiteB : Finite(B)
  shows cardinality(A ∪ B) ≤ cardinality(A) + cardinality(B)
proof
  have both := cardinality.inclusion_exclusion with finiteA, finiteB
  have natUnion := cardinality.nat with (Finite.union with finiteA, finiteB)
  have natMeet := cardinality.nat with (Finite.intersection_left at A, B with
    finiteA)
  have natA := cardinality.nat with finiteA
  have natB := cardinality.nat with finiteB
  arith
```

Previous: [Elementary number theory](math-numbers.md). Next: [Groups and Rings](math-groups.md).
