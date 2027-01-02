# Topology

*Chapter 16 of [Mathematics in Grace17](mathematics.md).*

A topology on a set X is a set of subsets of X, the open sets, closed
under unions and finite intersections. That definition uses nothing but
sets, membership, union, and intersection, and it is the reason I think of
topology as set theory at its purest: the structure is a family of sets and
the axioms are closure properties of the family. This chapter states the
definition as Cumulus does and proves its first theorems: open and closed
sets, the real line and metric spaces, continuity as "preimages of open
sets are open", compactness and Heine–Borel, and connectedness. Then come
two theorems where topology meets the earlier chapters. The
Cantor–Bendixson theorem peels a closed set of reals by transfinite
recursion through the ordinals of chapter 15, and Brouwer's fixed point
theorem is proved by the room-and-door counting of chapter 12.

## Open and closed sets

Here is the definition, from `Grace.Cumulus.Topology.Space`:

```g17 fragment
predicate IsTopology (X T : Set) :=
  (T ⊆ 𝒫(X)) ∧ X ∈ T ∧
  (∀ S, S ⊆ T → ⋃(S) ∈ T) ∧
  (∀ U ∈ T, ∀ V ∈ T, U ∩ V ∈ T)
predicate IsClosed (X T C : Set) := (C ⊆ X) ∧ complement(X, C) ∈ T
```

`T` is the set of open sets. The third clause closes it under the union
of any family `S` of open sets, and the fourth under intersections of two;
a closed set is one whose complement in `X` is open. The textbook also asks
that ∅ be open, and here that is a theorem: the empty set is the union of
the empty family, and the empty family is a subset of `T`:

```g17 import=Grace.Cumulus.Topology.Space
theorem topology.empty_open (X T : Set)
  requires topology : IsTopology(X, T)
  shows ∅ ∈ T
proof
  have inside := empty.subset at T
  have member := IsTopology.union with topology, inside
  rwa union.empty at member

```

`IsTopology.union` is the third clause taken out of the definition, and
`union.empty` says that ⋃∅ = ∅. `rwa` rewrites and then closes the goal
with the rewritten hypothesis. The union of two open sets is open in the
same way, as the union of the family {U, V} (`IsTopology.union2`).

*Try it.* Put the cursor after `have member := …` and read `member` before
the rewrite. Then replace `rwa union.empty at member` by `exact member`
and read the mismatch.

Closed sets satisfy the dual laws, by De Morgan: the complement of C ∪ D
is the intersection of the two complements, which is open, so C ∪ D is
closed (`IsClosed.union2`), and the intersection of any nonempty family
of closed sets is closed (`IsClosed.family_intersection`). The first
exercise proves the case of C ∩ D.

Interior and closure are defined from the family too: `interiorIn(T, A)`
is the union of the open sets inside A, and `closure(X, T, A)` the
intersection of the closed sets around it, with the laws a course proves
(`closure.least`, `closure.idempotent`, `closure.membership`).

The library also packages a space as one object, as chapter 13 packaged a
group: the structure `TopologicalSpace` has the fields `carrier` and
`opens` and the four axioms. Under a hypothesis `TopologicalSpace(X)`,
`Open(X, U)` and `Closed(X, C)` are the open and closed sets, `X.carrier`
the points, and `TopologicalSpace.mk(A, T)` builds a space from a set and
a topology; `TopologicalSpace.parts` and `TopologicalSpace.of_parts`
bridge the two forms. The library proves its theorems over the separate
pieces `IsTopology(X, T)` and restates the main ones for spaces. This
chapter works mostly with the separate pieces, because they show the sets.

## The real line and metric spaces

Chapter 6 measured closeness with balls: `openBall(x, E)` is the set of
reals within distance `E` of `x`. The topology of the real line is the
family of sets that contain a ball around each of their points:

```g17 fragment
def realTopology : Set :=
  { U ∈ 𝒫(ℝ) | ∀ x ∈ U, ∃ E ∈ ℝ, 0 < E ∧ openBall(x, E) ⊆ U }
```

`realTopology.topology` proves that it is a topology. The first thing to
check is that the balls themselves are open. On paper: if x is in the ball
of radius E around C, the ball of radius E − d(x, C) around x lies inside
it, since for y in that ball d(y, C) ≤ d(y, x) + d(x, C) < E.

```g17 import=Grace.Cumulus.Topology.Real
theorem ball.is_open (C E : Real)
  shows openBall(C, E) ∈ realTopology
proof
  apply realTopology.membership.backward
  refine ⟨(powerset.membership_iff.backward with (openBall.subset_reals at C, E)), ?_⟩
  intros x hx
  obtain ⟨realX, near⟩ := openBall.membership.forward with hx
  have radiusReal : E - dist(x, C) ∈ ℝ by typecheck
  have positive : (0:R) < E - dist(x, C) by linarith
  refine ⟨E - dist(x, C), radiusReal, positive, ?_⟩
  intros y hy
  obtain ⟨realY, nearY⟩ := openBall.membership.forward with hy
  apply openBall.membership.backward
  refine ⟨realY, ?_⟩
  have triangle := dist.triangle at y, x, C
  linarith
```

`realTopology.membership` is the membership law of the set-builder, and
its `backward` direction turns the two conditions into membership. At the
point `x` the proof names the new radius, `E - dist(x, C)`, and the last
`linarith` is the paper's triangle inequality.

*Try it.* Replace the radius `E - dist(x, C)` by `E` in both places and
read which step fails. Then step through and watch the goal after each
`refine`.

The same holds in any metric space. `IsMetric(X, d)` says that `d` is a
real-valued function on X × X that is nonnegative, zero exactly on the
diagonal, symmetric, and satisfies the triangle inequality, and
`metricTopology(X, d)` is the family of sets containing a ball around each
point. On the line, with `realDistance` the distance |x − y|, the two
definitions agree, `realDistance.topology`:
`metricTopology(ℝ, realDistance) = realTopology`.

The line is also Hausdorff, `realTopology.hausdorff`: two distinct points
lie in disjoint balls of half their distance. And it has a countable
basis: every open set is a union of open intervals with rational
endpoints, `rationalIntervals.basis`, and there are countably many of
those. That fact is what Cantor–Bendixson uses below.

## Continuity

A map between topological spaces is continuous when the preimage of every
open set is open:

```g17 fragment
predicate ContinuousMap (f X T Y S : Set) :=
  FunctionBetween(f, X, Y) ∧ (∀ V ∈ S, functionPreimage(f, X, V) ∈ T)
```

With this definition, a composite of continuous maps is continuous in one
line of paper: the preimage of W under g ∘ f is f⁻¹(g⁻¹(W)), and each
preimage keeps it open.

```g17 import=Grace.Cumulus.Topology.Continuity
theorem continuous.compose_maps (g f X T Y S Z R : Set)
  requires first : ContinuousMap(f, X, T, Y, S)
  requires second : ContinuousMap(g, Y, S, Z, R)
  shows ContinuousMap(compose(g, f, X, Y, Z), X, T, Z, R)
proof
  have fFunction := first.left
  have gFunction := second.left
  constructor
  . exact compose.function with fFunction, gFunction
  . intros W hW
    have step := functionPreimage.compose at g, f, X, Y, Z, W with fFunction, gFunction
    rw step
    have inner := second.right with W, hW
    exact first.right with functionPreimage(g, Y, W), inner
```

`compose(g, f, X, Y, Z)` is g ∘ f with its domains written out, and
`functionPreimage.compose` is the equation for its preimages. Compare the
ε–δ proof of the same fact in the style of [Calculus](math-calculus.md): it chooses δ for g, then
δ′ for f with that δ as its ε. The topological proof has no numbers in it.

On the real line the two definitions agree. `Continuous(f)` is the ε–δ
continuity of [Calculus](math-calculus.md) (chapter 7), at every point of ℝ, and `Continuous.continuous_map`
proves the equivalence. Here is the direction from ε–δ to open sets. On
paper: let V be open and f(x) ∈ V. Some ε-ball around f(x) lies in V;
continuity at x gives a δ whose ball maps into that ε-ball, so the δ-ball
around x lies in the preimage.

```g17 import=Grace.Cumulus.Topology.Real
theorem epsilon_delta.open_preimages (f : Set)
  requires continuous : Continuous(f)
  shows ContinuousMap(f, ℝ, realTopology, ℝ, realTopology)
proof
  obtain ⟨function, pointwise⟩ := continuous
  constructor
  . exact function
  . intros V hV
    have partsV := realTopology.membership.forward with hV
    apply realTopology.membership.backward
    constructor
    . exact powerset.membership_iff.backward with (functionPreimage.subset at f, ℝ, V)
    . intros x hx
      have inPreimage := functionPreimage.membership.forward with hx
      obtain ⟨E, hE, positive, ballInside⟩ := partsV.right with f(x), inPreimage.right
      obtain ⟨function2, control⟩ := pointwise with x, inPreimage.left
      obtain ⟨D, hD, positiveD, maps⟩ := control with E, hE, positive
      refine ⟨D, hD, positiveD, ?_⟩
      intros y hy
      have ballInsideD := openBall.subset_reals at x, D
      have realY := ballInsideD with y, hy
      apply functionPreimage.membership.backward
      refine ⟨realY, ?_⟩
      exact ballInside with f(y), (maps with y, realY, hy)
```

The three `obtain`s are the three choices of the paper proof: the ε-ball
inside V, the continuity at x, and the δ it gives. The converse direction
uses `ball.is_open` above: the preimage of an ε-ball is open, so it
contains a δ-ball around x.

*Try it.* Put the cursor on `refine ⟨D, hD, positiveD, ?_⟩` and read the
goal that remains. Then state the converse,
`ContinuousMap(f, ℝ, realTopology, ℝ, realTopology) → Continuous(f)`, and
find it with `exact?`.

For bundled spaces continuity is written `f : X ⇒ Y`, and
`Continuous.comp` is the composite.

## Compactness

A set is compact when every open cover of it has a finite subcover:

```g17 fragment
predicate OpenCover (T A C : Set) := (C ⊆ T) ∧ (A ⊆ ⋃(C))
predicate IsCompact (X T A : Set) :=
  (A ⊆ X) ∧ (∀ C, OpenCover(T, A, C) → ∃ F, F ⊆ C ∧ Finite(F) ∧ A ⊆ ⋃(F))
```

`Finite(F)` is chapter 12's finiteness: the subcover is equipotent to a
natural number. A union of two compact sets is compact. On paper: a cover
of A ∪ B covers A and covers B; take a finite subcover F of the first and G
of the second, and F ∪ G is finite and covers A ∪ B.

```g17 import=Grace.Cumulus.Topology.Compact
theorem compact.union_pair (X T A B : Set)
  requires compactA : IsCompact(X, T, A)
  requires compactB : IsCompact(X, T, B)
  shows IsCompact(X, T, A ∪ B)
proof
  constructor
  . exact union2.subset with compactA.left, compactB.left
  . intros C cover
    have coverA : OpenCover(T, A, C)
      constructor
      . exact cover.left
      . exact Subset.transitive with (union2.subset_left at A, B), cover.right
    have coverB : OpenCover(T, B, C)
      constructor
      . exact cover.left
      . exact Subset.transitive with (union2.subset_right at A, B), cover.right
    obtain ⟨F, hF, finiteF, coveredA⟩ := compactA.right with C, coverA
    obtain ⟨G, hG, finiteG, coveredB⟩ := compactB.right with C, coverB
    witness F ∪ G
    refine ⟨(union2.subset with hF, hG), (Finite.union with finiteF, finiteG), ?_⟩
    rw union.union2
    exact union2.monotone with coveredA, coveredB
```

`union.union2` says that ⋃(F ∪ G) = ⋃F ∪ ⋃G.

The Heine–Borel theorem says that a closed interval [A, B] is compact,
`closedInterval.compact`. The library's proof is the classical one: the
points x of [A, B] for which [A, x] has a finite subcover have a supremum,
by the completeness of ℝ from chapter 5, and the member of the cover
around that supremum pushes it to B. The bundled statement is
`Compact.interval`. With it, every closed subset of a closed interval is
compact, because a closed subset of a compact set is
(`IsCompact.closed_subset`):

```g17 import=Grace.Cumulus.Topology
theorem heine_borel (A B : Real)
  requires ordered : A ≤ B
  shows Compact(realLine, closedInterval(A, B))
proof
  exact Compact.interval with ordered

theorem closed_in_interval.compact (C : Set) (A B : Real)
  requires ordered : A ≤ B
  requires closed : IsClosed(ℝ, realTopology, C)
  requires inside : C ⊆ closedInterval(A, B)
  shows IsCompact(ℝ, realTopology, C)
proof
  have interval := closedInterval.compact with ordered
  exact IsCompact.closed_subset with realTopology.topology, interval, closed, inside
```

Compactness has a dual form in closed sets. A family has the finite
intersection property, `FiniteIntersectionProperty(S)`, when every finite
nonempty subfamily has a nonempty intersection.
`IsCompact.iff_closed_families` says that a space is compact exactly when
every nonempty family of closed sets with the finite intersection property
has a nonempty intersection. The proof is the complement of the
definition: if the closed sets had empty intersection, their complements
would be an open cover with no finite subcover. It is the form of
compactness that chapter 20 meets again in logic, where the compactness
theorem says that a set of sentences every finite part of which has a model
has a model.

## Connectedness

A space is connected when it does not split into two disjoint nonempty
open sets:

```g17 fragment
predicate Disconnection (X T U V : Set) :=
  U ∈ T ∧ V ∈ T ∧ Nonempty(U) ∧ Nonempty(V) ∧ Disjoint(U, V) ∧ U ∪ V = X
predicate IsConnected (X T : Set) := ¬(∃ U, ∃ V, Disconnection(X, T, U, V))
```

The smallest disconnected space is two points with every subset open, the
discrete topology 𝒫({a, b}): {a} and {b} split it.

```g17 import=Grace.Cumulus.Topology.Connected
theorem discrete_pair.disconnected (a b : Set)
  requires distinct : a ≠ b
  shows ¬IsConnected({a, b}, 𝒫({a, b}))
proof
  intro connected
  have negation : ¬(∃ U, ∃ V, Disconnection({a, b}, 𝒫({a, b}), U, V)) := connected
  apply negation
  have singletonA : {a} ⊆ {a, b} := singleton.subset_pair at a, b
  have singletonB : {b} ⊆ {a, b}
    intros z hz
    have same := singleton.membership.forward with hz
    rw same
    exact pair.right at a, b
  witness {a}
  witness {b}
  refine ⟨(powerset.membership_iff.backward with singletonA), (powerset.membership_iff.backward with singletonB), (Nonempty.singleton at a), (Nonempty.singleton at b), ?_, ?_⟩
  . apply Disjoint.iff.backward
    intros z hz hz2
    have sameA := singleton.membership.forward with hz
    have sameB := singleton.membership.forward with hz2
    apply distinct
    rw [← sameA, ← sameB]
    rfl
  . symm
    exact pair.eq_union2 at a, b
```

`have negation : … := connected` restates `connected` with its definition
unfolded, so that `apply negation` turns the goal into finding a
disconnection. The two `witness`es name it.

*Try it.* Replace the discrete topology by `{∅, {a, b}}`. The statement is
now false: `IsConnected.indiscrete` proves that a space with only the two
trivial open sets is connected. Read which step of the proof fails first.

For the real line, connectedness of an interval is the intermediate value
theorem in topological dress: a continuous function on [A, B] that starts
below V and ends above it takes the value V. Cumulus proves the analytic
form, `closedInterval.intermediate_value`, from the completeness of ℝ, and
uses it where a topological argument needs an interval to be connected:
`Complex.Connected` shows that disks and star-shaped sets of ℂ are
connected by running the intermediate value theorem along segments. Its
first corollary, `closedInterval.fixed_point`, is the fixed point theorem
in dimension one: a continuous map of [A, B] into itself has a fixed
point, because x − f(x) is ≤ 0 at A and ≥ 0 at B.

```g17 import=Grace.Cumulus.FixedPoint.Interval
theorem interval.fixed_point (f : Set) (A B : Real)
  requires ordered : A ≤ B
  requires continuous : ContinuousOn(f, closedInterval(A, B))
  requires maps : ∀ X ∈ closedInterval(A, B), f(X) ∈ closedInterval(A, B)
  shows ∃ C ∈ closedInterval(A, B), f(C) = C
proof
  exact closedInterval.fixed_point with ordered, continuous, maps
```

`ContinuousOn(f, S)` is ε–δ continuity at the points of S, within S. The
topological statement behind the intermediate value theorem, that [A, B]
is a connected subset of the line, is `closedInterval.connected`:
`IsConnectedSubset(ℝ, realTopology, closedInterval(A, B))` whenever
A ≤ B.

## Cantor–Bendixson

A point x is a limit point of A when every open set around x meets A at a
point other than x. The derived set of A is the set of its limit points,
and the points of A that are not limit points are isolated:

```g17 fragment
def derivedSet (X T A : Set) : Set := limitPoints(X, T, A)
```

For a closed set A the derived set lies inside A (`derivedSet.subset`) and
is closed again (`derivedSet.closed`), so it can be derived again. Cantor
iterated the operation to study the convergence of trigonometric series,
and that iteration is where the ordinals began. Each step removes the
isolated points; after ω steps, take the intersection of all the stages
and continue. It is a transfinite recursion, with a zero, a successor, and
a limit clause, as in chapter 15:

```g17 fragment
noncomputable transfinite def derived (X T A : Set, α : Ordinal) : Set
  | 0 => A
  | succ β => derivedSet(X, T, derived(X, T, A, β))
  | limit λ => ⋂(Relation.range(history))
```

`history` is the function β ↦ `derived(X, T, A, β)` on the ordinals below
λ, which the recursion supplies.

![Seven rows, each a copy of the real line, labelled X, X′, X″, X‴, a row of vertical dots, X^(ω) and X^(ω+1). Every row ends on the right with a red interval and a red Cantor set. In X, clusters of cream points crowd toward a point q; each row below keeps only the limit points of the row above, so the points thin out until X^(ω) holds only q and the red part, and X^(ω+1), labelled perfect kernel, holds only the red part](images/book/ch12-topology.svg "The Cantor–Bendixson derivatives of a closed set. Each derived set keeps only the limit points of the one above, and the process ends in the perfect kernel.")

Each stage is contained in the one before. On paper: the stage at α is
closed, by induction along the ordinals (`derived.closed`), and the derived
set of a closed set lies inside it.

```g17 import=Grace.Cumulus.Topology.CantorBendixson
theorem derived.shrinks (X T A α : Set)
  requires topology : IsTopology(X, T)
  requires closed : IsClosed(X, T, A)
  requires hAlpha : α ∈ Ordinal
  shows derived(X, T, A, next(α)) ⊆ derived(X, T, A, α)
proof
  have closedStage := derived.closed with topology, closed, hAlpha
  rw derived.next
  exact derivedSet.subset with topology, closedStage
```

`next(α)` is the successor ordinal α ∪ {α}, and `derived.next` is the
successor clause as an equation.

A decreasing sequence of sets indexed by all the ordinals must stop, since
the ordinals do not form a set. In a space with a countable basis B it
stops early, and the argument is a counting one. A point x removed at
stage α is isolated in that stage, so some basis set W meets the stage in x
alone. That W cannot serve a second removal: if W met a later stage in a
single point y, then y ≠ x, since x is gone from every later stage, and y
would be in the earlier stage too, so W would meet that one in two
points. So the stages at which something is removed inject into
B, and by Hartogs' theorem (chapter 15) the stages stabilize below the
Hartogs ordinal of B (`derived.stabilises`). The least stable stage is the
Cantor–Bendixson rank, and the stage there is the perfect kernel:

```g17 fragment
predicate Perfect (X T P : Set) := IsClosed(X, T, P) ∧ derivedSet(X, T, P) = P
def cantorBendixsonRank (X T A : Set) : Set := ⋂(stableStages(X, T, A))
def perfectKernel (X T A : Set) : Set :=
  derived(X, T, A, cantorBendixsonRank(X, T, A))
```

A perfect set is closed with no isolated points. The same coding shows
that the removed points are countable: each is coded by its basis set W,
injectively. This is the Cantor–Bendixson theorem, `cantorBendixson`, and
on the real line, with the rational intervals as the basis,
`reals.cantorBendixson`: a closed set of reals is a perfect kernel inside
it together with countably many other points. A closed set is therefore
countable or contains a nonempty perfect set:

```g17 import=Grace.Cumulus.Topology.Real.CantorBendixson
theorem closed_reals.dichotomy (A : Set)
  requires closed : IsClosed(ℝ, realTopology, A)
  shows Countable(A) ∨
    (∃ P, Nonempty(P) ∧ Perfect(ℝ, realTopology, P) ∧ P ⊆ A)
proof
  obtain ⟨perfect, inside, countable⟩ := reals.cantorBendixson with closed
  have split : Nonempty(perfectKernel(ℝ, realTopology, A)) ∨
    ¬Nonempty(perfectKernel(ℝ, realTopology, A)) by tauto
  cases split with nonempty | empty
  . right
    exact ⟨perfectKernel(ℝ, realTopology, A), nonempty, perfect, inside⟩
  . left
    have subset : A ⊆ A ∖ perfectKernel(ℝ, realTopology, A)
      intros x hx
      apply difference.membership.backward
      refine ⟨hx, ?_⟩
      intro inKernel
      exact empty with ⟨x, inKernel⟩
    exact Countable.subset with countable, subset
```

If the kernel is empty, all of A is the countable remainder.
`Countable.subset` passes countability to a subset.

*Try it.* Put the cursor after the `obtain` and read the three parts of
the theorem. Then replace the last line by `exact?` and compare what it
finds with `Countable.subset`.

A nonempty perfect set of reals is uncountable, `perfect.uncountable`, by
Cantor's nested intervals: given an enumeration, shrink closed intervals
around points of the set so that the n-th interval avoids the n-th point.
Together, `closed.countable_or_uncountable_perfect` says that a closed set
of reals is countable or contains an uncountable perfect set, which is
how Cantor settled the continuum problem for closed sets.

**Where Choice enters.** Hartogs' theorem and the coding by basis sets are
ZF arguments, so I expect the audit of `reals.cantorBendixson` to report
ZF (audit to confirm). The proof of `perfect.uncountable` picks the nested
intervals with a choice function (`Topology.Real.NestedChoice`), so its
audit lists Choice. That use is not necessary: the intervals can be taken
with rational endpoints and the first admissible pair in a fixed
enumeration of ℚ × ℚ chosen at each step.

## Brouwer's fixed point theorem

Every continuous map of the cube [0, 1]ⁿ to itself has a fixed point. The
library's proof is combinatorial, by Kuhn's cubical form of Sperner's
lemma, and its heart is the room-and-door count of chapter 12.

Cut the cube into a grid and each small cube into n! simplices, the Kuhn
simplices. Label each grid point x, coordinate by coordinate, by comparing
it with f(x): in coordinate i the label says whether f moves x up or down
there, with ties broken so that on the wall xᵢ = 0 it says up and on the
wall xᵢ = 1 it says down, as it must, since f stays in the cube. Kuhn's
lemma says that some simplex is completely labelled: for every coordinate
i it has a vertex labelled up and a vertex labelled down in i. The proof
is by induction on the dimension, and the step is `handshake` from
chapter 12, with the simplices as rooms and, as doors, their faces whose
labels are those of a completely labelled simplex one dimension down. A
room has zero, one, or two doors, and exactly one when it is completely
labelled; a door lies on one room if it is on the boundary of the cube and
on two otherwise. The boundary doors are the completely labelled simplices
of a wall, odd in number by the induction hypothesis, so the completely
labelled rooms are odd in number too, and there is one (`kuhn.parity`,
`kuhn.lemma`).

Refine the grid. At each scale a completely labelled simplex gives, for
each coordinate i, a point that f moves up in coordinate i and one that it
moves down, both within the simplex. A convergent subsequence of these
simplices, from the Bolzano–Weierstrass theorem in the cube, shrinks to a
point x, and by continuity f(x)ᵢ ≥ xᵢ and f(x)ᵢ ≤ xᵢ for every i, so
f(x) = x. `CubeContinuous(f, n)` says that f maps `unitCube(n)` to itself and is
continuous for the distance in each coordinate:

```g17 import=Grace.Cumulus.FixedPoint.BrouwerCube
theorem brouwer.any_cube (n : Nat) (f : Set)
  requires continuous : CubeContinuous(f, n)
  shows ∃ x ∈ unitCube(n), f(x) = x
proof
  exact brouwer.cube with continuous
```

For n = 1 this is `interval.fixed_point` above, proved the other way, by
the intermediate value theorem. The library transfers the theorem to
products of simplices, `brouwer.simplexProduct`, and
`Grace.Cumulus.GameTheory` uses that to prove Nash's theorem on
equilibria of finite games, in chapter 18.

**No Choice needed.** The proof picks one completely labelled simplex at
each scale. Writing "choose one" would bring in Choice, so Cumulus takes
the first one instead: the cells at each scale are finitely many lists of
naturals, and `lexLeast` in `Grace.Cumulus.Nat.LexLeast` names the
lexicographically least completely labelled cell by a unique description.
Brouwer's theorem is a theorem of ZF, and the axiom audit of `brouwer.cube`
shows exactly that.
<!-- VERIFY: audit shows ZF (book-gaps PR #101) -->

## Exercises

```g17 import=Grace.Cumulus.Topology.Space exercise
theorem exercise.closed_meet (X T C D : Set)
  requires topology : IsTopology(X, T)
  requires hC : IsClosed(X, T, C)
  requires hD : IsClosed(X, T, D)
  shows IsClosed(X, T, C ∩ D)
proof
  sorry
```

```g17 import=Grace.Cumulus.Topology.Space exercise
theorem exercise.open_complement (X T U : Set)
  requires topology : IsTopology(X, T)
  requires hU : U ∈ T
  shows IsClosed(X, T, complement(X, U))
proof
  sorry
```

## Solutions

The complement of C ∩ D is the union of the complements, which is open by
`IsTopology.union2`.

```g17 import=Grace.Cumulus.Topology.Space
theorem solution.closed_meet (X T C D : Set)
  requires topology : IsTopology(X, T)
  requires hC : IsClosed(X, T, C)
  requires hD : IsClosed(X, T, D)
  shows IsClosed(X, T, C ∩ D)
proof
  constructor
  . exact Subset.transitive with (intersection.subset_left at C, D), hC.left
  . rw complement.intersection_distrib
    exact IsTopology.union2 with topology, hC.right, hD.right
```

The complement of the complement of U is U, because U ⊆ X.

```g17 import=Grace.Cumulus.Topology.Space
theorem solution.open_complement (X T U : Set)
  requires topology : IsTopology(X, T)
  requires hU : U ∈ T
  shows IsClosed(X, T, complement(X, U))
proof
  have inside := IsTopology.subset with topology, hU
  constructor
  . exact complement.subset at X, U
  . have double := complement.complement with inside
    rwa double
```

Previous: [Ordinals, Cardinals, and Choice](math-settheory.md). Next: [Complex Analysis](math-complex.md).
