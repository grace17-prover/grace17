# Ordinals, Cardinals, and Choice

*Chapter 15 of [Mathematics in Grace17](mathematics.md).*

Every chapter so far has lived inside the universe of sets without asking
what that universe looks like. This chapter asks. The answer is the
cumulative hierarchy: start from the empty set, take power sets, take unions
at the limits, and continue through the ordinals. I build the ordinals,
define the hierarchy by transfinite recursion, and prove that every set
appears in it. Then come cardinality: the Cantor–Schröder–Bernstein theorem
and Cantor's theorem on power sets. Last come the axiom of Choice, Zorn's
lemma, and the well-ordering theorem, and how Grace17 reports which
theorems use Choice and which are theorems of ZF alone.

## The von Neumann ordinals

A set is *transitive* when its members are also its subsets, and an
*ordinal* is a transitive set of transitive sets.
`Grace.Cumulus.Set.Ordinal` declares both:

```g17 fragment
predicate Transitive (A : Set) := ∀ x ∈ A, (x ⊆ A)
class Ordinal (α : Set) := { α | Transitive(α) ∧ (∀ β ∈ α, Transitive(β)) }
def next (α : Set) : Set := α ∪ {α}
predicate Limit (λ : Set) := λ ∈ Ordinal ∧ λ ≠ ∅ ∧ (∀ α ∈ λ, next(α) ∈ λ)
```

`Ordinal` is a `class`: `α ∈ Ordinal` is a formula about α, not membership
in a set of all ordinals, which does not exist. With the axiom of Foundation
this definition is equivalent to the textbook one, a transitive set
well-ordered by membership (`Ordinal.well_order`). Each ordinal is the set
of all smaller ordinals, so 0 = ∅, 1 = {0}, 2 = {0, 1}, and the successor of
α is `next(α)`, which is α ∪ {α}.

![The von Neumann ordinals 0, 1, 2, 3 as nested sets](images/ordinals-von-neumann.svg "Each ordinal is the set of all smaller ordinals, so 3 = {0, 1, 2} = {∅, {∅}, {∅, {∅}}}.")

The natural numbers of [chapter 3](math-nat.md) are these very sets:
`next.natural` says that succ(n) = next(n), and so every natural is an
ordinal. A binder `(α : Ordinal)` supplies the hypothesis `α ∈ Ordinal`:

```g17 import=Grace.Cumulus.Set.Ordinal
theorem three.ordinal
  shows 3 ∈ Ordinal
proof
  exact Ordinal.natural at 3

theorem successor.ordinal (α : Ordinal)
  shows next(next(α)) ∈ Ordinal
proof
  have once := Ordinal.next with *
  exact Ordinal.next with once

theorem ordinal.member (α : Ordinal) (β : Set)
  requires hβ : β ∈ α
  shows β ∈ Ordinal
proof
  exact Ordinal.member with *
```

Any two ordinals are comparable (`Ordinal.trichotomy`: α ∈ β, α = β, or
β ∈ α), and every ordinal is 0, a successor, or a limit
(`Ordinal.cases`). The first limit is ω, the set of natural numbers
(`Ordinal.omega`), and the ordinals go on past it.

![Ordinals beyond the finite: 0, 1, 2, … , ω, ω+1, … , ω·2, … , ω², and on without end](images/ordinals-transfinite.svg "Past every finite ordinal lies ω, the first limit. A transfinite recursion has a case for zero, for successors, and for limits.")

*Try it.* State `next(α) ≠ α` for `(α : Ordinal)` and prove it from
`next.contains` and `Ordinal.not_member_self`. The proof of
`ordinalAdd.not_commutative` below uses the same idea.

## Transfinite recursion and ordinal arithmetic

Recursion on the naturals has a case for zero and a case for the successor.
Recursion on the ordinals needs one more, for limits, where the value is
assembled from all the earlier values. Grace17 writes it with the keyword
`transfinite`, and ordinal addition is the first example, in
`Grace.Cumulus.Set.Ordinal.Arithmetic`:

```g17 fragment
noncomputable transfinite def ordinalAdd (α : Ordinal, β : Ordinal) : Set
  | 0 => α
  | succ γ => next(ordinalAdd(α, γ))
  | limit λ => ⋃(Relation.range(history))
```

`history` is the set of pairs (γ, α + γ) for γ below the limit, a set by
Replacement, and the limit value is the union of its range. The keyword is
not a new axiom. The kernel justifies each such definition once, from
Replacement and the well-foundedness of the ordinals, and it checks that
the `Ordinal`, `Limit`, and successor it was handed are the von Neumann
ones. `noncomputable` says there is no evaluator for the definition: proofs
use its three equations.

Under `(α β : Ordinal)` the operations print as `+`, `*`, and `^`. The
associative and distributive laws hold, proved by transfinite induction on
the right argument (`ordinalAdd.associative`, `ordinalMul.distributive`),
but commutativity fails, and the first counterexample is the whole story of
ordinal arithmetic:

```g17 import=Grace.Cumulus.Set.Ordinal.Omega
theorem one_plus_omega
  shows 1 + ω ≠ ω + 1
proof
  intro equal
  have ωOrdinal := Ordinal.omega
  rw [ordinalAdd.one_omega, ordinalAdd.one] at equal
  have self := next.contains at ω
  rw ← equal at self
  exact Ordinal.not_member_self with self
```

Putting one step before ω is absorbed, 1 + ω = ω (`ordinalAdd.one_omega`),
while ω + 1 is next(ω), which contains ω. If the two were equal, ω would be
a member of itself. Multiplication fails the same way: 2 · ω = ω
(`ordinalMul.two_omega`), but ω · 2 is ω + ω.

## The cumulative hierarchy

With transfinite recursion, the universe of sets can be built in stages:

```g17 fragment
noncomputable transfinite def V (α : Ordinal) : Set
  | 0 => ∅
  | succ β => 𝒫(V β)
  | limit λ => ⋃ { V β | β < λ }
```

![The cumulative hierarchy V indexed by the ordinals](images/cumulative-hierarchy.svg "The stages of V. A successor stage is a powerset; a limit stage is the union of everything below it.")

The stages are transitive and grow with α. Neither fact can be proved
alone at a successor stage, so `V.transitive_and_monotone` proves them
together by one induction. Every set appears at some stage. To find the
stage, define the *rank* of a set by recursion on membership, which
Foundation makes well-founded: the keyword `foundation` lets a definition
use its own values at the members of its argument.

```g17 fragment
noncomputable foundation def rank (x : Set) : Set
  | x using history => next(⋃(Relation.range(history)))
```

So rank(x) is the successor of the supremum of the ranks of the members of
x. Then `rank.membership` says that x lies in V(rank(x)), by membership
induction, and the theorem that the hierarchy exhausts the universe is one
line:

```g17 import=Grace.Cumulus.Set.Hierarchy
theorem every_set.has_stage (x : Set)
  shows ∃ α, α ∈ Ordinal ∧ x ∈ V(α)
proof
  refine ⟨rank(x), rank.ordinal at x, rank.membership at x⟩
```

In the library's class notation this is `CumulativeUniverse.eq_Universe`:
the class of sets that occur in some V(α) is the class of all sets. This is
the iterative conception of set made into a theorem. Every object of this
book, every number, function, group, and hyperreal, lives at some stage of
V.

*Try it.* Open `rank.membership` in the library and read its proof. It is a
short membership induction in which each `have` names the fact it uses:
the induction hypothesis, `rank.member_bound`, and the monotonicity of `V`.

## Cardinality: Cantor–Schröder–Bernstein

[Chapter 10](math-functions.md) compared sets by bijections, `A ≃ B`.
Comparing sizes needs injections: A is *dominated* by B, `A ≼ B`, when
there is an injection from A into B. Domination is reflexive and
transitive, and the Cantor–Schröder–Bernstein theorem says it is
antisymmetric up to equipotence: injections both ways give a bijection.

```g17 import=Grace.Cumulus.Cardinal.Dominance
theorem schroeder_bernstein (A B : Set)
  requires hAB : A ≼ B
  requires hBA : B ≼ A
  shows A ≃ B
proof
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBA
  witness bernsteinMap(f, g, A, B)
  constructor
  . exact bernsteinMap.injective with hf, hg
  . exact bernsteinMap.surjective with hf, hg
```

The bijection is built explicitly. Start from the points of A outside the
image of g, and close under g ∘ f to get a chain. `bernsteinMap` sends a
point on the chain by f and a point off the chain back by the inverse of g.
The library's name for the theorem is `Equipotent.of_mutual_dominance`, and
its proof is the one above. It uses no choice.

![A partial order drawn as points joined by upward lines; a chain c₀, c₁, c₂, c₃ climbs the middle in teal inside a yellow band labelled C, continues upward in dots, and is bounded by a red point m at the top with nothing above it, over the statement every chain has an upper bound ⇒ a maximal m exists](images/book/ch10-settheory.svg "Zorn's lemma. If every chain in a partial order has an upper bound, some element m is maximal, with nothing above it.")

Cantor's theorem says that the power set is strictly bigger:

```g17 import=Grace.Cumulus.Cardinal.Dominance
theorem powerset.strictly_larger (A : Set)
  shows A ≼ 𝒫(A) ∧ ¬(𝒫(A) ≼ A)
proof
  exact ⟨Dominated.powerset at A, Cantor.powerset_not_dominated at A⟩
```

The first half sends x to {x}. The second is the diagonal argument: an
injection g from 𝒫(A) into A would put g(D) in D exactly when it is not, for
D the set of points g sends outside their own preimage. So the ranks of the
hierarchy grow in size without bound, and there is no largest cardinal.

*Try it.* Hartogs' theorem says that for every set A there is an ordinal
that does not inject into A (`Hartogs.theorem`). Read its statement and
compare it with Cantor's theorem. One is a fact about power sets, the other
about ordinals, and neither uses Choice.

## Zorn's lemma and the well-ordering theorem

The axiom of Choice enters Cumulus through choice functions on subsets. Its
most used consequence is Zorn's lemma: if every chain in a partially ordered
set has an upper bound, there is a maximal element. In
`Grace.Cumulus.Set.Order` the hypothesis is a predicate:

```g17 fragment
predicate Chain (A r C : Set) :=
  (C ⊆ A) ∧ (∀ x ∈ C, ∀ y ∈ C, Comparable(r, x, y))
predicate Maximal (A r m : Set) :=
  m ∈ A ∧ (∀ x ∈ A, relates(r, m, x) → x = m)
predicate ZornCondition (A r : Set) :=
  IsPartialOrder(A, r) ∧
  (∀ C, Chain(A, r, C) → ∃ u, UpperBound(A, r, C, u))
```

The empty chain is a chain, so the condition includes that A is nonempty.
The library's proof is short, because Hartogs' theorem does the work:

```g17 import=Grace.Cumulus.Set.Zorn
theorem zorn (A r : Set)
  requires zorn : ZornCondition(A, r)
  shows ∃ m, Maximal(A, r, m)
proof
  obtain ⟨c, choice⟩ := SubsetChoice.exists at A
  by_contra none
  have noMaximal : NoMaximal(A, r)
    intros x hx maximal
    apply none
    witness x
    exact maximal
  have ordinal := hartogsBound.ordinal at A
  have injection := zornSequence.injective with *
  exact hartogsBound.no_injection with injection
```

Suppose there is no maximal element. Then every chain has a strict upper
bound, and a choice function c picks one. Transfinite recursion along the
Hartogs ordinal of A builds a strictly increasing sequence, which is an
injection from that ordinal into A, and Hartogs' theorem says there is none.
The library's name is `Zorn.theorem`, and `Zorn.above` gives a maximal
element above any given one.

The well-ordering theorem has the same proof shape, with an enumeration of
A in place of the increasing sequence:

```g17 import=Grace.Cumulus.Set.WellOrdering
theorem well_ordered (A : Set)
  shows ∃ r, WellOrder(A, r)
proof
  exact WellOrder.exists at A
```

Zorn's lemma is how the algebra of [chapter 13](math-groups.md) gets its
maximal ideals (`MaximalIdeal.exists`). It is also how
[chapter 20](math-logic.md) gets nonprincipal ultrafilters.

## Axiom audits

Grace17 checks under three foundations: ZF, ZFC, and ZFG, which adds a
global choice selector and is what the Workbench uses. A theorem checked
under ZFG may still have a proof that uses no choice at all, and the *axiom
audit* says which. It lists every axiom a proof uses, directly or through
the theorems and definitions it depends on, with one dependency path to
each. So it answers the question this chapter raises: which theorems of
this book need Choice?

In the Workbench, hover over a theorem name for its axiom counts and Choice
status, or use the **Axioms** action beside QED when a proof is complete.
From the command line:

```sh
g17 axiom-audit lib/Grace/Cumulus/Set/Zorn.g17 \
  --theorem Grace.Cumulus.Set.Zorn.Zorn.theorem
```

and `g17 check --json --audit` audits every theorem of a file in one run. An
audit reports what the recorded proof used. It does not say that Choice is
necessary, only whether this proof needed it.

For the theorems of this chapter, the audits say:

| Theorem | Uses Choice? |
|---|---|
| `Ordinal.natural`, `Ordinal.trichotomy` | no |
| `ordinalAdd.not_commutative` | no |
| `CumulativeUniverse.eq_Universe` | no: ZF, Foundation among its axioms |
| `Equipotent.of_mutual_dominance` | no |
| `Cantor.powerset_not_dominated`, `Hartogs.theorem` | no |
| `Zorn.theorem`, `WellOrder.exists` | yes |
| `MaximalIdeal.exists` (chapter 13) | yes, through Zorn |

Most of this book is ZF. The group theory through Lagrange's and Sylow's
theorems, the cardinal arithmetic, and the real analysis of chapters 5 and
6 up to derivatives and the intermediate value theorem are checked under ZF
alone. Choice enters at a few named points: maximal ideals, the
nonprincipal ultrafilters of chapter 20, and well-orderings of arbitrary
sets. The audit finds every one of them.

*Try it.* Audit `lagrange` from chapter 13 and `MaximalIdeal.exists`, and
compare the paths the two reports give. Then audit your own
`schroeder_bernstein` above. Expect no Choice in it; check the report
before relying on that.

## Exercises

```g17 import=Grace.Cumulus.Cardinal.Dominance exercise
theorem exercise.dominated_chain (A B C : Set)
  requires hAB : A ≼ B
  requires hBC : B ≼ C
  shows A ≼ C
proof
  sorry
```

```g17 import=Grace.Cumulus.Cardinal.Dominance exercise
theorem exercise.powerset_twice (A : Set)
  shows A ≼ 𝒫(𝒫(A))
proof
  sorry
```

```g17 import=Grace.Cumulus.Set.Ordinal exercise
theorem exercise.member_subset (α : Ordinal) (β : Set)
  requires hβ : β ∈ α
  shows β ⊆ α
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Cardinal.Dominance
theorem solution.dominated_chain (A B C : Set)
  requires hAB : A ≼ B
  requires hBC : B ≼ C
  shows A ≼ C
proof
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  witness compose(g, f, A, B, C)
  exact compose.injective with hf, hg
```

The composite of injections is an injection. The library has this as
`Dominated.transitive`.

```g17 import=Grace.Cumulus.Cardinal.Dominance
theorem solution.powerset_twice (A : Set)
  shows A ≼ 𝒫(𝒫(A))
proof
  have once := Dominated.powerset at A
  have twice := Dominated.powerset at 𝒫(A)
  exact Dominated.transitive with once, twice
```

```g17 import=Grace.Cumulus.Set.Ordinal
theorem solution.member_subset (α : Ordinal) (β : Set)
  requires hβ : β ∈ α
  shows β ⊆ α
proof
  have transitive := Ordinal.transitive with *
  exact transitive with β, hβ
```

An ordinal is transitive, so its members are subsets.

Previous: [Linear Algebra](math-linear.md). Next: [Topology](math-topology.md).
