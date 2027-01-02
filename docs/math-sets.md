# Sets and Functions

*Chapter 2 of [Mathematics in Grace17](mathematics.md).*

Everything in Grace17 is a set: numbers, functions, groups, and the sets of
them. This chapter works with sets directly: inclusion, equality, unions and
intersections, families of sets, and power sets. Its second half turns to
functions, which are sets too. A function is its graph, and the library
gives it the vocabulary a mathematician expects: application `f(x)`,
lambdas, composition `g ∘ f`, injections, and surjections.

## Inclusion

`A ⊆ B` means `∀ x ∈ A, x ∈ B`. To prove an inclusion, take an arbitrary
element of `A` and show it is in `B`:

```g17 import=Grace.Cumulus.Set
theorem intersection.inside_left (A B : Set)
  shows A ∩ B ⊆ A
proof
  intros x hx
  obtain ⟨xA, xB⟩ := hx
  exact xA
```

`obtain ⟨xA, xB⟩ := hx` takes `hx : x ∈ A ∩ B` apart. Membership in an
intersection means membership in both sets, and `obtain` reads the
membership law of `∩` to split it into `xA : x ∈ A` and `xB : x ∈ B`.

![Two overlapping circles labelled A and B, with the lens where they overlap filled in yellow and a point x inside it, above the statement A ∩ B ⊆ A](images/book/ch2-sets.svg "The intersection of two sets. A point of A ∩ B is in both A and B, so A ∩ B ⊆ A.")

*Try it.* Change the statement to `A ∩ B ⊆ B` and fix the last line of the
proof. Then extend it: state and prove that `A ∩ B ∩ C ⊆ A`.

## Equality by extensionality

Two sets are equal precisely when they contain the same elements. This is
the Axiom of Extensionality, and the tactic `ext x` applies it: it turns
`A = B` into `x ∈ A ↔ x ∈ B` for an arbitrary `x`. Here is the proof the
previous chapter left unfinished:

```g17 import=Grace.Cumulus.Set
theorem inclusion.antisymmetric (A B : Set)
  requires AB : A ⊆ B
  requires BA : B ⊆ A
  shows A = B
proof
  ext x
  constructor
  . intro xA
    exact AB with x, xA
  . intro xB
    exact BA with x, xB
```

`constructor` splits the equivalence into its two directions, and each
bullet `.` proves one of them.

*Try it.* In the first bullet, use the wrong hypothesis: change
`exact AB with x, xA` to `exact BA with x, xA`. Grace17 answers
`xA proves x ∈ A, but application needs x ∈ B`, because `BA` takes an
element of `B`. Each bullet is checked against its own goal, so the error
points at the direction that went wrong.

For identities between unions, intersections, and differences, `simp` knows
the membership laws and the propositional logic that remains, so the
extensionality proof is often two lines:

```g17 import=Grace.Cumulus.Set
theorem intersection.distributes (A B C : Set)
  shows A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)
proof
  ext x
  simp
```

*Try it.* Replace `simp` with `sorry` and look at the goal after `ext x`:
it is the propositional statement `simp` proved. Then try other identities
the same way, such as `A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`, and see which ones
`simp` proves on its own.

## Unions and cases

An element of `A ∪ B` is in one of the two sets, and `rcases` names the two
cases:

```g17 import=Grace.Cumulus.Set
theorem union.inside (A B C : Set)
  requires AC : A ⊆ C
  requires BC : B ⊆ C
  shows A ∪ B ⊆ C
proof
  intros x hx
  rcases hx with xA | xB
  . exact AC with x, xA
  . exact BC with x, xB
```

## Families of sets

The union of a family `S` of sets, `⋃(S)`, has as elements the elements of
the members of `S`. An element of `⋃(S)` comes with a member of `S` that
contains it, and `obtain` names both:

```g17 import=Grace.Cumulus.Set
theorem family.union_inside (S B : Set)
  requires every : ∀ A ∈ S, A ⊆ B
  shows ⋃(S) ⊆ B
proof
  intros x hx
  obtain ⟨A, AS, xA⟩ := hx
  exact every with A, AS, x, xA
```

*Try it.* State the dual for intersections of families, using the library's
`⋂(S)` and a hypothesis that `S` is nonempty, and search for what you need
with `exact?`. The library defines `⋂(S)` as `{x ∈ ⋃(S) | ∀ A ∈ S, x ∈ A}`,
a subset of the union, because there is no set of everything for the
intersection of the empty family to be. So `⋂(∅) = ∅`
(`familyIntersection.empty`), and the membership law
`x ∈ ⋂(S) ↔ ∀ A ∈ S, x ∈ A` needs `S` nonempty. The library's form of the
dual is `familyIntersection.greatest`.

## Power sets

The power set `𝒫(A)` is the set of subsets of `A`, so `X ∈ 𝒫(A)` is read as
`X ⊆ A`. A larger set has a larger power set:

```g17 import=Grace.Cumulus.Set
theorem powerset.larger (A B : Set)
  requires A ⊆ B
  shows 𝒫(A) ⊆ 𝒫(B)
proof
  intros X hX
  exact Subset.transitive with hX, *
```

Here `hX : X ∈ 𝒫(A)` fills the premise `X ⊆ A` of `Subset.transitive`, and
`with hX, *` fills the other premise, `A ⊆ B`, from the hypothesis. This is
not an unfolding of the definition of `𝒫`. The law
`X ∈ 𝒫(A) ↔ X ⊆ A` is a theorem the library registers as a default rule,
and a fact fills a premise up to such a rule, by a checked step that uses
the law.

## Nonempty sets

A set is nonempty when it has an element: the library defines `Nonempty(A)`
as `∃ x, x ∈ A`. To prove an existential statement, give the witness and the
proof that it works:

```g17 import=Grace.Cumulus.Set
theorem nonempty.of_element (A x : Set)
  requires member : x ∈ A
  shows Nonempty(A)
proof
  exact ⟨x, member⟩
```

## Functions are sets of pairs

In set theory a function is its graph: a set of ordered pairs, one pair for
each point of its domain. Grace17 takes this definition literally.
`f : A → B` says that `f` is a function from `A` to `B`: a set of pairs
`(x, y)` with `x ∈ A` and `y ∈ B`, containing exactly one pair for each
`x ∈ A`. Then `f(x)` is the second entry of that pair, and it lies in `B`:

```g17 import=Grace.Cumulus.Set
theorem apply.closed (f A B x : Set)
  requires function : f : A → B
  requires xA : x ∈ A
  shows f(x) ∈ B
proof
  exact FunctionBetween.apply_closed with function, xA
```

`FunctionBetween` is the library's name for the predicate the arrow
notation stands for, so its lemmas are the ones to search for. The
hypothesis `f : A → B` can also go in the binders, as `(f : A → B)`; the
section *Soft types* at the end of this half explains how.

*Try it.* Replace the proof with `exact?`. The suggestion is the proof as
written, `exact FunctionBetween.apply_closed with function, xA`: the two
facts determine `f`, `A`, `B`, and `x`, so no parameter needs naming.

## Lambdas

`(x ∈ A ↦ e)` is the function on `A` that sends `x` to `e`, written as on
paper. `typecheck` proves that a lambda is a function into a set that
contains all its values, and `simp` applies a lambda to a point of its
domain. The examples of this half of the chapter use the natural numbers
ℕ, with `+` and `*`, which chapter 3 develops; two of them end with
`arith`, which proves linear facts about natural numbers and is described
there.

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat
theorem successor.function
  shows (n ∈ ℕ ↦ n + 1) : ℕ → ℕ
proof
  typecheck

theorem successor.value
  shows (n ∈ ℕ ↦ n + 1)(2) = 3
proof
  simp
```

A lambda is an ordinary set, defined from ZFC's Replacement axiom, so
everything this chapter proves about functions applies to it. Chapter 6
writes sequences as lambdas, in the short form `fun n => …` as well.

*Try it.* Change `3` to `4` in `successor.value`. `simp` still applies the
lambda, and reports the goal it could not close: `2 + 1 = 4`.

## Composition

For `f : A → B` and `g : B → C`, the composite `g ∘ f` is a function from
`A` to `C`, and `(g ∘ f)(x) = g(f(x))` at each `x ∈ A`:

```g17 import=Grace.Cumulus.Set
theorem compose.value (f g A B C x : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  requires hx : x ∈ A
  shows (g ∘ f)(x) = g(f(x))
proof
  exact composite.apply with hf, hg, hx
```

Two functions on the same domain are equal when they agree at every point.
`ext x` reduces an equation between functions to the equation of their
values at an arbitrary `x`, once each side is known to be a function on that
domain; a lambda always is, and `typecheck` shows that `g ∘ f` is:

```g17 import=Grace.Cumulus.Set
theorem composite.as_lambda (f g A B C : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  shows g ∘ f = (x ∈ A ↦ g(f(x)))
proof
  have composed : g ∘ f : A → C by typecheck
  ext x
  simp
```

After `ext x` the goal is `(g ∘ f)(x) = g(f(x))`, with the lambda on the
right already applied, and `simp` closes it with `composite.apply`, which
the library registers as a default rule of `simp`.

*Try it.* Delete the `have composed` line. `ext x` no longer sees an
equation between two functions on `A`, so it falls back to extensionality
for sets and asks for `x ∈ g ∘ f ↔ x ∈ (x ∈ A ↦ g(f(x)))`: a statement
about pairs, not values.

## Injections

`f : A ↪ B` says that `f` is an injection from `A` to `B`: a function that
never sends two points to the same value. The library proves injectivity
from cancellation, `InjectiveBetween.of_apply`, and uses it by cancelling,
`InjectiveBetween.apply_cancel`. With these two, the proof that a composite
of injections is an injection reads as on paper: if `g(f(x)) = g(f(y))`,
then `f(x) = f(y)` because `g` is injective, and `x = y` because `f` is.

```g17 import=Grace.Cumulus.Set
theorem injective.compose (f g A B C : Set)
  requires hf : f : A ↪ B
  requires hg : g : B ↪ C
  shows g ∘ f : A ↪ C
proof
  apply InjectiveBetween.of_apply
  . typecheck
  intros x hx y hy same
  have inner := InjectiveBetween.apply_cancel with hg, same
  exact InjectiveBetween.apply_cancel with hf, hx, hy, inner
```

`apply InjectiveBetween.of_apply` leaves two goals: that `g ∘ f` is a
function from `A` to `C`, which `typecheck` proves from the two injections,
and the cancellation law. `same` is `(g ∘ f)(x) = (g ∘ f)(y)`, and the
library has registered `composite.apply` so that a lemma applied to it
reads it as `g(f(x)) = g(f(y))`. The library has this theorem as
`composite.injective`.

*Try it.* Delete the line `. typecheck`. Then `intros` meets the first goal
and says so: `intros reached FunctionBetween(composite(g, f), A, C) before
it could introduce x`.

A function with a left inverse is injective. The hypothesis says that `g`
undoes `f`; nothing is required of `g` beyond that. On paper: if
`f(x) = f(y)`, then `x = g(f(x)) = g(f(y)) = y`.

```g17 import=Grace.Cumulus.Set
theorem injective.of_left_inverse (f g A B : Set)
  requires hf : f : A → B
  requires left : ∀ x ∈ A, g(f(x)) = x
  shows f : A ↪ B
proof
  apply InjectiveBetween.of_apply with hf
  intros x hx y hy same
  have gx := left with x, hx
  have gy := left with y, hy
  rw [← gx, ← gy, same]
```

`rw` rewrites the goal with equations, in the order listed, and `←`
rewrites an equation from right to left. The last line is the calculation
on paper: it rewrites `x` and `y` by their left-inverse equations, and then
`f(x)` by `f(y)`.

For a concrete function, the cancellation law is arithmetic: `2x = 2y`
gives `x = y`.

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat
theorem double.injective
  shows (n ∈ ℕ ↦ 2 * n) : ℕ ↪ ℕ
proof
  apply InjectiveBetween.of_apply
  . typecheck
  intros x hx y hy same
  simp at same
  arith
```

`simp at same` applies the lambda on both sides, leaving `2 * x = 2 * y`,
and `arith` concludes `x = y`.

## Surjections

`f : A ↠ B` says that `f` is a surjection: every point of `B` is a value.
`SurjectiveBetween.apply` takes a surjection apart: for `y ∈ B` it gives a
point `x ∈ A` with `f(x) = y`. `SurjectiveBetween.of_apply` goes the other
way, from a function `f : A → B` and that property for every `y ∈ B`.
The successor function on ℕ is injective but not onto, because no natural
number is sent to `0`:

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat
theorem successor.not_onto
  shows ¬((n ∈ ℕ ↦ n + 1) : ℕ ↠ ℕ)
proof
  intro onto
  have zero : 0 ∈ ℕ by typecheck
  obtain ⟨m, mN, value⟩ := SurjectiveBetween.apply with onto, zero
  simp at value
  arith
```

`value` is `(k ∈ ℕ ↦ k + 1)(m) = 0`, as the goal pane prints it, with
the bound variable renamed; `simp at value` applies the lambda,
leaving `m + 1 = 0`, from which `arith` finds the contradiction.

*Try it.* Change `0` to `5` in `zero`. The proof now fails at the last
step, `arith found no linear arithmetic contradiction`, because `m = 4` is
a preimage of `5`.

A composite of surjections is a surjection. On paper: given `z ∈ C`, pick
`y ∈ B` with `g(y) = z` and `x ∈ A` with `f(x) = y`; then
`(g ∘ f)(x) = z`. In Grace17 the steps are the same:

```g17 import=Grace.Cumulus.Set
theorem surjective.compose (f g A B C : Set)
  requires hf : f : A ↠ B
  requires hg : g : B ↠ C
  shows g ∘ f : A ↠ C
proof
  apply SurjectiveBetween.of_apply
  . typecheck
  intros z hz
  obtain ⟨y, hy, gy⟩ := SurjectiveBetween.apply with hg, hz
  obtain ⟨x, hx, fx⟩ := SurjectiveBetween.apply with hf, hy
  witness x
  refine ⟨hx, ?_⟩
  rw [composite.apply with *, fx, gy]
```

`witness x` answers the existential goal with the point `x`, and
`refine ⟨hx, ?_⟩` supplies `x ∈ A` and leaves the rest as the goal,
`(g ∘ f)(x) = z`. The three rewrites turn its left side into `g(f(x))`,
then `g(y)`, then `z`. The library has this theorem as
`composite.surjective`, and `exact?` finds it.

## Soft types

On paper, "let `f : A → B`" and "let `f` be a function from `A` to `B`" say
the same thing, and in Grace17 they are the same thing. A binder whose type
is not `Set` is a **soft type**: it names an arbitrary set and assumes a
formula about it. `(n : Nat)` assumes `Nat(n)`, that is `n ∈ ℕ`;
`(x : Integer)` assumes `Integer(x)`; and `(f : A → B)` assumes
`FunctionBetween(f, A, B)`, the formula this chapter has been writing as
`f : A → B`. `Set` is the one binder that assumes nothing. It names the
domain of discourse, the sets themselves, and does not claim that there is
a set of all sets. So `apply.closed` can take its function in the binders:

```g17 import=Grace.Cumulus.Set
theorem apply.closed' (A B x : Set) (f : A → B)
  requires x ∈ A
  shows f(x) ∈ B
proof
  exact FunctionBetween.apply_closed with *
```

The binder adds the hypothesis `f : A → B` without a name, and `with *`
finds it as it finds any other.

Because a soft type is a formula about a set, it is not a type in the sense
of Lean or Isabelle/HOL, where every term has one type fixed when it is
written. One set can satisfy many soft types at once. An injection
`f : A ↪ B` is also a function `f : A → B` (the library's
`InjectiveBetween.function`), and a function `f : A → B` whose values
all lie in `C` is also a function `f : A → C`
(`FunctionBetween.codomain_of_values`): the same set of pairs, with no
coercion between the two. And a soft type
can be proved, assumed, or negated like any formula. `successor.not_onto`
above proves `¬((n ∈ ℕ ↦ n + 1) : ℕ ↠ ℕ)`, a statement that a typing
judgment has no way to express.

A soft type creates obligations. When you apply a theorem, each soft-typed
binder becomes a fact to establish about the argument you supply, just as
a `requires` line does. Grace17 looks for it first among the facts in
context, and then with a soft-type inference engine called Tau. Tau knows
the checked theorems whose statements have the shape of typing rules, such
as `P(x) → Q(x)` ("every injection is a function"),
`P(x) → Q(y) → R(f(x, y))` ("a composite of functions is a function"), and
`Q(c)` for a constant `c`, and it answers a question by chaining them.
`typecheck` asks Tau to prove the goal, and `with *` asks the library's
registered instances and then Tau for each premise it fills. This is how
`typecheck` proved `g ∘ f : A → C` from two injections in
`injective.compose`: `InjectiveBetween.function` twice, then the instance
`composite.function`. The search is bounded and knows only rules of these
shapes, so it can fail on a fact that is true. Then you prove the fact
yourself, with a `have`, and it is in context for the step that needs it.
A proof about `√(4 * x)` in
[The real numbers and inequalities](math-reals.md) does this for the fact
that `4 * x` is in the domain of `√`.

You declare a soft type of your own as a `predicate` with one parameter.
A set `T` is *transitive* when its elements are also its subsets, and the
union of two transitive sets is transitive: an element of `S ∪ T` lies in
one of them, is a subset of it, and so is a subset of the union.

```g17 import=Grace.Cumulus.Set
predicate TransitiveSet (T : Set) := ∀ x ∈ T, x ⊆ T

theorem TransitiveSet.union (S T : TransitiveSet)
  shows TransitiveSet(S ∪ T)
proof
  have hS : TransitiveSet(S) by assumption
  have hT : TransitiveSet(T) by assumption
  unfold TransitiveSet at hS
  unfold TransitiveSet at hT
  unfold TransitiveSet
  intros x hx
  rcases hx with xS | xT
  . have inside := hS with x, xS
    exact union2.subset_of_subset_left with inside
  . have inside := hT with x, xT
    exact union2.subset_of_subset_right with inside

theorem TransitiveSet.union_three (A B C : TransitiveSet)
  shows TransitiveSet(A ∪ B ∪ C)
proof
  typecheck
```

The binders `(S T : TransitiveSet)` assume `TransitiveSet(S)` and
`TransitiveSet(T)`, and `by assumption` gives those hypotheses names, so
that the proof can unfold them. Once checked, `TransitiveSet.union` is a
typing rule, because its statement has the shape
`P(x) → Q(y) → R(f(x, y))`. It needs no registration: Tau consults every
checked theorem of the current module and of the modules it imports. So
`typecheck` proves `TransitiveSet.union_three` by using the rule twice.
A typing rule belongs beside the predicate or function it is about, so that
every module which sees one sees the other. The library's version of this
predicate is `Transitive`, the first step to the ordinals of [Ordinals,
Cardinals, and Choice](math-settheory.md).

A parameter of a predicate can itself have a soft type, and then the
predicate includes it: `Prime` is declared with `(p : Nat)`, so `Prime(p)`
says that `p` is a natural number as well as prime, and a proved
`Prime(p)` supplies `Nat(p)`.

None of this inference is trusted. Tau, the instance search, and
`typecheck` build proofs, and the kernel checks each one; the kernel itself
never sees a type, only the hypotheses `FunctionBetween(f, A, B)` and
`TransitiveSet(S)` of a first-order statement about sets. A defect in
inference could reject a good proof or give an unhelpful message, but it
could not make a false typing claim pass. Appendix B,
[Axiomatic Foundations and Trust](math-foundations.md), lists what the
kernel trusts.

*Try it.* In `TransitiveSet.union_three`, change the binders to
`(A B : TransitiveSet) (C : Set)`. `typecheck` now fails, because nothing
says `C` is transitive. Then add `requires TransitiveSet(C)` and it
succeeds again: a `requires` line and a soft-typed binder give Tau the same
fact.

Chapter 10 returns to functions to compare the sizes of sets: images and
preimages, Cantor's theorem, and countability.

## Exercises

```g17 import=Grace.Cumulus.Set exercise
theorem exercise.union_commutes (A B : Set)
  shows A ∪ B = B ∪ A
proof
  sorry
```

```g17 import=Grace.Cumulus.Set exercise
theorem exercise.inside_union (A S : Set)
  requires member : A ∈ S
  shows A ⊆ ⋃(S)
proof
  sorry
```

```g17 import=Grace.Cumulus.Set exercise
theorem exercise.intersection_inside (A B C : Set)
  requires A ⊆ C
  shows A ∩ B ⊆ C
proof
  sorry
```

```g17 import=Grace.Cumulus.Set exercise
theorem exercise.first_injective (f g A B C : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  requires composed : g ∘ f : A ↪ C
  shows f : A ↪ B
proof
  sorry
```

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat exercise
theorem exercise.successor_injective
  shows (n ∈ ℕ ↦ n + 1) : ℕ ↪ ℕ
proof
  sorry
```

```g17 import=Grace.Cumulus.Set exercise
predicate TransitiveSet (T : Set) := ∀ x ∈ T, x ⊆ T

theorem exercise.transitive_intersection (S T : TransitiveSet)
  shows TransitiveSet(S ∩ T)
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Set
theorem solution.union_commutes (A B : Set)
  shows A ∪ B = B ∪ A
proof
  ext x
  simp
```

```g17 import=Grace.Cumulus.Set
theorem solution.inside_union (A S : Set)
  requires member : A ∈ S
  shows A ⊆ ⋃(S)
proof
  intros x xA
  exact ⟨A, member, xA⟩
```

The witness `A`, the fact that it is a member of `S`, and the fact that `x`
is in it make up exactly what membership in `⋃(S)` asks for. The library
has this theorem too; `exact?` finds it, and the whole proof is then
`exact union.subset_of_member with *`.

```g17 import=Grace.Cumulus.Set
theorem solution.intersection_inside (A B C : Set)
  requires AC : A ⊆ C
  shows A ∩ B ⊆ C
proof
  intros x hx
  obtain ⟨xA, xB⟩ := hx
  exact AC with x, xA
```

```g17 import=Grace.Cumulus.Set
theorem solution.first_injective (f g A B C : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  requires composed : g ∘ f : A ↪ C
  shows f : A ↪ B
proof
  apply InjectiveBetween.of_apply with hf
  intros x hx y hy same
  have values : (g ∘ f)(x) = (g ∘ f)(y)
    rw [(composite.apply with hf, hg, hx), (composite.apply with hf, hg, hy), same]
  exact InjectiveBetween.apply_cancel with composed, hx, hy, values
```

If `f(x) = f(y)` then `g(f(x)) = g(f(y))`, which is
`(g ∘ f)(x) = (g ∘ f)(y)`, and `g ∘ f` cancels. The parentheses around each
rule in the `rw` list keep the commas of its `with` list apart from the
commas of the list.

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat
theorem solution.successor_injective
  shows (n ∈ ℕ ↦ n + 1) : ℕ ↪ ℕ
proof
  apply InjectiveBetween.of_apply
  . typecheck
  intros x hx y hy same
  simp at same
  arith
```

```g17 import=Grace.Cumulus.Set
predicate TransitiveSet (T : Set) := ∀ x ∈ T, x ⊆ T

theorem solution.transitive_intersection (S T : TransitiveSet)
  shows TransitiveSet(S ∩ T)
proof
  have hS : TransitiveSet(S) by assumption
  have hT : TransitiveSet(T) by assumption
  unfold TransitiveSet at hS
  unfold TransitiveSet at hT
  unfold TransitiveSet
  intros x hx
  obtain ⟨xS, xT⟩ := hx
  have insideS := hS with x, xS
  have insideT := hT with x, xT
  intros y hy
  have yS := insideS with y, hy
  have yT := insideT with y, hy
  exact ⟨yS, yT⟩
```

An element `x` of `S ∩ T` is a subset of `S` and of `T`, so each of its
elements `y` is in both. Once this theorem is checked it is a typing rule,
like `TransitiveSet.union`; in a module with both, `typecheck` proves
`TransitiveSet(A ∩ (B ∪ C))` from three transitive sets.

Previous: [Statements and proofs](math-statements.md). Next: [The natural numbers](math-nat.md).
