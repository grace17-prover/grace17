# Cardinality

*Chapter 10 of [Mathematics in Grace17](mathematics.md).*

Chapter 2 introduced functions as sets of pairs, with lambdas, composition,
injections, and surjections. This chapter uses them to compare the sizes of
sets, the subject Cantor founded: images and preimages, Cantor's theorem
that no set maps onto its power set, injections as a comparison of size,
and countability.

## Images and preimages

The image of `A` under `f : A → B` is `functionImage(f, A, B)`, the set of
values `f(x)` for `x ∈ A`; the preimage of `Y` is `functionPreimage(f, A,
Y)`, the set of `x ∈ A` with `f(x) ∈ Y`. Each is a set-builder, and `simp`
knows its membership law, so the identities between them are proved by
extensionality as in chapter 2:

```g17 import=Grace.Cumulus.Set
theorem preimage.intersection (f A Y Z : Set)
  shows functionPreimage(f, A, Y ∩ Z) = functionPreimage(f, A, Y) ∩ functionPreimage(f, A, Z)
proof
  ext x
  simp
```

```g17 import=Grace.Cumulus.Set
theorem image.value (f A B x : Set)
  requires hf : f : A → B
  requires hx : x ∈ A
  shows f(x) ∈ functionImage(f, A, B)
proof
  exact functionImage.value with hf, hx
```

*Try it.* Images do not commute with intersections in general. Search the
library with `g17 search 'name:functionImage'` and find the inclusion that
does hold, and the hypothesis under which it is an equality.

## Cantor's theorem

No function from a set onto its power set exists. Given `f : A → 𝒫(A)`,
the diagonal set `D = {x ∈ A | x ∉ f(x)}` differs from every `f(x)` at the
point `x` itself. If `f` were onto, `D = f(d)` for some `d`, and then
`d ∈ D` exactly when `d ∉ D`.

![A grid of 0s and 1s with rows f(0) to f(5) and columns 0 to 5; the diagonal entries are on red squares, and below the grid a row D in yellow boxes holds the flipped diagonal 1 0 1 0 0 1, beside the note D ≠ f(n) at n](images/book/ch7-functions.svg "Cantor's diagonal argument. Row f(n) records which elements belong to f(n), and flipping the diagonal gives a set D that differs from every f(n) at n.")

The proof names `D` by a definition, `diagonal`, so that its statements
can mention it. The definition is marked `private`: it is scaffolding for
this proof, not part of what the module exports. A set-builder can also be
written inline, in a statement or a proof, and Grace17 then lifts it to a
definition of its own (Appendix B explains how); the name keeps this proof
readable.

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Cardinal
private def diagonal (f A : Set) : Set := { x ∈ A | x ∉ f(x) }

theorem cantor (f A : Set)
  shows ¬(f : A ↠ 𝒫(A))
proof
  intro onto
  have inPower : diagonal(f, A) ∈ 𝒫(A)
    apply powerset.membership_iff.backward
    intros x hx
    obtain ⟨xA, _⟩ := hx
    exact xA
  obtain ⟨d, dA, value⟩ := SurjectiveBetween.apply with onto, inPower
  by_cases inside : d ∈ diagonal(f, A)
  . obtain ⟨_, notIn⟩ := inside
    rw value at notIn
    exact notIn with inside
  . apply inside
    refine ⟨dA, ?_⟩
    rw value
    exact inside
```

`value` is `f(d) = diagonal(f, A)`. In the first case `d ∈ D`, so by the
definition of `D`, `d ∉ f(d)`, which `rw value` turns into `d ∉ D`.
`obtain` takes `inside` apart and keeps it, so the last line can still use
it. In the
second case `d ∉ D`; to contradict it the proof shows `d ∈ D`, which asks for
`d ∈ A` and `d ∉ f(d)`, and the second is `d ∉ D` after the same rewrite.

*Try it.* Step through the two cases and watch `notIn` and the goal before
and after `rw value`. The library proves the theorem as
`Cantor.no_surjection_onto_powerset`; replace the proof by
`exact Cantor.no_surjection_onto_powerset`.

## Comparing sizes

Two sets have the same size when there is a bijection between them, and A
is at most as large as B when A injects into B. Cantor's insight was that
this comparison needs no numbers: it is a comparison of sets by functions,
and it works the same for finite and infinite sets. Cumulus defines the
notions exactly that way, in `Grace.Cumulus.Cardinal`, with the injections
and bijections of chapter 2 (`InjectiveBetween`, `BijectiveBetween`):

```g17 fragment
-- A and B are equipotent: some f is a bijection from A onto B.
predicate Equipotent (A B : Set) := ∃ f, BijectiveBetween(f, A, B)
notation infix 50 "≃" => Equipotent

-- A is dominated by B: some f is an injection from A into B.
predicate Dominated (A B : Set) := ∃ f, InjectiveBetween(f, A, B)
notation infix 50 "≼" => Dominated

-- Finite: equipotent with a natural number n = {0, …, n − 1}.
predicate HasCardinality (A n : Set) := Nat(n) ∧ A ≃ n
predicate Finite (A : Set) := ∃ n, HasCardinality(A, n)
predicate Infinite (A : Set) := ¬Finite(A)

-- Countable: injects into ℕ, so finite sets count as countable too.
predicate Countable (A : Set) := ∃ f, InjectiveBetween(f, A, ℕ)
predicate Uncountable (A : Set) := ¬Countable(A)
```

These are predicates on sets, and nothing more: there is no separate type
of cardinal numbers behind them. A natural number is itself a set, the von
Neumann numeral n = {0, 1, …, n − 1}, so "A has n elements" is literally
`A ≃ n`. Domination `≼` is reflexive and transitive, and the next
theorem shows that it is antisymmetric up to `≃`, without Choice.

The Cantor–Schröder–Bernstein theorem says that two injections, one each
way, give a bijection. Its proof, which builds the
bijection from the chains of the two injections, is in the library, and a
reader uses it by name:

```g17 import=Grace.Cumulus.Cardinal
theorem schroeder_bernstein (A B : Set)
  requires AB : A ≼ B
  requires BA : B ≼ A
  shows A ≃ B
proof
  exact Equipotent.of_mutual_dominance with AB, BA
```

By the definition above, a set is countable when it injects into ℕ. The
library proves that a product of countable sets is countable, and that ℚ is countable, as the
image of the countable set of fraction representatives:

```g17 import=Grace.Cumulus.Cardinal,Grace.Cumulus.Rat.Countable
theorem pairs.countable
  shows Countable(ℕ × ℕ)
proof
  have naturals := naturals.countable
  exact Countable.product with naturals, naturals

theorem rational_pairs.countable
  shows Countable(ℚ × ℚ)
proof
  have rationals := rationals.countable
  exact Countable.product with rationals, rationals
```

The power set of ℕ is not countable. This is the other form of Cantor's
theorem, `Cantor.powerset_not_dominated`: 𝒫(A) never injects into `A`.
`Countable(X)` and `X ≼ ℕ` are two names for one statement, as the
definitions show. `Countable` names the
special case that comes up most, and `≼` is the general comparison.
`Countable.dominated` passes from the first to the second
(`Countable.iff_dominated` states both directions):

```g17 import=Grace.Cumulus.Cardinal
theorem subsets.uncountable
  shows Uncountable(𝒫(ℕ))
proof
  unfold Uncountable
  intro countable
  exact Cantor.powerset_not_dominated with (Countable.dominated with countable)
```

The real numbers are uncountable too. The library proves it as
`reals.uncountable` by injecting 𝒫(ℕ) into ℝ:

```g17 import=Grace.Cumulus.Real.Uncountable.Final
theorem reals.not_countable
  shows ¬Countable(ℝ)
proof
  exact reals.uncountable
```

*Try it.* Prove `Countable(ℕ × ℕ × ℕ)`, reading the product as
`ℕ × (ℕ × ℕ)`. Then use `Countable.subset` (find its statement with
`g17 declaration Countable.subset`) to show that every subset of ℚ is
countable.

## Exercises

```g17 import=Grace.Cumulus.Set exercise
theorem exercise.preimage_union (f A Y Z : Set)
  shows functionPreimage(f, A, Y ∪ Z) = functionPreimage(f, A, Y) ∪ functionPreimage(f, A, Z)
proof
  sorry
```

```g17 import=Grace.Cumulus.Cardinal exercise
theorem exercise.triples
  shows Countable(ℕ × (ℕ × ℕ))
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Set
theorem solution.preimage_union (f A Y Z : Set)
  shows functionPreimage(f, A, Y ∪ Z) = functionPreimage(f, A, Y) ∪ functionPreimage(f, A, Z)
proof
  ext x
  simp
```

```g17 import=Grace.Cumulus.Cardinal
theorem solution.triples
  shows Countable(ℕ × (ℕ × ℕ))
proof
  have naturals := naturals.countable
  have pairs := Countable.product with naturals, naturals
  exact Countable.product with naturals, pairs
```

Previous: [Geometry](math-geometry.md). Next: [Elementary number theory](math-numbers.md).
