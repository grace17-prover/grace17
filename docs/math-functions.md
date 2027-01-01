# Functions and cardinality

*Chapter 7 of [Mathematics in Grace17](mathematics.md).*

In set theory a function is its graph: a set of ordered pairs, one pair for
each point of its domain. Grace17 takes this definition literally, and the
library gives functions the vocabulary a mathematician expects: application
`f(x)`, lambdas, composition `g ∘ f`, injections, surjections, images, and
preimages. The second half of the chapter uses them to compare the sizes of
sets, the subject Cantor founded.

## Functions are sets of pairs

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
notation stands for, so its lemmas are the ones to search for.

*Try it.* Replace the proof with `exact?`. The suggestion names
`FunctionBetween.apply_closed`; it also spells out the parameters with
`at f, A, B, x`, which the two facts already determine, so the shorter line
above is enough.

## Lambdas

`(x ∈ A ↦ e)` is the function on `A` that sends `x` to `e`, written as on
paper. `typecheck` proves that a lambda is a function into a set that
contains all its values, and `simp` applies a lambda to a point of its
domain:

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
everything this chapter proves about functions applies to it.

*Try it.* Change `3` to `4` in `successor.value`. `simp` still applies the
lambda, and reports the goal it could not close: `2 + 1 = 4`.

## Composition

For `f : A → B` and `g : B → C`, the composite `g ∘ f` is a function from
`A` to `C`, and `(g ∘ f)(x) = g(f(x))` at each `x ∈ A`:

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Set.Function.Composite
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

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Set.Function.Composite
theorem composite.as_lambda (f g A B C : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  shows g ∘ f = (x ∈ A ↦ g(f(x)))
proof
  have composed : g ∘ f : A → C by typecheck
  ext x
  exact composite.apply with *
```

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

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Set.Function.Composite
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
undoes `f`; nothing is required of `g` beyond that:

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Set.Function.Composite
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

The last line is the calculation `x = g(f(x)) = g(f(y)) = y`: it rewrites
`x` and `y` by their left-inverse equations, and then `f(x)` by `f(y)`.

For a concrete function, the cancellation law is arithmetic:

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat,Grace.Cumulus.Set.Function.Composite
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
The library states surjectivity on the graph, so taking a surjection apart
gives, for each `y ∈ B`, a point `x ∈ A` with `relates(f, x, y)`, that is
`(x, y) ∈ f`. `FunctionBetween.apply_value` turns that into `f(x) = y`.
The successor function on ℕ is injective but not onto, because no natural
number is sent to `0`:

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat,Grace.Cumulus.Set.Function.Composite
theorem successor.not_onto
  shows ¬((n ∈ ℕ ↦ n + 1) : ℕ ↠ ℕ)
proof
  intro onto
  obtain ⟨function, every⟩ := onto
  obtain ⟨m, mN, related⟩ := every with 0, (by typecheck)
  have value := FunctionBetween.apply_value with function, mN, related
  arith
```

`apply_value` gives `(n ∈ ℕ ↦ n + 1)(m) = 0`, and `have` states it with
the lambda already applied, `value : m + 1 = 0`, from which `arith` finds
the contradiction.

*Try it.* Change `0` to `5` in the second `obtain`. The proof now fails at
the last step, `arith found no linear arithmetic contradiction`, because
`m = 4` is a preimage of `5`.

A composite of surjections is a surjection. On paper: given `z ∈ C`, pick
`y ∈ B` with `g(y) = z` and `x ∈ A` with `f(x) = y`; then
`(g ∘ f)(x) = z`. In Grace17 the same steps pass through the graph form:

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Set.Function.Composite
theorem surjective.compose (f g A B C : Set)
  requires hf : f : A ↠ B
  requires hg : g : B ↠ C
  shows g ∘ f : A ↠ C
proof
  obtain ⟨fFunction, fOnto⟩ := hf
  obtain ⟨gFunction, gOnto⟩ := hg
  have composed : g ∘ f : A → C by typecheck
  refine ⟨composed, ?_⟩
  intros z hz
  obtain ⟨y, hy, yz⟩ := gOnto with z, hz
  obtain ⟨x, hx, xy⟩ := fOnto with y, hy
  have fx := FunctionBetween.apply_value with fFunction, hx, xy
  have gy := FunctionBetween.apply_value with gFunction, hy, yz
  have related := FunctionBetween.relates_apply with composed, hx
  have value := composite.apply with fFunction, gFunction, hx
  rw [value, fx, gy] at related
  exact ⟨x, hx, related⟩
```

`related` starts as `relates(g ∘ f, x, (g ∘ f)(x))`, and the three
rewrites turn its last entry into `g(f(x))`, then `g(y)`, then `z`.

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

A set-builder such as `D` is written as a definition for now. I make it
`private`: it is scaffolding for this proof, not part of what the module
exports.

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Set.Function.Composite,Grace.Cumulus.Cardinal
private def diagonal (f A : Set) : Set := { x ∈ A | x ∉ f(x) }

theorem cantor (f A : Set)
  shows ¬(f : A ↠ 𝒫(A))
proof
  intro onto
  obtain ⟨function, every⟩ := onto
  have inPower : diagonal(f, A) ∈ 𝒫(A)
    apply powerset.membership_iff.backward
    intros x hx
    obtain ⟨xA, _⟩ := hx
    exact xA
  obtain ⟨d, dA, related⟩ := every with diagonal(f, A), inPower
  have value := FunctionBetween.apply_value with function, dA, related
  by_cases inside : d ∈ diagonal(f, A)
  . have outside := inside
    obtain ⟨_, notIn⟩ := outside
    rw value at notIn
    exact notIn with inside
  . apply inside
    refine ⟨dA, ?_⟩
    rw value
    exact inside
```

`value` is `f(d) = diagonal(f, A)`. In the first case `d ∈ D`, so by the
definition of `D`, `d ∉ f(d)`, which `rw value` turns into `d ∉ D`. In the
second case `d ∉ D`; to contradict it I show `d ∈ D`, which asks for
`d ∈ A` and `d ∉ f(d)`, and the second is `d ∉ D` after the same rewrite.

*Try it.* Step through the two cases and watch `notIn` and the goal before
and after `rw value`. The library proves the theorem as
`Cantor.no_surjection_onto_powerset`; replace the proof by
`exact Cantor.no_surjection_onto_powerset`.

## Comparing sizes

`A ≼ B` says that `A` injects into `B`, and `A ≃ B` that there is a
bijection between them. The Cantor–Schröder–Bernstein theorem says that two
injections, one each way, give a bijection. Its proof, which builds the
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

A set is countable when it injects into ℕ. The library proves that a
product of countable sets is countable, and that ℚ is countable, as the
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
`Countable(X)` and `X ≼ ℕ` say the same thing in two predicates, so the
proof unpacks the injection and hands it over:

```g17 import=Grace.Cumulus.Cardinal
theorem subsets.uncountable
  shows Uncountable(𝒫(ℕ))
proof
  unfold Uncountable
  intro countable
  obtain ⟨f, injective⟩ := countable
  exact Cantor.powerset_not_dominated at ℕ with ⟨f, injective⟩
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

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Set.Function.Composite exercise
theorem exercise.first_injective (f g A B C : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  requires composed : g ∘ f : A ↪ C
  shows f : A ↪ B
proof
  sorry
```

```g17 import=Grace.Cumulus.Set exercise
theorem exercise.preimage_union (f A Y Z : Set)
  shows functionPreimage(f, A, Y ∪ Z) = functionPreimage(f, A, Y) ∪ functionPreimage(f, A, Z)
proof
  sorry
```

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat,Grace.Cumulus.Set.Function.Composite exercise
theorem exercise.successor_injective
  shows (n ∈ ℕ ↦ n + 1) : ℕ ↪ ℕ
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

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Set.Function.Composite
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

```g17 import=Grace.Cumulus.Set
theorem solution.preimage_union (f A Y Z : Set)
  shows functionPreimage(f, A, Y ∪ Z) = functionPreimage(f, A, Y) ∪ functionPreimage(f, A, Z)
proof
  ext x
  simp
```

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat,Grace.Cumulus.Set.Function.Composite
theorem solution.successor_injective
  shows (n ∈ ℕ ↦ n + 1) : ℕ ↪ ℕ
proof
  apply InjectiveBetween.of_apply
  . typecheck
  intros x hx y hy same
  simp at same
  arith
```

```g17 import=Grace.Cumulus.Cardinal
theorem solution.triples
  shows Countable(ℕ × (ℕ × ℕ))
proof
  have naturals := naturals.countable
  have pairs := Countable.product with naturals, naturals
  exact Countable.product with naturals, pairs
```

Previous: [Sequences and limits](math-limits.md). Next: [Elementary number theory](math-numbers.md).
