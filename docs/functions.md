# Functions

In set theory a function is a set of ordered pairs, and I kept it that way
in Grace17: there is no separate function type between you and the
mathematics. This page shows how to state and prove facts about functions as
you would on paper, with `f : A → B`, `f(x)`, `g ∘ f`, injections, and
surjections, and how the proof tools keep the bookkeeping out of your way.
Every example on the page is checked. The composite and the arrows are in
`Grace.Cumulus.Set.Function.Composite`.

## A function from A to B

`f : A → B` says that `f` is a function from `A` to `B`: a set of pairs
`(x, y)` with `x ∈ A` and `y ∈ B`, with exactly one pair for each `x ∈ A`.
Its value at `x` is `f(x)`. Once you know `f : A → B` and `x ∈ A`, the fact
`f(x) ∈ B` is routine, and `typecheck` supplies it:

```g17
theorem value (f A B x : Set)
  requires hf : f : A → B
  requires hx : x ∈ A
  shows f(x) ∈ B
proof
  typecheck
```

Usually you do not even write that step: when a theorem you apply needs
`f(x) ∈ B`, Grace17 discharges it from the typings in context.

## Composition

`g ∘ f` is the composite, and you write it without naming the sets in
between. For `f : A → B` and `g : B → C` it is a function from `A` to `C`,
and `(g ∘ f)(x) = g(f(x))`:

```g17
theorem composed.value (f g A B C x : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  requires hx : x ∈ A
  shows (g ∘ f)(x) = g(f(x))
proof
  exact composite.apply with hf, hg, hx

theorem composed.typed (f g A B C : Set)
  requires hf : f : A → B
  requires hg : g : B → C
  shows g ∘ f : A → C
proof
  typecheck
```

I defined `g ∘ f` as the composition of the graphs over the domain of `f`,
so it needs no carriers. It has the same values as the older
`compose(g, f, A, B, C)`, which names all three sets.

In practice you will seldom cite `composite.apply`. It is registered as an
unfold law, so wherever a step needs `g(f(x))` and you have `(g ∘ f)(x)`,
Grace17 reads one as the other. [Teaching Grace17 a law](#teaching-grace17-a-law)
below explains how.

## Injections, surjections, bijections

Three arrows name the special kinds of function:

| Written | Means |
|---|---|
| `f : A ↪ B` | an injection: `f(x) = f(y)` only when `x = y` |
| `f : A ↠ B` | a surjection: every `y ∈ B` is some `f(x)` |
| `f : A ⤖ B` | a bijection: both |

To use an injection, cancel it:

```g17
theorem cancel (f A B x y : Set)
  requires hf : f : A ↪ B
  requires hx : x ∈ A
  requires hy : y ∈ A
  requires same : f(x) = f(y)
  shows x = y
proof
  exact InjectiveBetween.apply_cancel with hf, hx, hy, same
```

To prove that a function is injective, give `InjectiveBetween.of_apply`
the function and its cancellation. Here is the composite of two
injections:

```g17
theorem composite.injective_again (f g A B C : Set)
  requires hf : f : A ↪ B
  requires hg : g : B ↪ C
  shows g ∘ f : A ↪ C
proof
  have cancel : ∀ x ∈ A, ∀ y ∈ A, (g ∘ f)(x) = (g ∘ f)(y) → x = y
    intros x hx y hy same
    exact InjectiveBetween.apply_cancel with hf, hx, hy, (InjectiveBetween.apply_cancel with hg, same)
  exact InjectiveBetween.of_apply with (composite.function with *), cancel
```

Notice what the proof does not say. `same` is `(g ∘ f)(x) = (g ∘ f)(y)`,
while cancelling `g` needs `g(a) = g(b)`, yet no rewrite connects them:
`(g ∘ f)(x)` is read as `g(f(x))` when the step is matched. Nor does the
inner cancellation mention `f(x) ∈ B` and `f(y) ∈ B`; they follow from the
typings.

## A definition by application, as on paper

Proofs read best when a notion is defined by application, the way a
textbook defines it. Here is injectivity defined that way, with an arrow of
its own:

```g17
predicate Injective (f A B : Set) := FunctionBetween(f, A, B) ∧ (∀ x ∈ A, ∀ y ∈ A, f(x) = f(y) → x = y)
notation mixfix "_ : _ ⇉ _" => Injective

instance Injective.function (f A B : Set)
  requires injective : f : A ⇉ B
  shows f : A → B
proof
  exact injective.left

theorem Injective.composite (f g A B C : Set)
  requires hf : f : A ⇉ B
  requires hg : g : B ⇉ C
  shows g ∘ f : A ⇉ C
proof
  intros x hx y hy same
  exact hf with hx, hy, (hg with same)
```

This is the proof a mathematician gives: let `x, y ∈ A` with
`g(f(x)) = g(f(y))`; cancel `g`, then cancel `f`. Each line does one
thing:

- **`intros x hx y hy same`.** The goal `g ∘ f : A ⇉ C` has two parts: that
  `g ∘ f` is a function from `A` to `C`, and that it cancels. `intros`
  proves the first as `typecheck` would and introduces the variables and
  premises of the second.
- **`hf with hx, hy, …`.** A fact with several binders takes all its
  premises in one list, in order.
- **`hg with same`.** An entry can fill a premise under a later binder:
  `same` fills `g(a) = g(b)`, which fixes `a` and `b` as `f(x)` and `f(y)`.
  Their memberships in `B` follow from the typings.

The arrow is not decoration. A predicate written with a mixfix arrow is
treated as a typing, like `f : A → B`, so `typecheck` uses the instance
`Injective.function` wherever it needs `f` to be a function. The library's
own `↪` is still defined through the pairs of `f` rather than by
application. I will move it to the definition above; until then, use
`InjectiveBetween.apply_cancel` and `InjectiveBetween.of_apply` as in the
previous section.

## Teaching Grace17 a law

`(g ∘ f)(x)` is read as `g(f(x))` because the library declares

```g17 fragment
register unfold composite.apply
```

right after proving the law. A construction of your own can do the same.
Here `twice(f)` is `f ∘ f`:

```g17
def twice (f : Set) : Set := f ∘ f

theorem twice.apply (f A x : Set)
  requires hf : f : A → A
  requires hx : x ∈ A
  shows twice(f)(x) = f(f(x))
proof
  unfold twice
  exact composite.apply with hf, hf, hx

register unfold twice.apply

theorem twice.stays (f A x : Set)
  requires hf : f : A → A
  requires hx : x ∈ A
  requires inside : f(f(x)) ∈ A
  shows twice(f)(x) ∈ A
proof
  exact inside
```

An unfold law is an equation whose left side is an application, under
whatever premises it needs. When `exact`, `have`, `with`, or `change`
compares a fact with what is wanted and finds them different, it reads the
left side of a registered law as its right side, on either side of the
comparison. The law's premises are discharged from the context by typing,
and a set that only a premise mentions, such as `A` above, is read off a
fact.

I chose this over making such laws default `simp` rules. A law is used only
where a comparison needs it, so your goals and facts stay as you wrote them,
and no proof breaks because a rewrite fired somewhere you did not expect.
The [notation guide](notation.md#registrations) lists the other
registrations.

## Compared with Lean

In Lean, `(g ∘ f) x` is `g (f x)` by definition, so the composite of two
injections is injective by the term `fun _ _ h => hf (hg h)`. Grace17
cannot make that step definitional: a function is a set, and
`(g ∘ f)(x) = g(f(x))` holds only for `x` in the domain. The unfold law and
the typings in context give back the same reading. The proof is two lines,
and each says what the mathematics says.

For how typings such as `f : A → B` work in general, see
[Types and instances](types.md); for the tactics used here, the
[tactic reference](tactics.md).
