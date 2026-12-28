# Functions

In set theory a function is a set of ordered pairs, and Grace17 keeps it
that way: no separate function type stands between you and the
mathematics. This page shows how to state and prove facts about functions
the way you would on paper: `f : A → B`, `f(x)`, `g ∘ f`, injections and
surjections. It also shows how the proof tools let you work with them
without bookkeeping. Every example is checked. The composite and the arrows
live in `Grace.Cumulus.Set.Function.Composite`.

## A function from A to B

`f : A → B` says that `f` is a function from `A` to `B`: a set of pairs
`(x, y)` with `x ∈ A` and `y ∈ B`, exactly one pair for each `x ∈ A`. The
value at `x` is written `f(x)`. Where the typing of `f` and the membership
of `x` are known, the membership of the value is routine, and `typecheck`
supplies it:

```g17
theorem value (f A B x : Set)
  requires hf : f : A → B
  requires hx : x ∈ A
  shows f(x) ∈ B
proof
  typecheck
```

You rarely write even this step. A premise such as `f(x) ∈ B` in a theorem
you apply is discharged on its own when the typings are in context.

## Composition

`g ∘ f` is the composite, written without naming the sets in between. For
`f : A → B` and `g : B → C` it is a function from `A` to `C`, and
`(g ∘ f)(x) = g(f(x))`:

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

The library defines `g ∘ f` as the composition of the graphs over the
domain of `f`, so it needs no carriers. The older `compose(g, f, A, B, C)`,
which names all three sets, has the same value at every `x ∈ A`.

You will seldom cite `composite.apply` at all. The library registers it,
and when a proof step needs `g(f(x))` but you have `(g ∘ f)(x)`, Grace17
reads one as the other (see [Teaching Grace17 a law](#teaching-grace17-a-law)
below).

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

To prove one, give the function and the cancellation to
`InjectiveBetween.of_apply`. Here is the composite of two injections:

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

Look at what is missing. `same` says `(g ∘ f)(x) = (g ∘ f)(y)`, and
cancelling `g` needs `g(a) = g(b)`. No rewrite connects them, because
`(g ∘ f)(x)` is read as `g(f(x))` when the step is matched. The premises
`f(x) ∈ B` and `f(y) ∈ B` of the inner cancellation are not written either:
they follow from the typings.

## A definition by application, as on paper

When a notion is defined by application, a proof about it reads like the
textbook proof. Here is injectivity defined that way, with an arrow of its
own:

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

The proof is the one a mathematician gives: let `x, y ∈ A` with
`g(f(x)) = g(f(y))`; cancel `g`, then cancel `f`. Each line does one thing:

- **`intros x hx y hy same`.** The goal `g ∘ f : A ⇉ C` is a typing fact
  (`g ∘ f` is a function from `A` to `C`) and a statement. `intros` proves
  the typing fact as `typecheck` would and introduces the statement's
  variables and premises.
- **`hf with hx, hy, …`.** A fact with several binders takes its premises in
  one list, in order, across all of them.
- **`hg with same`.** One entry may fill a premise under a later binder: here
  `same` fills `g(a) = g(b)`, and `a` and `b` are read off it as `f(x)` and
  `f(y)`. Their memberships in `B` follow from the typings.

The arrow notation matters. Declaring `Injective` with a mixfix arrow makes
it a typing predicate that `typecheck` can see through, so the instance
`Injective.function` is found wherever a function is needed. The library's
`↪` will move to this definition by application; until then, use
`InjectiveBetween.apply_cancel` and `InjectiveBetween.of_apply` as above.

## Teaching Grace17 a law

`(g ∘ f)(x)` is read as `g(f(x))` because the library declares

```g17 fragment
register unfold composite.apply
```

after proving the law. A construction of your own can do the same. Here
`twice(f)` is `f ∘ f`:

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
compare a fact with what is wanted and they differ, the left side of a
registered law is read as its right side, on either side of the
comparison. The law's premises are discharged from the context, by typing,
and a set that only a premise mentions, such as `A` above, is read off a
fact. I chose this over making the law a default `simp` rule. The law is
used only where a comparison needs it; your goals and facts stay as you
wrote them, and no proof breaks because a rewrite fired somewhere
unexpected.

## Compared with Lean

In Lean, `(g ∘ f) x` is `g (f x)` by definition, so the composite of
injections is the term `fun _ _ h => hf (hg h)`. Grace17 cannot make that
step definitional: a function is a set, and `(g ∘ f)(x) = g(f(x))` holds
only for `x` in the domain. The unfold law and the typing of the context
recover the same reading. The proof is two lines, and each line says what
the mathematics says.
