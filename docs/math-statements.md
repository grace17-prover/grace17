# Statements and proofs

*Chapter 1 of [Mathematics in Grace17](mathematics.md).*

This chapter is a brief tour of how mathematics is done in Grace17: how
you state a conjecture, prove it step by step against its goals, and read
what the kernel checked. If you already use a proof assistant such as Lean,
Isabelle or ACL2, the chapter ends with a short comparison of concepts and
techniques to help you get started.

## A first theorem

Here is the transitivity of inclusion, as you would write it on a blackboard:
if every element of A is in B, and every element of B is in C, then every
element of A is in C.

```g17 import=Grace.Cumulus.Set
theorem inclusion.transitive (A B C : Set)
  requires AB : A ⊆ B
  requires BC : B ⊆ C
  shows A ⊆ C
proof
  intros x hx
  have hB := AB with x, hx
  exact BC with x, hB
```

A theorem has three parts. The **binders** `(A B C : Set)` name the objects
it is about. Each **`requires`** line is a hypothesis, here named `AB` and
`BC` so the proof can refer to them. The **`shows`** line is the
conclusion, which the theorem asserts and must be proved under those
hypotheses.

The proof is a sequence of steps, each justified by the rules of
first-order logic from the axioms of set theory, definitions, and theorems
already proved. Each step changes the
**goal**, the statement still to be proved, and the facts available for it:

- `intros x hx` unfolds the goal `A ⊆ C`, which means `∀ x ∈ A, x ∈ C`: it
  introduces an arbitrary `x` and the fact `hx : x ∈ A`, leaving the goal
  `x ∈ C`.
- `have hB := AB with x, hx` applies the hypothesis `AB` to `x` and `hx`,
  giving the fact `hB : x ∈ B`.
- `exact BC with x, hB` applies `BC` the same way and gives exactly the goal,
  so the proof is done.

![Four goal panes stacked top to bottom and joined by arrows labelled with the tactics intros x hx, have hB := AB with x, hx, and exact BC with x, hB; the goal goes from A ⊆ C to x ∈ C while the new facts hx : x ∈ A and hB : x ∈ B appear, and the last pane reads no goals with a check mark](images/book/ch1-statements.svg "The proof of inclusion.transitive, one goal state per step. Each tactic changes the goal and the facts available, until no goal is left.")

*Try it.* Put the cursor on each line of the proof in turn: the goal pane
shows the goal and the facts after that
step, so you can watch the proof move from `A ⊆ C` to `x ∈ C` to nothing
left. Then delete the `have` line and change the last line to
`exact BC with x, hx`. Grace17 answers `hx proves x ∈ A, but application
needs x ∈ B`: the fact you gave and the one `BC` needed at that point.

When the proof is complete, Grace17 builds a proof term from these steps,
and the kernel checks it from the axioms of set theory. The steps themselves
are not trusted: if one of them were wrong, the kernel would reject the
proof. Appendix B, [Axiomatic Foundations and Trust](math-foundations.md),
says exactly what the kernel checks and how you can check it yourself.

## Hypotheses without names

A hypothesis needs a name only when the proof mentions it. When the proof
uses a library theorem whose premises match the hypotheses, `with *` finds
them, and the statement can leave the names out:

```g17 import=Grace.Cumulus.Set
theorem inclusion.transitive' (A B C : Set)
  requires A ⊆ B
  requires B ⊆ C
  shows A ⊆ C
proof
  exact Subset.transitive with *
```

`Subset.transitive` is the library's own version of `inclusion.transitive`. `with
*` fills each of its premises from a fact in context that has exactly that
statement. Cumulus writes its theorems this way: a hypothesis has a name when
the proof uses it, and otherwise the formula speaks for itself.

## The loop: write, check, read the goal

Proving in Grace17 is a loop. Write a step, check the file, read the goal the
step left, and write the next step. In the Workbench the goal pane shows the
goal and the local facts after the step under the cursor. On the command
line, `g17 check --json` reports every step's goals, and `g17 goal` shows the
goals at a position. For a file `Inclusion.g17` holding `inclusion.transitive` in
a module, with line 7 a line of its proof:

```
g17 check --json Inclusion.g17
g17 goal Inclusion.g17 --line 7
```

Write `sorry` for a step you have not done yet. The file still checks, the
theorem is reported as admitted, and the goal at the `sorry` is shown, so you
can work on one part of a proof at a time:

```g17 import=Grace.Cumulus.Set exercise
theorem inclusion.antisymmetric (A B : Set)
  requires A ⊆ B
  requires B ⊆ A
  shows A = B
proof
  ext x
  sorry
```

Here `ext x` turns the equation of sets into `x ∈ A ↔ x ∈ B`, and the goal at
the `sorry` says so. The next chapter finishes this proof; before reading
on, try finishing it yourself in the Workbench, one step at a time, checking
the goal after each.

## Asking for a step

When you do not know the name of the theorem you need, ask. `exact?` searches
the library for a theorem that closes the goal, and `rw?` for an equation
that rewrites it; the Workbench lists what they find, and `g17 suggest` does
the same on the command line:

```
g17 suggest Inclusion.g17 --line 7 --tactic 'exact?'
```

A suggestion is a line you can paste. A finished proof contains no `?` step.
Searching is also a good way to learn the library: put `exact?` on a goal
you can already prove and see which theorems Grace17 offers.

## Coming from Lean, Isabelle or ACL2

If you know Lean, Isabelle or ACL2, much of this chapter will look familiar, and
some of it is familiar in a misleading way. Here is a short table of
correspondences. The middle column is only the nearest analogue; the right
column is what to keep in mind.

| Grace17 | Nearest analogue | Where the analogy breaks |
|---|---|---|
| `requires h : P`, `shows Q` | Isabelle's `assumes` and `shows`; a hypothesis `(h : P)` and the goal in Lean; `(implies P Q)` in an ACL2 `defthm` | |
| `(A B : Set)` | a variable of a type; an untyped variable in ACL2 | `Set` names the one domain of discourse: every object is a set, and there is one sort, with no hierarchy of types or universes. ACL2 also has one untyped domain, but its objects are numbers, symbols and conses, not sets |
| `(x : Integer)` | a typed binder, `(x : ℤ)`; the hypothesis `(integerp x)` in ACL2 | a *soft type*, much as in ACL2: the hypothesis `Integer(x)`, that is `x ∈ ℤ`, about a set `x` |
| `x ∈ A` | `x : A`, or `x ∈ A` for a set `A` | always a proposition about two sets, never a typing judgment |
| `f : A → B` | a function type | the hypothesis that `f` is a set of pairs, a function from `A` to `B` (chapter 2) |
| `T at a, b with p, q` | explicit arguments, `T a b p q` in Lean, `T[of a b, OF p q]` in Isabelle, `:use ((:instance T (a …) (b …)))` in ACL2 | `at` takes the terms, `with` takes the proofs of the premises |
| `with *` | filling each premise by assumption | each premise is filled from a fact in context with that statement |
| `(x ∈ A ↦ e)`, `fun n => e` | a λ-abstraction | a set of pairs, named by a definition from Replacement; β-reduction is a proved equation (chapter 2, Appendix B) |
| `unfold P` | unfolding a definition | a definition is an equation or an equivalence, and opening it is a checked step; nothing is unfolded by conversion |
| `instance` | a type class instance | a checked theorem, registered for the bounded search that `typecheck` and `with *` run |
| `simp`, `ring`, `linarith`, `nlinarith`, `positivity`, `linear_combination`, `exact?` | Lean's tactics of the same names | each builds a derivation that the kernel checks |
| `field` | Lean's `field_simp` | `ring` under another name: it asks for the nonzero facts it needs (chapter 5) |
| `induction n with …` | `induction` in Lean, `induct` in Isabelle; ACL2 often chooses an induction scheme itself | you name the variable and the scheme; Grace17 does not guess an induction |
| `measure μ` after a recursive definition | `termination_by` in Lean, a `termination` proof in Isabelle, `:measure` in ACL2 | the measure is an ordinal, and its decrease is a checked proof obligation (chapter 19) |
| `sorry` | `sorry`; `skip-proofs` in ACL2 | closes the goal by a new, named axiom, which the axiom audit reports |
| `theorem … proof` | `theorem … := by …` in Lean, `lemma … proof … qed` in Isabelle, `defthm` with `:hints` in ACL2 | a proof is not a term of the logic: the logic is first-order set theory, and a proof is a derivation the kernel checks |

Two more differences matter early. Computation is by proved equations:
`compute` evaluates with the defining equations of the definitions
involved, and the kernel checks that evaluation (Appendix B). And a
lambda, a set-builder, or a structure is always an ordinary set, so every
theorem about sets applies to it.

## Exercises

```g17 import=Grace.Cumulus.Set exercise
theorem exercise.subset_self (A : Set)
  shows A ⊆ A
proof
  sorry
```

```g17 import=Grace.Cumulus.Set exercise
theorem exercise.inclusion_chain (A B C D : Set)
  requires A ⊆ B
  requires B ⊆ C
  requires C ⊆ D
  shows A ⊆ D
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Set
theorem solution.subset_self (A : Set)
  shows A ⊆ A
proof
  intros x hx
  exact hx
```

```g17 import=Grace.Cumulus.Set
theorem solution.inclusion_chain (A B C D : Set)
  requires AB : A ⊆ B
  requires BC : B ⊆ C
  requires CD : C ⊆ D
  shows A ⊆ D
proof
  have AC := Subset.transitive with AB, BC
  exact Subset.transitive with AC, CD
```

Previous: [Introduction](math-introduction.md). Next: [Sets and Functions](math-sets.md).
