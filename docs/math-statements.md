# Statements and proofs

*Chapter 1 of [Mathematics in Grace17](mathematics.md).*

For why Grace17 is built on set theory, see the [Introduction](introduction.md).

## A first theorem

Here is the transitivity of inclusion, as I would write it on a blackboard:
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
`BC` so the proof can refer to them. The **`shows`** line is the claim.

The proof is a sequence of steps, one per line. Each step changes the
**goal**, the statement still to be proved, and the facts available for it:

- `intros x hx` unfolds the goal `A ⊆ C`, which means `∀ x ∈ A, x ∈ C`: it
  introduces an arbitrary `x` and the fact `hx : x ∈ A`, leaving the goal
  `x ∈ C`.
- `have hB := AB with x, hx` applies the hypothesis `AB` to `x` and `hx`,
  giving the fact `hB : x ∈ B`.
- `exact BC with x, hB` applies `BC` the same way and gives exactly the goal,
  so the proof is done.

*Try it.* Open the example in the Workbench and put the cursor on each line
of the proof in turn: the goal pane shows the goal and the facts after that
step, so you can watch the proof move from `A ⊆ C` to `x ∈ C` to nothing
left. Then delete the `have` line and change the last line to
`exact BC with x, hx`. Grace17 answers `hx proves x ∈ A, but application
needs x ∈ B`: the fact you gave and the one `BC` needed at that point.

When the proof is complete, Grace17 builds a proof term from these steps,
and the kernel checks it from the axioms of set theory. The steps themselves
are not trusted: if one of them were wrong, the kernel would reject the
proof.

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

`Subset.transitive` is the library's own version of the theorem above. `with
*` fills each of its premises from a fact in context that has exactly that
statement. Cumulus writes its theorems this way: a hypothesis has a name when
the proof uses it, and otherwise the formula speaks for itself.

## The loop: write, check, read the goal

Proving in Grace17 is a loop. Write a step, check the file, read the goal the
step left, and write the next step. In the Workbench the goal pane shows the
goal and the local facts after the step under the cursor. On the command
line, `g17 check --json` reports every step's goals, and `g17 goal` shows the
goals at a position:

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

Next: [Sets](math-sets.md).
