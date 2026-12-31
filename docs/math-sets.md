# Sets

*Chapter 2 of [Mathematics in Grace17](mathematics.md).*

Everything in Grace17 is a set: numbers, functions, groups, and the sets of
them. This chapter works with sets directly: inclusion, equality, unions and
intersections, families of sets, and power sets.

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

*Try it.* Change the statement to `A ∩ B ⊆ B` and fix the last line of the
proof. Then extend it: state and prove that `A ∩ B ∩ C ⊆ A`.

## Equality by extensionality

Two sets are equal when they have the same elements. `ext x` turns `A = B`
into `x ∈ A ↔ x ∈ B` for an arbitrary `x`. Here is the proof the previous
chapter left unfinished:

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
with `exact?`.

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

Here `hX : X ∈ 𝒫(A)` is used directly as `X ⊆ A`, and `with hX, *` fills the
other premise, `A ⊆ B`, from the hypothesis.

## Nonempty sets

A set is nonempty when it has an element. To prove an existential statement,
give the witness and the proof that it works:

```g17 import=Grace.Cumulus.Set
theorem nonempty.of_element (A x : Set)
  requires member : x ∈ A
  shows Nonempty(A)
proof
  exact ⟨x, member⟩
```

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

Previous: [Statements and proofs](math-statements.md). Next: [The natural numbers](math-nat.md).
