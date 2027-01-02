# Groups and Rings

*Chapter 13 of [Mathematics in Grace17](mathematics.md).*

A group, in set theory, is a set with some structure: a carrier, an
operation, a unit, and an inverse, all of them sets, satisfying the group
laws. Cumulus takes this literally, and then arranges the notation so that a
proof about a group reads as it does on paper: under a hypothesis
`Group(G)`, the product is `a * b`, the inverse is `a⁻¹`, and `(a b : G)`
says that a and b are elements of G. This chapter shows how that works, and
uses it for the first theorems of group theory, Lagrange's theorem and the
first isomorphism theorem, and then for rings, ideals, and quotients. The
fields at the end lead into [chapter 22](math-fields.md).

## A group is a set with structure

`Grace.Cumulus.Algebra.Group.Basic` declares the group structure:

```g17 fragment
structure Group
  | carrier : Set
  | mul : carrier × carrier → carrier
  | one : carrier
  | inv : carrier → carrier
  where
    mul_assoc : ∀ a b c ∈ carrier, mul(mul(a, b), c) = mul(a, mul(b, c))
    one_mul : ∀ a ∈ carrier, mul(one, a) = a
    mul_one : ∀ a ∈ carrier, mul(a, one) = a
    inv_mul : ∀ a ∈ carrier, mul(inv(a), a) = one
    mul_inv : ∀ a ∈ carrier, mul(a, inv(a)) = one
```

A group value G is read back by its projections `G.carrier`, `G.mul`,
`G.one`, and `G.inv`, and `Group(G)` is the predicate that G has this shape
and satisfies the laws. The structure is an ordinary set, a datatype value
holding four sets. The kernel knows nothing about algebra; every law is a
first-order statement about those sets.

## Reading a * b from the hypothesis Group(G)

Writing `call2(G.mul, a, b)` in every proof would be unbearable, and Cumulus
never asks for it. Next to the predicate it declares

```g17 fragment
notation infixl 70 "*" => call2(G.mul, _, _) via hypothesis Group(G) for G.carrier
notation postfix 90 "⁻¹" => apply(G.inv, _) via hypothesis Group(G) for G.carrier
```

and the declaration `via hypothesis` means: wherever a hypothesis `Group(G)`
is in scope and an operand lies in `G.carrier`, `*` is the operation of G.
The hypothesis may be a section hypothesis, a `requires` line, or a fact in
the proof, and goals print the operation back the same way. The binder
`(a b : G)` is membership in the carrier, and `x ∈ G`, `S ⊆ G`, `Finite(G)`,
and `cardinality(G)` read the carrier off the structure variable. On
naturals `*` stays multiplication of naturals, and the operands decide
between the two readings.

In a section with the hypothesis `group : Group(G)`, here is left
cancellation, proved from the laws by rewriting:

```g17 import=Grace.Cumulus.Algebra.Group
section Groups
variable (G : Set)
hypothesis group : Group(G)

theorem cancel_left (a b : G)
  shows a⁻¹ * (a * b) = b
proof
  rw [← mul_assoc, Group.inv_mul, one_mul]
  rfl

theorem socks_and_shoes (a b : G)
  shows (a * b)⁻¹ = b⁻¹ * a⁻¹
proof
  have product : a * b * (b⁻¹ * a⁻¹) = G.one
    rw [mul_assoc, mul_inv_cancel_left, Group.mul_inv]
    rfl
  exact inv_eq_of_mul_eq_one_right with *

end Groups
```

The laws have their standard names, `mul_assoc`, `one_mul`, `mul_one`,
`inv_inv`, and the two inverse laws `Group.inv_mul` and `Group.mul_inv`. In
the first proof, `← mul_assoc` regroups a⁻¹ * (a * b) as (a⁻¹ * a) * b, and
the other two rewrites reduce it to b. The second is the rule for the inverse
of a product: b⁻¹a⁻¹ is a right inverse of ab, and an inverse is unique
(`inv_eq_of_mul_eq_one_right`). `with *` fills in every premise of that
lemma, the group and the memberships of a and b, from the section and the
binders. The membership of a compound term such as `b⁻¹ * a⁻¹` in the
carrier is supplied by the instances `Group.mul_mem` and `Group.inv_mem`.

*Try it.* Put the cursor after each rewrite in `cancel_left` and watch the
goal. Then delete `hypothesis group : Group(G)`: the statement no longer
reads, because nothing in scope says what `*` means on a and b, and Grace17
says so. Finally replace the proof of `socks_and_shoes` with
`group_simp`, the rewrite set of the group laws, and see whether it closes.

## Sections, and what a module exports

The block above opened with three lines that the rest of the book uses
again and again:

```g17 fragment
section Groups
variable (G : Set)
hypothesis group : Group(G)
```

A **section** declares a context once for a family of theorems. Each
`variable` is a parameter of every theorem in it, and each `hypothesis` is a
premise of every theorem in it. A hypothesis is a premise, never an axiom:
nothing is assumed about the universe of sets, and at `end Groups` the
context closes. What remains is what the section proved, with the context
put back into each statement. Outside the section, `socks_and_shoes` is a
theorem about every group:

```g17 fragment
theorem socks_and_shoes (G : Set) (a b : G)
  requires group : Group(G)
  shows (a * b)⁻¹ = b⁻¹ * a⁻¹
```

You apply it as any theorem, and `with *` finds the group and the
memberships in your context. `g17 signature socks_and_shoes` prints the
parameters and premises in the order an `at` list and a `with` list supply
them: the section's first, then the theorem's own. Every theorem of a section
takes every hypothesis of the section, used or not, so Cumulus keeps
weak assumptions in an outer section and stronger ones in a nested section
inside it, and Grace17 warns about a section hypothesis that a proof never
uses. A definition inside a section takes the section's variables as its
leading parameters in the same way.

Sections are how mathematics is written from axioms. The theorems above
never look inside G. A group is a set, a datatype value holding four sets,
but the proofs use only the laws of `Group(G)`, so they hold for every
group however it is built: the integers under addition, the permutations of
a set, the units modulo p. The encoding is there, and the kernel checks
everything down to it, but you never have to see it.

A module can hide its own scaffolding in the same spirit. It exports every
declaration it makes, inside sections included, unless the declaration is
marked `private`:

```g17 fragment
private theorem step (…)      -- this module only
theorem result (…)            -- this module and every importer
local register simp step      -- a simp rule until the end of the section
```

A private theorem is checked like any other, and the exported theorems
that use it keep their proofs, but no importer can name it, and
`g17 search` does not list it. A `local register` makes a rule available
to `simp` or `arith` until the end of its section and never exports it.
So a long argument can keep its lemmas and the rewriting that combines them
to itself and publish only its results, as the Cantor proof of
[chapter 10](math-functions.md) keeps its diagonal set private. In the
other direction, a subject's entry point, such as
`Grace.Cumulus.Algebra.Group`, imports the modules of its area and
re-exports their public names, which is how one import brings the whole of
group theory into scope, and nothing private with it.
[Modules, namespaces, and sections](modules.md) is the full reference,
with namespaces, `open`, and `export open`.

<!-- VERIFY: g17 signature socks_and_shoes on this block (parameter and premise
     order, and whether the binder guards come before `group`); adjust the
     fragment to match. -->

*Try it.* After `end Groups` in the block above, add a theorem with its own
`requires group : Group(G)` that proves `(a * b)⁻¹ = b⁻¹ * a⁻¹` in one line
from `socks_and_shoes`. Then move `hypothesis group` below `cancel_left`,
as a `requires` line of each theorem instead, and see that nothing else
changes.

## Subgroups, cosets, and Lagrange's theorem

`Subgroup(H, G)` says that H is a subset of the carrier of G containing the
unit and closed under the operation and inverses, and the same notation is
declared for it: under `Subgroup(H, G)` a binder `(h : H)` is `h ∈ H`, and
`h * k` is the operation of G. The subgroups every group has are
`Subgroup.whole` and `Subgroup.trivial`, the intersection of two subgroups
is one (`Subgroup.intersection`), and `Subgroup.of_mul_inv` is the one-step
criterion: a nonempty subset closed under x, y ↦ xy⁻¹ is a subgroup.

The left coset of H by g is g • H, the set `leftCoset(G, g, H)`, and two
cosets are equal or disjoint (`leftCoset.eq_or_disjoint`). Membership and
equality of cosets reduce to membership in H:

```g17 import=Grace.Cumulus.Algebra.Group
section Cosets
variable (G H : Set)
hypothesis group : Group(G)
hypothesis subgroup : Subgroup(H, G)

theorem coset.is_subgroup_iff (x : G)
  shows x • H = H ↔ x ∈ H
proof
  exact leftCoset.eq_self_iff with *

theorem coset.same_iff (x y : G)
  shows x • H = y • H ↔ x⁻¹ * y ∈ H
proof
  exact leftCoset.eq_iff with *

end Cosets
```

Every coset has as many elements as H, by translation, and the cosets
partition G. So a finite group has order equal to the number of cosets
times the order of the subgroup. That is Lagrange's theorem, with
`order(G)` the number of elements of G and `index(G, H)` the number of left
cosets:

```g17 import=Grace.Cumulus.Algebra.Group
section Lagrange
variable (G H : Set)
hypothesis group : Group(G)
hypothesis subgroup : Subgroup(H, G)

theorem lagrange.count
  requires finite : Finite(G)
  shows order(G) = index(G, H) * cardinality(H)
proof
  exact lagrange with *

theorem lagrange.divides
  requires finite : Finite(G)
  shows cardinality(H) ∣ order(G)
proof
  exact lagrange.theorem with *

end Lagrange
```

The product in `lagrange.count` is the product of natural numbers, not the
group operation: neither operand lies in G, and the instance `index.nat`
places the index in ℕ. The library's proof of `lagrange` is a calculation
of four steps: the order of G is the size of the union of the cosets, which
is the number of cosets times the common size of each
(`cardinality.big_union_constant`).

![A rounded rectangle labelled G holding twelve points in four tall rounded regions of three points each; the first region, H, is filled in red and the others, g₁H, g₂H and g₃H, are outlined in teal, with dotted lines joining the points row by row; a brace marks |H| beside H, a bracket under the four regions is labelled [G : H], and below it reads |G| = [G : H] · |H| and 12 = 4 · 3](images/book/ch9-groups.svg "Lagrange's theorem. The cosets of H split G into pieces of the same size |H|, so |G| = [G : H] · |H|.")

The first application is to the subgroup generated by one element. Its size
is the order of the element, so the order of every element of a finite
group divides the order of the group (`elementOrder.divides_order`), and
g<sup>order(G)</sup> is the unit (`pow_order_eq_one`). With G the units modulo a
prime p, that is Fermat's little theorem of [chapter 11](math-numbers.md).

*Try it.* In `lagrange.count`, replace `with *` by `with finite` and read
which premises are still missing. Then use `exact?` on a statement of your
own, `elementOrder(G, g) ≤ order(G)` for `(g : G)` in a finite group, and
compare the answer with `elementOrder.le_order`.

## Homomorphisms, kernels, and normal subgroups

A homomorphism `f : G →* H` is a function between the carriers preserving
the operation. The notation is a guard: the hypothesis opens to `Group(G)`,
`Group(H)`, the function, and the law, so it supplies both groups' notation
at once. In `f(a * b) = f(a) * f(b)`, the first `*` is read in G, because a
and b lie there, and the second in H, because f maps into H. The unit and
inverses come for free:

```g17 import=Grace.Cumulus.Algebra.Group
section Homs
variable (f G H : Set)
hypothesis hom : f : G →* H

theorem hom.quotient (a b : G)
  shows f(a * b⁻¹) = f(a) * f(b)⁻¹
proof
  rw [GroupHom.map_mul, GroupHom.map_inv]
  rfl

end Homs
```

The kernel `ker(f)` is the set of elements sent to the unit of H, a function
supplied by the hypothesis. It is a subgroup (`GroupHom.kernel_subgroup`),
and f is injective exactly when its kernel is trivial
(`GroupHom.injective_iff_kernel_trivial`). A subgroup is *normal*,
`NormalSubgroup(N, G)`, when it is closed under conjugation by every element
of G. Kernels are normal, and the library's proof is the computation on
paper, f(gng⁻¹) = f(g) · 1 · f(g)⁻¹ = 1:

```g17 import=Grace.Cumulus.Algebra.Group
section Homs
variable (f G H : Set)
hypothesis hom : f : G →* H

theorem kernel.normal
  shows NormalSubgroup(ker(f), G)
proof
  have group := GroupHom.source with hom
  have target := GroupHom.target with hom
  have subgroup := GroupHom.kernel_subgroup with hom
  apply NormalSubgroup.mk with subgroup
  intros g hg n hn
  obtain ⟨nIn, vn⟩ := kernel.membership.forward with hn
  have vanishes : f(conjugate(G, g, n)) = H.one
    rw [conjugate.value, GroupHom.map_mul, GroupHom.map_mul, GroupHom.map_inv, vn, mul_one, Group.mul_inv]
    rfl
  exact kernel.of_value with (conjugate.mem with *), vanishes

end Homs
```

`conjugate(G, g, n)` is gng⁻¹, and `conjugate.value` unfolds it. The
rewrites apply the homomorphism laws, then f(n) = 1, then the group laws in
H.

## Quotients and the first isomorphism theorem

For a normal subgroup N, the cosets of N form a group, the quotient `G ⧸ N`
(the value `quotientGroup(G, N)`): x • N times y • N is xy • N, which is
well defined exactly because N is normal (`cosetRelation.mul_compatible`).
`quotientGroup.group` says it is a group, and `quotientGroup.mul_class`
computes its operation on classes. A homomorphism f descends to the quotient
by its kernel, and the descended map `inducedMap(f)` is injective. If f is
onto, it is an isomorphism:

```g17 import=Grace.Cumulus.Algebra.Group
section Homs
variable (f G H : Set)
hypothesis hom : f : G →* H

theorem first_isomorphism
  requires onto : SurjectiveBetween(f, G.carrier, H.carrier)
  shows inducedMap(f) : G ⧸ ker(f) ≃* H
proof
  exact GroupHom.first_isomorphism with *

end Homs
```

`f : G ≃* H` is a bijective homomorphism, written as a guard like `→*`.
Without surjectivity, `GroupHom.first_isomorphism_range` identifies
G ⧸ ker(f) with the image of f.

*Try it.* Step into the library's proof of `GroupHom.first_isomorphism`
from the Workbench's library browser, and read how it assembles
`GroupHom.quotient_hom`, `GroupHom.quotient_injective`, and
`GroupHom.quotient_surjective`.

## Rings and ideals

A ring extends two groups, the additive abelian group and the
multiplicative monoid, with the distributive law. Under `Ring(R)`,
`CommRing(R)`, or `Field(R)` the notation is `x + y`, `x * y`, `-x`, and
`x - y`, a binder `(x : R)` is membership in the carrier, and `R[0]`,
`R[1]`, `R[2]` are the ring's own numerals. In a commutative ring the tactic
`ring` proves polynomial identities:

```g17 import=Grace.Cumulus.Algebra.Ring
section Rings
variable (R : Set)
hypothesis ring : CommRing(R)

theorem square_of_sum (x y : R)
  shows (x + y) ^ 2 = x ^ 2 + R[2] * (x * y) + y ^ 2
proof
  ring

end Rings
```

An ideal of R, `Ideal(R, I)`, is a subset containing 0, closed under
addition and negation, and absorbing multiplication by every element of R
on either side. Under `Ideal(R, I)` a binder `(x : I)` is `x ∈ I`, and the
closure facts are instances:

```g17 import=Grace.Cumulus.Algebra.Ring.Ideal
section Ideals
variable (R I : Set)
hypothesis ring : Ring(R)
hypothesis ideal : Ideal(R, I)

theorem ideal.combination (a : R) (x y : I)
  shows a * x + y ∈ I
proof
  have ax : a * x ∈ I := Ideal.mul_left_mem with *
  exact Ideal.add_mem with *

end Ideals
```

An ideal containing 1 is the whole ring (`Ideal.contains_one`), so a
*proper* ideal, `ProperIdeal(R, I)`, is one without 1. A *maximal* ideal,
`MaximalIdeal(R, M)`, is a proper ideal with no proper ideal strictly above
it, and `MaximalIdeal.overideal` says that an ideal above M is M or R.

## Quotient rings and the first isomorphism theorem

The quotient `R ⧸ I` is the ring of classes of the relation x − y ∈ I,
written with the ring as the left operand, as for groups. In a commutative
ring it is a commutative ring (`quotientRing.comm_ring`), and two classes
are equal exactly when the difference of representatives lies in I
(`quotientRing.class_eq_iff`). A ring homomorphism `f : R →+* S` has a
kernel `ker(f)`, an ideal (`ringKernel.ideal`), and the first isomorphism
theorem has the same shape as for groups:

```g17 import=Grace.Cumulus.Algebra.Ring.FirstIsomorphism
section RingHoms
variable (f R S : Set)
hypothesis source : CommRing(R)
hypothesis target : CommRing(S)
hypothesis hom : f : R →+* S

theorem kernel.ideal
  shows Ideal(R, ker(f))
proof
  exact ringKernel.ideal with *

theorem ring.first_isomorphism
  requires onto : SurjectiveBetween(f, R.carrier, S.carrier)
  shows inducedMap(f) : R ⧸ ker(f) ≃+* S
proof
  exact RingHom.first_isomorphism with *

end RingHoms
```

The same spelling `ker(f)` means the group kernel under `f : G →* H` and the
ring kernel under `f : R →+* S`. Each is read off the hypothesis about f.

## Fields

A field is a commutative ring in which 0 ≠ 1 and every nonzero element has
an inverse, `Field(R)`. The bridge between ideals and fields is the
classical one: for an ideal I of a commutative ring, the quotient is a
field exactly when I is maximal. The library states it over the pieces of
the ring as `idealQuotient.is_field_iff_maximal`, in
`Grace.Cumulus.Algebra.Field.Quotient`, and `idealQuotient.field_of_maximal`
gives the quotient field together with an explicit inverse.

Maximal ideals exist in every nontrivial ring (`MaximalIdeal.exists`), and
every proper ideal lies in one (`ProperIdeal.extends_maximal`). Both proofs
use Zorn's lemma, and so the axiom of Choice; [chapter 15](math-settheory.md)
shows how Grace17 reports that. These two facts are what
[chapter 22](math-fields.md) uses to adjoin a root of a polynomial:
K[X] modulo a maximal ideal containing the polynomial is a field in which
the polynomial has a root.

## Exercises

```g17 import=Grace.Cumulus.Algebra.Group exercise
section Groups
variable (G : Set)
hypothesis group : Group(G)

theorem exercise.cancel (a b c : G)
  requires equal : a * b = a * c
  shows b = c
proof
  sorry

end Groups
```

```g17 import=Grace.Cumulus.Algebra.Group exercise
section Homs
variable (f G H : Set)
hypothesis hom : f : G →* H

theorem exercise.hom_conjugate (a b : G)
  shows f(a * b * a⁻¹) = f(a) * f(b) * f(a)⁻¹
proof
  sorry

end Homs
```

```g17 import=Grace.Cumulus.Algebra.Ring.Ideal exercise
section Ideals
variable (R I : Set)
hypothesis ring : Ring(R)
hypothesis ideal : Ideal(R, I)

theorem exercise.two_combination (a b : R) (x y : I)
  shows a * x + b * y ∈ I
proof
  sorry

end Ideals
```

## Solutions

```g17 import=Grace.Cumulus.Algebra.Group
section Groups
variable (G : Set)
hypothesis group : Group(G)

theorem solution.cancel (a b c : G)
  requires equal : a * b = a * c
  shows b = c
proof
  calc
    b = a⁻¹ * (a * b) := by rw inv_mul_cancel_left
    _ = a⁻¹ * (a * c) := by rw equal
    _ = c := by rw inv_mul_cancel_left

end Groups
```

Multiply on the left by a⁻¹. The library has it as `mul_left_cancel`.

```g17 import=Grace.Cumulus.Algebra.Group
section Homs
variable (f G H : Set)
hypothesis hom : f : G →* H

theorem solution.hom_conjugate (a b : G)
  shows f(a * b * a⁻¹) = f(a) * f(b) * f(a)⁻¹
proof
  rw [GroupHom.map_mul, GroupHom.map_mul, GroupHom.map_inv]
  rfl

end Homs
```

```g17 import=Grace.Cumulus.Algebra.Ring.Ideal
section Ideals
variable (R I : Set)
hypothesis ring : Ring(R)
hypothesis ideal : Ideal(R, I)

theorem solution.two_combination (a b : R) (x y : I)
  shows a * x + b * y ∈ I
proof
  have ax : a * x ∈ I := Ideal.mul_left_mem with *
  have bx : b * y ∈ I := Ideal.mul_left_mem with *
  exact Ideal.add_mem with *

end Ideals
```

Previous: [Counting and Combinatorics](math-combinatorics.md). Next: [Linear Algebra](math-linear.md).
