# Logic and Model Theory

*Chapter 20 of [Mathematics in Grace17](mathematics.md).*

Model theory studies mathematical structures through the sentences they
satisfy. It is the part of logic where a set-theoretic foundation pays off
most directly: a formula is a set, built by a datatype; a structure is a set,
a universe with its operations and relations; and satisfaction is a set too,
the set of assignments under which a formula holds. Nothing in this chapter
needs a second universe of syntax or a reflection principle. The library
defines first-order logic inside ZFC and proves its classical theorems there:
Łoś's theorem, compactness, Löwenheim–Skolem, the back-and-forth method, and
the existence of nonstandard models of arithmetic. The chapter ends with the
question a set theorist asks of every one of them: which need the axiom of
Choice?

## Terms and formulas as data

A signature names the symbols a language may use, each with its arity:

```g17 fragment
structure Signature
  | funs rels : Set
  | funArity : funs → ℕ
  | relArity : rels → ℕ
```

Terms and formulas are datatypes. Variables are named by natural numbers,
`Term.var(i)` being vᵢ, and a term applies a function symbol to an argument
list, built from `nil` and `cons` in the same datatype:

```g17 fragment
datatype Term
  | var(index : Set)
  | app(symbol : Set, args : self)
  | nil
  | cons(head tail : self)

datatype Formula
  | eq(left right : Set)
  | rel(symbol args : Set)
  | neg(body : self)
  | conj(left right : self)
  | ex(variable : Set, body : self)
```

Formulas are built from equations and relation atoms with ¬, ∧, and ∃, so
every induction on a formula has five cases. The other connectives are
abbreviations in `Grace.Cumulus.Logic.Syntax`: `disj(φ, ψ)` is
¬(¬φ ∧ ¬ψ), `imp(φ, ψ)` is ¬(φ ∧ ¬ψ), `all(x, φ)` is ¬∃x ¬φ, and
`allBelow(n, φ)` closes φ under ∀v₀ … ∀vₙ₋₁.

The datatype holds every formula of every language. The formulas of a
particular signature `L` form a set, `formulas(L)`, built in stages as the
lists over a set are, and the sentences are the formulas with no free
variables, `sentences(L)`. The free variables are computed by structural
recursion, `freeVars(φ)`, with the ∃ case removing its variable. Here is
the sentence ∀v₀ (v₀ = v₀), which the library calls `verum`:

```g17 import=Grace.Cumulus.Logic.Syntax
theorem truth.sentence (L : Set)
  shows verum ∈ sentences(L)
proof
  have zeroNat : 0 ∈ ℕ by typecheck
  have variable := terms.var at L, 0 with zeroNat
  have equation := formulas.eq with variable, variable
  have formula := formulas.all_iff.backward with ⟨zeroNat, equation⟩
  unfold verum
  apply sentences.membership.backward
  refine ⟨formula, ?_⟩
  rw [freeVars.all, freeVars, termVars]
  ext y
  simp
```

The proof is the one on paper: v₀ is a term, v₀ = v₀ an atomic formula,
its universal closure a formula, and the free variables of the closure are
{0} ∖ {0} = ∅. The `rw` computes them: `freeVars.all` says that ∀ removes
its variable, and the equations of `freeVars` and `termVars` do the rest.

*Try it.* Step onto `ext y` and read the goal: it is the computed set of
free variables, equated with ∅. Then change `all_iff` to `ex_iff` and
`verum` to `Formula.ex(0, Formula.eq(Term.var(0), Term.var(0)))`, and adapt
the proof to the existential sentence.

## Structures

An `L`-structure is a nonempty universe with an operation for each function
symbol and a relation for each relation symbol, of the right arities.
Tuples are lists, so an n-ary operation is a function
`tuples(M, n) → M`:

```g17 fragment
structure Structure (L : Signature)
  | universe func rel : Set
  where
    nonempty : Nonempty(universe)
    funcTyped : ∀ f ∈ L.funs,
      func(f) : tuples(universe, L.funArity(f)) → universe
    relTyped : ∀ r ∈ L.rels, rel(r) ⊆ tuples(universe, L.relArity(r))
```

`Structure(M, L)` says that `M` is an `L`-structure. The concrete
signatures of the library number their symbols. The signature of orders,
`orderSignature`, has one binary relation symbol `0`, and
`orderStructure(A, lt)` makes a strict order `lt` on `A` into a structure;
the signature of rings, `ringSignature`, has the symbols 0, 1, +, ·, −
numbered 0 to 4, and `ringStructure(R)` reads a ring of Cumulus as a
structure. So (ℚ, <) is `orderStructure(ℚ, rationalLess)`, an ordinary set.

## Satisfaction

Tarski defined truth by recursion on formulas. Grace17 predicates do not
recurse, so the library follows Tarski's original form of the definition:
`satisfies(M, φ)` is the *set* of assignments under which φ holds, defined
by structural recursion, each connective an operation on sets of
assignments.

```g17 fragment
def satisfies (M : Set) (φ : Formula) -> Set
  | M, Formula.eq(t, u) => equalizer(M, t, u)
  | M, Formula.rel(r, args) => relationHolds(M, r, args)
  | M, Formula.neg(ψ) => assignments(M) ∖ satisfies(M, ψ)
  | M, Formula.conj(ψ, χ) => satisfies(M, ψ) ∩ satisfies(M, χ)
  | M, Formula.ex(x, ψ) => projection(M, x, satisfies(M, ψ))
```

Negation is complement, conjunction intersection, and ∃x projection along
x. An assignment is a function ℕ → M, one value for each variable, and
`assign(s, x, a)` is `s` with `x` sent to `a`. Then `M ⊨ φ[s]` is written as
on paper: it is notation, declared in `Grace.Cumulus.Logic.Semantics`, for
the predicate `Satisfies(M, φ, s)`, which says `s ∈ satisfies(M, φ)`.

Tarski's clauses are theorems. Conjunction, for example, is membership in
an intersection:

```g17 import=Grace.Cumulus.Logic.Semantics
theorem tarski.conj (M φ ψ s : Set)
  shows M ⊨ Formula.conj(φ, ψ)[s] ↔ M ⊨ φ[s] ∧ M ⊨ ψ[s]
proof
  unfold Satisfies
  rw satisfies
  simp
```

`unfold Satisfies` exposes the membership `s ∈ satisfies(M, …)`, `rw
satisfies` applies the recursion equation for `conj`, and `simp` knows what
it means to lie in an intersection. The derived connectives follow from the
clauses for the primitive ones. Implication is a negated conjunction, and
its clause comes from two uses of the negation clause
`Satisfies.neg_iff`:

```g17 import=Grace.Cumulus.Logic.Semantics
theorem tarski.imp (M φ ψ s : Set)
  requires assignment : s ∈ assignments(M)
  shows M ⊨ imp(φ, ψ)[s] ↔ (M ⊨ φ[s] → M ⊨ ψ[s])
proof
  unfold imp
  have outer := Satisfies.neg_iff at M, Formula.conj(φ, Formula.neg(ψ)), s with assignment
  have right := Satisfies.neg_iff at M, ψ, s with assignment
  rw [outer, Satisfies.conj_iff, right]
  tauto
```

The negation clause needs `s` to be an assignment: the complement is taken
in `assignments(M)`. After the rewrites the goal is
¬(A ∧ ¬B) ↔ (A → B), a tautology.

*Try it.* Delete the `requires assignment` line. The two `have` lines can no
longer supply the premise of `Satisfies.neg_iff`, and Grace17 reports the
missing fact. Then state and prove the clause for `disj(φ, ψ)`; the library
has it as `Satisfies.disj_iff`.

The ∃ clause, `Satisfies.ex_iff`, is the one that reads like the textbook:

```text
theorem Satisfies.ex_iff (M x φ s : Set)
  requires assignment : s ∈ assignments(M)
  shows M ⊨ Formula.ex(x, φ)[s] ↔
    (∃ a ∈ Structure.universe(M), M ⊨ φ[assign(s, x, a)])
```

Satisfaction depends only on the free variables, `Satisfies.coincidence`,
proved by induction on φ. For a sentence, then, one assignment is as good as
another.

## Sentences, theories, and models

`M ⊨ σ` says that σ holds under every assignment, `Models(M, σ)`; for a
sentence it is the same as holding under any one assignment,
`Models.sentence_iff`. A theory is a set of sentences, `Theory(L, T)`, and
the vocabulary of the subject is a handful of predicates in
`Grace.Cumulus.Logic.Semantics`:

```g17 fragment
predicate ModelOf (L M T : Set) := Structure(M, L) ∧ (∀ σ ∈ T, M ⊨ σ)
predicate Satisfiable (L T : Set) := ∃ M, ModelOf(L, M, T)
predicate FinitelySatisfiable (L T : Set) :=
  ∀ Δ, Δ ⊆ T → Finite(Δ) → Satisfiable(L, Δ)
predicate Entails (L T σ : Set) := ∀ M, ModelOf(L, M, T) → M ⊨ σ
predicate Complete (L T : Set) :=
  Theory(L, T) ∧ Satisfiable(L, T) ∧
  (∀ σ ∈ sentences(L), Entails(L, T, σ) ∨ Entails(L, T, Formula.neg(σ)))
```

Semantic consequence is quantification over all structures, and the proofs
about it read as on paper. A theory entails its own members:

```g17 import=Grace.Cumulus.Logic.Semantics
theorem entails.member (L T σ : Set)
  requires member : σ ∈ T
  shows Entails(L, T, σ)
proof
  intros M model
  obtain ⟨structure, every⟩ := model
  exact every with σ, member
```

A larger theory entails more, `Entails.mono`, and T ⊨ σ exactly when
T ∪ {¬σ} has no model, `Entails.iff_unsatisfiable`. The theory of a
structure, `theoryOf(L, M)`, is the set of sentences true
in it, and it is complete: every sentence or its negation holds in `M`
(`theoryOf.complete`).

## Elementary equivalence

Two structures are elementarily equivalent when they satisfy the same
sentences. The library defines it as an equation of sets,
`theoryOf(L, M) = theoryOf(L, N)`, so its laws are the laws of equality:

```g17 import=Grace.Cumulus.Logic.Semantics
theorem equivalent.transitive (L M N P : Set)
  requires first : ElementarilyEquivalent(L, M, N)
  requires second : ElementarilyEquivalent(L, N, P)
  shows ElementarilyEquivalent(L, M, P)
proof
  unfold ElementarilyEquivalent at first
  unfold ElementarilyEquivalent at second
  unfold ElementarilyEquivalent
  rw [first, second]
```

`ElementarilyEquivalent.iff` states it the usual way, σ by σ. Isomorphic
structures are elementarily equivalent; in `Grace.Cumulus.Logic.Morphisms`
an isomorphism is an elementary embedding (by induction on formulas, with
surjectivity for the ∃ step), and an elementary embedding preserves
sentences:

```g17 import=Grace.Cumulus.Logic.Morphisms
theorem isomorphic.equivalent (L M N : Set)
  requires isomorphic : Isomorphic(L, M, N)
  shows ElementarilyEquivalent(L, M, N)
proof
  obtain ⟨h, iso⟩ := isomorphic
  have elementary := Isomorphism.elementary with iso
  exact ElementaryEmbedding.elementarily_equivalent with elementary
```

The converse fails, and the rest of the chapter is largely about how badly.

## Back and forth: (ℚ, <) ≡ (ℝ, <)

The rationals are countable and the reals are not, so they are not
isomorphic. Yet no first-order sentence about the order tells them apart.
The argument has three steps, each a theorem of the library.

First, Cantor's back-and-forth: any two countable dense linear orders
without endpoints are isomorphic (`Cantor.back_and_forth`, in
`Grace.Cumulus.Order.BackAndForth`). The proof enumerates both orders and
builds finite partial isomorphisms, alternately adding the next point of
one side and a partner for the next point of the other. The partner is
the candidate of least index in the right cut, so the recursion needs no
choices. Second, the Łoś–Vaught test: a satisfiable theory in a countable
signature, with no finite models and categorical in ℵ₀, is complete
(`LosVaught.test`). The six axioms of dense linear orders without
endpoints, `dloAxioms`, pass it:

```g17 import=Grace.Cumulus.Logic.DenseOrders
theorem dense_orders.complete
  requires countable : CountableSignature(orderSignature)
  shows Complete(orderSignature, dloAxioms)
proof
  have satisfiable : Satisfiable(orderSignature, dloAxioms) :=
    ⟨orderStructure(ℚ, rationalLess), rationals.dlo_model⟩
  exact LosVaught.test with countable, dloAxioms.theory, satisfiable,
    dloAxioms.no_finite_models, dloAxioms.countably_categorical
```

ℚ is a model, so the theory is satisfiable, and the last line passes the
five hypotheses of the test. I have left the countability of the signature
as a hypothesis. The library's `dloAxioms.complete` proves it, since the
signature has no function symbols and one relation symbol, from a lemma
`orderSignature.parts` that computes the pieces of the signature. That lemma
is `private` in the module: it is scaffolding for the module's own proofs,
and what the module exports are the statements a reader wants, such as
`dloAxioms.complete` itself. A module you write can keep its helpers private
the same way.

Third, a complete theory has elementarily equivalent models
(`Complete.iff_equivalent_models`), and ℚ and ℝ are both models:

```g17 import=Grace.Cumulus.Logic.DenseOrders
theorem rationals_reals.equivalent
  shows ElementarilyEquivalent(orderSignature,
    orderStructure(ℚ, rationalLess), orderStructure(ℝ, realLess))
proof
  have satisfiable : Satisfiable(orderSignature, dloAxioms) :=
    ⟨orderStructure(ℚ, rationalLess), rationals.dlo_model⟩
  have models := (Complete.iff_equivalent_models with dloAxioms.theory, satisfiable).forward
    with dloAxioms.complete
  exact models with orderStructure(ℚ, rationalLess), orderStructure(ℝ, realLess),
    rationals.dlo_model, reals.dlo_model
```

*Try it.* Replace `reals.dlo_model` with `rationals.dlo_model` in the last
line and read what Grace17 reports: the model fact no longer matches the
structure named before it. Then look up `dloAxioms.models_iff`, which
connects the six sentences to the order-theoretic predicate
`DenseWithoutEndpoints(A, lt)`.

## Löwenheim–Skolem

The completeness proof above passed through countable models, and they come
from the downward Löwenheim–Skolem theorem: in a countable signature, every
countable set of elements lies in a countable elementary substructure.

```text
theorem LowenheimSkolem.downward (L N A : Set)
  requires countable : CountableSignature(L)
  requires structure : Structure(N, L)
  requires sub : A ⊆ Structure.universe(N)
  requires small : Countable(A)
  shows ∃ M, ElementarySubstructure(L, M, N) ∧ A ⊆ Structure.universe(M) ∧
    Countable(Structure.universe(M))
```

The library's proof is the textbook's Skolem hull. The syntax of a countable
signature is countable (`formulas.countable`, by explicit codes into ℕ). A
choice function answers every query "is there a b with N ⊨ φ[s, x ↦ b]?",
and closing A under the answers and the operations, ω times, gives a set
that passes the Tarski–Vaught test (`TarskiVaught.test`). Applied to the
empty set, it gives `LowenheimSkolem.countable_model`: a satisfiable theory
in a countable signature has a countable model. So the first-order theory of
ℝ as an ordered field has a countable model, a fact with the flavour of
Skolem's paradox and no paradox in it.

## Ultrafilters

The remaining theorems are built from ultrafilters. A filter on a set I is a
family of subsets closed under finite intersections and supersets, holding I
and not ∅; an ultrafilter decides every subset, containing it or its
complement:

```g17 fragment
predicate Ultrafilter (I U : Set) :=
  Filter(I, U) ∧ (∀ A ∈ 𝒫(I), A ∈ U ∨ (I ∖ A) ∈ U)
```

An ultrafilter is a way of saying "almost every index": a property holds
almost everywhere when the set where it holds is in U. It cannot hold both
almost everywhere and almost nowhere:

```g17 import=Grace.Cumulus.Set.Filter
theorem ultrafilter.complement (I U A : Set)
  requires ultra : Ultrafilter(I, U)
  requires sub : A ⊆ I
  shows (I ∖ A) ∈ U ↔ A ∉ U
proof
  obtain ⟨filter, decides⟩ := ultra
  obtain ⟨family, whole, proper, meets, upward⟩ := filter
  constructor
  . intros outside inside
    have both := meets with A, inside, I ∖ A, outside
    have empty : A ∩ (I ∖ A) = ∅
      ext y
      simp
    rw empty at both
    exact proper with both
  . intro absent
    have choice := decides with A, (powerset.membership_iff.backward with sub)
    cases choice with inside | outside
    . exfalso
      exact absent with inside
    . exact outside
```

The principal ultrafilters, the sets containing a fixed index, are dull.
The interesting ones are nonprincipal, and on an infinite set they contain
every cofinite set (`Nonprincipal.cofinite`). Their existence,
`Nonprincipal.exists`, is the ultrafilter lemma: extend the filter of
cofinite sets to a maximal filter by Zorn's lemma. No one has ever written
a nonprincipal ultrafilter down, and in ZF alone one cannot prove that one
exists.

## Ultraproducts and Łoś's theorem

Given a family of `L`-structures `Ms` indexed by I and an ultrafilter U on
I, the ultraproduct ∏ Ms / U is the product of the universes, with two
elements identified when they agree at almost every index. Operations act
on representatives index by index, and a relation holds of classes when it
holds at almost every index. `ultraproduct(L, I, U, Ms)` is that
structure, in `Grace.Cumulus.Logic.Ultraproduct`; the ultrapower
`ultrapower(L, I, U, M)` is the case of a constant family.

![A row of small structures M0 to M7 and onward, each a circle holding a few related points, with a teal mark under each that is filled where the sentence φ holds and hollow at M0 and M3 where it fails; a yellow bar under the filled marks labelled ∈ U, and dotted lines from the row down to a larger circle labelled ∏ Mᵢ / U with a filled mark, above the statement ∏ Mᵢ / U ⊨ φ ⟺ {i | Mᵢ ⊨ φ} ∈ U](images/book/ch11-logic.svg "Łoś's theorem for a sentence. The ultraproduct satisfies φ exactly when the set of indices where Mᵢ satisfies φ belongs to the ultrafilter U.")

Łoś's theorem says that the ultraproduct satisfies a formula exactly when
almost every factor does. A sequence of representatives σ gives an
assignment of the ultraproduct, `classAssignment(I, U, Ms, σ)`, and at each
index i an assignment of the factor, `coordinate(σ, i)`; `truthSet(I, Ms,
φ, σ)` is the set of indices where φ holds at the coordinates. In a section
whose hypotheses are `Signature(L)`, `StructureFamily(L, I, Ms)`, and
`Ultrafilter(I, U)`, the library states:

```text
theorem Los.theorem (φ σ : Set)
  requires formula : φ ∈ formulas(L)
  requires representatives : σ ∈ functionSpace(ℕ, productUniverse(I, Ms))
  shows ultraproduct(L, I, U, Ms) ⊨ φ[classAssignment(I, U, Ms, σ)] ↔
    truthSet(I, Ms, φ, σ) ∈ U
```

The proof is an induction on φ with one step per clause of `satisfies`, and
each step is a property of ultrafilters: the atoms are the definition of the
operations and relations on classes, ¬ is `Ultrafilter.complement_iff`, ∧
is `Ultrafilter.inter_iff`, and ∃ chooses a witness in each factor where
one exists. For a sentence the assignment drops out, `Los.sentence`, and
with a nonprincipal ultrafilter a sentence true in all but finitely many
factors holds in the ultraproduct. Here is that corollary, proved from
`Los.sentence` in a section with the same hypotheses:

```g17 import=Grace.Cumulus.Logic.Los
section Factors
variable (L I U Ms : Set)
hypothesis signature : Signature(L)
hypothesis family : StructureFamily(L, I, Ms)
hypothesis ultra : Ultrafilter(I, U)

theorem almost_all.holds (φ : Set)
  requires free : Nonprincipal(I, U)
  requires sentence : φ ∈ sentences(L)
  requires cofinite : Finite(I ∖ modelIndices(I, Ms, φ))
  shows ultraproduct(L, I, U, Ms) ⊨ φ
proof
  have sub : modelIndices(I, Ms, φ) ⊆ I
    intros i hi
    exact (modelIndices.membership.forward with hi).left
  have large := Nonprincipal.cofinite with free, sub, cofinite
  exact (Los.sentence at L, I, U, Ms, φ with signature, family, ultra, sentence).backward with large

end Factors
```

`modelIndices(I, Ms, φ)` is the set of indices whose factor satisfies φ. A
theorem of the library's section takes the section's hypotheses first, so
`Los.sentence` is given `signature, family, ultra` before its own
`sentence`.

*Try it.* Replace `Nonprincipal.cofinite with free, sub, cofinite` with
`Nonprincipal.cofinite with free, cofinite` and read which premise is
missing. Then find `Los.almost_all` with `exact?`.

A structure is elementarily equivalent to each of its ultrapowers, and
more: the diagonal map sending a to the class of the constant family at a
is an elementary embedding (`diagonal.elementary`,
`ultrapower.elementarily_equivalent`). Every later construction in this
chapter and the next is an ultrapower or an ultraproduct read through Łoś.

## Compactness

A theory has a model as soon as each of its finite parts does. The
library proves it with an ultraproduct: index the models of the finite
parts by the finite parts themselves, take an ultrafilter containing, for
each finite part Δ, the set of finite parts above Δ (these sets have the
finite intersection property), and apply Łoś: each σ ∈ T holds in every
factor above {σ}, so in the ultraproduct. With the theorem `compactness`,
satisfiability and finite satisfiability are the same:

```g17 import=Grace.Cumulus.Logic.Compactness
theorem compactness.both_ways (L T : Set)
  requires signature : Signature(L)
  requires theory : Theory(L, T)
  shows Satisfiable(L, T) ↔ FinitelySatisfiable(L, T)
proof
  constructor
  . intro satisfiable
    obtain ⟨M, model⟩ := satisfiable
    obtain ⟨structure, holds⟩ := model
    intros Δ sub finite
    refine ⟨M, structure, ?_⟩
    intros σ hσ
    exact holds with σ, (sub with σ, hσ)
  . intro finitely
    exact compactness with signature, theory, finitely
```

The forward direction is trivial, a model of T is a model of each part;
the backward direction is the theorem. Two consequences follow in the
library. Consequence is finitary: if T ⊨ σ then some finite Δ ⊆ T has
Δ ⊨ σ (`Entails.finite_part`). And a theory with arbitrarily large finite
models has an infinite one (`compactness.infinite_model`), through the
sentences `atLeast(n)`, "there are at least n elements".

## A nonstandard model of arithmetic

True arithmetic is the theory of (ℕ, 0, 1, +, ·, <), `trueArithmetic`, the
set of all sentences true in the standard model. Take the ultrapower ℕ<sup>ℕ</sup>/U
by a nonprincipal ultrafilter. By Łoś it satisfies true arithmetic
(`ultrapower.true_arithmetic`), and the class of the identity sequence
(0, 1, 2, …) lies above every numeral, since for each n the indices where
it exceeds n form a cofinite set (`ultrapower.above_numerals`). Together:

```g17 import=Grace.Cumulus.Logic.Arithmetic
theorem arithmetic.nonstandard
  shows ∃ M, ModelOf(arithmeticSignature, M, trueArithmetic) ∧ (∃ c, AboveNumerals(M, c))
proof
  have infinite : Infinite(ℕ)
    unfold Infinite
    exact omega.infinite
  obtain ⟨U, free⟩ := Nonprincipal.exists at ℕ with infinite
  have model := ultrapower.true_arithmetic at U with free
  have above := ultrapower.above_numerals at U with free
  exact ⟨ultrapower(arithmeticSignature, ℕ, U, standardModel), model,
    ⟨ultraClass(ℕ, U, constantFamily(ℕ, standardModel), identitySequence), above⟩⟩
```

So the sentences true of ℕ do not pin ℕ down. The library says it
precisely in `trueArithmetic.not_categorical`: such a model is elementarily
equivalent to ℕ and not isomorphic to it, because an isomorphism sends each
numeral to the same numeral, and the preimage of the element above them all
would be a natural number above itself.

*Try it.* Delete the `have infinite` block and step onto the `obtain`:
`Nonprincipal.exists` needs the index set to be infinite. Then compare this
proof with the compactness proof of the same fact that textbooks give
(add a constant c and the sentences c > n), and notice that the ultrapower
names the nonstandard element explicitly.

## Where Choice enters

Every theorem in Grace17 carries an axiom audit: the list of axioms its
checked proof used, read off the proof itself (see
[Axiom audits](axiom-audit.md)). In model theory the audit answers a
classical question theorem by theorem. The library was written to put each
use of Choice in one named theorem, and the audits show where they are:

| result | Choice? | why |
|---|---|---|
| syntax, satisfaction, the coincidence lemma | no | structural recursion and induction |
| isomorphism invariance, Tarski–Vaught | no | induction on formulas |
| Cantor's back-and-forth, DLO categorical in ℵ₀ | no | the enumerations come from countability; each step takes a least index |
| countability of the syntax | no | explicit codes into ℕ |
| ultraproduct construction, computation rules | no | quotients of a product |
| `Nonprincipal.exists` | yes | the ultrafilter lemma (Zorn) |
| `Los.theorem` | yes | the ∃ step chooses a witness in each factor |
| `compactness` | yes | the ultrafilter, Łoś, and one model for each finite part |
| `LowenheimSkolem.downward`, `LosVaught.test` | yes | Skolem witnesses from a choice function |
| DLO complete, (ℚ, <) ≡ (ℝ, <) | yes, in this proof | through `LosVaught.test` |
| nonstandard model of arithmetic | yes | the ultrafilter and Łoś |

Two rows deserve a comment. The completeness of the theory of dense linear
orders is provable in ZF; this library's proof reaches it through the
Łoś–Vaught test, which uses Löwenheim–Skolem, and the audit reports what the
recorded proof used, not what is necessary. Categoricity in ℵ₀, the heart of
the argument, is Choice-free. And compactness is not merely proved with
Choice: over ZF it is equivalent to the ultrafilter lemma, so no proof could
avoid it.

One technique recurs where a proof needs a model for each member of a
family, as compactness does for the finite parts. The models of a theory
form a proper class, and choosing from a class is not an axiom of ZFC. The
library uses Scott's trick: among the models it takes those of least rank,
which form a set, and chooses from that (`Satisfiable.models_family`).

*Try it.* Open the axiom audit of `Cantor.back_and_forth` in the Workbench,
and then of `Los.theorem`. The first should report no use of Choice; the
second should show Choice, with a dependency path through the choice of
witnesses. Then audit `dense_orders.complete` from this chapter and find
the theorem on its path where Choice comes in.

## Exercises

```g17 import=Grace.Cumulus.Logic.Semantics exercise
theorem exercise.equivalent_symmetric (L M N : Set)
  requires equivalent : ElementarilyEquivalent(L, M, N)
  shows ElementarilyEquivalent(L, N, M)
proof
  sorry
```

```g17 import=Grace.Cumulus.Logic.Semantics exercise
theorem exercise.satisfiable_smaller (L T T' : Set)
  requires sub : T ⊆ T'
  requires satisfiable : Satisfiable(L, T')
  shows Satisfiable(L, T)
proof
  sorry
```

```g17 import=Grace.Cumulus.Logic.Los exercise
section Everywhere
variable (L I U Ms : Set)
hypothesis signature : Signature(L)
hypothesis family : StructureFamily(L, I, Ms)
hypothesis ultra : Ultrafilter(I, U)

theorem exercise.everywhere (φ : Set)
  requires sentence : φ ∈ sentences(L)
  requires every : ∀ i ∈ I, Ms(i) ⊨ φ
  shows ultraproduct(L, I, U, Ms) ⊨ φ
proof
  sorry

end Everywhere
```

## Solutions

```g17 import=Grace.Cumulus.Logic.Semantics
theorem solution.equivalent_symmetric (L M N : Set)
  requires equivalent : ElementarilyEquivalent(L, M, N)
  shows ElementarilyEquivalent(L, N, M)
proof
  unfold ElementarilyEquivalent at equivalent
  unfold ElementarilyEquivalent
  rw equivalent
```

After unfolding, the hypothesis is `theoryOf(L, M) = theoryOf(L, N)` and
the goal the same equation reversed; rewriting with the hypothesis leaves
`theoryOf(L, N) = theoryOf(L, N)`.

```g17 import=Grace.Cumulus.Logic.Semantics
theorem solution.satisfiable_smaller (L T T' : Set)
  requires sub : T ⊆ T'
  requires satisfiable : Satisfiable(L, T')
  shows Satisfiable(L, T)
proof
  obtain ⟨M, model⟩ := satisfiable
  obtain ⟨structure, every⟩ := model
  refine ⟨M, structure, ?_⟩
  intros σ hσ
  exact every with σ, (sub with σ, hσ)
```

The same model works; it is the first half of `compactness.both_ways`.

```g17 import=Grace.Cumulus.Logic.Los
section Everywhere
variable (L I U Ms : Set)
hypothesis signature : Signature(L)
hypothesis family : StructureFamily(L, I, Ms)
hypothesis ultra : Ultrafilter(I, U)

theorem solution.everywhere (φ : Set)
  requires sentence : φ ∈ sentences(L)
  requires every : ∀ i ∈ I, Ms(i) ⊨ φ
  shows ultraproduct(L, I, U, Ms) ⊨ φ
proof
  have whole : I ∈ U := ultra.left.right.left
  have same : modelIndices(I, Ms, φ) = I
    ext i
    constructor
    . intro hi
      exact (modelIndices.membership.forward with hi).left
    . intro hi
      exact modelIndices.membership.backward with ⟨hi, (every with i, hi)⟩
  rw ← same at whole
  exact (Los.sentence at L, I, U, Ms, φ with signature, family, ultra, sentence).backward with whole

end Everywhere
```

Every filter contains the whole index set, the second conjunct of
`Filter(I, U)`, and here the set of indices where φ holds is all of I. No
nonprincipal ultrafilter is needed.

Previous: [Theory of Computation](math-computation.md). Next: [Calculus with Infinitesimals](math-infinitesimals.md).
