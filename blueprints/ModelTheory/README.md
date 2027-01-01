# First-order model theory: blueprint

Model theory is the part of logic where a set-theoretic foundation pays off
most directly. A structure is a set: a universe with a function assigning
operations to symbols and a function assigning relations to symbols. The
satisfaction relation is a set too: for each formula φ, the set of
assignments that satisfy it. An ultraproduct is a quotient of a product of
sets by an equivalence defined from an ultrafilter, itself a set of sets.
Nothing in this blueprint needs a second universe of syntax or a
reflection principle; the syntax is data of the same kind, and every
construction is a set built by Separation, Replacement, and recursion.

This blueprint plans first-order model theory in Cumulus as checked Grace17
modules: every definition final, every theorem stated in full and admitted
with `sorry` until proved, the import graph the dependency graph of the
proof. The module root is `blueprints/`; the modules are `ModelTheory.*`.
A module whose last admission goes is promoted into Cumulus under the home
named in its header, with its module line renamed and its imports made
relative, and is then held to the Cumulus rules: at most three imports for
a proof module, headers, and no admissions.

```sh
node bin/g17.ts check --json --continue --module-root blueprints blueprints/ModelTheory/<Module>.g17
node scripts/blueprint-status.ts blueprints/ModelTheory   # theorems per module
```

Every module elaborates on its own with the first command.

## The results

The blueprint builds the theory and then spends it on five applications.

1. **Łoś's theorem** (`Los.theorem`, `Los.sentence`). A formula holds in an
   ultraproduct ∏ Mᵢ / U at the classes of representatives exactly when the
   set of indices where it holds at their coordinates is in U.
2. **Compactness** (`compactness`). A theory every finite part of which has
   a model has a model, proved by an ultraproduct of models of the finite
   parts.
3. **Nonstandard arithmetic** (`trueArithmetic.nonstandard_model`). The
   ultrapower ℕ^ℕ/U is a model of every sentence true in (ℕ, 0, 1, +, ·, <)
   and holds an element above every numeral, the class of the identity.
4. **The hyperreals and nonstandard analysis** (`Hyperreals`,
   `Nonstandard`). *ℝ = ℝ^ℕ/U is a non-Archimedean ordered field extending
   ℝ, transfer holds for every first-order statement about any functions
   and sets of reals, and convergence, continuity, uniform continuity, and
   the derivative are characterized by infinitesimals, each as an
   equivalence with the ε–δ definition already in Cumulus. The sum,
   product, and chain rules, continuity of composites, boundedness of
   convergent sequences, and the intermediate value theorem are then
   proved again with infinitesimals, for a side-by-side book chapter.
5. **Dense linear orders** (`dloAxioms.complete`,
   `rationals.reals_elementarily_equivalent`). Cantor's back-and-forth
   makes the theory of dense linear orders without endpoints categorical in
   ℵ₀, the Łoś–Vaught test makes it complete, and so (ℚ, <) and (ℝ, <)
   satisfy the same first-order sentences.
6. **Pseudofinite fields and Ax–Grothendieck**
   (`ultraRing.pseudofinite`, `complexes.ax_grothendieck`). A nonprincipal
   ultraproduct of finite fields of unbounded size is an infinite field
   satisfying every sentence true in all finite fields; and every injective
   polynomial map ℂⁿ → ℂⁿ is surjective, because it is so over finite
   fields.
7. **Ax–Kochen** (`AxKochen.artin_asymptotic`). For each degree d, all
   but finitely many ℚₚ have the property Artin conjectured: every form of
   degree d in more than d² variables has a nontrivial zero. This is a
   later stage; the p-adic and Laurent series fields and the
   Ax–Kochen–Ershov principle are not in Cumulus, and the blueprint states
   the theorem over families with the required properties, with the deep
   inputs as named hypotheses.

## Where Choice enters

I want the audit to show exactly where the axiom of choice is used, and
the blueprint places each use in one named theorem:

| theorem | why Choice | could ZF do it? |
|---|---|---|
| `Filter.extends_to_ultrafilter` | Zorn's lemma on filters | no: the ultrafilter lemma is independent of ZF |
| `Nonprincipal.exists` | the ultrafilter lemma on the cofinite filter | no |
| `productUniverse.nonempty` | a product of nonempty sets is nonempty | for an ultrapower yes (constant functions); in general no |
| `classAssignment.surjective` | a representative for each of countably many variables | countable choice suffices |
| `Los.theorem` (∃ step) | a witness in each factor of a set in U | no, in general |
| `Satisfiable.models_family` | a model for each finite part, chosen from a set of models of least rank (Scott's trick) | no |
| `compactness` | the three uses above | compactness is equivalent to the ultrafilter lemma over ZF |
| `LowenheimSkolem.downward` | Skolem witnesses | no, in general |
| `Steinitz.isomorphic` | transcendence bases by Zorn | no |

Everything else is ZF: the syntax, satisfaction, the coincidence lemma,
isomorphism invariance, the Tarski–Vaught test, the ultraproduct
construction and its computation rules, Cantor's back-and-forth (the
enumerations come from `Countable`), the algebraic closure of 𝔽ₚ (it is
countable, built as a chain of finite fields with explicit enumerations),
and all the algebra of Fields and FiniteFields. The applications inherit
Choice from the ultrafilter: the nonstandard model of arithmetic, the
hyperreals, pseudofinite fields, Ax–Grothendieck (twice: the ultrafilter
and Steinitz), and Ax–Kochen. `g17 check --audit` on each promoted module
is the evidence.

## Design decisions

- **Variables are named by naturals.** `Term.var(i)` is vᵢ and an
  assignment is a function ℕ → M, `assignments(M) = functionSpace(ℕ,
  M.universe)`, updated by `assign(s, x, a)`. The ∃ clause is then one line
  and needs no shifting, and every theorem here (Łoś, Tarski–Vaught,
  isomorphism invariance, compactness, the applications) is about
  satisfaction under assignments, not about substitution. De Bruijn
  indices would make substitution capture-free but every assignment a list
  with shifting; since nothing here substitutes a term for a variable, I
  chose names. Substitution, when the completeness theorem comes, is
  planned with renaming to fresh variables, which ℕ always has.
- **Terms and argument lists are one datatype.** A datatype field cannot be
  a list of the datatype itself (see the gaps below), so `Term` has the
  constructors `var`, `app(symbol, args)`, `nil`, `cons(head, tail)`; a
  term f(t₁, …, tₙ) is `app(f, argList([t₁, …, tₙ]))`. Evaluation is one
  structural recursion that returns an element for a term and a list of
  elements for an argument list, so `value(M, s, app(f, args)) =
  M.func(f)(value(M, s, args))`.
- **Formulas use ¬, ∧, ∃ and equality.** `Formula` has `eq`, `rel`,
  `neg`, `conj`, `ex`; `disj`, `imp`, `iff`, `all`, `verum`, and the
  closures `allBelow(n, φ)`, `exBelow(n, φ)` are abbreviations. Five cases
  in every induction.
- **The syntax of a signature is a set.** The datatype predicates are not
  sets, so `terms(L)` and `formulas(L)` are built in stages by recursion on
  n (as `lists(A)` is in Cumulus) and `sentences(L)` is separated from
  them. A theory is a subset of `sentences(L)`, and the theory of a
  structure, `theoryOf(L, M)`, is a set. Structural induction on a
  well-formed formula is `induction φ` on the datatype together with the
  inversion lemmas `formulas.neg_iff`, `conj_iff`, `ex_iff`, `cases`.
- **Tuples are lists.** `tuples(A, n)` is the lists over A of length n; an
  n-ary operation is a function `tuples(M, n) → M`, and an n-ary relation
  a subset of `tuples(M, n)`. Lists rather than functions on n because
  evaluation of an argument list is a list by structural recursion, with no
  index arithmetic, and Cumulus has `lists`, `listMap`, and `length`.
- **A signature and a structure are Grace17 structures.**
  `structure Signature | funs rels : Set | funArity : funs → ℕ | relArity
  : rels → ℕ`, and `structure Structure (L : Signature) | universe func
  rel : Set` with the laws that the universe is nonempty, each `func(f)` is
  an operation of the right arity, and each `rel(r)` a set of tuples of
  the right arity. Symbols are arbitrary sets; the concrete signatures
  number them (0, 1, +, ·, − are 0, …, 4).
- **Satisfaction is the set of satisfying assignments.** Grace17
  predicates do not recurse, and here that turns into Tarski's original
  definition: `satisfying(M, φ)` is defined by structural recursion on φ,
  with each connective an operation on sets of assignments (complement,
  intersection, and the projection along a variable), and
  `Satisfies(M, φ, s)` is `s ∈ satisfying(M, φ)`. `M ⊨ σ` is
  `satisfying(M, σ) = assignments(M)`; for a sentence this is equivalent
  to satisfaction at any one assignment (`Models.sentence_iff`).
- **Ultraproducts act on representatives.** `ultraFunc` is the set of
  pairs (classes of a tuple of representatives, class of the pointwise
  value), a relation whose functionality is the theorem
  `ultraFunc.function`; relations hold of classes when they hold
  pointwise on a set in U. The two computation rules
  `ultraproduct.func_classes` and `rel_classes_iff` are all that Łoś's
  proof reads.
- **Transfer for the hyperreals uses the full structure on ℝ.** I weighed
  three routes: Łoś over the ordered field signature (transfers only
  statements about + · <), an expansion by the finitely many symbols a
  statement uses (a new signature and ultrapower per statement), and the
  ultrapower of a superstructure (transfer for higher types, at the cost of
  bounded formulas over a cumulative hierarchy). I chose the *full
  structure*: `fullSignature(ℝ)` has a symbol for every operation and
  relation on ℝ of every arity, and the symbol is the pair (arity,
  meaning), so `fullStructure(ℝ)` interprets each symbol by itself. This
  is a set, because the operations and relations of each arity form a
  set; one ultrapower `hyperStructure(U)` then serves every statement, and
  *f, *S, *r are read off as the interpretations of `funSymbol(ℝ, f)`,
  `setSymbol(S)`, `relSymbol(r)`. Transfer is the single theorem
  `transfer : ElementaryEmbedding(fullSignature(ℝ), star(U),
  fullStructure(ℝ), hyperStructure(U))`. The ordered field of hyperreals is
  `hyperField(U)`, whose operations are *+, *·, *− and whose order is *<;
  `hyperField.ordered_field` comes from Łoś, since the ordered field axioms
  are sentences true in ℝ. A user states theorems about *ℝ with
  `OrderedField(hyperField(U), hyperLess(U))` in scope, which makes the
  library's `+`, `*`, and `-` notations read in *ℝ, and computes with the
  index-by-index rule `starFun.class`: *f([g]) = [f ∘ g].
- **Nonstandard characterizations avoid division.** The derivative is
  characterized as f(A + h) − f(A) = h · (D + ε) with ε infinitesimal,
  for every nonzero infinitesimal h; this is the quotient condition
  multiplied out, and needs no *-inverse.
- **Sentences too long to write by hand are stated by definability.** The
  Ax–Grothendieck property for n polynomials of degree at most d, and
  "every form of degree d in n variables has a nontrivial zero", are each
  one sentence of the ring signature; the blueprint states
  `AxGrothendieckProperty.definable` and `FormsHaveZeros.definable` as
  existence of that sentence, and the proving agent constructs it with the
  term builders of `Fields` (`addT`, `mulT`, `powT`, `monicSum`). The
  sentences that are short are written out: the field and ordered field
  axioms, n · 1 = 0, the monic root sentences of algebraically closed
  fields, the dense order axioms, and "there are at least n elements".
- **The Ax–Kochen inputs are hypotheses, not definitions I cannot yet
  give.** ℚₚ and 𝔽ₚ((t)) are not in Cumulus. Rather than define them
  badly, the final theorem is stated for any two families over the primes
  with the properties the proof reads (`PadicLike`, `LaurentLike`:
  Henselian, characteristic, residue field 𝔽ₚ, value group ℤ, p a
  uniformizer), the Ax–Kochen–Ershov principle is the nullary predicate
  `AxKochenErshov()` taken as `requires ake : AxKochenErshov()`, as
  `TarskiGrothendieck()` is in `LargeCardinal.Axioms`, and Lang's theorem
  that 𝔽ₚ((t)) is C₂ is the hypothesis `lang` on the Laurent family. When
  the p-adics land, the families are instantiated and the hypotheses
  become theorems one at a time.
- **Valued fields through valuation rings.** `ValuationRing(K, O)` needs
  no ordered group; the value group is K^×/O^× ordered by divisibility in
  O, built as a structure in the ordered group signature, and Henselian is
  the derivative-free criterion: every Xⁿ + Xⁿ⁻¹ + aₙ₋₂Xⁿ⁻² + … + a₀ with
  the aᵢ in the maximal ideal has a root in O.

## Key statements

```g17
structure Structure (L : Signature)
  | universe func rel : Set
  where
    nonempty : Nonempty(universe)
    funcTyped : ∀ f ∈ L.funs,
      func(f) : tuples(universe, L.funArity(f)) → universe
    relTyped : ∀ r ∈ L.rels, rel(r) ⊆ tuples(universe, L.relArity(r))

def satisfying (M : Set) (φ : Formula) -> Set
  | M, Formula.eq(t, u) => equalizer(M, t, u)
  | M, Formula.rel(r, args) => relationHolds(M, r, args)
  | M, Formula.neg(ψ) => assignments(M) ∖ satisfying(M, ψ)
  | M, Formula.conj(ψ, χ) => satisfying(M, ψ) ∩ satisfying(M, χ)
  | M, Formula.ex(x, ψ) => projection(M, x, satisfying(M, ψ))

theorem Satisfies.coincidence (L M φ s s' : Set)
  requires structure : Structure(M, L)
  requires formula : φ ∈ formulas(L)
  requires assignment : s ∈ assignments(M)
  requires assignment' : s' ∈ assignments(M)
  requires agree : ∀ i ∈ freeVars(φ), s(i) = s'(i)
  shows Satisfies(M, φ, s) ↔ Satisfies(M, φ, s')

theorem Isomorphic.elementarily_equivalent (L M N : Set)
  requires isomorphic : Isomorphic(L, M, N)
  shows ElementarilyEquivalent(L, M, N)

theorem TarskiVaught.test (L M N : Set)
  requires sub : Substructure(L, M, N)
  requires witnesses : ∀ φ ∈ formulas(L), ∀ x ∈ ℕ, ∀ s ∈ assignments(M),
    (∃ b ∈ Structure.universe(N), Satisfies(N, φ, assign(s, x, b))) →
      (∃ a ∈ Structure.universe(M), Satisfies(N, φ, assign(s, x, a)))
  shows ElementarySubstructure(L, M, N)

theorem Nonprincipal.exists (I : Set)
  requires infinite : Infinite(I)
  shows ∃ U, Nonprincipal(I, U)

-- in section Los: Signature(L), StructureFamily(L, I, Ms), Ultrafilter(I, U)
theorem Los.theorem (φ σ : Set)
  requires formula : φ ∈ formulas(L)
  requires representatives : σ ∈ functionSpace(ℕ, productUniverse(I, Ms))
  shows Satisfies(ultraproduct(L, I, U, Ms), φ, classAssignment(I, U, Ms, σ)) ↔
    truthSet(I, Ms, φ, σ) ∈ U

theorem compactness (L T : Set)
  requires signature : Signature(L)
  requires theory : Theory(L, T)
  requires finitely : FinitelySatisfiable(L, T)
  shows Satisfiable(L, T)

theorem trueArithmetic.nonstandard_model
  shows ∃ M, ModelOf(arithmeticSignature, M, trueArithmetic) ∧ (∃ c, AboveNumerals(M, c))

-- in section Hyperreals: Nonprincipal(ℕ, U)
theorem transfer
  shows ElementaryEmbedding(fullSignature(ℝ), star(U), fullStructure(ℝ), hyperStructure(U))
theorem hyperField.ordered_field
  shows OrderedField(hyperField(U), hyperLess(U))
theorem hyperreals.non_archimedean
  shows ∃ ω ∈ hyperreals(U), ∀ n ∈ ℕ, relates(hyperLess(U), star(U)(realNat(n)), ω)

-- in section Nonstandard: Nonprincipal(ℕ, U)
theorem ContinuousAt.iff_nonstandard (f : Set) (A : Real)
  requires function : f : ℝ → ℝ
  shows ContinuousAt(f, A) ↔
    (∀ x ∈ hyperreals(U), InfinitelyClose(U, x, star(U)(A)) →
      InfinitelyClose(U, starFun(U, f)(x), star(U)(f(A))))
theorem HasDerivativeAt.iff_nonstandard (f : Set) (D A : Real)
  requires function : f : ℝ → ℝ
  shows HasDerivativeAt(f, D, A) ↔
    (∀ h, Infinitesimal(U, h) → h ≠ star(U)(realZero) →
      ∃ ε, Infinitesimal(U, ε) ∧
        hyperSub(U, starFun(U, f)(hyperAdd(U, star(U)(A), h)), star(U)(f(A))) =
          hyperMul(U, h, hyperAdd(U, star(U)(D), ε)))

theorem rationals.reals_elementarily_equivalent
  shows ElementarilyEquivalent(orderSignature,
    orderStructure(ℚ, rationalLess), orderStructure(ℝ, realLess))

theorem primeFields.ultraproduct (U : Set)
  requires free : Nonprincipal(primes, U)
  shows Pseudofinite(ultraRing(primes, U, primeFields)) ∧
    CharacteristicZero(ultraRing(primes, U, primeFields))

theorem complexes.ax_grothendieck (P : Set) (n : Nat)
  requires system : PolynomialSystem(complexRing, P, n)
  requires injective : InjectiveBetween(polyMap(complexRing, P, n),
    points(complexRing, n), points(complexRing, n))
  shows SurjectiveBetween(polyMap(complexRing, P, n),
    points(complexRing, n), points(complexRing, n))

-- in section Families: PadicLike and LaurentLike families Qp, Op, Fpt, Opt
theorem AxKochen.artin_asymptotic (d : Nat)
  requires ake : AxKochenErshov()
  requires lang : ∀ p ∈ primes, QuasiClosed(Fpt(p), 2)
  requires positive : d ≠ 0
  shows Finite(artinExceptions(Qp, d))
```

## The proofs

- **Coincidence lemma** by induction on φ; the ∃ case updates both
  assignments at x, which still agree on the free variables of the body.
  `Models.sentence_iff` follows, since two assignments agree on the empty
  set, and `assignments.nonempty` (a constant function; ZF) makes "some
  assignment" and "every assignment" the same for sentences.
- **Isomorphism invariance** by induction on φ with
  `Embedding.value` for the atoms and surjectivity for the ∃ step.
- **Tarski–Vaught**: induction on φ, the ∃ step being the hypothesis.
- **Łoś**: atoms by `Los.value` and the computation rules; ¬ by
  `Ultrafilter.complement_iff`; ∧ by `Ultrafilter.inter_iff`; ∃ forward
  takes a representative of the witness class, backward chooses a witness
  in each factor of the truth set (Choice) and extends by anything
  elsewhere (Choice again, or `productUniverse.nonempty`).
- **Compactness**: index by `finiteParts(T)`; the sets `above(T, Δ)` have
  the finite intersection property (the union of finitely many finite
  parts is a finite part), so an ultrafilter contains them all; choose a
  model of each finite part (Scott's trick bounds their ranks so the
  choice is from a set); each σ ∈ T holds on `above(T, {σ})`, so by Łoś in
  the ultraproduct.
- **Nonstandard arithmetic**: by `ultrapower.elementarily_equivalent`,
  the ultrapower satisfies true arithmetic; {k | n < k} is cofinite, so by
  `Nonprincipal.cofinite` and the relation rule the class of the identity
  is above the numeral n.
- **Back-and-forth**: enumerate A and B by the injections into ℕ, and
  build an increasing sequence of finite partial isomorphisms by recursion
  on n, going forth at even steps with the least unused element of A and
  back at odd steps with the least unused element of B
  (`PartialIsomorphism.extend_forth` and its mirror). The union is the
  isomorphism. No Choice: every step takes a least index.
- **DLO complete**: no finite models (density and no endpoints give
  infinitely many elements), categorical in ℵ₀ by back-and-forth through
  `orderStructure.isomorphic_iff` and `orderStructure.of_structure`, so
  complete by `LosVaught.test`; ℚ and ℝ are both models, hence
  elementarily equivalent by `Complete.iff_equivalent_models`.
- **Pseudofinite**: the field axioms hold in every factor; "at least n
  elements" holds off `smallIndices(I, Ks, n)`, a finite set; each
  sentence of `finiteFieldTheory` holds everywhere. For the prime fields,
  ¬(p · 1 = 0) fails only at p.
- **Ax–Grothendieck**: pigeonhole in Fⁿ for F finite; a locally finite
  field reduces to a finite subfield holding the coefficients and the
  target point; `AxGrothendieckProperty.definable` and Łoś give the
  property in the ultraproduct of the closures of the 𝔽ₚ, an
  algebraically closed field of characteristic 0 (`acf0Theory`, whose
  axioms each hold in all but finitely many factors) of the size of the
  continuum (`ultraRing.continuum`); Steinitz makes it isomorphic to ℂ,
  and isomorphism preserves the sentence. I chose this route over the
  completeness of ACF₀: completeness by quantifier elimination is a large
  separate development, and the Lefschetz principle through compactness
  needs that completeness too, while the isomorphism route needs only
  Steinitz, which is pure field theory and useful elsewhere.
- **Hyperreals**: `transfer` is `diagonal.elementary` for the full
  structure; the ordered field axioms transfer; ω is the class of
  (realNat(0), realNat(1), …), above realNat(n) on a cofinite set.
- **Nonstandard analysis**: the standard part of a limited x is the
  supremum of the reals r with *r < x (completeness of ℝ). Convergence:
  forward by transfer of "∀ n ≥ N₀, |u(n) − L| < ε" to *ℕ; backward by
  contradiction, the failure of the ε–N condition for a standard ε
  producing, by transfer, an infinite N with |*u(N) − L| ≥ ε. Continuity,
  uniform continuity, and the derivative follow the same pattern. The
  showcase theorems are then algebra on infinitesimals: for the chain rule,
  *f(A + h) − f(A) = h(D + ε) and *g(f(A) + k) − g(f(A)) = k(K + δ) with
  k = h(D + ε) give the product h(D + ε)(K + δ) = h(KD + η). The
  intermediate value theorem splits [A, B] into N equal steps for an
  infinite hypernatural N, takes by transfer the last partition point with
  *f below V, and shows f at its standard part is V.
- **Ax–Kochen**: for a nonprincipal U on the primes, both ultraproducts
  are Henselian (`Henselian.axiomatizable` and Łoś), with residue field
  the ultraproduct of the 𝔽ₚ (characteristic 0) and value group ℤ^U/U;
  `AxKochenErshov()` makes them elementarily equivalent. If the symmetric
  difference of the primes satisfying σ in the two families were infinite,
  a nonprincipal U containing it (`Nonprincipal.exists_containing`) would
  separate the ultraproducts. Finally `FormsHaveZeros(K, d² + 1, d)` is one
  sentence (`FormsHaveZeros.definable`, `FormsHaveZeros.mono`) true in
  every 𝔽ₚ((t)) by `lang`.

## Modules

| module | stage | home in Cumulus (relative to `Grace.Cumulus`) | statements | difficulty |
|---|---|---|---:|---|
| Syntax | 1 | Logic/Syntax | 23 | medium: stage induction for the inversion lemmas |
| Semantics | 1 | Logic/Semantics | 33 | medium-large: the coincidence lemma, sentences |
| Morphisms | 1 | Logic/Morphisms | 11 | medium: isomorphism invariance, Tarski–Vaught |
| Filters | 2 | Set/Filter | 15 | medium: Zorn on filters, the cofinite filter |
| Ultraproduct | 2 | Logic/Ultraproduct | 13 | large: well-definedness on tuples of classes |
| Los | 2 | Logic/Los | 8 | large: the induction with the Choice step |
| Compactness | 2 | Logic/Compactness | 8 | medium-large: Scott's trick, FIP of `above` |
| LowenheimSkolem | 2 | Logic/LowenheimSkolem | 5 | large: countable syntax, the ω-closure, Łoś–Vaught |
| BackAndForth | 3 | Order/BackAndForth | 6 | large: the recursion of partial isomorphisms |
| DenseOrders | 3 | Logic/DenseOrders | 12 | medium: unfolding six axioms, categoricity |
| Arithmetic | 3 | Logic/Arithmetic | 9 | medium: numerals, the cofinite argument |
| Fields | 4 | Logic/Fields | 15 | large: the axiom sentences against `Field`, `OrderedField`, `IsAlgebraicallyClosed` |
| Hyperreals | 4 | Real/Hyperreal | 17 | large: the full structure, transfer, the field |
| Nonstandard | 4 | Real/Nonstandard | 25 | large: standard part, four characterizations, IVT |
| FiniteFields | 5 | Algebra/Field/Finite | 8 | very large: fields of order pⁿ and the closure of 𝔽ₚ need splitting fields, not yet in Cumulus |
| Pseudofinite | 5 | Logic/Pseudofinite | 9 | medium, given Los and Fields |
| Steinitz | 5 | Algebra/Field/Steinitz | 3 | very large: transcendence bases and the extension of isomorphisms of algebraically closed fields |
| AxGrothendieck | 5 | Logic/AxGrothendieck | 8 | large: the definability sentence, the continuum cardinality |
| ValuedFields | 6 | Algebra/Valuation | 8 | medium: valuation rings, residue field, the sentence for forms |
| AxKochen | 6 | Logic/AxKochen | 6 | large given the hypotheses: Łoś in three signatures, the residue and value group ultraproducts |

Stage 6 also needs a library that is not planned as modules here, listed
so the size is clear:

- ℤₚ as the inverse limit of the `integersMod(pⁿ)` (or as p-adic digit
  sequences) and ℚₚ as its fraction field; its valuation ring, residue
  field 𝔽ₚ, value group ℤ, and Hensel's lemma by Newton iteration with
  completeness. Very large: roughly the size of the Dedekind reals in
  Cumulus.
- 𝔽ₚ[[t]] and 𝔽ₚ((t)) as coefficient maps on ℕ and on ℤ with bounded
  support, on the pattern of `polynomials(I, A, z)`; Hensel's lemma for
  them. Large.
- Lang's theorem that 𝔽ₚ((t)) is C₂ (through Chevalley–Warning,
  `FiniteField.chevalley_warning`, and Lang's transfer of Cᵢ to complete
  discretely valued fields and their Laurent series). Very large.
- The Ax–Kochen–Ershov principle itself: quantifier elimination or a
  back-and-forth between ℵ₁-saturated Henselian valued fields of residue
  characteristic 0, with the embedding lemmas for immediate and residue
  extensions. This is the deepest input of the whole plan, and the reason
  it is a named hypothesis; proving it is a campaign of its own, larger
  than everything else here together.

Once those exist, `PadicLike(padicField(p), padicIntegers(p), p)`,
`LaurentLike(…)`, `QuasiClosed(laurentField(p), 2)`, and
`AxKochenErshov()` are theorems, and `AxKochen.artin_asymptotic`
specializes to ℚₚ with no hypotheses.

```mermaid
graph TD
  Syntax --> Semantics
  Semantics --> Morphisms
  Morphisms --> Ultraproduct
  Filters --> Ultraproduct
  Ultraproduct --> Los
  Los --> Compactness
  Morphisms --> LowenheimSkolem
  LowenheimSkolem --> DenseOrders
  BackAndForth --> DenseOrders
  Compactness --> Arithmetic
  Fields --> Arithmetic
  Semantics --> Fields
  Morphisms --> Fields
  Los --> Hyperreals
  Fields --> Hyperreals
  Hyperreals --> Nonstandard
  Fields --> FiniteFields
  Los --> Pseudofinite
  FiniteFields --> Pseudofinite
  FiniteFields --> Steinitz
  Pseudofinite --> AxGrothendieck
  Steinitz --> AxGrothendieck
  Pseudofinite --> ValuedFields
  ValuedFields --> AxKochen
```

Library imports: `Syntax` takes `List.Lists`, `Set.Function.Space`, and
`Cardinal.Finite`; `Filters` takes `Set.MaximalPrinciple`,
`Cardinal.Dominance`, and `Topology.CompactMore`; `Ultraproduct` takes
`Relation.Quotient`; `LowenheimSkolem` takes `Cardinal.Countable` and
`Cardinal.Dominance`; `BackAndForth` takes `Rat.Density`,
`Rat.Countable`, `Cardinal.Dominance`, and `Real.Core`; `Fields` takes
`Algebra.Field.AlgebraicClosure` and `NumberTheory.Prime`; `FiniteFields`
takes `Algebra.Ring.Integers`, `Algebra.Ring.Subring`, and
`Cardinal.Countable`; `Steinitz` takes `Complex.FundamentalTheorem`;
`AxGrothendieck` and `ValuedFields` take
`Algebra.Polynomial.BundledEvaluation` and `Cardinal.NaturalSum`, and
`ValuedFields` also `Algebra.Ring.Quotient` and `Int.Order`; `Hyperreals`
takes `Real.Field` and `Real.Natural`; `Nonstandard` takes
`Real.Analysis.ChainRule`, `Real.Analysis.IntermediateValue`, and
`Real.Analysis.Sequences`. On promotion, modules over three imports
split or import an area root.

## Order and division for proving agents

Each agent owns one module, works through the machine interface, never
edits another module's statements, and reports a statement that needs to
change rather than proving around it.

1. **Wave 1, independent:** Syntax; Filters; BackAndForth; and the pure
   algebra of FiniteFields (`primeField.field`, `Subfield.field`,
   `Finite.injective_surjective`).
2. **Wave 2:** Semantics.
3. **Wave 3:** Morphisms; Fields.
4. **Wave 4:** Ultraproduct; LowenheimSkolem.
5. **Wave 5:** Los, the heart; one strong agent.
6. **Wave 6, in parallel:** Compactness; Hyperreals; Pseudofinite;
   DenseOrders; Steinitz (pure field theory, startable any time after
   Fields).
7. **Wave 7, in parallel:** Arithmetic; Nonstandard (one agent for the
   orders of magnitude and the standard part, one for the
   characterizations, one for the showcase proofs); AxGrothendieck;
   ValuedFields.
8. **Wave 8:** AxKochen, then the stage 6 library as its own campaign.

The remaining halves of FiniteFields (fields of order pⁿ, the closure of
𝔽ₚ) need splitting fields and belong with Steinitz to one algebra agent.

## Grace17 gaps

Each is an error or a missing feature the blueprint worked around; the
workaround is in place and natural enough to keep, but the system should
accept the first form.

1. **A datatype field cannot be a list of the datatype.** The natural
   declaration

   ```g17
   datatype Term
     | var(index : Set)
     | func(symbol : Set, args : List(self))
   ```

   is refused with `constructor fields must have type \`Set\`, \`self\`,
   or a datatype parameter`. Nested datatypes (a `self` under `List`, or
   mutual datatypes) would remove the `nil`/`cons` constructors from
   `Term`. Workaround: one datatype for terms and argument lists.
2. **A replacement image is accepted only as the whole body of a `def`.**
   `def unionImg (A : Set) : Set := A ∪ {{x} | x ∈ A}` is refused with `no
   notation for ∈ is in scope here; import the module that declares it, or
   declare the notation`, while `def img (A : Set) : Set := {{x} | x ∈ A}`
   checks. A separation `{x ∈ A | P}` as an operand is accepted.
   Workaround: a helper `def` for each image (`monicRootSentences`,
   `notCharSentences`, `applicationFamily`, `variableTerms`).
3. **No set comprehension in a theorem statement.**
   `shows Finite({i ∈ I | i ∈ A}) ∨ True` is refused with the same
   message, `no notation for ∈ is in scope here; import the module that
   declares it, or declare the notation`, for separations and images
   alike, inside or outside a section. Workaround: a named `def` for every
   such set (`modelIndices`, `indicesIn`, `sequenceClasses`,
   `closeness`, `satisfyingPrimes`).
4. **No set comprehension in the clauses of an equation-style
   definition.** `| A, Formula.eq(t, u) => {s ∈ A | t = u}` and `| L, zero
   => {Term.var(i) | i ∈ L}` are refused with the same message. This is
   the one that shaped satisfaction: each Tarski clause had to become a
   named set operation (`equalizer`, `relationHolds`, `projection`), which
   reads well but should not be forced.
5. **The same error in a well-founded definition is reported past the end
   of the file.** `def termStage (L : Set) (n : Nat) : Set := if n = 0
   then {Term.var(i) | i ∈ ℕ} else …` in a 56-line module is reported at
   line 60 with the message of gap 2.
6. **Unbounded quantifiers over several variables.** `∃ g h, p = (g, h) ∧
   …` in a definition is refused with `no notation for ∃ is in scope here;
   import the module that declares it, or declare the notation`, and
   `∀ M N, ModelOf(L, M, T) → …` in a statement with `malformed formula`;
   the bounded `∃ t u ∈ terms(L), …` is accepted. Workaround: `∃ g, ∃ h,`
   and `∀ M, ∀ N,`.
7. **No reification of statements into syntax.** Transfer is a theorem
   about formulas, so a user transferring "∀ x, f(x) ≤ g(x)" writes the
   formula `all(0, …)` over `funSymbol(ℝ, f)` by hand and proves that its
   satisfaction unfolds to the statement. A `transfer` tactic (declared by
   the library through a registration, since the elaborator may not know
   library names) that reifies a goal over standard functions and sets
   into a formula of `fullSignature(ℝ)`, applies `transfer`, and unfolds
   satisfaction in *ℝ would make nonstandard proofs read as on paper. The
   same reification would write the sentences that the definability
   theorems only assert to exist.
8. **Predicates do not recurse.** This is a design rule rather than an
   error, and here it led to the better definition (satisfaction as a set
   of assignments); I record it because a recursive predicate would have
   been the first thing a newcomer tries.

## Status

<!-- blueprint-status -->
| module | theorems | proved | admitted |
|---|---:|---:|---:|
| Syntax | 23 | 0 | 23 |
| Semantics | 33 | 0 | 33 |
| Morphisms | 11 | 0 | 11 |
| Filters | 15 | 0 | 15 |
| Ultraproduct | 13 | 0 | 13 |
| Los | 8 | 0 | 8 |
| Compactness | 8 | 0 | 8 |
| LowenheimSkolem | 5 | 0 | 5 |
| BackAndForth | 6 | 0 | 6 |
| DenseOrders | 12 | 0 | 12 |
| Arithmetic | 9 | 0 | 9 |
| Fields | 15 | 0 | 15 |
| Hyperreals | 17 | 0 | 17 |
| Nonstandard | 25 | 0 | 25 |
| FiniteFields | 8 | 0 | 8 |
| Pseudofinite | 9 | 0 | 9 |
| Steinitz | 3 | 0 | 3 |
| AxGrothendieck | 8 | 0 | 8 |
| ValuedFields | 8 | 0 | 8 |
| AxKochen | 6 | 0 | 6 |
| **total** | **242** | **0** | **242** |
<!-- /blueprint-status -->
