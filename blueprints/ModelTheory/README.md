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
relative, and is then held to the Cumulus rules: headers, few imports, and
no admissions.

Everything on the way to Łoś's theorem, compactness, the hyperreals, and
Ax–Grothendieck is promoted, each module to the home named in its row of
the module table: the logic to `Grace.Cumulus.Logic`, filters to
`Grace.Cumulus.Set.Filter`, the back-and-forth to
`Grace.Cumulus.Order.BackAndForth`, the hyperreals and nonstandard
analysis to `Grace.Cumulus.Real`, and the field algebra to
`Grace.Cumulus.Algebra`. What remains here imports them from Cumulus: the
real closed fields and Tarski's theorem (RealClosed, ImaginaryField,
PowerSums, Laplace, RealClosedPolynomials, SignDiagrams, Tarski,
HyperrealsRealClosed), the optional Steinitz route, the Ax–Kochen stage
(ValuedFields, AxKochen), and the admitted quantifier elimination and
completeness of ACF₀ in RootDiagrams, whose proved part, `ACF0.transfer`,
is in Cumulus.

```sh
node bin/g17.ts check --json --continue --module-root blueprints blueprints/ModelTheory/<Module>.g17
node scripts/blueprint-status.ts blueprints/ModelTheory   # theorems per module
```

Every module elaborates on its own with the first command.

## The results

The blueprint builds the theory and then spends it on its applications.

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
   On top of this sits a calculus layer in the style of Keisler's
   *Elementary Calculus*: `*f`, `x ≈ y`, `st(x)`, and `Δ(f, x, dx)` as
   notation, the derivative as the standard part of Δy/Δx, worked
   derivatives of x², x³, 1/x, and √x, hyperfinite sums, the integral as
   the standard part of an infinite Riemann sum, and the fundamental
   theorem of calculus (`InfinitesimalCalculus`).
5. **Dense linear orders** (`dloAxioms.complete`,
   `rationals.reals_elementarily_equivalent`). Cantor's back-and-forth
   makes the theory of dense linear orders without endpoints categorical in
   ℵ₀, the Łoś–Vaught test makes it complete, and so (ℚ, <) and (ℝ, <)
   satisfy the same first-order sentences.
6. **Real closed fields and Tarski's theorem**
   (`hyperreals.non_archimedean_real_closed`, `realClosedFields.complete`,
   `RealClosedField.transfer_to_reals`). *ℝ is a non-Archimedean real
   closed field. The theory of real closed fields admits quantifier
   elimination by the Muchnik method [Passmore 2011, §2.2.3], so it is
   complete: a first-order statement about ordered fields true in some
   real closed field, *ℝ included, is true in ℝ.
7. **Algebraically closed fields of characteristic 0**
   (`ACF0.transfer`; `acf0.quantifier_elimination`, `acf0.complete`). The
   same method with root diagrams in place of sign diagrams [Passmore
   2011, §2.1.3]. The transfer between any two fields of ACF₀, which is
   what Ax–Grothendieck needs, is proved from the method's lifting step
   read semantically, without writing out the eliminated formula; the
   elimination and completeness statements themselves are still admitted.
8. **Pseudofinite fields and Ax–Grothendieck**
   (`ultraRing.pseudofinite`, `complexes.ax_grothendieck`). A nonprincipal
   ultraproduct of finite fields of unbounded size is an infinite field
   satisfying every sentence true in all finite fields; and every injective
   polynomial map ℂⁿ → ℂⁿ is surjective, because it is so over finite
   fields: the property passes by Łoś to an ultraproduct of the algebraic
   closures of the 𝔽ₚ, an algebraically closed field of characteristic 0,
   and from there to ℂ by the completeness of ACF₀.
9. **Ax–Kochen** (`AxKochen.artin_asymptotic`). For each degree d, all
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
| `Ultrafilter.exists_containing` | the ultrafilter lemma on the generated filter | no |
| `Nonprincipal.exists_containing` | the ultrafilter lemma on the sets cofinite in A | no |
| `productUniverse.nonempty` | a product of nonempty sets is nonempty | for an ultrapower yes (constant functions); in general no |
| `ultraproduct.structure`, `ultraproduct.principal` | the universe of a structure is nonempty, so both need an element of the product, from `productUniverse.nonempty` | for an ultrapower yes: `diagonal.embedding` builds the structure from a constant function and is ZF |
| `classAssignment.surjective` | a representative for each of countably many variables | countable choice suffices |
| `Los.theorem` (∃ step) | a witness in each factor of a set in U | no, in general |
| `Los.sentence`, `Los.almost_all`, `diagonal.elementary`, `ultrapower.elementarily_equivalent` | through `Los.theorem`; `Los.sentence` also takes its representatives from `productUniverse.nonempty` | no, in general |
| `Satisfiable.models_family` | a model for each finite part, chosen from a set of models of least rank (Scott's trick) | no |
| `compactness` | the three uses above; `compactness.iff`, `Entails.finite_part`, and `compactness.infinite_model` through it | compactness is equivalent to the ultrafilter lemma over ZF |
| `LowenheimSkolem.downward` | Skolem witnesses, picked by one choice function on the subsets of the universe; the countable union of the stages | no, in general |
| `LowenheimSkolem.countable_model`, `LosVaught.test` | through `LowenheimSkolem.downward` | no, in general |
| `Steinitz.isomorphic` (optional route only) | transcendence bases by Zorn | no |
| `IsField.adjoin_root` (RootAdjunction), and through it `SplitsAs.extend`, `IsField.splitting_field`, `IsField.power_roots`, `FiniteField.exists_of_order` | a maximal ideal above (g) in K[X] (Zorn) | yes: an irreducible factor of g by induction on the degree, and (g) maximal by Bézout; Cumulus has no division algorithm yet |
| `IsField.power_roots_all_at` (PowerRoots), `primeClosure.root`, `primeField.algebraic_closure` | the root adjunction at each stage, and a maximal ideal above all the relations in K[x(m, i), y(m, i, j)] | the closure of 𝔽ₚ is countable, so a ZF construction exists (a chain of finite fields with explicit enumerations), at the cost of embeddings between finite fields and a colimit |
| `closures.family` (AxGrothendieck) | one closure of 𝔽ₚ for each p, from a set of least rank (Scott's trick) | no, in general |
| `complexRing.acf0` (AxGrothendieck) | the library's fundamental theorem of algebra (`Complex.FundamentalTheorem`), whose minimum of \|p\| on a disk is found through sequential compactness with a choice function (`SubsetChoice`) | yes: the fundamental theorem of algebra is a theorem of ZF |
| `transfer`, `transfer.sentence`, `hyperField.elementarily_equivalent` | Łoś for an ultrapower of ℝ (`diagonal.elementary`, `ultrapower.elementarily_equivalent`) | no, in general |
| `hyperField.ordered_field`, `star.ring_hom` | the ordered field axioms are read off `hyperField.elementarily_equivalent` | yes: each law can be checked index by index, the inverse taken pointwise by the real inverse |

Everything else is ZF: the syntax, satisfaction, the coincidence lemma,
isomorphism invariance, the Tarski–Vaught test, the ultraproduct
construction and its computation rules, Cantor's back-and-forth (the
enumerations come from `Countable`), all the algebra of Fields and FiniteFields, the real closed field
definitions and `reals.real_closed`, and the whole of the Muchnik
method: parametric polynomials, Muchnik closures, sign
and root diagrams (both are defined canonically, the minimal sign diagram
by `defunique` and the root diagram as a multiset of columns, so no
sample point is ever chosen), lifting, `realClosedFields.complete`,
`acf0.complete`, and `RealClosedField.transfer_to_reals`. The
applications inherit Choice from the ultrafilter alone: the nonstandard
model of arithmetic, the hyperreals and everything nonstandard (transfer
and the existence of infinitesimals need the nonprincipal ultrafilter,
and the calculus then runs in ZFC on top of it), pseudofinite fields,
Ax–Grothendieck (the ultraproduct of the closures of the 𝔽ₚ; its transfer
to ℂ by `ACF0.transfer` is ZF, where the earlier Steinitz route added a
second use of Choice), and Ax–Kochen. The second proof of *ℝ ≡ ℝ as
ordered fields (`hyperreals.elementarily_equivalent_reals_ordered_field`)
uses Choice only to build *ℝ. `g17 check --audit` on each promoted module
is the evidence. The audits of Syntax, Filters, BackAndForth, and the
algebra of FiniteFields (`primeField.field`, `Subfield.field`,
`Finite.injective_surjective`) confirm it: Choice appears in the four
Filters theorems of the table and nowhere else. The audit of Semantics
shows no Choice in any of its proved theorems, and that of Morphisms none
in any of its theorems: isomorphism invariance, the Tarski–Vaught test,
and the inverse of an isomorphism (`converse`) are ZF. The audit of Ultraproduct
shows Choice in `productUniverse.nonempty`, `ultraproduct.structure`, and
`ultraproduct.principal` only: the quotient, well-definedness
(`ultraFunc.function`), the representatives of tuples of classes, the
computation rules `func_classes` and `rel_classes_iff`, and the diagonal
embedding into an ultrapower are ZF. The audit of Los shows Choice in
`classAssignment.surjective` (a representative for every variable, chosen
by `SubsetChoice`), in the private induction behind `Los.theorem` (the
backward ∃ step chooses a witness at every index of the truth set, and
any element elsewhere), and in the theorems built on it: `Los.theorem`,
`Los.sentence`, `Los.almost_all`, `diagonal.elementary`, and
`ultrapower.elementarily_equivalent`. The evaluation of terms index by
index (`Los.value`) and the class assignment of representatives
(`classAssignment.assignment`) are ZF. The audit of Compactness shows Choice in
`compactness` (the ultrafilter containing every `above(T, Δ)` and Łoś's
theorem) and in the three theorems built on it, and in
`Satisfiable.models_family`, where it enters only in the selection of a
model of each finite part from the union of the stages V(α) at the least
ranks (`SubsetChoice`). Scott's trick itself is ZF: the least ranks are
collected by the `defimage` `leastRanks` and `LeastModelRank.exists` is
Choice-free, as are the finite intersection property
(`aboveFamily.finite_intersection`) and everything about `atLeast(n)`.
The audit of LowenheimSkolem shows Choice in `LowenheimSkolem.downward`
(the choice function `SubsetChoice` that answers every query, and the
countable union of the countable stages, `Countable.union`, in the private
`skolemHull.countable`), and in `LowenheimSkolem.countable_model` and
`LosVaught.test` through it. The countability of the syntax
(`terms.countable`, `formulas.countable`) is ZF: terms, argument lists,
and formulas are coded by explicit structural recursion into ℕ through
the pairing of ℕ × ℕ, as are lists over a countable set.
The audit of DenseOrders shows Choice in `dloAxioms.complete` and
`rationals.reals_elementarily_equivalent` only, through `LosVaught.test`
(the countable models of the Łoś–Vaught argument come from the downward
Löwenheim–Skolem theorem); the axioms, the models ℚ and ℝ, the absence
of finite models, and categoricity in ℵ₀ are ZF.
The audit of Arithmetic shows Choice in `ultrapower.true_arithmetic`
(through `ultrapower.elementarily_equivalent`), in
`ultrapower.above_numerals` (through `Los.theorem`, applied to one atom;
the relation rule `ultraproduct.rel_classes_iff` would give the same
without Choice), and in `trueArithmetic.nonstandard_model`, which also
takes the ultrafilter from `Nonprincipal.exists`. The standard model, the
numerals, `trueArithmetic.complete`, and `trueArithmetic.not_categorical`
are ZF.
The audit of Pseudofinite shows Choice in every public theorem:
`ultraRing.structure` through `ultraproduct.structure` (a representative
in the product), the transfer theorems through `Los.sentence`, and
`Pseudofinite.exists` also through `Nonprincipal.exists`. The private
algebra (operations read back from tuples, the numerals of a field of
characteristic p, the size of 𝔽ₚ) is ZF.
The audit of FiniteFields shows no Choice in any of its theorems: the
characteristic of a finite field (`n ↦ n · 1` is not injective on ℕ), its
local finiteness (the field itself is the finite subfield), and the
infinitude of an algebraically closed field (`IsAlgebraicallyClosed.infinite`
of Cumulus) are ZF.
The audit of Fields shows no Choice in any of its theorems. The audit of
Hyperreals shows Choice in `transfer`, `transfer.sentence`, and
`hyperField.elementarily_equivalent`, each through `Los.theorem` (the
witness chosen by `SubsetChoice` at every index), and in
`hyperField.ordered_field` and `star.ring_hom`, which read the ordered
field axioms off that equivalence. The nonprincipal ultrafilter is the
section hypothesis, so its existence is not among them. The computation
rules `starFun.class`, `starFun.extends`, `starSet.mem_iff`,
`starSet.standard`, and `star.order_iff`, the theorems
`hyperreals.classes`, `hyperreals.non_archimedean`, and
`star.not_surjective`, and the isomorphism of the ordered field of
hyperreals with the ultrapower of the ordered field of reals are ZF.
The audit of HyperrealsRealClosed shows Choice in all three of its
theorems, each through `hyperField.elementarily_equivalent` (and so
`Los.theorem`); only the private `ringNat.realNat` is ZF.
The audit of Nonstandard shows Choice only where a sequence is chosen
index by index (the private `choice.sequence`, through `SubsetChoice`):
the backward directions of `ConvergesTo.iff_nonstandard`,
`ContinuousAt.iff_nonstandard`, `UniformContinuousOn.iff_nonstandard`,
and `HasDerivativeAt.iff_nonstandard`, the showcase theorems that read
those characterizations (`sum_rule`, `product_rule`, `chain_rule`,
`continuous_comp`), and `intermediate_value`, which chooses a crossing
step for each partition. Everything else, the standard part and its laws
included, is ZF given the ultrafilter: it is proved on representatives
and never passes through `Los.theorem`, and `convergent_bounded` is ZF.
The audit of InfinitesimalCalculus shows Choice in the derivative
theorems (`derivative.standard_part`, `.of_standard_part`, `.square`,
`.cube`, `.reciprocal`, `.sqrt`), in `TendsToAt.iff_infinitesimal`, in
`integral.standard_part`, and in `infinite_sum.theorem`, each through
`choice.sequence`: the derivative theorems read
`HasDerivativeAt.iff_nonstandard`, whose backward direction chooses
witnesses, `integral.standard_part` reads `ConvergesTo.iff_nonstandard`,
and the infinite sum theorem also chooses a box with the largest gap in
each partition. The increments (`increment.square`, `.cube`), the
hyperfinite sums, the fundamental theorem, and the extreme and mean value
theorems are ZF.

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
  definition: `satisfies(M, φ)` is defined by structural recursion on φ,
  with each connective an operation on sets of assignments (complement,
  intersection, and the projection along a variable), and
  `M ⊨ φ[s]`, the predicate `Satisfies(M, φ, s)`, is
  `s ∈ satisfies(M, φ)`. `M ⊨ σ` is
  `satisfies(M, σ) = assignments(M)`; for a sentence this is equivalent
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

- **Parametric polynomials are lists of terms.** The Muchnik method works
  with polynomials in x over ℤ[ȳ] [Passmore 2011, §2.1.3.2]. I represent
  one as a list of ordered-ring terms in which x does not occur, lowest
  degree first (`parametricPolys(x)`). Then every operation of the
  procedure is a term operation (tail, formal derivative, pseudo-remainder
  built from `addT`, `mulT`, `negT`, `numeralT`), the sign conditions it
  produces are atomic formulas on those terms (`signAtom`), and its
  semantics is plain evaluation: `evalPoly(R, lt, s, p, ξ)` evaluates the
  coefficients under s and the list at ξ by Horner's rule, which is
  `hornerAt` of Cumulus on the Horner pair (leading coefficient, lower
  coefficients), the same representation as the CAD blueprint
  (`valueAt.horner`). Degree is formal, the length of the list minus one,
  the empty list being the zero polynomial of degree −∞; a leading
  coefficient that vanishes at the parameters is exactly Case I of the
  lifting lemmas, handled by the tail. Using `polynomialRing(ℤ, n)` for
  ℤ[ȳ] would give exact degrees, but the eliminated formula must be
  written back as terms, and the lifting lemma reads only signs of
  coefficients at the parameters, so terms are the shorter path.
- **Diagrams are canonical sets.** The minimal sign diagram D*(β, s) of
  [Lemma 2.2.13] is a `defunique` over lists of columns of the datatype
  `Sign`, so the lifting lemma is a statement about a function of
  diagrams: `signDiagram.lifting` says one function carries D*(β, s) to
  D*(β p, s) in every real closed field and under every assignment. A root
  diagram over an algebraically closed field is unique only up to
  permutations and anti-solution columns [Obs. 2.1.14]; I take the
  multiset of its columns, `rootDiagramOf(K, s, β)`, the number of roots
  realizing each column pattern plus the one anti-solution column, which
  is canonical and needs no labels.
- **A correction to the real lifting lemma.** In Case II.b of [Lemma
  2.2.17] the sign of p at a root ζ of q is copied from the
  pseudo-remainder r, but γᵏ·p = h·q + r (γ the leading coefficient of q,
  k the number of pseudo-division steps) gives p(ζ)·γᵏ = r(ζ), so the sign
  of p is the sign of r times the sign of γᵏ; the nullity is as stated.
  `lifting.root_column` states the corrected rule; the lifted diagram
  reads sgn(γ) from the constant row of e!·γ, which the Muchnik sequence
  contains.
- **Real closed fields keep the classical axioms.** `RealClosedField`
  is an ordered field in which every nonnegative element is a square and
  every monic polynomial of odd degree has a root, as in [Passmore 2011,
  Def. 2.2.2] and in `rcfAxioms`. I considered axiomatizing by the
  intermediate value property for polynomials instead, since that is what
  the lifting lemma of the Muchnik method reads, and decided against it: the classical
  axioms are the ones every text states and the ones ℝ and *ℝ are checked
  against, and the intermediate value property, Rolle's theorem, and the
  rest of `RealClosedPolynomials` are theorems derived from them through
  the algebraic closedness of R(√−1) (`RealClosedField.iff_imaginary_closed`),
  not assumptions.
- **Statement changes on the way to Ax–Grothendieck.** `ACF0.root_count`
  (moved to RootCounting) now requires a nonempty coefficient list: for
  the empty list, the zero polynomial, the count was false.
  `ACF0.simple_of_not_derivative_root` requires a nonempty list and the
  point in the field for the same reason. The evaluation lemmas of
  ParametricPolynomials (`toPoly.value`, `evaluation.builders`) hold over
  any field with any relation, not only an ordered field, so the ACF₀
  side reads terms through `orderedRingStructure(K, ∅)`, which has the
  same terms and values as `ringStructure(K)` (`ringSignature.terms`,
  `value.bridge`). `ACF0`, `rootMultiplicity`, and the root count moved
  from RootDiagrams to RootCounting, and `PolynomialSystem`, `polyMap`,
  `DegreeAtMost`, and `AxGrothendieckProperty` from AxGrothendieck to
  PolynomialMaps, unchanged; a few helpers of ParametricPolynomials and
  Muchnik became public for the new modules.
- **The nonstandard notation is declared by the library.** In
  `InfinitesimalCalculus`, `x + y`, `x - y`, `x * y`, `x / y` read in *ℝ,
  `*f` is the extension, `x ≈ y` is infinite closeness, `st(x)` the
  standard part, and `Δ(f, x, dx)` Keisler's increment, each declared with
  `via hypothesis Nonprincipal(ℕ, U)`, so they read wherever the
  ultrafilter is in scope; the operands are placed in *ℝ by membership
  facts, which instances supply (`Infinitesimal.hyperreal`,
  `hypernaturals.hyperreal`, `star.hyperreal`,
  `hyperfiniteSum.hyperreal`). Real operands keep the real operations, so
  `star(U)(X + X) + dx` is the real sum X + X starred and then added in *ℝ.
- **Hyperfinite sums are extensions of partial sums.** Σ_{k<N} u(k) for a
  hypernatural N is `hyperfiniteSum(U, u, N)`, the extension of the
  sequence of partial sums evaluated at N; the infinite Riemann sum is
  the extension of the sequence of left Riemann sums with n equal steps,
  evaluated at an infinite hypernatural. Transfer gives them the recursion
  of finite sums (`hyperfiniteSum.succ`).

## Key statements

```g17
structure Structure (L : Signature)
  | universe func rel : Set
  where
    nonempty : Nonempty(universe)
    funcTyped : ∀ f ∈ L.funs,
      func(f) : tuples(universe, L.funArity(f)) → universe
    relTyped : ∀ r ∈ L.rels, rel(r) ⊆ tuples(universe, L.relArity(r))

def satisfies (M : Set) (φ : Formula) -> Set
  | M, Formula.eq(t, u) => equalizer(M, t, u)
  | M, Formula.rel(r, args) => relationHolds(M, r, args)
  | M, Formula.neg(ψ) => assignments(M) ∖ satisfies(M, ψ)
  | M, Formula.conj(ψ, χ) => satisfies(M, ψ) ∩ satisfies(M, χ)
  | M, Formula.ex(x, ψ) => projection(M, x, satisfies(M, ψ))

theorem Satisfies.coincidence (L M φ s s' : Set)
  requires structure : Structure(M, L)
  requires formula : φ ∈ formulas(L)
  requires assignment : s ∈ assignments(M)
  requires assignment' : s' ∈ assignments(M)
  requires agree : ∀ i ∈ freeVars(φ), s(i) = s'(i)
  shows M ⊨ φ[s] ↔ M ⊨ φ[s']

theorem Isomorphic.elementarily_equivalent (L M N : Set)
  requires isomorphic : Isomorphic(L, M, N)
  shows ElementarilyEquivalent(L, M, N)

theorem TarskiVaught.test (L M N : Set)
  requires sub : Substructure(L, M, N)
  requires witnesses : ∀ φ ∈ formulas(L), ∀ x ∈ ℕ, ∀ s ∈ assignments(M),
    (∃ b ∈ Structure.universe(N), N ⊨ φ[assign(s, x, b)]) →
      (∃ a ∈ Structure.universe(M), N ⊨ φ[assign(s, x, a)])
  shows ElementarySubstructure(L, M, N)

theorem Nonprincipal.exists (I : Set)
  requires infinite : Infinite(I)
  shows ∃ U, Nonprincipal(I, U)

-- in section Los: Signature(L), StructureFamily(L, I, Ms), Ultrafilter(I, U)
theorem Los.theorem (φ σ : Set)
  requires formula : φ ∈ formulas(L)
  requires representatives : σ ∈ functionSpace(ℕ, productUniverse(I, Ms))
  shows ultraproduct(L, I, U, Ms) ⊨ φ[classAssignment(I, U, Ms, σ)] ↔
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

-- Real closed fields and Tarski's theorem
predicate RealClosedField (R lt : Set) :=
  OrderedField(R, lt) ∧
  (∀ x ∈ Ring.carrier(R), (x = Ring.zero(R) ∨ relates(lt, Ring.zero(R), x)) →
    ∃ y ∈ Ring.carrier(R), call2(Ring.mul(R), y, y) = x) ∧
  (∀ cs, List(Ring.carrier(R), cs) → Odd(length{Ring.carrier(R)}(cs)) →
    ∃ x ∈ Ring.carrier(R), monicValue{Ring.carrier(R)}(identity(Ring.carrier(R)),
      Ring.add(R), Ring.mul(R), Ring.one(R), x, cs) = Ring.zero(R))

theorem hyperreals.non_archimedean_real_closed   -- section: Nonprincipal(ℕ, U)
  shows RealClosedField(hyperField(U), hyperLess(U)) ∧
    ¬Archimedean(hyperField(U), hyperLess(U))

theorem RealClosedField.iff_polynomial_ivp (R lt : Set)
  requires field : OrderedField(R, lt)
  shows RealClosedField(R, lt) ↔ PolynomialIVP(R, lt)

theorem signDiagram.lifting (β p : Set)
  requires sequence : MuchnikSequence(append{ringTerms}(p :: [], β))
  requires nonconstant : 1 < polyLength(p)
  shows ∃ lift, ∀ R, ∀ lt, ∀ s, RealClosedField(R, lt) →
    s ∈ assignments(orderedRingStructure(R, lt)) →
    lift(signDiagramOf(R, lt, s, β)) = signDiagramOf(R, lt, s, append{ringTerms}(p :: [], β))

theorem realClosedFields.quantifier_elimination (φ : Set)
  requires formula : φ ∈ formulas(orderedRingSignature)
  shows ∃ ψ ∈ formulas(orderedRingSignature), quantifierCount(ψ) = 0 ∧
    freeVars(ψ) ⊆ freeVars(φ) ∧
    (∀ R, ∀ lt, RealClosedField(R, lt) → ∀ s ∈ assignments(orderedRingStructure(R, lt)),
      orderedRingStructure(R, lt) ⊨ φ[s] ↔
        orderedRingStructure(R, lt) ⊨ ψ[s])

theorem realClosedFields.complete
  shows Complete(orderedRingSignature, rcfAxioms)

theorem RealClosedField.transfer_to_reals (σ R lt : Set)
  requires sentence : σ ∈ sentences(orderedRingSignature)
  requires closed : RealClosedField(R, lt)
  requires holds : orderedRingStructure(R, lt) ⊨ σ
  shows orderedRingStructure(realRing, realLess) ⊨ σ

theorem acf0.complete
  shows Complete(ringSignature, acf0Theory)

-- Keisler's calculus, in section Keisler: Nonprincipal(ℕ, U)
theorem derivative.standard_part (f : Set) (D X : Real)
  requires function : f : ℝ → ℝ
  requires derivative : HasDerivativeAt(f, D, X)
  shows ∀ dx, Infinitesimal(U, dx) → dx ≠ star(U)(realZero) →
    Limited(U, Δ(f, X, dx) / dx) ∧ st(Δ(f, X, dx) / dx) = D

theorem increment.square (dx : Set) (X : Real)
  requires small : dx ∈ hyperreals(U)
  shows Δ(square, X, dx) = dx * (star(U)(X + X) + dx)

theorem integral.standard_part (f : Set) (A B I : Real)
  requires less : A < B
  requires continuous : ContinuousOn(f, closedInterval(A, B))
  requires integral : HasRiemannIntegral(f, A, B, I)
  shows ∀ N, InfiniteHypernatural(U, N) →
    Limited(U, starSequence(U, leftRiemannSums(f, A, B))(N)) ∧
    st(starSequence(U, leftRiemannSums(f, A, B))(N)) = I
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
- **Löwenheim–Skolem**: the syntax is countable by explicit codes
  (`termCode`, `formulaCode`: a tag for each constructor paired with the
  codes of its fields, injective by structural induction over the terms
  together with the argument lists of lists of terms). For the downward
  theorem a query is a formula φ, a variable x, and a finite list ps of
  parameters, read as the assignment sending vᵢ to the i-th entry of ps
  (and to a fixed b₀ past its end); one choice function on the subsets of
  N picks an answer b with N ⊨ φ[ps, x ↦ b] when there is one. Stage 0
  is A ∪ {b₀}, and stage n + 1 adds the answers to the queries with
  parameters from stage n and the values of the operations on its tuples;
  each stage is countable (a countable image of formulas × ℕ × lists), so
  their union is, by `Countable.union`. It is closed under the operations,
  so it carries the induced substructure, and it passes the Tarski–Vaught
  test: the finitely many free variables of φ are below some m, the first
  m values of an assignment lie in one stage, and by the coincidence lemma
  the query with those m values as parameters asks the same question. The
  countable model is the hull of ∅ in any model; Łoś–Vaught takes
  countable models of T ∪ {σ} and T ∪ {¬σ}, which categoricity makes
  isomorphic.
- **Nonstandard arithmetic**: by `ultrapower.elementarily_equivalent`,
  the ultrapower satisfies true arithmetic. For the class of the identity,
  Łoś's theorem is applied to the atom `lessF(numeralT(n), v₀)` under the
  assignment whose every representative is the identity sequence: its
  truth set is {k | n < k}, cofinite, so in U by `Nonprincipal.cofinite`.
  The value of a numeral does not depend on the assignment
  (`numeralT.value_any`), and in ℕ it is the number itself. ℕ has no
  element above every numeral, and no structure with one is isomorphic to
  ℕ: an isomorphism sends the numeral k to the numeral k of M
  (`Embedding.value`), so the preimage k of c would satisfy k < k.
- **Back-and-forth**: enumerate A and B by the injections into ℕ, and
  build an increasing sequence of finite partial isomorphisms by recursion
  on n: stage n + 1 takes the point of A of index n forth and then the
  point of B of index n back (`PartialIsomorphism.extend_forth` and its
  mirror), each image or preimage being the candidate of least index. A new
  point goes where its cut puts it: the images of the smaller and of the
  larger points of the domain are finite, so a point between them exists
  by density. The union is the isomorphism. The same stages with B = ℚ
  give `Cantor.embeds_in_rationals`, the back steps adding nothing when A
  is not dense. No Choice: every step takes a least index.
- **DLO complete**: every structure of the order signature is, by the
  identity, the order structure of its own universe under the relation it
  holds of pairs (`structureLess`), so a model of the axioms is a dense
  order without endpoints on its universe (`dloAxioms.models_iff`, one
  axiom at a time through the universal closures). No finite models: a
  finite nonempty strict linear order has a greatest element
  (`StrictLinearOrder.greatest`, made public in BackAndForth), which no
  greatest element forbids. Categorical in ℵ₀ by `Cantor.back_and_forth`
  through `orderStructure.isomorphic_iff`, so complete by
  `LosVaught.test`; ℚ and ℝ are both models, hence elementarily
  equivalent by `Complete.iff_equivalent_models`.
- **Pseudofinite**: the ultraproduct structure of a family of fields is
  the structure of its ring (`ultraRing.structure`: its operations are a
  function on the five symbols, each read back from its ring operation,
  and it has no relations), so Łoś transfers ring sentences. The field
  axioms hold in every factor; "at least n elements" holds off
  `smallIndices(I, Ks, n)`, a finite set; each sentence of
  `finiteFieldTheory` holds everywhere. For characteristic zero, a field
  has characteristic zero or a prime q (`Field.characteristic`), and
  ¬(q · 1 = 0) fails only in the factor of characteristic q: in
  characteristic p, m · 1 ≠ 0 whenever p ∤ m, since by Fermat
  m · m^(p−2) = p·d + 1 and the two sides are 0 and 1. The same fact
  makes 0, 1, …, p − 1 distinct in 𝔽ₚ, so 𝔽ₚ has at least n elements for
  n ≤ p and the small indices of the prime fields lie below n.
- **Ax–Grothendieck**: pigeonhole in Fⁿ for F finite; a locally finite
  field reduces to a finite subfield holding the coefficients and the
  target point; `AxGrothendieckProperty.definable` and Łoś give the
  property in the ultraproduct of the closures of the 𝔽ₚ, an
  algebraically closed field of characteristic 0 (`acf0Theory`, whose
  axioms each hold in all but finitely many factors,
  `algebraicClosures.ultraproduct_acf0`); ℂ is another
  (`complexRing.acf0`), and `ACF0.transfer`, proved by the Muchnik
  method, carries the sentence to ℂ. The
  earlier route, Steinitz's isomorphism of the ultraproduct with ℂ by
  cardinality (`Steinitz`, `ultraRing.continuum`,
  `algebraicClosures.ultraproduct_complex`), stays in the blueprint as an
  optional alternative; it needs transcendence bases and Choice, and the
  completeness route needs neither.
- **The Muchnik method (Passmore variant)** [Passmore 2011, §2.1.3 and
  §2.2.3]. Muchnik's paper gives much less detail than this; the
  procedure formalized here follows my thesis and may differ from
  Muchnik's original. Collect the polynomials in x of a quantifier-free φ
  (`toPoly`), close them under tail, derivative, and pseudo-remainder
  (`muchnikClosure`, finite since each operation shortens the list,
  `muchnikClosure.finite`), and list the closure by degree
  (`MuchnikSequence.exists`). Its constant fragment comes first; the
  diagram of the constants at the parameters is just their signs. Each
  further member p is added by the lifting lemma: Case I, the leading
  coefficient vanishes at the parameters, gives p the row of its tail
  (`evalPoly.tail_of_leading_zero`); Case II.a, the outer columns, takes
  the sign of the leading coefficient and the parity of the degree
  (`OrderedField.eventual_domination`); Case II.b, a root of a lower q,
  takes the row of the pseudo-remainder with the sign of γᵏ
  (`prem.at_root`, `lifting.root_column`); Case II.c, between two roots,
  uses Rolle and the intermediate value property
  (`RealClosedField.polynomial_rolle`, `lifting.between_opposite`,
  `lifting.between_same`). By the prefix lemma (`MuchnikSequence.prefix`)
  the induction runs along the sequence (`signDiagram.from_constants`).
  The eliminated formula is the disjunction, over the sign columns of the
  constant fragment whose lifted diagram has a column satisfying φ, of the
  sign conditions of that column; unrealizable candidates contribute
  false disjuncts [Lemma 2.1.29]. Induction on φ gives full elimination,
  and a quantifier-free sentence compares integer numerals, so every
  ordered field decides it alike (`quantifierFree.sentence_uniform`):
  the theory is complete. Over ACF₀ the same induction lifts root
  diagrams, counting the new roots of p as its degree minus the
  multiplicities already present (`ACF0.root_count`, multiplicities read
  from the derivative rows, `rootMultiplicity`), every new root being
  simple (`ACF0.simple_of_not_derivative_root`).
- **Transfer for ACF₀ by the lifting step alone** (RootCounting,
  RootPatterns, RootDiagrams). For `ACF0.transfer` I do not build the
  eliminated formula. Over a finite set N of polynomials in x, the zero
  pattern of ξ is the set of members of N vanishing at ξ
  (`zeroPattern`); the members vanishing identically form the
  anti-pattern, realized by all but finitely many ξ (`antiPattern.realized`,
  by `characteristicZero.infinite`). Two pairs (K, s), (K', s') of ACF₀
  fields and assignments have the same diagram over N when the
  anti-patterns agree and every other pattern has fibers of the same size
  (`SameDiagram`). Along a Muchnik set, added by degree, the diagram
  extends: a constant splits nothing, a polynomial whose leading
  coefficient vanishes reads as its tail, and otherwise the pattern of an
  old root is read from the pseudo-remainder by the shortest non-vanishing
  member of the pattern (`premReads`, `oldRoots.fiber_reads`), while the
  new roots are simple and number the degree minus the multiplicities at
  the old ones (`roots.split`, `newRoots.simple`, `multiplicity.match`),
  sums over fibers matched pattern by pattern (`natSum.by_patterns`). So
  two fields whose constant members agree realize the same zero patterns
  (`pattern.transfer`). By induction on a formula, the differences of the
  sides of its equations, and under ∃x the coefficients of the constant
  members of the Muchnik closure of its terms read in x (`termsOf`), are
  finitely many ring terms whose vanishing decides the formula in every
  ACF₀ field (`termsOf.decides`). For a sentence all variables may be set
  to 0, where every ring term is an integer n·1 − m·1
  (`ringTerms.integer_valued`) and so vanishes alike in every field of
  characteristic 0: that is `ACF0.transfer`.
- **The Ax–Grothendieck sentence** (PolynomialMaps). For n and d, the
  monomials of degree at most d are finitely many (`monosUpTo.finite`,
  inside the box of exponents at most d); with an enumeration e of them and
  a coding G of the pairs (i, m) by the variables below L, the i-th
  polynomial is the term Σⱼ v_{G(i, e(j))} · ∏ₖ v_{b+k}^{e(j)(k)}
  (`polyT`), whose value at an assignment is the evaluation at the point
  in the variables b, …, b + n − 1 of the polynomial with the
  coefficients read from G (`polyT.value`, through
  `polynomialEvaluate.on_domain` and the enumeration of finite sums). The
  sentence closes, over all coefficient variables, "if the two points in
  the blocks at L and L + n have equal images then they are equal, then
  every point in the second block is the image of one in the first"
  (`injF.iff`, `surjF.iff`, over blocks of quantifiers with
  `allFrom.iff`); writing the coefficients of a given system into an
  assignment (`sourceAssign`) recovers it, so the sentence holds in a
  field exactly when the property does (`AxGrothendieckProperty.sentence`).
- **Real closed hyperreals**: each axiom of `rcfAxioms` is a sentence
  true in ℝ (`reals.real_closed`: square roots from `Real/Sqrt`, odd
  degree roots by the intermediate value theorem), so true in *ℝ by
  `hyperField.elementarily_equivalent`.
- **Keisler's calculus**: the derivative of x² is the standard part of
  Δy/Δx = 2x + Δx (`increment.square`), and the same algebra gives x³,
  1/x, and √x once `derivative.of_standard_part` turns a standard part
  into `HasDerivativeAt`. The integral theorem compares the left sums with
  the ε–δ Riemann sums through `HasRiemannIntegral`; the infinite sum
  theorem adds the N increments of an additive interval function and
  bounds the error by (max |ε|)·(B − A), infinitesimal; the fundamental
  theorem follows by the increment argument, the increment of the area
  function over dx lying between the extreme values of *f on [x, x + dx]
  times dx.
- **Hyperreals**: `transfer` is `diagonal.elementary` for the full
  structure. The ordered field of hyperreals is not reached by
  translating sentences into the full signature: the identity of *ℝ is an
  isomorphism from the ultrapower of (ℝ, 0, 1, +, ·, −, <) in the ordered
  ring signature onto `orderedRingStructure(hyperField(U), hyperLess(U))`,
  because the two ultrapowers have the same classes (both constant
  families have the functions ℕ → ℝ as their product) and each ring symbol
  acts on representatives as its full symbol does (`constSymbol`,
  `opSymbol`, `funSymbol`, `relSymbol`). Łoś for that ultrapower gives
  `hyperField.elementarily_equivalent`, and the ordered field axioms, true
  in ℝ, come across through `orderedFieldAxioms.models_iff`. ω is the
  class of (realNat(0), realNat(1), …), above realNat(n) on the cofinite
  set of indices past n; it is no star, since a real equals realNat(i) for
  at most one i and U holds no finite set.
- **Fields**: each axiom is read in a structure by
  `Models.allBelow_iff` (a universal closure holds when its body holds
  under every assignment) and the values of the term builders in the
  ring of the structure; the one-sided laws of the axioms give the
  two-sided laws of `IsField` by commutativity. The monic root sentences
  are read as the odd-degree ones of RealClosed: the coefficients
  v₀, …, vₙ₋₁ of an assignment form a `coefficientWindow`, and Horner's
  rule over it is `monicSum` plus the leading power. A field of nonzero
  characteristic has a prime characteristic by strong induction through
  a prime divisor and `IsCommRing.numeral_mul`.
- **Nonstandard analysis**: every hyperreal is the class of a sequence
  (`hyperreals.classes`), and the operations and the order of *ℝ act on
  representatives index by index (`starFun.class`, `starOp.class`,
  `starRel.class_iff`, `hyperClass.eq_iff` in Hyperreals). Nonstandard
  is proved on that footing rather than by transferring formulas: x is
  infinitesimal exactly when, for each standard r > 0, the indices where
  |g(i)| < r form a set of U, and every arithmetic fact is a real
  inequality on the meet of finitely many sets of U. The standard part of
  a limited [g] is the supremum of the reals r with {i : r < g(i)} ∈ U.
  Each characterization goes forward index by index from the ε–δ
  definition, and backward by contradiction: the failure of the ε–δ
  condition at a standard ε gives, by countable choice, a sequence of
  witnesses within 1/(i + 1), whose class refutes the nonstandard
  condition. The showcase theorems are algebra on infinitesimals as
  planned: for the chain rule, *f(A + h) − f(A) = h(D + ε) and
  *g(f(A) + k) − g(f(A)) = k(K + δ) with k = h(D + ε) give
  h(KD + Dδ + εK + εδ); when the increment k of f vanishes on a set of U,
  D is 0 and the error is 0. The intermediate value theorem takes, for
  each n, a step of the partition of [A, B] into n + 1 parts where f
  crosses V (one exists by induction along the partition), and C is the
  standard part of the class of the left ends; the right ends are one
  infinitesimal step away, so continuity at C within [A, B] puts f(C) on
  both sides of V. That a convergent sequence is bounded is proved
  directly, a bound on a prefix by induction plus the ε–N tail.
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
| Syntax | 1 | promoted: Logic/Syntax | 23 | medium: stage induction for the inversion lemmas |
| Semantics | 1 | promoted: Logic/Semantics | 33 | medium-large: the coincidence lemma, sentences |
| Morphisms | 1 | promoted: Logic/Morphisms | 11 | medium: isomorphism invariance, Tarski–Vaught |
| Filters | 2 | promoted: Set/Filter | 15 | medium: Zorn on filters, the cofinite filter |
| Ultraproduct | 2 | promoted: Logic/Ultraproduct | 13 | large: well-definedness on tuples of classes |
| Los | 2 | promoted: Logic/Los | 8 | large: the induction with the Choice step |
| Compactness | 2 | promoted: Logic/Compactness | 8 | medium-large: Scott's trick, FIP of `above` |
| LowenheimSkolem | 2 | promoted: Logic/LowenheimSkolem | 5 | large: countable syntax, the ω-closure, Łoś–Vaught |
| BackAndForth | 3 | promoted: Order/BackAndForth | 6 | large: the recursion of partial isomorphisms |
| DenseOrders | 3 | promoted: Logic/DenseOrders | 12 | medium: unfolding six axioms, categoricity |
| Arithmetic | 3 | promoted: Logic/Arithmetic | 9 | medium: numerals, the cofinite argument |
| Fields | 4 | promoted: Logic/Fields | 15 | large: the axiom sentences against `Field`, `OrderedField`, `IsAlgebraicallyClosed` |
| Hyperreals | 4 | promoted: Real/Hyperreal | 17 | large: the full structure, transfer, the field |
| Nonstandard | 4 | promoted: Real/Nonstandard | 25 | large: standard part, four characterizations, IVT |
| InfinitesimalCalculus | 4 | promoted: Real/InfinitesimalCalculus | 22 | large: the worked derivatives are small; hyperfinite sums, the integral as a standard part, the infinite sum theorem, and FTC are each medium-large; EVT by a hyperfinite maximum is medium |
| RealClosed | 4 | Algebra/OrderedField/RealClosed and Logic/RealClosed | 7 | medium: `reals.real_closed` from `Real/Sqrt` and the IVT; `rcfAxioms.models_iff` is unfolding; the F(√−1) characterization is large and later |
| HyperrealsRealClosed | 4 | Real/Hyperreal | 3 | small, by Łoś |
| ParametricPolynomials | 7 | promoted: Logic/ParametricPolynomials | 10 | medium-large: the term operations against evaluation, the pseudo-remainder identity |
| RealClosedPolynomials | 7 | Algebra/OrderedField/RealClosedPolynomials | 5 | large: Rolle and monotonicity without analysis; RCF ⇔ polynomial IVP needs the classical odd-degree and square-root constructions |
| Muchnik | 7 | promoted: Logic/Muchnik | 8 | medium: stage induction on lengths |
| SignDiagrams | 7 | Logic/RealClosed/SignDiagrams | 8 | large: existence and uniqueness of the minimal diagram, the four lifting cases |
| Tarski | 7 | Logic/RealClosed/Tarski | 8 | large: building ψ from the candidate columns, the induction on formulas, uniform decision of quantifier-free sentences |
| RootCounting | 7 | promoted: Algebra/Polynomial/RootCount | 75 | done: multiplicities from derivatives, the root count over ACF₀ |
| RootPatterns | 7 | promoted: Logic/AlgebraicallyClosed/RootPatterns | 56 | done: zero patterns and their fibers along a Muchnik set |
| RootDiagrams | 7 | Logic/AlgebraicallyClosed/RootDiagrams (`ACF0.transfer` and its lemmas are promoted there) | 5 | the multiset diagram's lifting, QE, and completeness still admitted |
| Frobenius | 5 | promoted: Algebra/Ring/Frobenius | 11 | done: the binomial theorem and p ∣ C(p, j) |
| RootAdjunction | 5 | promoted: Algebra/Field/RootAdjunction | 16 | done: leading coefficients of Horner forms, Zorn |
| SplittingRoots | 5 | promoted: Algebra/Field/SplittingRoots | 43 | done: splitting fields over any field, X^q − X separable |
| PowerRoots | 5 | promoted: Algebra/Field/FiniteFieldExistence | 19 | done: one field with all the roots, by a maximal ideal |
| PrimeClosure | 5 | promoted: Algebra/Field/FiniteFieldClosure | 24 | done: finite spans and the Frobenius pigeonhole |
| FiniteFields | 5 | promoted: Algebra/Field/Finite | 8 | done |
| Pseudofinite | 5 | promoted: Logic/Pseudofinite | 9 | medium, given Los and Fields |
| Steinitz (optional) | 5 | Algebra/Field/Steinitz | 5 | very large: transcendence bases; no longer on the Ax–Grothendieck path |
| PolynomialMaps | 5 | promoted: Logic/PolynomialMaps | 35 | done: the Ax–Grothendieck sentence for n and d |
| AxGrothendieck | 5 | promoted: Logic/AxGrothendieck | 8 | done |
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
  Pseudofinite --> Steinitz
  Pseudofinite --> AxGrothendieck
  RootDiagrams --> AxGrothendieck
  ParametricPolynomials --> PolynomialMaps
  PolynomialMaps --> AxGrothendieck
  Fields --> RealClosed
  RealClosed --> HyperrealsRealClosed
  Hyperreals --> HyperrealsRealClosed
  Fields --> ParametricPolynomials
  ParametricPolynomials --> Muchnik
  RealClosed --> RealClosedPolynomials
  ParametricPolynomials --> RealClosedPolynomials
  Muchnik --> SignDiagrams
  RealClosedPolynomials --> SignDiagrams
  SignDiagrams --> Tarski
  HyperrealsRealClosed --> Tarski
  ParametricPolynomials --> RootCounting
  RootCounting --> RootPatterns
  Muchnik --> RootPatterns
  RootPatterns --> RootDiagrams
  Nonstandard --> InfinitesimalCalculus
  Pseudofinite --> ValuedFields
  ValuedFields --> AxKochen
```

Library imports: `Syntax` takes `List.Lists`, `Set.Function.Space`, and
`Cardinal.Finite`; `Morphisms` takes `Set.Function.Composite`; `Filters` takes `Set.MaximalPrinciple`,
`Cardinal.Dominance`, and `Topology.CompactMore`; `Ultraproduct` takes
`Relation.Quotient`; `Compactness` takes `Combinatorics.Pigeonhole`; `LowenheimSkolem` takes `Cardinal.Countable` and
`Cardinal.Dominance`; `BackAndForth` takes `Rat.Density`,
`Rat.Countable`, `Cardinal.Dominance`, `Real.Core`,
`Combinatorics.Pigeonhole`, `List.IfThenElse`, and
`Set.Ordinal.Recursion`; `Fields` takes
`Algebra.Field.AlgebraicClosure` and `NumberTheory.Prime`; `FiniteFields`
takes `Algebra.Ring.Integers`, `Algebra.Ring.Subring`,
`Cardinal.Countable`, `Combinatorics.Pigeonhole`,
`NumberTheory.IntegerRemainder`, and `NumberTheory.Euler`; `Steinitz` takes `Complex.FundamentalTheorem`;
`AxGrothendieck` and `ValuedFields` take
`Algebra.Polynomial.BundledEvaluation` and `Cardinal.NaturalSum`,
`AxGrothendieck` also `Complex.Field`, and `ValuedFields` also
`Algebra.Ring.Quotient` and `Int.Order`; `RealClosed` takes
`Algebra.OrderedField.Defs`, `Nat.Parity`, `Real.Sqrt`, `Real.Field`,
`Real.Natural`, `Real.HarmonicSeries` (the Archimedean property),
`Real.Analysis.IntermediateValue`, and `Real.Analysis.Differentiation`
(constant functions are continuous);
`ParametricPolynomials` takes `List.TakeDrop`, `Cardinal.ListSupport`,
and `Algebra.Polynomial.Horner`; `RootCounting` takes
`Cardinal.NaturalSumLaws`, `Algebra.Polynomial.HornerRoots`, and
`Cardinal.Dominance`; `RootPatterns` takes `Cardinal.FiniteUnion`,
`Combinatorics.Partitions`, and `Combinatorics.ErdosSzekeres`;
`PolynomialMaps` takes `Algebra.Polynomial.BundledEvaluation`,
`Cardinal.NaturalSumLaws`, `Cardinal.Product`, and
`Combinatorics.Functions`; `InfinitesimalCalculus` takes
`Real.Analysis.Integration.IndefiniteIntegral`, `Real.Sqrt`, and
`Real.Analysis.OpenIntervals`; `Hyperreals`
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
4. **Wave 4, in parallel:** Ultraproduct; LowenheimSkolem; RealClosed;
   ParametricPolynomials. The Muchnik track needs only Fields and
   Semantics, so it can run beside the ultraproduct track from here on.
5. **Wave 5, in parallel:** Los, the heart, with one strong agent;
   Muchnik; RealClosedPolynomials.
6. **Wave 6, in parallel:** Compactness; Hyperreals; Pseudofinite;
   DenseOrders; SignDiagrams (one agent for the diagram and its
   uniqueness, one for the lifting cases); RootDiagrams.
7. **Wave 7, in parallel:** Arithmetic; Nonstandard (one agent for the
   orders of magnitude and the standard part, one for the
   characterizations, one for the showcase proofs);
   HyperrealsRealClosed; Tarski; AxGrothendieck (after RootDiagrams);
   ValuedFields.
8. **Wave 8, in parallel:** InfinitesimalCalculus (one agent for the
   derivatives and limits, one for hyperfinite sums, the integral, and
   FTC); AxKochen, then the stage 6 library as its own campaign.

Steinitz, now optional, goes to an algebra agent if it is wanted.

## Finite fields of every order and the closure of 𝔽ₚ: the plan

Cumulus has one-variable polynomials as Horner coefficient lists
(`monicValue`, `hornerAt`, synthetic division `hornerQuotient`), bundled
polynomial rings with evaluation, derivatives (`partialDerivative.mul`,
`.pow`), quotients by maximal ideals as fields, Zorn for maximal ideals,
the binomial theorem and p ∣ C(p, j), and finite spans of algebraic
elements (`AlgebraicOver.finite_adjoin`). It has no degree theory for
products and no construction of extension fields. I take the route that
needs the least of both: a polynomial is a monic coefficient list, a root
in an extension S along f : K → S is `monicValue(f, …, x, cs) = 0`, and
the only polynomial ring I use is K[X] itself.

1. **Frobenius** (new module). In a commutative ring with p · 1 = 0,
   (a + b)ᵖ = aᵖ + bᵖ by the binomial theorem, so x ↦ x^q, q = pⁿ, is
   additive; it is multiplicative always and sends −a to −aᵠ. In a field
   the fixed points of x ↦ x^q are closed under the field operations.
2. **RootAdjunction** (new module). A monic g of positive degree over a
   field K has a root in a field extension: K[X]/M for a maximal M ⊇ (g),
   with K mapping in through the constants and the class of X a root.
   The work is that (g) is proper, by leading coefficients of Horner
   forms: g·h has the top coefficient of h at degree deg g + deg h, and 1
   has none there. Choice enters once, for the maximal ideal (Zorn). A ZF
   route exists (an irreducible factor by induction on the degree and
   Bézout in K[X]) and needs the division algorithm, which Cumulus lacks.
3. **SplittingRoots** (new module). For q = pⁿ and g = X^q − X, divide
   out distinct roots r₁, …, r_k one at a time by synthetic division,
   keeping g(x) = (x − r₁)⋯(x − r_k)·h(x) for x in every commutative ring
   over K. While k < q, h has positive degree; adjoin a root y of h. It is
   a root of g, and it is new: if h(r_i) = 0 then, read in K[X] at X,
   g = (X − r_i)²·E, so the derivative g′ = q·X^(q−1) − 1 = −1 vanishes
   at r_i. After q steps h is 1, so the roots of g are exactly the q
   distinct r_i, and they form a subfield by (1): a field of order pⁿ
   (`FiniteField.exists_of_order`). The step runs over any field of
   characteristic p, so repeating it gives, for each N, a field where
   X^(pᵐ) − X has pᵐ distinct roots for every m ≤ N.
4. **The closure of 𝔽ₚ** (new module). Compactness gives a field Ω of
   characteristic p with pᵐ distinct roots of X^(pᵐ) − X for every m ≥ 1
   (one sentence for each m, each finite part satisfied by the field of
   step 3); dividing them out as in (3), X^(pᵐ) − X = ∏ (X − r) over them
   in every extension of Ω. K = {x ∈ Ω | x^(pᵐ) = x for some m ≥ 1} is a
   subfield by (1), countable (a countable union of finite sets) and
   locally finite (finitely many elements are fixed by one common power).
   It is algebraically closed: a monic h over K has its coefficients in
   one finite E = {x | x^(pᴺ) = x}; adjoin a root α of h over Ω. The span
   of E[α] is finite (`AlgebraicOver.finite_adjoin` over a finite E), so
   the Frobenius powers of α repeat, and injectivity gives α^(pᵐ) = α;
   the product form puts α among the roots in Ω, which lie in K. Choice
   enters through compactness (the ultrafilter) and the root adjunction.
   The directed union of the 𝔽_{p^{n!}} of the first plan needs
   embeddings between finite fields and a colimit construction, which is
   more work than the compactness route.

## Tarski's theorem: the route

Three routes to the completeness of the theory of real closed fields were
on the table, and the blueprint takes the Muchnik method.

- **Sturm and Thom over an arbitrary real closed field.** The CAD
  blueprint proves Sturm's theorem and Thom's lemma over ℝ on Horner
  pairs. Generalizing them would mean restating `RealSign`,
  `SignVariations`, `RealHorner`, `RealConstantSign`, `RealRootOrder`,
  `RealSquarefree`, `Sturm`, and `Thom` over the pieces of an ordered
  field with a real-closedness hypothesis, replacing ℝ's intermediate
  value theorem and derivative analysis by the polynomial facts of
  `RealClosedPolynomials`; the `Horner*` modules are already generic.
  Sturm counts roots, but quantifier elimination from it still needs a
  parametric sign determination (Ben-Or–Kozen–Reif or Tarski's own), a
  second large development.
- **Robinson.** Model completeness by real closures and Artin–Schreier
  theory, with the real algebraic numbers as the prime model. Cumulus
  lacks ordered field extensions, real closures (existence needs Zorn,
  so Choice), Artin–Schreier theory, algebraic field extensions with
  degrees, and the algebraic numbers. It proves completeness without
  elimination and without an algorithm.
- **Muchnik** [Passmore 2011, §2.1.3, §2.2.3]. One elementary induction
  on Muchnik sequences, with no root counting and no subresultants: the
  only facts about the field are the intermediate value property and
  Rolle's theorem for polynomials and eventual domination by the leading
  term, and the same machinery, with root diagrams, gives ACF₀. It is
  Choice-free and effective, it yields quantifier elimination, not only
  completeness, and it reuses the ordered-field vocabulary of this
  blueprint. This is the route I chose.

The CAD blueprint keeps its own purpose: the Muchnik method suffices for
completeness and decidability, while the geometric statements over ℝ,
cell decomposition and the semialgebraic projection theorem, are CAD's.
The two share the Horner-pair representation of a specialized polynomial
(`valueAt.horner`), so the univariate facts proved there for ℝ
(`RealRootOrder`, `RealConstantSign`) are the ℝ instances of the
`RealClosedPolynomials` statements.

## Real closed fields: R(√−1) and the polynomial facts, the plan

The polynomial facts that the lifting lemma of the Muchnik method reads are derived from
the classical axioms in three new modules and RealClosedPolynomials.

1. **ImaginaryField.** R(√−1) is `adjoinImaginary(R)` of RealClosed, pairs
   (a, b) with the usual operations (its operations are now written as
   lambdas, the same sets, so that their values compute). For an ordered
   field R it is a field (`imaginary.field`; a² + b² > 0 off the origin),
   with the ring embedding a ↦ (a, 0) (`realEmbedding.hom`), conjugation
   as a ring endomorphism that is an involution and fixes exactly the
   embedded elements (`conjugation.hom`, `.involution`, `.fixed`). When
   the nonnegative elements of R are squares every element of R(√−1) is a
   square (`imaginary.square_root`: with ρ = √(a² + b²), x² = (ρ + a)/2,
   y² = (ρ − a)/2, and 2xy = ±b), so every monic quadratic has a root
   (`imaginary.quadratic_root`). Cumulus has no quadratic extension of an
   abstract field (`Algebra/Field/QuadraticAdjoin` adjoins √d inside ℝ,
   and ℂ is built over ℝ only), so this is built here.
2. **PowerSums** (over any field L and any subset F of L closed under the
   ring operations and under division by the numerals 1, …, N). This is
   the symmetric-function step. The fundamental theorem on symmetric
   polynomials would need multivariate polynomials, permutations, and a
   leading-term induction; Laplace's argument only needs it for the
   coefficients of one product over the roots, and Newton's identities
   give that with lists and sums alone. For a list w of N elements of L,
   let a = `monicFactorCoefficients(w)` (Cumulus: the lower coefficients
   of ∏ (X − wᵢ)), Dₘ(x) the Horner value of the coefficients from m on
   (so Dₘ(0) = aₘ, D_N = 1, and Dₘ(x) = aₘ + x·Dₘ₊₁(x)), Pⱼ = Σ wᵢʲ and
   Sₘ⁽ʲ⁾ = Σ wᵢʲ·Dₘ(wᵢ). Then
   - Newton: Sₘ⁽⁰⁾ = m·aₘ for m ≤ N, by induction on w (the new list's
     Dₘ at x is aₘ₋₁ + (x − r)·Dₘ(x));
   - Sₘ⁽ʲ⁾ = aₘ·Pⱼ + Sₘ₊₁⁽ʲ⁺¹⁾, S_N⁽ʲ⁾ = Pⱼ, and S₀⁽ʲ⁾ = 0 (each wᵢ is a
     root), so (N − m)·aₘ = −Sₘ₊₁⁽¹⁾.
   From these, by induction on N − m, all power sums in F give all aₘ in F
   (`powerSums.coefficients`), and by strong induction on j all aₘ in F
   give all power sums in F (`coefficients.power_sums`). Then for the list
   of pairwise products w₍ᵢ₎w₍ⱼ₎, i < j (`pairProducts`), 2·Pⱼ(pairs) =
   Pⱼ(w)² − P₂ⱼ(w), and for the shifted list wᵢ + c the power sums are
   Σ wᵢʲ·h(wᵢ) for h = (X + c)ʲ with coefficients in F. So if the
   coefficients of ∏ (X − wᵢ) lie in F, so do those of
   ∏_{i<j} (X − (wᵢ + c)(wⱼ + c)), for every c ∈ F.
   Two monic coefficient lists of one length with the same values on an
   infinite field are equal (`monicValue.coefficients_unique`, from
   `hornerAt.exists_nonzero_avoiding_of_coefficient`), which identifies
   the coefficients of the split polynomial with those of the product.
3. **Laplace.** Every monic polynomial over R of degree 2ᵏ·m, m odd, has
   a root in R(√−1), by induction on k. For k = 0 it is the odd-degree
   axiom. For k ≥ 1 take a splitting field L of the polynomial over
   R(√−1) (`IsField.splitting_field`) with roots r₁, …, r_n in L. For
   c = 0, 1, …, M (M the number of pairs) the polynomial
   ∏_{i<j} (X − (rᵢ + c)(rⱼ + c)) has its coefficients in the image of R
   (step 2), so it is the image of a real monic polynomial of degree
   n(n − 1)/2 = 2ᵏ⁻¹·m(n − 1) with m(n − 1) odd; by induction it has a
   root in R(√−1), which is one of the (rᵢ + c)(rⱼ + c). Two values of c
   share a pair of roots (y, y′) (pigeonhole on the finite set of pairs of
   roots), so y + y′ and y·y′ lie in the image of R(√−1), and y is a root
   of a quadratic over R(√−1), which has its roots there (step 1): the
   root of the polynomial lies in R(√−1). A monic polynomial p over
   R(√−1) becomes real as p·p̄ (its coefficients are fixed by
   conjugation), and a root z of p·p̄ is a root of p or z̄ is. Backward,
   if R(√−1) is algebraically closed, square roots come from the roots of
   X² − (x, 0), and an odd-degree real polynomial has a real root by
   induction on the degree: a nonreal root z gives the real factor
   (X − z)(X − z̄), and the quotient is real and of odd degree.
   `RealClosedField.iff_imaginary_closed` moves from RealClosed to
   Laplace, which imports the modules above, themselves importing
   RealClosed; its statement is unchanged.
4. **RealClosedPolynomials.** Over a real closed field a polynomial with
   no root in [a, b] is a product of a constant, linear factors X − r with
   r outside [a, b], and factors (X − u)² + v² that are positive
   everywhere, so it keeps its sign on [a, b]: the intermediate value
   property. Rolle's theorem follows by dividing out the multiplicities
   of a and b at consecutive roots and applying the intermediate value
   property to the cofactor of the derivative, and monotonicity from
   Rolle.

## A book chapter: calculus with infinitesimals

The `InfinitesimalCalculus` and `Nonstandard` modules are written to be
read beside the ε–δ modules of `Real/Analysis`, for a chapter of
*Mathematics in Grace17* in which the reader does calculus as Keisler's
students do and then compares.

1. **Hyperreals.** *ℝ as ℝ^ℕ/U; infinitesimals exist
   (`Infinitesimal.exists`); `x ≈ y`; finite and infinite hyperreals; the
   standard part (`standardPart.close`, `.add`, `.mul`). Try it: compute
   *f at the class of (1, 1/2, 1/3, …) with `starFun.class`.
2. **The derivative by increments.** Δy = *f(x + Δx) − f(x); f′(x) =
   st(Δy/Δx) (`derivative.standard_part`, `derivative.of_standard_part`);
   the worked derivatives of x², x³, 1/x, √x, each a few lines of algebra
   on the increment. The ε–δ side: `HasDerivativeAt` and its proofs in
   `Real/Analysis/Differentiation`.
3. **The rules.** Sum, product, and chain rule (`nonstandard.sum_rule`,
   `.product_rule`, `.chain_rule`) against `HasDerivativeAt.add`,
   `.mul`, `.comp`: the nonstandard chain rule is the product
   h(D + ε)(K + δ) = h(KD + η), where the ε–δ proof juggles two radii.
4. **Limits and continuity.** `TendsToAt.iff_infinitesimal`,
   `ContinuousAt.iff_nonstandard`; the intermediate and extreme value
   theorems by hyperfinite partitions (`nonstandard.intermediate_value`,
   `extreme_value.maximum`), against the supremum arguments of
   `Real/Analysis/IntermediateValue` and `ExtremeValue`; the mean value
   theorem from them.
5. **The integral as an infinite sum.** Hyperfinite sums
   (`hyperfiniteSum.succ`); ∫ₐᵇ f = st(Σ_{k<N} *f(a + kΔx)Δx)
   (`integral.standard_part`) against `HasRiemannIntegral`; the infinite
   sum theorem.
6. **The fundamental theorem.** `fundamental_theorem.derivative` and
   `.antiderivative` by the increment argument, against
   `Real/Analysis/Integration/FTCFirst`.

Each section ends with the Try-it exercises of the book: step through the
nonstandard proof, change a function, and prove the next example.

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

9. **An `if` is accepted only at the top of a clause body.** The clause
   `| K, s, ξ, p :: rest => (if evalIn(K, s, p, ξ) = Ring.zero(K) then
   Bool.false else Bool.true) :: nullityColumn(K, s, ξ, rest)` is refused
   with `no notation for = is in scope here; import the module that
   declares it, or declare the notation`, as are the comprehensions of
   gaps 2–4. The documentation says so (the body's `if`s stand at the top
   or in branches), but a conditional as an operand is ordinary
   mathematics. Workaround: a helper `def` holding the `if` (`nullity`,
   `status`).
10. **A prefix notation supplied by a hypothesis needs a carrier.**
    `notation prefix 95 "*" => starFun(U, _) via hypothesis
    Nonprincipal(ℕ, U)` is refused with `expected infix, prefix, postfix,
    alias, or typed numeral notation`; adding `for hyperreals(U)` makes it
    work, and then `*f` reads as `starFun(U, f)` while a real `a * b`
    stays real multiplication. The message should say that `for` is
    missing.
11. **Placement by hypothesis notations sees memberships only.** `x + dx`
    with `Infinitesimal(U, dx)` in scope, or `N + 1` with `N ∈
    hypernaturals(U)`, is refused with `cannot resolve notation + for
    operand types Set, ?; candidates are untyped; Nat; Ordinal; Integer;
    Rational; Real` until an instance proves `dx ∈ hyperreals(U)` from
    the predicate. Instances do it (`Infinitesimal.hyperreal`,
    `hypernaturals.hyperreal`), but an instance cannot go from `x ∈
    starSet(U, S)` to `x ∈ hyperreals(U)`: `instance variables must occur
    in its conclusion or in a hypothesis-shaped premise; unconstrained:
    S`. A subset fact `starSet(U, S) ⊆ hyperreals(U)` should place the
    members of the subset.

12. **A finite-set induction without its library names a theorem, not a
    module.** `induction finite with G a` in a module that does not import
    `Cardinal.Counting` is refused with `unknown finite-set induction
    theorem Finite.induction`, where `if … then … else …` says `needs its
    laws: import Grace.Cumulus.List.IfThenElse`. The message should name
    the module to import.
13. **An inferred measure without its library blames the definition.** A
    recursive `def` on `n - 1` in a module that does not import
    `Set.Ordinal.Recursion` is refused with `bfStage calls itself, and no
    parameter or pair of parameters decreases at every call by omega; write
    its measure after the body`, although `n` decreases; with `measure n by
    omega` written, the message is the right one, `a definition by a
    measure is built from measureOrder.wellFounded and the rest of
    Grace.Cumulus.Set.Ordinal.Recursion; import it`. The inferred path
    should say the same.
14. **`rw` misses an occurrence under a quantifier in a later conjunct.**
    With `same : twiceSet(t) = u`, the goal `Nonempty(twiceSet(t)) ∧ (∀ a
    ∈ A, a ∈ twiceSet(t))` becomes `Nonempty(u) ∧ (∀ a ∈ A, a ∈
    twiceSet(t))` after `rw same`; the goal `∀ a ∈ A, a ∈ twiceSet(t)`
    alone is rewritten. Workaround: rewrite again after `refine`, or
    rewrite the facts instead (`rw ← (bfStage.succ at …) at grows,
    covers`).

17. **A failure in a private theorem is reported under the public theorem
    before it.** In Semantics, `unknown proof argList.shape; no local fact
    of this proof and no declaration in scope has this name`, raised in the
    private `value.wellFormed`, is reported with `theorem:
    ModelTheory.Semantics.value.app`, and `g17 goal` at a line of the
    private `assign.relates_iff` answers with `theorem:
    ModelTheory.Semantics.assignments.nonempty` and that theorem's
    `lineStart`. The diagnostic should name the private theorem.
18. **The helper of a comprehension inside a definition prints without its
    prefix.** `def assign (s x a : Set) : Set := {p ∈ s | ∀ b, p ≠ (x, b)}
    ∪ {(x, a)}` makes the helper `assign.family`, which the goal pane
    prints as `family(s, x, a)`; `unfold family at kept` is then refused
    with `unknown proof family; no local fact of this proof and no
    declaration in scope has this name`. The printed name should be
    `assign.family`, whose law `assign.family.membership` is what works.
19. **`simp` unfolds a difference in a hypothesis but not in the goal.**
    With `s ∈ assignments(M)` and `s ∉ satisfies(M, φ)` in scope, `simp`
    on the goal `s ∈ assignments(M) ∖ satisfies(M, φ)` fails with
    `simplification did not close the logical goal s ∈
    difference(assignments(M), satisfies(M, φ))`, while `simp at member`
    turns the same membership in a hypothesis into the conjunction. The
    same holds for intersections: with `xs ∈ tuples(M.universe,
    L.relArity(r))` in scope, `simp [hxs]` on `xs ∈ N.rel(r) ∩
    tuples(M.universe, L.relArity(r)) ↔ xs ∈ N.rel(r)` fails with
    `simplification did not close the logical goal xs ∈ N.rel(r)`.
    Workaround: `difference.membership.backward`,
    `intersection.membership.backward`.
20. **A `serve` session keeps a dependency that was edited on disk.** With
    one `g17 serve --port 0` session, after `theorem assignments.mem_iff`
    was made public in Semantics.g17, a `check` of Morphisms.g17 (which
    imports Semantics) still failed with `unknown proof
    assignments.mem_iff; ModelTheory.Semantics.assignments.mem_iff in
    module ModelTheory.Semantics is private to its module`; a new session
    checked the same files. The machine interface says a dependency
    rewritten between two requests is read again.
15. **A generalized variable used before it is introduced is reported at
    the `induction` line.** In `induction n generalizing φ with`, a branch
    that uses `φ` without `intros φ …` fails with `unknown variable or
    constant φ` at the column of `φ` in the `induction` line, not at the
    use.
16. **A step after a goal `simp` closed is reported as a dedent.** `have
    applied : t ∈ applications(…)` proved by `simp [applications]` and then
    `exact ⟨ts, tuple, rfl⟩` fails with `dedent after completing local
    proof applied`; the message should say that `simp` already closed the
    goal.
21. **No Replacement by a formula, and no unbounded definite
    description.** Scott's trick needs the least ordinal α such that V(α)
    holds a model of Δ, as a function of Δ, so that Replacement collects
    those ordinals over the finite parts of T. The kernel's Replacement
    event takes an arbitrary functional relation, but the surface admits
    only images of terms: `def leastRanks (L T : Set) : Set := {α | Δ ∈
    finiteParts(T), α ∈ Ordinal ∧ (∃ M ∈ V(α), ModelOf(L, M, Δ))}` is
    refused with `no notation for ∈ is in scope here; import the module
    that declares it, or declare the notation`, and a `defunique` needs a
    bounding set, `defunique leastModelRank (L Δ : Set) (α : Set) := …` being
    refused with ``expected `defunique f (parameters) (x ∈ A) := predicate`
    followed by an existence proof``. Resolved by `defimage`, Replacement
    by a formula with its functionality as the obligation:
    `Satisfiable.models_family` collects the least ranks with `defimage
    leastRanks (L T : Set) := {α | Δ ∈ finiteParts(T), LeastModelRank(L,
    Δ, α)}` and chooses the models from the union of the stages V(α).
22. **`rw` with an equation of a recursive definition is not uniform under
    a later conjunct.** In `differentFrom.formula`, `rw differentFrom` on
    the goal `differentFrom(j, 0) ∈ formulas(L) ∧ (∀ x ∈
    freeVars(differentFrom(j, 0)), …)` rewrote only the first conjunct (as
    in gap 14), while the same step in `pairwiseDistinct.formula` rewrote
    both. Workaround: `try rw differentFrom at hx` after `intros`.
23. **`simp` does not refute a membership in the natural 0.** With `hi : i ∈
    0` for the `Nat` zero, `simp at hi` leaves the goal open (`the branch
    opened at line 385 (intro holds) ends with 1 goal unproved`); `rw
    nat.zero at hi` first, giving `i ∈ ∅`, lets `simp at hi` close it.
24. **A nested anonymous constructor after a witness leaves its holes
    unfilled.** `refine ⟨h, ⟨⟨structureU, structureJ, injective, ?_, ?_⟩,
    surjective⟩⟩` for `∃ h, Isomorphism(L, h, M, N)` fails at the `refine`
    line with `2 goals remain; next is ∀ f ∈ L.funs, …`, though the two
    bullets that follow prove them; `witness h` and then `refine
    ⟨⟨structureU, structureJ, injective, ?_, ?_⟩, surjective⟩` works.
    The same holds without a witness: `refine ⟨⟨zero, ?_⟩, ⟨one, ?_⟩, ⟨add,
    ?_⟩, ⟨mul, ?_⟩, ⟨neg, ?_⟩⟩` for five conjunctions fails with `1 goal
    remains; next is termVars(negT(a)) ⊆ n`. Workaround: prove each part
    with `have` and close with one anonymous constructor.
25. **A lambda of a definition does not match the same lambda written in
    a proof.** After `unfold star` and `unfold diagonal`, the goal
    `(a ∈ Structure.universe(fullStructure(ℝ)) ↦ ultraClass(ℕ, U,
    constantFamily(ℕ, fullStructure(ℝ)), (i ∈ ℕ ↦ a))) : … → hyperreals(U)`
    is refused by `apply LambdaOn.function_between with lambda`, where
    `lambda` states `LambdaOn` of the lambda as printed, with `named
    premise lambda (LambdaOn((x ∈ Structure.universe(fullStructure(ℝ)) ↦
    …))) matches no requirement; requirement 1 is LambdaOn(f, A)`, and by
    `typecheck` with `typecheck could not infer FunctionBetween((x ∈
    Structure.universe(fullStructure(ℝ)) ↦ …), …)`. The lifted lambda of
    `diagonal` and the written one print alike but are different terms.
    Workaround: the typing of `star(U)` from `diagonal.embedding`.
26. **A rule applied `with` several facts inside a rewrite list is split
    at its commas.** `rw [Satisfies.imp_iff with hs, lessF.satisfies_iff
    with structure, hs, tX, tY]` fails with `rewrite needs an equality or
    an equivalence, under ∀ and premises; the rule states s ∈
    assignments(M)`, and `rw [closure, Models.allBelow_iff with structure,
    body.left]` with `… but its premise eq(addT(vx, zeroT), vx) ∈
    formulas(L) is not established`. Parenthesizing the entry works; the
    message should say so, as the one for an `at` list does. A projection
    of an applied theorem is refused as a rule, `unknown rule
    (nullaryOp.function with constant).right`, though `exact` and `have`
    accept it.
27. **Rewriting several hypotheses needs every rule to match each.** `rw
    [realRing.carrierOf, realRing.addOf, realRing.zeroOf] at i0, i2` fails
    with `rewrite rule realRing.carrierOf (realRing.carrier = ℝ) does not
    match i0 : ringInterpretation(realRing)(0) = nullaryOp(realRing.zero)`.
    Rules that match nothing in one of the hypotheses could be skipped
    there. Workaround: one `rw` per hypothesis.
28. **A private theorem of a section takes the section hypotheses, and a
    rewrite with it says only that it does not match.** In section
    Hyperreals, `rw [relationSupport.mem_iff, …]` with a helper that does
    not mention U fails with `rewrite rule relationSupport.mem_iff (i ∈
    relationSupport(…) ↔ …) does not match the goal i ∈ relationSupport(ℕ,
    constantFamily(ℕ, fullStructure(ℝ)), setSymbol(S), [g]) ↔ …`, although
    the left side matches: the missing premise is the section hypothesis
    `free`. Workaround: state such helpers before the section.
29. **`unknown tactic` for a tactic given too many names.** `intro every
    s hs` and `unfold relates ringArities at hy, hz` fail with `unknown
    tactic` and nothing else; `intros every s hs` and one `unfold` per
    name work. A dotted local name, `have single.value : …`, fails the
    same way.

Gaps 14 and 20 recur: `rw [universeP, universeQ]` on an `Isomorphism`
goal rewrites the first conjuncts but not the universes inside the
quantified `funcs` and `rels` conjuncts, and a `serve` session kept the
private `tuples.one` of Fields after it was made public (`unknown proof
tuples.one; ModelTheory.Fields.tuples.one in module ModelTheory.Fields is
private to its module`) until a new session.

30. **A lambda in a goal after `induction` on a list is not the lambda
    written with the same text.** In `reals.monic_continuous`, stated as
    `Continuous((x ∈ ℝ ↦ monicValue{ℝ}(…, x, cs)))` with `(cs : List(ℝ))`,
    the nil case proved `Continuous((y ∈ ℝ ↦ monicValue{ℝ}(…, y, [])))`
    and `exact` answered `proof establishes Continuous((x ∈ ℝ ↦
    monicValue(ℝ, identity(ℝ), realAdd, realMul, realOne, x, []))), but the
    goal is Continuous((x ∈ ℝ ↦ monicValue(ℝ, identity(ℝ), realAdd,
    realMul, realOne, x, [])))`; with the premises named instead,
    `Continuous.of_pointwise: named premise function
    (FunctionBetween((x ∈ ℝ ↦ …), ℝ, ℝ)) matches no requirement`. The two
    terms print alike and are different lambdas. Workaround: state the
    lemma for every g with `∀ x ∈ ℝ, g(x) = …` and instantiate it with a
    lambda only outside the induction.
31. **A comparison with an unplaced operand reads in ℕ without a word.**
    `shows … 1 ≤ monicValue{ℝ}(identity(ℝ), realAdd, realMul, realOne,
    x, cs)` is accepted as the natural-number order, and the proof then
    fails in `linarith` with `arith could not construct the negated
    comparison: realOne is not known to be a natural number`. Workaround:
    `(1:R) ≤ …`. Fixed in the blueprint: the typing rule
    `monicValue.real` of RealClosed (Horner evaluation with real
    operations, `f : A → ℝ`, `plus, times : ℝ × ℝ → ℝ`, `unit, x ∈ ℝ`,
    concludes `monicValue{A}(f, plus, times, unit, x, cs) ∈ ℝ`, at
    distinct variables as a rule must) places the value, and `g17
    elaborate` now reads the comparison as `relates(realLe, realOne,
    monicValue(…))`. The system should still refuse an unplaced
    comparison rather than read it in ℕ.
32. **`succ(…)` in a `have` inside an induction branch is not placed in
    ℕ.** In `induction k generalizing start with | succ(j) using ih`,
    `have shift : succ(start) + j = start + succ(j) by …` fails with
    `cannot resolve notation + for operand types Nat, ?; candidates are
    Nat; untyped; Ordinal; Integer; Rational; Real`, while the same line
    checks in `coefficientWindow.length_below` of `List/Sequence`; in
    `shiftUp.shape` of ParametricPolynomials, `have sum :
    succ(length{ringTerms}(p) + j) = length{ringTerms}(p) + succ(j)` fails
    the same way, with `Nat(j)` in context, and `length{ringTerms}(p) + j +
    1 = length{ringTerms}(p) + (j + 1)` checks. Workarounds: `j + 1`, or
    `add.successor_shift at start, j`. The reading depends on what else
    is loaded: in `muchnikStage.new` of Muchnik, `have old : … ∨
    polyLength(p) + succ(j) ≤ D` checks when Muchnik.g17 is checked
    alone, in a `serve` session or by `g17 check`, and fails with the
    message above in the whole-blueprint check of
    `blueprint-model-theory.test.ts`. Gap 17 recurs here as well:
    failures in the private helpers of RealClosed and ParametricPolynomials
    are reported under the public theorem or definition before them.
33. **`omega` misses a nested truncated difference.** In
    `MuchnikSequence.leading_row`, with `pNat : Nat(polyLength(p))` and
    `1 < polyLength(p)` in scope, `have one : polyLength(p) -
    (polyLength(p) - 1) = 1 by omega` fails with `omega could not prove
    polyLength(p) - (polyLength(p) - 1) = 1 from the linear facts about
    integers in context`, and after writing polyLength(p) as `1 + 1 + d`
    with `omega could not prove 1 + 1 + d - (1 + 1 + d - 1) = 1`; the
    single difference `1 + (polyLength(p) - 1) = polyLength(p)` is proved.
    Workaround: that fact and `sub.add_right at 1, polyLength(p) - 1`.
34. **`linarith` does not read an abstract ordered field.** Under
    `OrderedField(R, lt)` with `a, b ∈ R.carrier` and `relates(lt, a, b)`,
    the goal `relates(lt, a + a, b + b)` fails with `linarith cannot read
    relates(lt, R.add(a, a), R.add(b, b)) as linear arithmetic it decides:
    arith decides equalities and comparisons of naturals, and linarith
    comparisons over ℝ, ℚ, and ℤ with the operands' sorts in context`.
    RealClosedPolynomials argues about signs in an arbitrary ordered field
    (the Cauchy bound of `eventual_domination`, the sign changes of
    `iff_polynomial_ivp`), and every such step is then a chain of
    `IsOrderedField` lemmas by hand.

35. **A carrier notation reads `∈ U` as membership in the carrier.**
    Under `notation infixl 60 "+" => hyperAdd(U, _, _) via hypothesis
    Nonprincipal(ℕ, U) for hyperreals(U)` (InfinitesimalCalculus), the
    formula `A ∈ U` elaborates as `A ∈ hyperreals(U)`: `g17 elaborate 'A
    ∈ U' --variables '(A : Set)'` in the section prints `A ∈
    hyperreals(U)`. So a statement about the ultrafilter itself, such as
    `requires nonzero : nonzeroIndices(k) ∈ U`, silently means something
    else. Workaround: state such facts through a lemma of a module without
    the notation (`hyperDiv.cancel` asks `hyperClass(U, k) ≠
    star(U)(realZero)` and derives the set of U inside).

36. **A ring variable named like a natural-number constant shadows it in
    `arith`.** In a section with `variable (A add zero neg mul one : Set)`
    and `notation ring R := (A, add, zero, neg, mul, one)`, a natural fact
    such as `k + 0 = q` fails in `arith` with "cannot read zero < zero":
    the literal 0 is read as the ring's `zero`. Renaming the variable to
    `z` does not help inside a `notation ring` section (the literal is then
    the ring's numeral, "cannot read z < z"), and a bare `1` in an `at`
    list becomes the ring's one ("application needs unit : ℕ"). Minimal
    reproduction: the section above with `theorem t (k q : Nat) requires
    h : k + 0 = q shows k = q proof arith`. Workaround: every natural
    step in a private lemma outside the section, and `(1:N)` in `at`
    lists; `omega` needs `Grace.Cumulus.Int` besides.
37. **A literal index set in `notation ring P := R[1]` makes every later
    literal ambiguous.** `polynomialVariable(1, R, 0)` inside `P[…]` is
    refused ("the literal 1 fills polynomialVariable's parameter I beside
    no element of the ring P"), and `(1:N)` then moves the complaint to the
    next literal. Workaround: a section over a variable index set I and
    index j with the hypothesis that every monomial is a power of X_j,
    instantiated at 1 and 0 outside the section.
38. **`monicValue{T}` with a list typed over a subset T cannot be compared
    with `monicValue{A}` in a statement.** A theorem with `(cs : List(T))`
    stating `monicValue{A}(…, cs)` is refused with "incompatible soft type
    for argument cs of monicValue", even with `requires List(A, cs)`.
    Workaround: state both sides with `{T}` and change the carrier inside
    a proof through `monicValue.mapped_coefficients` and the inclusion.

39. **A continuation line that begins with `structure` ends the tactic.**
    With a local proof named `structure`, `have h := conjAll.iff at
    ringSignature, M, G, k with` followed by a line `structure` leaves the
    branch with its goal unproved ("the branch opened at line … ends with
    1 goal unproved"), as if the line were a new declaration. Workaround:
    break before `with`, so the continuation reads `with structure`.
40. **The predecessor bound by `succ(j)` has no sort for `+` in a
    recursive `def`.** `def allFrom (k b : Nat, φ : Set) → Set | zero, b,
    φ => φ | succ(j), b, φ => all(b + j, allFrom(j, b, φ))` is refused with
    "cannot resolve notation + for operand types Nat, ?". Workaround:
    `add(b, j)`.
41. **`induction` cannot run inside a `have`.** After `intros k hk`, a
    local proof that runs `induction k` fails with "unknown induction
    variable k". Workaround: a separate theorem over `(k : Nat)`
    (`polyT.partial`).
42. **`rw` with an equation does not reach under a binder.** With
    `listed : termsOf(Formula.eq(t, u)) = {addT(t, negT(u))}`, `rw listed`
    leaves the occurrence inside `∀ K, ∀ s, … → Finite(termsOf(…))`
    unchanged. Workaround: `intros` first, then `rw`.

## References

- [Passmore 2011] Grant Olney Passmore, *Combined Decision Procedures for
  Nonlinear Arithmetics, Real and Complex*, PhD thesis, University of
  Edinburgh, 2011. Chapter 2: §2.1.2 (the ACF axioms, Def. 2.1.8), §2.1.3
  (ACF₀ quantifier elimination: root diagrams, Defs. 2.1.10–2.1.15 and
  Lemma 2.1.15; Muchnik sets and sequences, Defs. 2.1.16–2.1.25 and
  Lemmas 2.1.24, 2.1.26; single-quantifier elimination, Thm. 2.1.30 and
  Lemma 2.1.31), §2.2.2 (the RCF axioms, Def. 2.2.2), §2.2.3 (RCF
  quantifier elimination: sign diagrams, Defs. 2.2.3–2.2.12 and Lemma
  2.2.13; Thm. 2.2.16; the diagram lifting lemma 2.2.17).
- H. Jerome Keisler, *Elementary Calculus: An Infinitesimal Approach*.

## Ax–Grothendieck status

`complexes.ax_grothendieck` is proved with no admitted dependency:
`g17 check --json --audit` on AxGrothendieck lists no sorry among its
dependencies. The two admissions it rested on are gone:
`ACF0.transfer` is proved by the Muchnik method (RootCounting,
RootPatterns, RootDiagrams), and `AxGrothendieckProperty.definable` by
the sentence of PolynomialMaps. Choice enters through the nonprincipal
ultrafilter and Łoś, `closures.family`, and the library's fundamental
theorem of algebra behind `complexRing.acf0`; the transfer and the
definability are ZF. RootDiagrams still admits the root diagram lifting,
quantifier elimination, completeness of ACF₀, and the uniformity of
quantifier-free sentences; none of them is on the path.

## Status

<!-- blueprint-status -->
| module | theorems | proved | admitted |
|---|---:|---:|---:|
| ModelTheory.Arithmetic | 39 | 39 | 0 |
| ModelTheory.AxGrothendieck | 24 | 24 | 0 |
| ModelTheory.AxKochen | 6 | 0 | 6 |
| ModelTheory.BackAndForth | 47 | 47 | 0 |
| ModelTheory.Compactness | 21 | 21 | 0 |
| ModelTheory.DenseOrders | 49 | 49 | 0 |
| ModelTheory.Fields | 122 | 122 | 0 |
| ModelTheory.Filters | 20 | 20 | 0 |
| ModelTheory.FiniteFields | 24 | 24 | 0 |
| ModelTheory.Frobenius | 11 | 11 | 0 |
| ModelTheory.Hyperreals | 69 | 69 | 0 |
| ModelTheory.HyperrealsRealClosed | 5 | 5 | 0 |
| ModelTheory.ImaginaryField | 54 | 54 | 0 |
| ModelTheory.InfinitesimalCalculus | 46 | 46 | 0 |
| ModelTheory.Laplace | 56 | 56 | 0 |
| ModelTheory.Los | 21 | 21 | 0 |
| ModelTheory.LowenheimSkolem | 53 | 53 | 0 |
| ModelTheory.Morphisms | 24 | 24 | 0 |
| ModelTheory.Muchnik | 49 | 49 | 0 |
| ModelTheory.Nonstandard | 90 | 90 | 0 |
| ModelTheory.ParametricPolynomials | 71 | 71 | 0 |
| ModelTheory.PolynomialMaps | 35 | 35 | 0 |
| ModelTheory.PowerRoots | 19 | 19 | 0 |
| ModelTheory.PowerSums | 75 | 75 | 0 |
| ModelTheory.PrimeClosure | 24 | 24 | 0 |
| ModelTheory.Pseudofinite | 30 | 30 | 0 |
| ModelTheory.RealClosed | 44 | 44 | 0 |
| ModelTheory.RealClosedPolynomials | 5 | 0 | 5 |
| ModelTheory.RootAdjunction | 16 | 16 | 0 |
| ModelTheory.RootCounting | 75 | 75 | 0 |
| ModelTheory.RootDiagrams | 20 | 15 | 5 |
| ModelTheory.RootPatterns | 56 | 56 | 0 |
| ModelTheory.Semantics | 51 | 51 | 0 |
| ModelTheory.SignDiagrams | 10 | 1 | 9 |
| ModelTheory.SplittingRoots | 43 | 43 | 0 |
| ModelTheory.Steinitz | 5 | 0 | 5 |
| ModelTheory.Syntax | 77 | 77 | 0 |
| ModelTheory.Tarski | 8 | 0 | 8 |
| ModelTheory.Ultraproduct | 41 | 41 | 0 |
| ModelTheory.ValuedFields | 25 | 17 | 8 |
| **total** | **1560** | **1514** | **46** |
<!-- /blueprint-status -->

Changes to proved modules for Nonstandard: in Hyperreals, `star.apply`,
`hyperClass.mem`, `starRel.class_iff`, and the definition
`relatedIndices` are now public, and `starOp.class` (a binary extension
acts index by index) and `hyperClass.eq_iff` (classes agree when their
sequences agree on a set of U) are added. No statement of Nonstandard or
HyperrealsRealClosed was changed; in Nonstandard the section was split
in two (`Representatives`, then `Nonstandard`) so that the `defunique`
of the standard part, which sits between them, can use the facts about
representatives.

InfinitesimalCalculus is proved on the same footing as Nonstandard, whose
index-by-index facts (`hyper.rep`, the `.class` rules, `close.class`,
`slope.indices`, `slope.equation`, `choice.sequence`, …) are now public so
that later modules can use them; `natSeq.infinite` is added (the class of
(0, 1, 2, …) is an infinite hypernatural). The derivatives of x², x³, 1/x,
and √x are Keisler's computations: the increment is written as
dx(D + ε) and `HasDerivativeAt.iff_nonstandard` does the rest; for 1/x and
√x the error ε is bounded index by index. The integral is the standard
part of the Riemann sums at the infinite hypernatural (0, 1, 2, …), since
the left Riemann sums are Cumulus Riemann sums over the equal partition
and converge. The infinite sum theorem takes, for each n, a box of the
n-part partition with the largest gap |Bf(box) − f(left end)·(B − A)/n|,
applies the local hypothesis at the class of those boxes, and sums the
boxes against the Riemann sum (`box.telescope`). The fundamental theorem
(both parts), the extreme value theorem, and the mean value theorem are
read from Cumulus (`FTC.derivative_of_integral`, `FTC.continuous_derivative`,
`ContinuousOn.closed_interval_maximum`, `MeanValue.theorem`), not reproved
with infinitesimals.

FiniteFields proves `FiniteField.characteristic`,
`FiniteField.locally_finite`, and `LocallyFinite.infinite_of_closed`; the
last needs no local finiteness, since Cumulus already proves that an
algebraically closed field is infinite. It imports
`Algebra.Field.Infinite` for that, which brings the Cumulus numeral
`ringNat` into scope beside the one of Fields, so the two are named with
their modules where both appear. `FiniteField.exists_of_order` and
`primeField.algebraic_closure` are proved below.

FiniteFields now proves `FiniteField.exists_of_order` and
`primeField.algebraic_closure`, on the new modules Frobenius,
RootAdjunction, SplittingRoots, PowerRoots, and PrimeClosure (the plan
above, with one change: the field Ω holding every root is not made by
compactness but as K[x(m, i), y(m, i, j)] modulo a maximal ideal above the
relations x(m, i)^(pᵐ) = x(m, i) and (x(m, i) − x(m, j))·y(m, i, j) = 1;
the relations with m ≤ N vanish in a field of step N of the splitting
construction, so the ideal is proper, and no sentences are needed). It
imports PrimeClosure. No statement of FiniteFields changed; its comment on
the closure claimed no Choice, which was wrong for this construction and
is replaced.

The splitting-field API is over an arbitrary field, for the later proof of
`RealClosedField.iff_imaginary_closed` by Laplace's argument:
`IsField.adjoin_root` (RootAdjunction) gives a root of any monic
coefficient list of positive length in a field extension, and
`IsField.splitting_field` (SplittingRoots) gives, for any monic list gs
over a field K, a field L, a homomorphism f : K → L, and a list rs of
length deg gs with `SplitsAs(L, listMap(f, gs), rs, [])`: gs = ∏ (X − r)
read at every x of every commutative ring over L, in particular in L[X],
so the coefficients of gs are the elementary symmetric functions of the
roots. `SplitsAs.roots` and `linearProduct.zero_iff` identify the roots,
`linearProduct.repeated` extracts a repeated root. The fundamental
theorem on symmetric polynomials is not stated yet; Laplace needs it in
the form "a polynomial expression in the roots, symmetric in them, with
coefficients in K, lies in f(K)".

AxGrothendieck proves everything but `AxGrothendieckProperty.definable`:
pigeonhole for finite fields, a finite subfield holding the coefficients
and the target for locally finite fields (a polynomial with coefficients
in a subring takes values in it at its points, `polynomialAt.in_subring`),
the ultraproduct of the closures as a model of ACF₀, ℂ as one
(`complexes.algebraically_closed`, `complexNumeral.nonzero`), the degree
bound, and the transfer; `AxGrothendieckProperty.complex` and
`complexes.ax_grothendieck` rest on the admitted definability sentence and
on `ACF0.transfer` (RootDiagrams). The closures are chosen one for each p
by Scott's trick (`closures.family`). No statement of AxGrothendieck
changed.

Pseudofinite imports Compactness (for `atLeast`) and
`NumberTheory.Infinitude` (the primes are infinite) beside Los and
FiniteFields. No statement of Pseudofinite changed.

For DenseOrders, the private `StrictLinearOrder.greatest` of
BackAndForth (a finite nonempty part of a strict linear order has a
greatest element) is now public, and DenseOrders imports Fields for the
tuples of length two and `pairLists`. No statement of DenseOrders changed.

Statements found false as first written, and restated:

- `Ultrafilter.inter_iff` now requires `A ⊆ I` and `B ⊆ I`, as
  `Ultrafilter.union_iff` does: with I = {0}, U = {{0}}, A = {0, 1} and
  B = {0}, A ∩ B is in U but A is not, since U holds only subsets of I.

Statements that could not be proved as first written, and restated:

- `LowenheimSkolem.countable_model` now requires `Theory(L, T)`. The
  elementary substructure agrees with the model on formulas of L, but T
  was any set, and satisfaction of a set outside `formulas(L)` is not
  constrained by any law, so nothing carries it to the substructure.
  `LosVaught.test`, its only use, already requires `Theory(L, T)`.

- `MuchnikSequence` is now `MuchnikSequence(x, β)`, with
  `List(parametricPolys(x), β)` and the list functions on β read over
  `parametricPolys(x)`; `MuchnikSequence.exists`, `.prefix`,
  `.leading_row`, `signDiagram.lifting`, `signDiagram.from_constants`, and
  `rootDiagram.lifting` take x and read β the same way. As first written
  it asked `List(ringTerms, β)`, that each entry be a term, while the
  entries are polynomials, lists of terms: `exists` would need the members
  of a Muchnik set to be terms, and `prefix` needs each entry to be a list,
  so that tail, derivative, and pseudo-remainder shorten it and its images
  fall before it in a sequence ordered by length. `leading_row` also
  requires `List(parametricPolys(x), β)`: its sequence is
  `append{parametricPolys(x)}(p :: [], β)`, and nothing about the
  appended list tells that β is a list. The same reading of β as a list
  of terms remains in SignDiagrams and RootDiagrams outside these
  statements (`signDiagramOf` requires `List(ringTerms, β)`, and
  `RootOf`, `RootIn`, `signColumn`, `columnPatterns` read β over
  `ringTerms`); they need the same change before the lifting lemmas can be
  proved.

- `polyLength` reads the length of `listIn{ringTerms}(p)`, for the reason
  given for `premSteps` below; on parametric polynomials it is the length
  (`polyLength.value`).
- `MuchnikSet.zero`, `muchnikClosure.least`, and
  `constantFragment.muchnik` now require the set (for `least`, the
  Muchnik set T) to lie in `parametricPolys(x)`, as `muchnikClosure.muchnik`
  and `.finite` already did, and as [Passmore 2011, Def. 2.1.19] presumes
  (M ⊂ A[x]). Observation 2.1.20, 0 ∈ M, is proved by taking tails down to
  the zero polynomial, and `tail` of a set that is not a list is not
  constrained by any law, so nothing reaches [] from such a member.

- `premSteps` now reads the lengths of `listIn{ringTerms}(p)` and
  `listIn{ringTerms}(q)`: its declared type `Nat` is an obligation for
  every p and q, and `length{ringTerms}(p)` is a natural number only for a
  list p (`length.closed` needs `List(A, xs)`), while truncated
  subtraction `sub(m, n)` is defined by recursion on a natural n. On lists
  of terms, the only arguments it is used at, `listIn` is the identity
  (`listIn.list_self`), so the count is unchanged (`premSteps.value`).

- `RealClosedField.parts` now requires `Ring.Data(R)`: `OrderedField(R,
  lt)` contains `Field(R)`, whose first conjunct is `Ring.Data(R)`, that R
  is a value of the `Ring` structure; the projections of a set that is not
  such a value are not constrained by any law, so the pieces satisfying
  `IsRealClosedField` say nothing about the shape of R, and the backward
  direction cannot be proved. With the requirement both directions are
  proved.

- `sqrtFunction` in InfinitesimalCalculus is now x ↦ √|x| (it was x ↦ √x).
  `realSqrt` is a `defunique` with the premise 0 ≤ X, so at a negative x
  its value is ⋃∅ = ∅, which is not a real: x ↦ √x is not a function
  ℝ → ℝ, and `derivative.sqrt`, whose `HasDerivativeAt` asks for one,
  was false. At the X > 0 of the theorem the two agree near X, so the
  statement keeps its meaning.

- `Models.conj_iff` now requires `Formula(σ)` and `Formula(τ)`:
  satisfaction is defined by equations on the constructors of `Formula`
  only, so for a σ outside the datatype nothing bounds `satisfies(M, σ)`
  by `assignments(M)`, and `M ⊨ σ` does not follow from `M ⊨
  Formula.conj(σ, τ)`. With the two requirements it is proved from
  `satisfies.subset`.
