# Tactic reference

Every tactic in Grace17, organized as the Workbench **Help** panel presents
them: the first moves, logic and witnesses, changing the view, search and
automation, arithmetic, shaping a development, and induction. This page is
rendered from the Help source by `npm run docs:tactics`, so the two never
disagree. For a guided tour of writing proofs, read
[Proving theorems in Grace17](proving.md); for declarations, see
[definitions](definitions.md); for types and instances, see
[types](types.md).

Tactics are not part of the trusted kernel. They transform goals and build a
proof term, and the kernel checks that term from scratch before admitting the
theorem. A broken or hostile tactic can fail, exhaust its budget, or produce a
rejected proof; it cannot prove a false statement. Every entry below therefore
ends with the natural-deduction rule schema its proof term reduces to, with
`Γ` standing for the current local context.

## Conventions

- Almost always, we prefer proofs with one tactic per line. You can of
  course change this as you wish, for example by using semicolons to put
  several tactics on the same line. A leading `.` marks the next focused
  subgoal.
- Transformation tactics accept an `at h` suffix to act on a named local fact
  instead of the goal: `unfold Subset at hAB`, `rw hxy at h`,
  `simp [add] at h`, `ring_nf at h`, `symm at h`.
- A proof expression is a fact optionally applied to arguments: mathematical
  terms after `at`, checked premises after `with`, `.forward` and
  `.backward` for the directions of an equivalence, and `.left` and
  `.right` for the sides of a conjunction. The same expression grammar is
  used by `exact`, `show`, `apply`, `have`, `specialize`, `refine`,
  and `calc` justifications.
- `with *` fills omitted premises from checked local evidence and stops at a
  source theorem's `shows`; `with *{n}` fills exactly `n` premises.

## Command index

| Section | Commands |
|---|---|
| [The first moves](#the-first-moves) | [`intro h`](#intro-h), [`intros x hx y hy`](#intros-x-hx-y-hy), [`exact fact`](#exact-fact), [`show P := fact`](#show-p-fact), [`assumption`](#assumption), [`rfl  /  reflexivity`](#rfl-reflexivity), [`apply fact`](#apply-fact), [`have h := fact with premises`](#have-h-fact-with-premises), [`fact with ⟨a, b⟩`](#fact-with-a-b), [`fact at terms with *`](#fact-at-terms-with), [`fact at terms with *{n}`](#fact-at-terms-with-n), [`have h : P := fact with *`](#have-h-p-fact-with), [`have h : P`](#have-h-p), [`have h : P by tactic`](#have-h-p-by-tactic), [`calc`](#calc), [`specialize h with x, hx`](#specialize-h-with-x-hx) |
| [Logic and witnesses](#logic-and-witnesses) | [`constructor  /  split`](#constructor-split), [`split  /  split_ifs`](#split-splitifs), [`refine ⟨a, ha, b, hb, _⟩`](#refine-a-ha-b-hb), [`left  /  right`](#left-right), [`witness t  /  use t`](#witness-t-use-t), [`rcases h with ⟨h₁, h₂, h₃⟩`](#rcases-h-with-h1-h2-h3), [`obtain ⟨x, hx, rfl⟩ := fact`](#obtain-x-hx-rfl-fact), [`cases h with hp \| hq`](#cases-h-with-hp-hq), [`rcases h with hp \| hq \| hr`](#rcases-h-with-hp-hq-hr), [`obtain ⟨x, hx, y, hy⟩ := fact`](#obtain-x-hx-y-hy-fact), [`exfalso`](#exfalso), [`by_contra h`](#bycontra-h), [`by_cases h : P`](#bycases-h-p), [`contradiction`](#contradiction), [`tauto`](#tauto) |
| [Changing the view](#changing-the-view) | [`symm  /  symm at h`](#symm-symm-at-h), [`rw h  /  rewrite h  /  rw ← h`](#rw-h-rewrite-h-rw-h), [`rw [h₁, h₂] / rwa h`](#rw-h1-h2-rwa-h), [`rw under h at fact`](#rw-under-h-at-fact), [`simp [rules]`](#simp-rules), [`simpa [rules] using fact`](#simpa-rules-using-fact), [`unfold name`](#unfold-name), [`change P`](#change-p), [`ext x`](#ext-x), [`clear h`](#clear-h), [`rename h => betterName`](#rename-h-bettername), [`revert h`](#revert-h), [`set x := t with h`](#set-x-t-with-h) |
| [Search and automation](#search-and-automation) | [`exact?`](#exact), [`apply?`](#apply), [`rw?`](#rw), [`settle with rules`](#settle-with-rules), [`typecheck`](#typecheck), [`synthesize`](#synthesize), [`cc  /  congruence  /  cc [facts]`](#cc-congruence-cc-facts), [`decide`](#decide), [`compute`](#compute) |
| [Arithmetic](#arithmetic) | [`ring`](#ring), [`ring [h₁, h₂]`](#ring-h1-h2), [`ring (monomials := N)`](#ring-monomials-n), [`ring_nf`](#ringnf), [`linear_combination 2 * h1 - h2`](#linearcombination-2-h1---h2), [`wu`](#wu), [`wu (nondegenerate := [h₁, h₂])`](#wu-nondegenerate-h1-h2), [`wu (order := [x₁, x₂])`](#wu-order-x1-x2), [`arith`](#arith), [`linarith`](#linarith), [`positivity`](#positivity), [`omega`](#omega) |
| [Shaping a development](#shaping-a-development) | [`sorry`](#sorry), [`. tactic`](#tactic), [`t <;> u`](#t-u), [`all_goals t`](#allgoals-t), [`try t`](#try-t), [`tactic1; . tactic2`](#tactic1-tactic2), [`tactic solve(rule) := simp [$rule]`](#tactic-solverule-simp-rule) |
| [Induction](#induction) | [`induction n [generalizing s ...] [with]`](#induction-n-generalizing-s-with), [`induction finite with G a`](#induction-finite-with-g-a), [`induction x using membership`](#induction-x-using-membership), [`induction x over A ordered by r certified by founded`](#induction-x-over-a-ordered-by-r-certified-by-founded) |

## The first moves

Most proofs are a handful of moves. Read the goal, expose its outer shape, and take one small step.

### `intro h`

**Introduce an implication premise or quantified variable.** For a goal P → Q, intro h extends Γ with the named local hypothesis h : P and leaves Q to prove. For a goal ∀ x, P(x), intro x chooses a fresh arbitrary x and leaves P(x). A goal stated through a defined predicate, or a membership t ∈ f(…) in a set-builder definition, whose body is an implication or a ∀ is opened one layer first. Use intro x at h to specialize the leading ∀ in a local fact.

For a bounded universal goal `∀ q ∈ ℚ, P(q)`, `intro q` introduces the set and the next `intro` names its membership hypothesis; `intros q qRational` does both.

`intro x at h` specializes the leading universal quantifier of a local fact `h` at an already-introduced term; it is the hypothesis-local form of universal elimination.

```g17
-- goal: P → P
intro h
-- h : P, goal: P
exact h
```

Rule schema:

```text
Γ, h : P ⊢ Q
────────────  →I
Γ ⊢ P → Q
discharges the local hypothesis h : P

Γ ⊢ P(a)
─────────────  ∀I
Γ ⊢ ∀ x, P(x)
a is fresh and does not occur free in Γ
```

### `intros x hx y hy`

**Introduce several leading variables and premises in one move.** Names are consumed from left to right across leading ∀ binders and implications. Use spaces, commas, or both. A bare intros introduces every leading ∀ and premise: each variable keeps its bound name, primed when that name is taken, and the premises are named h, h', h'', and so on. A name the goal already mentions as a variable is refused, with a primed name suggested; names may carry primes, x' and h''. A defined predicate goal such as A ⊆ B is introduced through its definition, so no unfold is needed first; a definition that is a typing fact and a statement, such as an injection f : A ↪ B defined as f : A → B and its cancellation law, has its typing fact proved as typecheck proves it, and intros continues into the statement. If the goal runs out of binders or premises, the error names where it stopped. The proof term is the same as for several intro lines. A bare intros also looks through a defined predicate whose body begins with ∀ or →, as `A ⊆ B`, and does nothing when there is nothing to introduce, as in Lean, so `refine ⟨…⟩ <;> intros <;> typecheck` runs on every component.

`intros` is the compact form of consecutive `intro` commands. The elaborator nests the same checked ∀I and →I steps and stops with a diagnostic if the goal runs out of leading binders or premises.

A pattern in place of a name takes the hypothesis apart as it is introduced, as Lean's `rintro` does: `intros x ⟨hx, kx⟩ y ⟨hy, ky⟩` introduces a fresh name for each pattern and opens it with `rcases`, and a step after `;` on the same line runs next, so `. intros x ⟨hx, kx⟩; exact ⟨(hMul with hx), (kMul with kx)⟩` is one line.

```g17
-- goal: ∀ x, P(x) → ∀ y, Q(y) → R(x, y)
intros x, hx y hy
-- x and y are arbitrary; hx : P(x), hy : Q(y)
```

Rule schema:

```text
Γ, x : Set, hx : P(x), y : Set, hy : Q(y) ⊢ R(x, y)
───────────────────────────────────────────────────  ∀I, →I
Γ ⊢ ∀ x, P(x) → ∀ y, Q(y) → R(x, y)
x and y are fresh; hx and hy are discharged
```

### `exact fact`

**Finish with a fact whose statement is exactly the current goal.** A proof may be written in place as (by tactics): exact ⟨(by omega), (by omega)⟩, or close with (by omega), proves the proposition its position expects. The fact may be a local hypothesis, a theorem, or a theorem applied to arguments and premises. Carrier guards such as Nat(n + m) between or after the supplied premises are discharged on their own, by soft typing or from the context. Write theorem at terms with premises to consume leading ∀ binders and implications immediately. Equivalences expose .forward and .backward directions. For source theorems the at list is optional: exact theorem, exact theorem with h1, h2, and exact theorem with * infer the arguments from the goal, from the named premises in any order, and from uniquely matching local facts, including generated Nat and dependent List(A) guards. A bare exact theorem then discharges every requirement from local facts. The conclusion meets the goal structurally or through one layer of a predicate definition on either side, beneath the connectives included, so exact pair.member with h closes relates(w, x, y) from a conclusion (x, y) ∈ w and an annotated have h : t ∈ ℕ := thm with h takes a conclusion Nat(t); it meets it too through the fields of structures, a projection of a constructed value, Order.points(Order.mk(A, r)) beside A, or of a named value with field equations, Order.points(powersetLattice(X)) beside 𝒫(X), through a definition that only chains fields, algebraCarrier(A) beside Ring.carrier(Algebra.ring(A)), and through call2(f, x, y) beside f((x, y)); the parameters the goal fixes are known before a parenthesised entry is read. A bare rfl entry is the equation requirement whose open side the other fixes, so thm with finite, rfl reads cardinality(F) = n as n := cardinality(F). A theorem stated by a ∀, named bare or in parentheses, is instantiated against the requirement it fills, its own binders renamed apart from the names in scope; it waits for the entries that fix the parameters its requirement mentions, so the order of the list does not matter, and a bare theorem with requires clauses has them discharged from the context. A parenthesised application takes projections: (thm with h).left, .right, .forward, .backward. Matching is structural, with a 2048-match limit and no unfolding; a named premise that fits several requirements is read each way in turn until the parameters are fixed, and an ambiguous context match asks for explicit arguments. An at list may stop short, thm at K, J with first, second, the facts and the goal fixing the rest; a named fact that proves a premise already discharged from the context is accepted as redundant evidence; and closed arithmetic on literals that an instantiation produces inside the statement, A ^ (1 + 1) after at …, 1, is folded to the numeral. A local or derived predicate fact such as subset : A ⊆ B takes arguments through its definition (subset with x, hx), past a leading typing conjunct as for an injection, and evidence standing where a binder is expected instantiates the leading binders from the premise it matches. A local fact with nested binders, ∀ x ∈ A, ∀ y ∈ A, f(x) = f(y) → x = y, takes its premises in one list across all of them, hf with hx, hy, same, and an entry may fill a premise under a later binder, hf with same. exact ⟨a, b⟩ is refine with every component supplied. Where no proposition is expected, `(by tactics : P)` states it, as in Lean: `rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r`.

A proof expression may consume arguments immediately: mathematical terms after `at`, then checked premise facts after `with`, as in `exact transitive at x, y, z with hxy, hyz`. The same expression works after `have` and `apply`.

For a source theorem, `exact theorem with *`, `show P := theorem with *`, and `have h := theorem with *` can omit `at`: the conclusion is matched against the goal when there is one, then uniquely matching local premises determine the remaining parameters. Matching is structural, indexed by formula head, and capped at 2,048 attempts; it does not unfold definitions, backchain, or choose between ambiguous substitutions. Typed parameters participate through their generated guards, and every guard still needs checked evidence. An explicit `at` list is the fallback.

`exact theorem.forward with *` and `exact theorem.backward with *` infer parameters from the selected conclusion and unique local premise matches, including the selected antecedent, which still requires evidence. An implication or negation inside the selected conclusion remains intact.

The conclusion meets the goal structurally or through one layer of a predicate definition on either side, beneath the connectives included: `exact pair.member with h` closes `relates(w, x, y)` from a conclusion `(x, y) ∈ w`, `have h : t ∈ ℕ := thm with h` takes a conclusion `Nat(t)`, and `apply` bridges a conclusion the same way once its premises are proved. A bare `rfl` entry is the equation requirement whose open side the other fixes, `thm with finite, rfl` reading `cardinality(F) = n` as `n := cardinality(F)`; a theorem stated by a `∀`, named bare or in parentheses, is instantiated against the requirement it fills; and a projection `h.right.left` opens the predicate definition of `h`. In an unannotated `have`, a parameter that occurs only in the conclusion is fixed by nothing: the error names it and offers the stated fact `have h : … := thm with facts` or an `at` list with holes, `thm at leftEnd, rightEnd, _, _ with edge`, where `_` leaves a parameter to the premises.

```g17
-- f : P → Q, hP : P, goal: Q
exact f with hP
-- remaining : y ∈ W, goal: y ∈ insert(x, W)
exact insert.contains with remaining
```

Rule schema:

```text
fact establishes P
──────────────────  exact
Γ ⊢ P
```

### `show P := fact`

**State the conclusion and finish it with a fact.** P must be the focused goal, and the proof expression must establish it. Stating the conclusion makes a long proof readable, and the check catches a goal that has drifted.

`show` compares `P` with the focused goal and then closes the goal with the proof expression. Use it to make the conclusion of a long proof readable.

```g17
-- h : x = y, goal: x = y
show x = y := h
```

Rule schema:

```text
fact establishes P    P is the focused goal
───────────────────────────────────────────  exact
Γ ⊢ P
the displayed statement must match the goal
```

### `assumption`

**Finish from a matching local fact.** Use it when the fact's name does not matter. Only the local context is searched.

```g17
-- hxy : x = y, goal: x = y
assumption
```

Rule schema:

```text
h : P ∈ Γ
─────────  hyp
Γ ⊢ P
```

### `rfl  /  reflexivity`

**Finish a definitionally reflexive equality.** Both sides must reduce to the same term. The proof is equality reflexivity. A rewrite that ends its branch closes a goal it makes reflexive, so no rfl is needed after it; a rfl written there still closes the goal.

`rfl` also appears inside `rcases` and `obtain` patterns, where it means equality elimination of a discovered equation.

```g17
theorem self (x : Set)
  shows x = x
proof
  rfl
```

Rule schema:

```text
(no premises)
─────────────  =I
Γ ⊢ t = t
```

### `apply fact`

**Use a theorem or local fact backwards from its conclusion.** For a declared theorem, bare apply infers parameters from the goal and uniquely matching local premises. Carrier guards it can discharge are discharged, and so are the section hypotheses in scope among the declared premises, as with * discharges them, so a section theorem applied under its own hypotheses opens only the goals they leave; the remaining premises become goals in their written order, from the first that is not a section hypothesis. The equivalence directions work the same way. A conclusion equal to the goal stays as it is, implication included; a conclusion that meets the goal through one layer of a predicate definition, (x, y) ∈ w for relates(w, x, y), is bridged once the premises are proved. Ambiguous parameters need explicit at arguments, and anything supplied with with is checked first.

`apply theorem at args` makes the generated carrier guards the first goals, before the declared premises. When a premise needs its own derivation, prefer `have h : P` followed by `exact theorem at args with *`.

`apply theorem with *` requests checked evidence for the declared premises; use bare `apply` when those premises should remain to be proved. `apply theorem.forward` and `.backward` leave open requirements and the selected antecedent as goals, and stop when the residual conclusion equals the goal, preserving an implication or negation that is itself the requested result.

```g17
-- goal: x ∈ {x}
apply singleton.membership.backward at x, x
rfl
```

Rule schema:

```text
Γ ⊢ P₁ → … → Pₙ → Q    Γ ⊢ P₁    …    Γ ⊢ Pₙ
────────────────────────────────────────────  →E
Γ ⊢ Q
```

### `have h := fact with premises`

**Apply an available fact and give the result a local name.** The optional at list supplies mathematical terms. For source theorems, omit at and name local premises in any order: parameters are inferred by matching each premise against the requirement it fits, and in exact, show, and apply also by matching the conclusion against the goal. For example: have image := IsRingHom.image_comm_ring with source, target, hom. Matching is structural, and a premise stated through a defined predicate meets a requirement stated by its body, or the other way round, through one layer of the definition, so relates(w, x, y) fills the requirement (x, y) ∈ w, and a membership t ∈ f(…) in a set-builder definition opens through its membership law the same way; a numeral matches the constructor term of the same value; a parenthesised application among the premises is read first when its facts fix its parameters, and otherwise after the other entries, against the requirement it fills, so that its statement fixes the remaining parameters; a theorem stated by a ∀ waits the same way, so the order of the list does not matter. A conflict or an undetermined parameter is an error asking for an at list; a parameter that occurs only in the conclusion is named, with the stated form have h : … := thm with facts and an at list with holes, thm at G, _, _ with member, where _ leaves a parameter to the premises. A trailing * fills the remaining premises after inference. Entries that are terms rather than local facts are read as quantified arguments. Omit with to keep an unspecialized fact.

Use `specialize` when the unspecialized fact is already on the board and you want to replace it; use `have ... with` when the applied result is the fact you want from the start.

A premise meets its requirement through one layer of a predicate definition on either side, so `xy : relates(w, x, y)` fills `(x, y) ∈ w` without `unfold relates at xy`; a numeral such as `0` matches the constructor `zero` an induction case substitutes; and a parenthesised application, `thm with (inner with bound), h`, is read against the requirement it fills once the other entries have fixed what they can, so its statement can fix a parameter no other entry mentions. A theorem stated by a `∀` waits the same way, so the order of the list does not matter: `Joined.monotone with union2.subset_left, joined` reads `joined` first, and the waiting entries are read again until none can be placed; its own binders are renamed apart from the names in scope, and a bare theorem with `requires` clauses has them discharged from the context before its conclusion fills the requirement. A parenthesised application takes projections, `(thm with h).left`, `.right`, `.forward`, and `.backward`, and a trailing `with` or `at` list applies the projected fact.

`have h := fact` without `with` binds an available fact unchanged. This is separate from `have h : P`, which opens a proof block for a new proposition.

```g17
-- h : ∀ x, x ∈ A → P(x), hx : x ∈ A
have result := h with x, hx
-- result : P(x)
```

Rule schema:

```text
Γ ⊢ P    Γ, h : P ⊢ Q
─────────────────────  cut
Γ ⊢ Q
the at and with arguments first use ∀E and →E to obtain P
```

### `fact with ⟨a, b⟩`

**Supply a conjunction or existential premise in place.** An anonymous constructor is a proof expression wherever its proposition is known: in a with list, after exact or show, in an annotated have, and as a refine component. Nested constructors go through predicate definitions. In an unannotated have, the components fix the parameters of the applied theorem as named entries do: have m := lemma.backward with ⟨hJ, extendsJ⟩ matches hJ and extendsJ against the conjuncts of the requirement, so no at list is needed and no context fact of the same shape can choose another instance. When a requirement is a conjunction and the with list supplies its conjuncts in order, as difference.membership.backward with inSpace, notInjective does for x ∈ A ∧ x ∉ B, the entries are combined as ⟨inSpace, notInjective⟩ would be; a genuine mismatch keeps its message. Parentheses group a multi-premise application inside refine ⟨…⟩, where commas separate components. A local fact that is a transparent predicate application, such as subset : A ⊆ B, applies to arguments through its definition without unfolding it first. When the definition is not a ∀ or an implication, Disjoint(X, Y) defined as X ∩ Y = ∅, and the library states a law <Predicate>.iff whose right side is one, Disjoint.iff : Disjoint(A, B) ↔ ∀ x ∈ A, ¬(x ∈ B), the fact applies through that law instead, so disjoint with v, member, vInY proves ⊥; the law is tried only when the direct application has no argument to take.

```g17
-- ih : ∀ y, y ∈ H ∧ R(y, x) → P(y), hy : y ∈ H, earlier : R(y, x)
obtain ⟨closed, increasing⟩ := ih with y, ⟨hy, earlier⟩
```

Rule schema:

```text
Γ ⊢ A    Γ ⊢ B    fact establishes (A ∧ B) → P
──────────────────────────────────────────────  ∧I, →E
Γ ⊢ P
the constructor is checked against the premise it fills
```

### `fact at terms with *`

**Infer routine premises already visible on the board.** Grace17 reconstructs soft-type facts such as Nat(n) from the local context when applying a typed theorem. For source theorems, with * consumes generated guards and declared requires clauses, stopping at shows even if the conclusion is an implication or negation. Equivalence directions also consume the selected side. A missing requirement is an error. A local proof value has no declared boundary, so * consumes its leading implication chain. Name the premises when the choice matters mathematically.

Bare `*` stops at a source theorem's `shows` boundary even when evidence for an antecedent in the conclusion is available, so conditional and negative results are preserved. To eliminate such an implication, name the evidence after the star: `with *, evidence`. A named premise may also precede the star: `with named, *`.

`with *` draws on local facts, instance synthesis, and Tau refinement reconstruction, in that order. It does not find library theorems or prove reflexive equalities: bind `have one := realZero.lt_one` or `have same : t = t` with `rfl` first, or list the premise explicitly.

A requirement an instance in scope can supply, such as a section hypothesis `CommRing(S)` with an instance for `CommRing` visible, fixes `S` from a lone local fact of its shape only after every other requirement has had its turn, so `rw RingHom.map_pow with *` finds `S` from the homomorphism fact `f : R →+* S` and `CommRing(S)` from the instance.

For local proof values and declarations without a source boundary, `*` consumes the leading implication chain; use a count to preserve a remainder.

A partial `at` list followed by facts seeds the leading parameters, the section variables of a section theorem, and the facts fix the rest. When that reading fails, the terms are read as the trailing parameters instead, once the facts have fixed the leading ones: with `hom : f : G →* H`, `GroupHom.map_mul at G.one, G.one with hom` names `a` and `b` of `f(a * b) = f(a) * f(b)`, and `hom` fixes `f`, `G` and `H`, as Lean's `hf 1 1` does.

```g17
-- aNat : Nat(a), bNat : Nat(b), h : a = b
have copied := equality.copy at a, b with *
-- copied : a = b
```

Rule schema:

```text
Γ contains checked evidence for every required premise
──────────────────────────────────────────────────────  ∀E, →E
Γ ⊢ Q
soft-type evidence and exact matching premises are reconstructed from Γ
```

### `fact at terms with *{n}`

**Fill exactly n premise arguments, preserving a partial application.** A counted star expands to n comma-separated assumption entries before proof-argument parsing. Counts range from 1 to 256. It can be mixed with named premises and used in specialize. A counted star does not stop at the declared conclusion. It consumes the written number of premises and fails if evidence is missing. Quantified terms still need explicit arguments.

A counted star can consume an implication inside a conclusion, for example to pass the contradicting fact to a negated lemma: `exact realLe.not_less at A, B with *{2}, le, lt` establishes `⊥` from `¬(B < A)` and the two comparisons.

```g17
-- h needs three guards followed by a mathematical premise
have partial := h at a, b, c with *{3}
-- The mathematical premise remains available as a goal when applying partial.
```

Rule schema:

```text
Γ ⊢ P₁ → … → Pₙ → R    Γ ⊢ P₁    …    Γ ⊢ Pₙ
────────────────────────────────────────────  repeated →E
Γ ⊢ R
1 ≤ n ≤ 256; R may retain further premises; counted stars expand to explicit assumption arguments
```

### `have h : P := fact with *`

**Infer a local fact from its stated proposition.** The annotation guides the same bounded parameter inference as exact with *. Equivalence .forward and .backward applications infer from the selected conclusion and antecedent; the antecedent still needs evidence. The proof must establish P; the annotation is checked against it and supplies no evidence. A missing premise or an ambiguous carrier is an error. An unannotated have never uses the enclosing goal for inference.

The annotation is checked against the proof even if `h` is never used. It supplies no evidence and does not become an assumption while proving itself.

```g17
have diagonal : n = n := natural with *
```

Rule schema:

```text
Γ ⊢ P    Γ, h : P ⊢ Q
─────────────────────  cut
Γ ⊢ Q
P guides bounded inference and is checked against the resulting proof
```

### `have h : P`

**Prove a local lemma in an indented block.** When the block closes, the checked fact is available in the surrounding proof. Small lemmas keep the shape of the argument visible. A local proposition may continue on a more-indented line after an operator or a comma, ∧, ∨, →, ↔, ∈, ⊆, ∪ and the others, or on a more-indented line that begins with one; the block follows beneath the last line. The terms of exact, witness, refine, apply, and have h := also continue on a more-indented line.

Blocks nest; a dedent resumes the surrounding goal, and dedenting while the local goal is unfinished is a focused diagnostic. A block can start immediately after a branch bullet with its body indented beneath the command.

Local lemmas are scoped to their branch. A universally quantified local lemma can be reused under a later binder with the same variable name without capture. The local proposition is not available as an assumption while proving itself.

Introduced term variables and existential witnesses also belong to one goal: sibling `have` proofs and sibling constructor or case branches may reuse witness names, and a witness never escapes its local proof.

```g17
have diagonal : x = x
  rfl
exact diagonal
```

Rule schema:

```text
Γ ⊢ P    Γ, h : P ⊢ Q
─────────────────────  cut
Γ ⊢ Q
```

### `have h : P by tactic`

**Prove a local lemma with the tactics on the same line.** The tactics after by, separated by ;, run in order on P in a nested script, and h is then available in the surrounding proof. With nothing after by, the indented block on the following lines is the proof, as for have h : P. The proposition may begin on the next line, more indented than the have. With binders, `have selfInverse (x : G) : x⁻¹ = x by tactic` is a local lemma, as Lean's `have h (x : G) : …`: the binders are read as a theorem's are, each with its guard, the statement is closed over them, and the tactic runs after they are introduced; `selfInverse at a * b` instantiates it.

```g17
have alternatives : y = x ∨ y ≠ x by tauto
have bounded : n < succ(n) by
  arith
```

Rule schema:

```text
Γ ⊢ P    Γ, h : P ⊢ Q
─────────────────────  cut
Γ ⊢ Q
the tactic proves P
```

### `calc`

**Present an equality or inequality as a chain of steps.** Each indented line has the form left relation right := justification. Write _ for the preceding right-hand endpoint. Equality, homogeneous < and ≤, mixed strict and non-strict order, and equality steps within an inequality chain are supported for registered numeric orders. A justification may be a proof expression or a tactic sequence after by, as in by rw h; ring, which runs every tactic on the step. Direct proof expressions receive the step proposition for bounded with * parameter inference. The goal-state panel follows the residual relation after every line. The elaborator uses the named transitivity theorems, equality elimination, and Tau for typing premises, leaving the kernel unchanged.

The `_` on a later line is the preceding right-hand endpoint. After a nonfinal line the visible goal becomes the remaining relation, so cursor-based goal states follow the calculation. A wrong starting point, broken intermediate endpoint, or wrong final endpoint is reported at the responsible line.

Strict rational and real inequalities may be chained in the same notation. Natural-number calculations support homogeneous `<` and `≤` as well as the mixed compositions `<` followed by `≤` and `≤` followed by `<`; the relation registry names a checked transitivity theorem for every supported composition, and unsupported or ambiguous compositions are rejected.

Each direct justification passes its own step proposition to bounded `with *` inference, so `_ = y := lemma with *` can infer the lemma's parameters from that step alone.

```g17
-- hab : a ≤ b, hbc : b < c, hcd : c = d
calc
  a ≤ b := hab
  _ < c := hbc
  _ = d := hcd
```

Rule schema:

```text
Γ ⊢ a R b    Γ ⊢ b S c    checked transitivity: R ; S ⇒ T
─────────────────────────────────────────────────────────  relation transitivity
Γ ⊢ a T c
each displayed justification and the named composition theorem are kernel-checked
```

### `specialize h with x, hx`

**Feed arguments and premises to a local theorem already on the board.** Grace17 consumes leading ∀ binders and implication premises in order, replacing h with the specialized result. Use with * to fill a local implication chain, or *{n} for exactly n premises. Local facts have no declared-requirement boundary. Use fact at terms with premises instead when you want to apply and name a fact in one line.

`specialize` uses the same proof-application parser as `have` and `exact`, including bare `*` and counted `*{n}`. Because a local fact has no declared-requirement boundary, bare `*` consumes its whole leading implication chain; use a count to keep a remainder.

```g17
-- h : ∀ x, x ∈ A → P(x), hx : x ∈ A
specialize h with x, hx
-- h : P(x)
```

Rule schema:

```text
h : ∀ x, R(x) → P(x) ∈ Γ    hx : R(t) ∈ Γ
─────────────────────────────────────────  ∀E, →E
Γ ⊢ P(t)
```

## Logic and witnesses

The natural-deduction moves. Each name says what shape the proof takes.

### `constructor  /  split`

**Split a conjunction or equivalence goal.** A conjunction yields its two sides. An equivalence yields its forward and backward implications.

```g17
-- goal: P ∧ Q
constructor
. exact hP
. exact hQ
```

Rule schema:

```text
Γ ⊢ P    Γ ⊢ Q
──────────────  ∧I
Γ ⊢ P ∧ Q
For P ↔ Q, the premises are Γ ⊢ P → Q and Γ ⊢ Q → P
```

### `split  /  split_ifs`

**Prove a goal with if c then a else b by cases on c.** The first case has h : c and reads the term as a; the second has h : ¬c and reads it as b. The condition is shown as the definition wrote it, x ≤ y, Even(n), or ∀ y ∈ A, y ∈ x; a Boolean term t is split as t = Bool.true and its negation. split splits a conjunction or an equivalence first when the goal is one; split_ifs always splits an if. When c or ¬c is already a fact, simp reads the if without a split.

```g17
-- goal: length((if x ≤ y then x :: y :: rest else y :: ins(x, rest))) = …
split
. simp [length]
. simp [length, ih]
```

Rule schema:

```text
Γ, c ⊢ P[a]    Γ, ¬c ⊢ P[b]
───────────────────────────  ∨E
Γ ⊢ P[if c then a else b]
excluded middle on c, and the laws of the Boolean choice in each case
```

### `refine ⟨a, ha, b, hb, _⟩`

**Build nested witnesses and conjunctions in one pattern.** A _ standing for the bound of a witness, the 1 ∈ ℕ of refine ⟨1, _, …⟩ for ∃ a ∈ ℕ, …, is filled by typing or from the context; any other _ is a goal for the next lines, as ?_ always is. Grace17 follows transparent predicate definitions, the membership law of a set-builder definition at a goal t ∈ f(…), ∃, ∧, and ↔ recursively. Terms fill existential witnesses, checked facts fill proposition leaves, and _ leaves a focused goal. Nested patterns such as ⟨⟨h.right.left, ?_⟩, ?_⟩ preserve grouping; ?_ leaves a proposition as a focused goal, and at a conjunction with entries still to come it stands for the first conjunct, so ⟨a, ha, ?_, ?_, hc⟩ fills A ∧ B ∧ C. Local facts support checked .left/.right projections, including nested paths. A fact proving a whole nested conjunction may occupy one entry. Each proof component supplies its expected proposition for bounded with * inference. An existential component can be a complete proof, a fact whose statement is the existential in any position, a nested constructor with entries after it fills the first conjunct, a final _ at a conjunction leaves the whole of it, and a predicate met inside the constructor opens through its definition. The elaborator emits each introduction separately.

Nested patterns such as `⟨⟨h.right.left, ?_⟩, ?_⟩` preserve grouping. `_` is a flattened leaf hole; `?_` leaves an entire proposition as a focused goal, including a conjunction or an existential whose witness is supplied later. `?_` is a hole for a proof; a term witness must be written out. Every hole must be discharged before QED.

Local conjunction facts support `.left` and `.right`, nested as needed, in proof expressions, in `with` lists, and as rules for `rw`, `simp`, `simpa`, and `settle`. They require an explicit conjunction: unfold a named predicate first. A dotted path rooted in a local fact is resolved locally before global names and never searches the context.

An existential component may be an existing existential proof: `refine ⟨xs, list, spans, table⟩` replaces a final hole followed by `exact table`, and `exact ⟨fibre, derivatives, value⟩` fills `(∃ e, …) ∧ P ∧ Q` from `fibre : ∃ e, …` in any position; an entry that is not a fact proving the existential is its witness.

A nested constructor with entries after it fills the first conjunct, so `⟨classes(X), ⟨X, member, rfl⟩, member⟩` proves `∃ C, (∃ Y, Y ∈ A ∧ C = classes(Y)) ∧ X ∈ A` with any term as the witness; a final `_` at a conjunction leaves the whole of it, so `refine ⟨hp, _⟩` into a set-builder whose condition is a conjunction leaves that conjunction as one goal; and a predicate met inside the constructor opens through its definition, its generated guards discharged from the context, as many layers as the shape demands: `exact ⟨A, h, h⟩` proves `Wrapped(A)` defined as `∃ B, Guarded(A, B)` with `Guarded` a conjunction, with no `unfold` first. An entry that proves the predicate itself, directly or through a definition, is taken as it stands.

```g17
-- goal: ∃ x, x ∈ A ∧ ∃ y, y ∈ B ∧ R(x, y)
refine ⟨a, ha, b, hb, _⟩
-- goal: R(a, b)
```

Rule schema:

```text
Γ ⊢ a ∈ A    Γ ⊢ b ∈ B    Γ ⊢ R(a, b)
─────────────────────────────────────  ∃I, ∧I
Γ ⊢ ∃ x, x ∈ A ∧ ∃ y, y ∈ B ∧ R(x, y)
_ leaves its corresponding premise as a goal
```

### `left  /  right`

**Choose a side of a disjunction.** The selected proposition becomes the focused goal.

```g17
-- h : P, goal: P ∨ Q
left
exact h
```

Rule schema:

```text
Γ ⊢ P
─────────  ∨I₁
Γ ⊢ P ∨ Q
right uses the symmetric rule ∨I₂
```

### `witness t  /  use t`

**Supply an existential witness.** After choosing t, the existential body with t substituted is the new goal.

Under a bounded existential `∃ q ∈ ℚ, P(q)`, supplying the witness leaves its membership condition `q ∈ ℚ` as a goal alongside `P(q)`.

```g17
-- goal: ∃ x, x = a
witness a
rfl
```

Rule schema:

```text
Γ ⊢ P(t)
─────────────  ∃I
Γ ⊢ ∃ x, P(x)
```

### `rcases h with ⟨h₁, h₂, h₃⟩`

**Open nested conjunctions or existentials in one checked step.** The pattern follows the logical structure recursively. A flat pattern descends through right-associated ∧ and ∃, nested brackets group entries, and _ ignores one. Parentheses may replace angle brackets. A component may be a choice of alternatives, same | path: the disjunction that component binds is split once the rest of the pattern is opened, one branch per alternative, and each alternative is itself a pattern, so ⟨_, rfl | ⟨z, hz, rfl⟩⟩ opens three branches. A projection such as partition.right.left is a source too, opened through the predicate's definition, and so is an application, (thm with h) or the bare thm with h before the pattern's with. A fact t ∈ f(…) stated by membership in a set-builder definition is taken apart through its membership law, one layer, as a defined predicate is through its definition; the same law serves .left and .right projections of the fact.

Flat entries follow the usual right-associated shape of `∧` and `∃`; nested brackets make a subpattern explicit; `_` discards an entry. The elaborator still emits each conjunction or existential elimination separately.

Destructure a transparent predicate directly: `rcases h with ⟨…⟩` follows its definition, so an `unfold P at h` before it is unnecessary; a projection `h.right.left` through the definition is a source too. A fact `member : a ∈ pathReached(…)` stated by membership in a set-builder definition is taken apart through its membership law the same way, one layer, so `rcases member with ⟨vertex, same | ⟨P, subset, parity⟩⟩` needs no `unfold pathReached at member`; `member.left` and `member.right` project through the law too.

A component may be a choice of alternatives, `⟨_, same | path⟩`: the disjunction that component binds is split once the rest of the pattern is opened, one branch per alternative, and each alternative is itself a pattern, so `⟨inA, same | rfl | ⟨z, hz, rfl⟩⟩` opens three branches.

The subject may be a proof expression as well as a local fact: `rcases (thm with h) with rfl | rfl | rfl` and the bare `rcases thm with h with rfl | rfl | rfl` open the application's statement, the pattern following the last `with` outside the brackets; `cases (thm with h) with first | rest` takes the same subjects.

```g17
-- h : P ∧ Q ∧ R
rcases h with ⟨hP, hQ, hR⟩
-- hP : P, hQ : Q, hR : R
```

Rule schema:

```text
Γ ⊢ P ∧ Q ∧ R
─────────────────────────  ∧E
Γ, h₁ : P, h₂ : Q, h₃ : R
the recursive pattern abbreviates repeated conjunction elimination
```

### `obtain ⟨x, hx, rfl⟩ := fact`

**Open data and substitute an equality immediately.** An rfl pattern consumes an equality that identifies a discovered variable, rewrites the goal and local facts, and keeps the representative equation out of the rest of the proof. It is equality elimination, used for unpacking structured objects. The side substituted is a variable not occurring in the other side; an equation with no such side is reported. A goal binder that would capture the replacement is renamed, not skipped.

An `rfl` entry is equality elimination. If the packed data exposes `y = t` or `t = y`, the pattern substitutes away the discovered variable and rewrites the goal and local facts, the facts the same pattern binds after it included: `obtain ⟨⟨⟨w, hw, rfl⟩, notLeft⟩, notRight⟩ := hX` with `hX : ((∃ w, w ∈ A ∧ X = f(w)) ∧ X ∉ F) ∧ X ≠ ∅` leaves `notLeft : f(w) ∉ F` and `notRight : f(w) ≠ ∅`.

```g17
-- packed : ∃ y, P(y) ∧ y = x
obtain ⟨y, hy, rfl⟩ := packed
-- hy is now available in the rewritten context
```

Rule schema:

```text
Γ ⊢ ∃ x, P(x) ∧ x = t    Γ, hx : P(t) ⊢ Q
─────────────────────────────────────────  ∃E, =E
Γ ⊢ Q
x is fresh; equality elimination substitutes t for x
```

### `cases h with hp | hq`

**Reason by cases on a disjunction.** Grace17 creates one goal for each side, and each branch receives its own case fact.

Each branch receives its own case fact, and the branches are independent goals: witness names introduced in one branch may be reused in another.

```g17
-- h : P ∨ Q, goal: Q ∨ P
cases h with hP | hQ
. right; exact hP
. left; exact hQ
```

Rule schema:

```text
Γ ⊢ P ∨ Q    Γ, hp : P ⊢ R    Γ, hq : Q ⊢ R
───────────────────────────────────────────  ∨E
Γ ⊢ R
the branch hypotheses hp and hq are discharged
```

### `rcases h with hp | hq | hr`

**Flatten a finite disjunction into named branches.** Nested disjunctions associate in either direction. Grace17 gives each leaf its own branch and reconstructs the nested ∨ elimination proof, so trichotomy reads as one three-way split. A leaf may be a pattern instead of a name: rfl substitutes the alternative's equation in its branch, and ⟨x, hx, rfl⟩ opens the alternative's data, as in rcases h with rfl | ⟨x, hx, rfl⟩.

The written disjunction may associate to the left or to the right; Grace17 reconstructs the nested ∨-elimination proof in either case.

```g17
-- comparison : a < b ∨ a = b ∨ b < a
rcases comparison with less | equal | greater
. exact lessCase with less
. exact equalCase with equal
. exact greaterCase with greater
```

Rule schema:

```text
Γ ⊢ P ∨ Q ∨ R    Γ, hp : P ⊢ S    Γ, hq : Q ⊢ S    Γ, hr : R ⊢ S
────────────────────────────────────────────────────────────────  ∨E
Γ ⊢ S
nested disjunction elimination discharges all three branch hypotheses
```

### `obtain ⟨x, hx, y, hy⟩ := fact`

**Name all the witnesses and facts inside a packed result.** This is the expression form of recursive rcases, and it keeps the fact beside its parts, so a fact needs no copy before obtain takes it apart; rcases h removes h, freeing the name, and a later use of h is reported with the line that took it apart. It opens alternating existentials and conjunctions from left to right and each ∃E freshness condition is checked. Alternatives nest inside a component as in rcases: obtain ⟨inA, same | path⟩ := reached opens one branch per alternative.

The pattern grammar is the same as for `rcases`: flat right-associated entries, nested brackets, `_`, `rfl`, and alternatives inside a component. An outer witness remains in scope in nested proofs, so `obtain` rejects reusing its name there.

```g17
-- packed : ∃ x, P(x) ∧ ∃ y, Q(x, y)
obtain ⟨x, hx, y, hxy⟩ := packed
-- x y : Set, hx : P(x), hxy : Q(x, y)
```

Rule schema:

```text
Γ ⊢ ∃ x, P(x) ∧ ∃ y, Q(x, y)    Γ, a : Set, ha : P(a), b : Set, hab : Q(a, b) ⊢ R
─────────────────────────────────────────────────────────────────────────────────  ∃E, ∧E
Γ ⊢ R
a and b are fresh; the recursive pattern abbreviates repeated eliminations
```

### `exfalso`

**Reduce the goal to a contradiction.** Once ⊥ is proved, false elimination gives the original proposition.

A contradiction branch must start with `exfalso`: a proof that establishes `⊥` against a goal that is still `∃ …` or another proposition is reported as establishing the wrong formula.

```g17
-- h : ⊥, goal: P
exfalso
exact h
```

Rule schema:

```text
Γ ⊢ ⊥
─────  ⊥E
Γ ⊢ P
```

### `by_contra h`

**Assume the negation of the goal as h and prove ⊥.** The negated goal becomes the local fact h, or this when no name is given. Grace17 reconstructs the result with checked classical double-negation elimination.

```g17
-- goal: x ∈ Y
by_contra absent
-- absent : ¬x ∈ Y, goal: ⊥
have member : x ∈ X ∖ Y by simp [hx, absent]
rw h at member
simp at member
```

Rule schema:

```text
Γ, h : ¬P ⊢ ⊥
─────────────  classical
Γ ⊢ P
discharges the local hypothesis h : ¬P
```

### `by_cases h : P`

**Split the goal on a proposition and its negation.** Two goals follow, the first with h : P and the second with h : ¬P, each taking a bullet as after cases; the name defaults to h. The split is excluded middle for P, reconstructed by checked classical double-negation elimination, so by_cases h : P is the idiom have split : P ∨ ¬P by tauto followed by cases split with h | h in one step. The proposition may begin on the next line, more indented than the by_cases, as after have h :.

`by_cases h : P` is the one-step form of `have split : P ∨ ¬P by tauto` followed by `cases split with h | h`. The proposition is read in the scope of the goal, so notation and soft types of the local context apply to it. With nothing after the colon, `by_cases h :` takes its proposition from the next, more indented line, as `have h :` does; a proposition may also break after an operator or a comma, or before an operator, like any other step.

```g17
-- goal: x = y ∨ x ≠ y
by_cases h : x = y
. left; exact h
. right; exact h
```

Rule schema:

```text
Γ, h : P ⊢ Q    Γ, h : ¬P ⊢ Q
─────────────────────────────  ∨E
Γ ⊢ Q
on P ∨ ¬P by classical double-negation elimination; the branch hypotheses h are discharged
```

### `contradiction`

**Finish from contradictory local facts.** A fact together with its negation, a fact ⊥, or a fact t ≠ t closes the goal at once; otherwise a short search derives ⊥ from the facts and builds the proof. When neither finds a clash, the message says so and suggests deriving the contradicting fact first.

```g17
-- hP : P, hnP : ¬P
contradiction
```

Rule schema:

```text
h : P ∈ Γ    hn : ¬P ∈ Γ
────────────────────────  ¬E, ⊥E
Γ ⊢ Q
search constructs the displayed natural-deduction steps
```

### `tauto`

**Finish classical propositional reasoning.** Predicates, equalities, and quantified formulas are atoms. An equation and its mirror image are one atom, so a = b, b = a, a ≠ b, and ¬(b = a) are decided together. The proof is a case split on those atoms. When the atoms alone do not decide the goal, set-builder membership atoms and membership in compound sets are opened one layer in the goal and the facts, so c ∈ fiber(A, C, r) and (r, c) ∈ A are decided together, and a bounded existential over a union, ∃ i ∈ G ∪ {a}, P(i), is settled by the logical search. When neither decides it, a first-order search runs: the goal is denied, an existential fact and a denied universal one are opened at a fresh witness, a universal fact is instantiated at the variables, witnesses and compound terms in play, a bounded one `∀ x ∈ A, …` where some `t ∈ A` is stated, the definitions of the predicates and set-builders in play and the default simp equivalences apply where the atom they define occurs, stated sides of implications and equivalences are chained, and a quantified formula inside a connective is decided by cases. So the drinker paradox, `(∃ x ∈ A, ∀ y ∈ B, R(x, y)) → ∀ y ∈ B, ∃ x ∈ A, R(x, y)`, and `A ⊆ B → B ⊆ C → A ⊆ C` are `tauto`. The search is bounded in witnesses, splits, instances and rounds; when it finds nothing it says so, and the converse quantifier swap is rejected.

`tauto` is complete for classical propositional logic. Equality, predicate, and quantified formulas are atoms; `∧`, `∨`, implication, equivalence, negation, and `⊥` are decided propositionally. An equation is the same atom in either orientation, so `a = b` and `b = a` are one atom, as are `a ≠ b` and `¬(b = a)`; from `h : a = b` the goal `¬(b ≠ a)` closes, and a lemma stated as `l = v ∨ r = v` meets a hypothesis `v ≠ l`. This is a reading of the atoms, not equality reasoning: `a = b` and `b = c` do not give `a = c`, which is for `cc`. Search branches on an atom only while the current partial valuation leaves the goal and all hypotheses undecided; each split is an instance of excluded middle, and each leaf is a natural-deduction proof. The default fuel is 65,536 search nodes, and exhaustion is an error. When the atoms alone do not decide the goal, every set-builder membership atom of the goal and the facts, `c ∈ fiber(A, C, r)`, is opened one layer by its membership law, and membership in `∪`, `∩`, `∖`, `{a}`, and `{a, b}` by the default laws, so `(r, c) ∈ A` and the opened atom are decided together; a bounded existential the opening leaves, `∃ i ∈ G ∪ {a}, (i, x) ∈ P`, is then settled by the logical search with those laws, which finds the witness `a` once the union is a disjunction.

```g17
-- goal: ((P → Q) → P) → P
tauto
```

Rule schema:

```text
certificate : propositional derivation of P from Γ
──────────────────────────────────────────────────  tauto
Γ ⊢ P
the derivation is a case split on atoms
```

## Changing the view

A proof often gets easy once the right definition is exposed or the goal is rewritten into the right shape.

### `symm  /  symm at h`

**Reverse an equality goal or a named equality fact.** The operation builds the kernel equality-symmetry proof. The at form updates only the named local fact; the goal form asks for the reversed equality as a new goal.

```g17
-- h : x = y, goal: y = x
symm
show x = y := h
```

Rule schema:

```text
Γ ⊢ s = t
─────────  =sym
Γ ⊢ t = s
the at form stores the result as a local fact
```

### `rw h  /  rewrite h  /  rw ← h`

**Rewrite forward or backward with an equality or an equivalence.** Add at localName to rewrite a local fact instead of the goal. rw moves with p, hp rewrites with the instance that application names, as have inst := moves with p, hp then rw inst would; the parameters the facts leave open are fixed by the one instance of the rule's rewritten side that occurs in the goal, or in the fact named after at, so rw crossing.restrict with edges needs no at list, and a side that occurs at several distinct instances is rewritten at each in turn; a with list that does not apply is reported with the application rw read. A parenthesised application, rw (thm with facts), is a rule too, in rw, rwa, and the rule lists of simp, and so are the explicit instantiations rw (thm at terms) and rw thm{x := t, …}, which choose one instance; after a rule, a bare at a, b names facts to rewrite, each in turn. A goal the rewrite makes reflexive is closed when the rewrite ends its branch, the script, a dedent, or a sibling bullet following it, as simp closes one; a step written after it in the same branch, rfl included, still finds the goal as written. A rule P ↔ Q, possibly under ∀ and premises, rewrites the subformula P of the goal or fact by Q, at every occurrence of the instance matched first, with the implications built from the connectives on the path; ← rewrites Q by P. A rule and a target that differ only through the fields of structures meet once both are read through them, as exact meets a goal: rw complexAdd.pair rewrites Ring.add(complexRing)(((a, b), (c, d))), and a rule stated with Order.points(powersetLattice(Z)) rewrites 𝒫(X); the target is then written with its fields read through. A rule that selects nothing is reported with its sides and the goal or fact, printed with the notation in scope; when the other orientation would match, the report names it, rw ← h, and when the rule's side occurs but a premise of the rule is not established, the premise is named, List(A, d :: ds), with the advice to prove it first or supply it with with.

Rewriting is equality elimination. A notation token names its underlying definition wherever a rule is expected.

`rw thm with facts` fixes the parameters the facts leave open from the goal, or from the fact named after `at`: the rule's left side, or its right side under `←`, is matched against every subterm, and the one instance that occurs fixes them, so `rw crossing.restrict with edges` needs no `at` list; a side that occurs at several distinct instances is rewritten at each in turn, and an explicit instantiation chooses one: `rw (thm at terms)` and `rw thm{x := t}` are rules as `rw (thm with facts)` is, in `rw`, `rwa`, and the rule lists of `simp`. Several facts after `at`, `rw h at a, b`, are each rewritten; `rwa h at a, b` closes from whichever matches. `rw thm with *` rewrites every distinct instance of the rule's side the goal holds at that moment; an instance the rewrite itself exposes, `f(a * b)` inside the `f(a * b) * f(c)` that `RingHom.map_mul` leaves, takes another call, and a call that finds no instance left is reported as having nothing left to rewrite. A rule and a target that differ only in closed arithmetic on literals, `headOne(1, …)` against `headOne(0 + 1, …)`, are rewritten once the literal terms of each are folded to their numerals, and a closed numeral equation, `1 + 1 = 2`, whose side does not occur leaves the target as it is, since an instantiated statement already holds the numeral it computes.

`unfold` leaves local equalities unapplied, so `rw h` after `unfold f` finds the instance the definition exposed; `cc` closes a goal that follows from the context equalities directly.

A local `∀` fact applied to arguments is a rule too: `rw h with v, hv` rewrites with the instance of `h : ∀ v ∈ V, f(v) = g(v)` that `v, hv` fix. The location after `at` may be a projection, `rw same at obstruction.right.right`: the projected fact is bound under that name first and then rewritten. A rule that matches nothing outside the binders of the goal or fact is applied under them, as `rw under` would, when neither side of the equation mentions the bound variable.

```g17
-- hxy : x = y, goal: pair(x, x) = pair(y, y)
rw hxy
-- h : x ∈ A ↔ P(x), goal: x ∈ A ∨ Q
rw h
-- goal: P(x) ∨ Q
```

Rule schema:

```text
Γ ⊢ s = t    Γ ⊢ P(s)
─────────────────────  =E
Γ ⊢ P(t)
the backward form exchanges s and t
```

### `rw [h₁, h₂] / rwa h`

**Rewrite with several rules in turn, or rewrite and close from the context.** A rewrite that ends its bullet branch and leaves an equality or an equivalence between identical sides closes the goal. rw [a, b, ← c] performs the single rewrites in order, on the goal or at a fact; a rule that fails is reported by its own name and located at the rule in the list. An entry applied with its own at or with list is parenthesized, rw [(thm at a with h), (thm2 at b with k)], since the commas of the list separate its rules; the message for an unparenthesized entry says so. An entry may be an inline proof, `rw (by ring : c * a - c * b = c * (a - b))`, as Lean's `rw [show … by …]`. rwa h is rw h followed by closing the rewritten goal from a matching local fact; rwa h at fact rewrites the fact and then uses it to close the goal; rwa h at a, b rewrites every fact listed and closes from whichever matches.

```g17
-- h1 : a = b, h2 : b = c, hc : Nat(c), goal: Nat(a)
rwa [h1, h2]
```

Rule schema:

```text
Γ ⊢ a = b    Γ, P(b) ⊢ Q  or  P(b) ∈ Γ
──────────────────────────────────────  =E
Γ ⊢ P(a)  or  Γ ⊢ Q
each rule rewrites in turn; rwa then closes by hypothesis
```

### `rw under h at fact`

**Rewrite safely inside a quantified proposition.** The explicit under form crosses ∀ or ∃ only when the equality's source and replacement do not depend on that binder's variable. It works on a goal or named fact and accepts ← for reverse rewriting. Plain rw looks under binders only when the rule matches nothing outside them. The rewrite is equality elimination; an equality that mentions the bound variable is not rewritten beneath it.

```g17
-- h : a = b, fact : ∃ x, R(a, x)
rw under h at fact
-- fact : ∃ x, R(b, x)
```

Rule schema:

```text
Γ ⊢ s = t    Γ ⊢ ∃ x, P(s, x)
─────────────────────────────  =E
Γ ⊢ ∃ x, P(t, x)
x occurs free in neither s nor t; ∀ and reverse rewriting are analogous
```

### `simp [rules]`

**Normalize, decide membership, and close with the logical search.** A rule that is an equivalence, such as a membership law, is opened at every instance of a fact under simp […] at h, inside binders included, as unfold opens it; the law x ∉ ∅ and any rule stating a negation rewrite the atom to ⊥, which is absorbed: ⊥ ∧ P is ⊥, ⊥ ∨ P is P, and P ↔ ⊥ is ¬P. A residue the rewrites leave is closed when it is a propositional consequence of the context or a closed numeral computation, as 1 + 1 = 2 is. simp with rules is equivalent. It closes the goal when normalization, ground reasoning, or the logical search suffice; otherwise a checked proposition equivalence may replace the focused goal so simplification can continue incrementally. Membership in compound sets needs no rules: the laws of ∪, ∩, ∖, {a}, {a, b}, △, and ∅ are applied by default, in a goal and under simp at h alike, so x ∈ A ∖ {a} opens to x ∈ A ∧ x ≠ a everywhere; the visible membership characterizations and the Subset definition are instantiated where the goal's atoms match them, universal hypotheses are instantiated at the terms in play, and the result is decided by case analysis with congruence closure, so ext y then simp proves insert(x, V ∖ {x}) = V from x ∈ V, and C ∖ {f} ⊆ (T ∖ {f}) ∪ {e} follows by simp from C ⊆ T ∪ {e} and f ≠ e. Other definitions are named, as in simp [pow]; simp [*] adds every local equation, equivalence, or universally quantified fact, as in induction xs <;> simp [app, *], where it brings in the induction hypothesis. A predicate definition among the rules, simp [EvenSet] or simp [EvenSet] at h, is opened wherever the goal or fact mentions it, as unfold opens it. Inside a logical goal the named equalities are applied to a bounded fixed point, so simp [fst.pair, snd.pair] reduces every layer of fst(fst(((a, b), c))) ∈ A and leaves a ∈ A for the next tactic, or closes the goal when the context settles it. Add at h to simplify a proved proposition in place, or at h, k to simplify several in turn. Conditional rewrite hypotheses use context and soft typing by default; opt into recursive relief with simp (backchain := 2, work := 128) [rules]. Relief shares its work allowance and never splits cases. In a disjunction, the incremental pass may use negated sibling literals, discharging them in the reconstructed proof. A fact among the rules settles its atom everywhere, inside opened bodies and under binders, ⊤ for the fact and ⊥ for its negation; closed numerals are evaluated in any subformula; the truth values are absorbed; and the residue stays as the next goal whenever a rule made progress. A fact brought to ⊥ by simp […] at h closes the goal, and so does a residue the other facts of the context refute, x ∉ A beside hA : x ∈ A; a residue the context does not refute stands as the rules left it. An equation between distinct closed literals, 0 = 1, and an equation of ordered pairs with a distinct literal coordinate, (0, e) = (1, k), are ⊥ in every position, in a goal, inside a residue, and in a fact, so simp at h with h : 0 = 1 closes the goal. The Subset definition is instantiated with or without named rules. In the logical search a conjunction, an implication, and a universal goal are decomposed before any hypothesis is split, so the cost depends on the goal and the rules rather than on the number of unrelated hypotheses. `simp [rules] at h₁ h₂ ⊢` simplifies each named fact and, for `⊢`, the goal, as in Lean. `A ∈ 𝒫(B) ↔ A ⊆ B` is a default rule, and a fact meets a requirement up to a default equivalence, so `X ⊆ U` fills a premise `X ∈ 𝒫(U)`.

`simp` normalizes with checked definitions, equalities, ground computation, and routine logical assembly. It evaluates closed `Bool` expressions and discharges many constructive propositional tautologies; for complete classical propositional reasoning use `tauto`.

Incremental use: if the rules do not close the goal but a supplied equivalence changes the outer proposition, `simp` leaves the equivalent simplified proposition as the next goal and records the checked backward implication. If no outer equivalence applies, it can perform one equality rewrite inside a logical goal, including a negated condition, without rewriting beneath quantifiers or splitting cases. In a disjunction it may use the negations of sibling literals while rewriting one literal and discharges those assumptions in the reconstructed proof.

`simp [rules] at h` forward-simplifies an arbitrary proved proposition through checked equivalences and equality transport: `simp [pair.membership] at h` turns `h : x ∈ pair(a, b)` into `h : x = a ∨ x = b`.

A set-builder definition named among the rules, `simp [f] at h`, opens every `t ∈ f(…)` instance of the fact, as `simp [f.membership] at h` does; an equivalence such as `union2.membership` is opened at every instance too, under `∃` and `∀` included, so `simp [union2.membership, singleton.membership] at hf` turns `hf : x ∈ {a} ∪ {b}` into `hf : x = a ∨ x = b` in one step. The membership laws of the library's set operations are applied by default, `∪`, `{a}`, `∖ {a}`, `△`, the pair, and the empty set: `simp at h` with `h : a ∈ ∅ ∧ P` leaves `h : ⊥`. Each default is a `register simp` declaration in the module that proves the law, so a module sees the defaults of the modules it imports, and a law of your own joins them by the same declaration.

A fact named among the rules settles its atom wherever it occurs, inside opened set-builder bodies and under binders included: `he : e ∈ F` makes every `e ∈ F` of the goal `⊤` and `he : e ∉ F` makes it `⊥`, a universal fact `∀ x, x ∈ F` settles every instance, `t = t` is `⊤`, and a closed equation between numeral expressions is evaluated to `⊤` or `⊥` in any subformula, under `↔`, `∨`, `∧`, and `¬` included. The truth values are absorbed, `⊤ ∧ P`, `⊤ → P`, and `P ↔ ⊤` to `P`, `⊤ ∨ P` and `⊥ → P` to `⊤`, beside the laws for `⊥`, and what remains is decided propositionally, so `simp [Even.zero, Even.not_one]` decides a goal over those atoms. With rules, `simp` leaves the residue as the next goal whenever a rule made progress, so `simp [leftV, rightV]` on `leftEnd(e) ∈ V ∧ P ↔ rightEnd(e) ∈ V ∧ Q` leaves `P ↔ Q`, and reports an error only when nothing changed. An equality residue the rules closed is evaluated: `simp [h]` with `h : x = 2` proves `x = 1 + 1`. The same decision runs on a fact, and a fact brought to `⊥` closes the goal: `simp [difference.singleton_membership] at h` with `h : e ∈ F ∖ {e}` finishes the proof, as a conjunct `x ∈ ∅` or `x ≠ x` does. An equation between distinct closed literals, `0 = 1` or `1 = 0`, is `⊥` in every position, in a goal, inside a residue, and in a fact, where `simp at h` with `h : 0 = 1` closes the goal; so is an equation of ordered pairs with a distinct literal coordinate, `(0, e) = (1, k)` or `((e, 0), k) = ((e, 1), k)`, refuted through the injectivity of pairing, and a goal `(0, e) ≠ (1, k)` closes by `simp`. The Subset definition is instantiated with or without named rules, so `simp [QsubC, he, hf]` proves `(Q ∪ {e}) ∪ {f} ⊆ C` from `QsubC : Q ⊆ C`. In the logical search a conjunction, an implication, and a universal goal are decomposed before any hypothesis is split, so the disjunctions and existentials of an unrelated hypothesis cost one split beneath the decomposed goal at most, and the cost of the search depends on the goal and the rules rather than on the number of hypotheses.

A predicate definition named among the rules is opened at every instance first, as `unfold` opens it, so `simp [EvenSet] at parity` turns every `EvenSet(A)` in `parity` into `Even(cardinality(A))` before the rest of the simplification; the equivalence rewriting that follows reaches the outer proposition.

Conditional rewrite rules use direct contextual evidence and soft-type reasoning by default. Recursive relief needs explicit limits, `simp (backchain := 2, work := 128) [rules]`, also accepted by `simp ... at h` and `simpa`. `backchain` bounds recursive rule applications along a hypothesis path; `work` is one allowance shared across relief entries, attempted conclusions and conjuncts, contextual bindings, sibling guards, and the closure phases. Relief can select conjuncts of a rule conclusion and either direction of an equivalence, and may bind a rule variable absent from the conclusion by matching a hypothesis against a contextual fact; it never guesses witnesses or splits cases, and exhaustion leaves the rewrite unapplied.

Context equalities receive a conservative occurs check: an expanding fact `x = f(x)` is oriented as `f(x) → x`, rewrite paths are cycle-checked, and normalization has an explicit depth limit. These are termination controls.

Under `simp […] at h` an equation of the context is a rule only when it is named: `simp [RingHom.map_add, RingHom.map_pow] at mapped` with `cusp : x ^ 2 + y ^ 3 = h * s` in context pushes the homomorphism through `mapped : f(x ^ 2 + y ^ 3) = f(h * s)` and leaves `cusp` alone, so a fact is never rewritten into a triviality by the hypothesis it was meant to meet; `simp [RingHom.map_add, cusp] at mapped` applies it. The context still discharges the guards of the rules, and in a goal the context equalities rewrite as before. A guard that neither the context nor soft typing settles is asked of the instance search, so a membership an `instance` declaration supplies lets a conditional rule such as `Ring.sub.value` fire inside `simp` as it does under `ring`.

Closed natural arithmetic is evaluated wherever it occurs, as Lean's simp reduces `1 + 1`: `(1 + 1) * n` becomes `2 * n`, each step a computation certificate. The bodies of lambdas, the summands of sums among them, are simplified as the rest of the term is, in a goal and in a fact, so `simpa using add_pow at ℕ, natAddition, 0, natMultiplication, 1, 1, 1, n with *` reads `(1 + 1) ^ n = ∑ k ≤ n, C(n, k) * 1 ^ k * 1 ^ (n - k)` as `2 ^ n = ∑ k ≤ n, C(n, k)` and closes `∑ k ≤ n, (n choose k) = 2 ^ n`.

Rewrites reach under `∀` and `∃` in a goal and in a fact alike: an instance that does not mention the bound variable is replaced in place, and one that mentions it is reached with the binder opened, as `unfold` reaches it, so `simp [restrictScalars, Algebra.mk.base]` rewrites inside `∀ a ∈ Ring.carrier(Algebra.base(restrictScalars(A, K, ι))), …` and `simp [fst.pair, snd.pair] at h` reaches an `∃` inside a disjunction of `h`.

A closed equation, as a goal or as an atom of a residue, is evaluated only when the size its unfolding can reach is within the evaluation budget, a million nodes and as many steps, estimated before the evaluation starts from the definitions involved: a value of a polynomial ring over the complex numbers unfolds past any budget, through the nested pairs of its structures, and is rewritten with the named rules instead of exhausting the heap. `simp (compute := N) [rules]` sets the budget for one call, and when nothing changed and the evaluation was refused the message names the estimate to give. The rewriting itself stops after 10000 steps, and the message names the budget to raise with `simp (steps := N) [rules]`. The settings share one list, `simp (backchain := 2, work := 128, compute := 200000, steps := 40000) [rules]`.

```g17
-- goal: x ∈ {x, y}
simp [pair.membership]
```

Rule schema:

```text
checked equations reduce P to Q    Γ ⊢ Q
────────────────────────────────────────  simp
Γ ⊢ P
every reduction is justified by a named fact or definition
```

### `simpa [rules] using fact`

**Normalize a fact and the goal, then use the checked result.** Normalizes both sides before logical search, including capture-safe rewriting of binder-independent terms beneath quantifiers. Normalization is cycle-checked and bounded, and the logical fallback has work and depth limits.

Binder-independent terms are rewritten beneath `∀` and `∃` without guessing witnesses; a rewrite that depends on a bound variable or would capture it is not performed. Logical normalization is cycle-checked and limited to 256 transport steps per side, equality normalization keeps its separate rewrite fuel, and the logical fallback stops at a 1,000-step budget or 64 nested search states.

An equation that simplifies to a match for an equivalence whose left side is an equation, `a = a * b ↔ b = 1`, becomes that equivalence's right side, its guards relieved from the context, as Lean's simp does with `self_eq_mul_right`. The group laws `one_mul`, `mul_one`, `inv_one`, `inv_inv`, `Group.inv_mul`, `Group.mul_inv`, and the four equivalences `mul_right_eq_self`, `self_eq_mul_right`, `mul_left_eq_self`, `self_eq_mul_left` are default simp rules, so a homomorphism sends the unit to the unit in one line:

```g17
-- hom : f : G →* H
simpa using GroupHom.map_mul at G.one, G.one with hom
-- closes f(G.one) = H.one
```

```g17
-- shape : u = (a ↦ b), pairLess : R((a ↦ b), v)
simpa [shape] using pairLess
```

Rule schema:

```text
Γ ⊢ P    checked equations normalize P and Q to the same formula
────────────────────────────────────────────────────────────────  simp, exact
Γ ⊢ Q
the normalized fact must match the normalized goal
```

### `unfold name`

**Expose one definition.** The named definition is opened at every instance of the goal, or of the fact named by at h, in one call: under every connective and relation, inside arguments, and inside a ∀ or ∃ whose bound variable the instance mentions. A set-builder def f(…) : Set := { x ∈ A | φ } is its membership law, so unfold f opens every t ∈ f(…) instance into t ∈ A ∧ φ and reports when the goal or fact mentions f(…) only as a set: reason about f(…) on a side of = or ⊆ with ext. A defined predicate at the head of the goal or fact is opened through its definition, with its generated carrier guards supplied or peeled. Nothing else changes: local equalities are never applied, so the result depends on the definition alone and not on the context; bring a context equality h in afterwards with rw h, with simp [name, h], or close from the context with cc. A definition the goal or fact does not mention is reported. Notation such as % may name its underlying definition directly. A name declared at two arities means the one the goal, or the fact named by at, mentions. unfold name at a, b opens the definition in each fact listed.

A set-builder `def f(…) : Set := { x ∈ A | φ }` has its membership law as its definition, so `unfold f` opens every `t ∈ f(…)` instance of the goal or fact into `t ∈ A ∧ φ`. When the only mentions of `f(…)` are as a set, on a side of `=` or `⊆`, `unfold f` reports that it opens membership instances and that `ext` is the way to reason about `f(…)` as a set.

A short name that more than one visible module declares, `polynomialConstant` with four arguments beside the bundled `polynomialConstant` with two, is read as the declaration the goal, or the fact after `at`, mentions; the name is ambiguous only when both occur, and the qualified name then selects one. `unfold` handles predicate definitions and defining equations alike, so `unfold nat.succ` exposes a compact numeral as its von Neumann set `union(pair(n, pair(n, n)))` in a checked equality without changing the evaluator's native representation. `unfold` never rewrites with local equalities: after `unfold f`, a context equality `h` is applied by `rw h` or by `simp [f, h]`, and `cc` closes a goal the context equalities settle. Every instance opens in one call, so a second `unfold f` on the same goal or fact reports that there is nothing left to unfold. `unfold f at a, b` opens the definition in each fact named.

```g17
-- goal mentions a % b
unfold %
-- the goal now contains remainder's defining body
```

Rule schema:

```text
Γ ⊢ name(x) = body(x)    Γ ⊢ P(body(x))
───────────────────────────────────────  def
Γ ⊢ P(name(x))
```

### `change P`

**Restate the goal, or a fact, in a form it already has.** change P replaces the goal by P, and change P at h restates the fact h as P, when the two differ only as exact sees through them: one layer of a predicate definition, the fields of a constructed or named structure value, definitions that only chain fields, and call2. The step is checked once, when it is taken, and a statement that differs in substance is refused with both forms. Use it to bring a goal into the shape a theorem states, or to read a field of a named structure as what it is.

```g17
-- goal: Y ∈ points(powersetLattice(X))
change Y ∈ 𝒫(X)
```

Rule schema:

```text
Γ ⊢ P    P and Q agree through definitions and fields
─────────────────────────────────────────────────────  change
Γ ⊢ Q
```

### `ext x`

**Prove set equality one member at a time.** Grace17 introduces a fresh x and reduces A = B to x ∈ A ↔ x ∈ B using checked extensionality.

An equation between two functions on one domain A is proved pointwise instead, as Lean's `funext`. Each side is a lambda `(x ∈ A ↦ e)`, or a function f with `f : A → B` or `f ∈ functionSpace(A, B)` in context, which is read as `(x ∈ A ↦ f(x))`. `ext x` leaves the equation of the two values at x, with `xMember : x ∈ A` in context; `ext x hx` names that fact hx.

```g17
-- hf : f ∈ functionSpace(X, R.carrier), goal: (x ∈ X ↦ R.zero + f(x)) = f
ext x
ring
```

```g17
-- goal: {a, a} = {a}
ext x
simp
```

Rule schema:

```text
Γ, x : Set ⊢ x ∈ A ↔ x ∈ B
──────────────────────────  ext
Γ ⊢ A = B
```

### `clear h`

**Remove a local fact from the visible board.** It only changes what you see.

Unused assumptions never need to be mentioned.

```g17
-- hUnused : P, h : Q, goal: Q
clear hUnused
exact h
```

Rule schema:

```text
Γ ⊢ Q
────────────  weak
Γ, h : P ⊢ Q
```

### `rename h => betterName`

**Rename a local fact.** Only the name changes.

```g17
rename this => memberOfA
exact memberOfA
```

Rule schema:

```text
Γ, h : P ⊢ Q
─────────────────────  α
Γ, betterName : P ⊢ Q
```

### `revert h`

**Move an assumption back into the goal.** This is especially useful before induction when h depends on the variable that will change.

`revert` is required before `induction x using membership` for any assumption that mentions `x`; the induction then reintroduces it inside the body.

```g17
-- h : P(x), goal: Q(x)
revert h
-- goal: P(x) → Q(x)
```

Rule schema:

```text
Γ, h : P ⊢ Q
────────────  →I
Γ ⊢ P → Q
discharges the local hypothesis h : P
```

### `set x := t with h`

**Name a term, and write the name for it in the goal.** x is a fresh variable and h : x = t a new local fact; every occurrence of t in the goal becomes x, and later steps may write x for t. Facts already proved keep t: rw h at fact, or ← h, moves between the two spellings. The proof of the renamed goal under h is generalized over x and instantiated at t, so nothing is assumed.

`set` is the usual way to shorten a term that recurs through a proof: after `set C := A ∩ B with hC`, the goal reads `C` wherever it read `A ∩ B`, `hC : C = A ∩ B` is a local fact, and the following steps write `C`. The name must be new, and `t` is read in the scope of the step, so it may mention the variables introduced so far. Facts proved earlier keep the original term; `rw hC at fact` renames one, and `rw ← hC` restores the term in the goal. Taking the name apart again needs no step: the equation is the only thing that binds it.

```g17
-- goal: A ∩ B ⊆ B ∪ (A ∩ B)
set C := A ∩ B with hC
-- hC : C = A ∩ B, goal: C ⊆ B ∪ C
```

Rule schema:

```text
Γ, h : x = t ⊢ P(x)
───────────────────  ∀I ∀E refl
Γ ⊢ P(t)
x fresh; the renamed goal is generalized over x and instantiated at t
```

## Search and automation

Let Grace17 find the library fact or clear routine residue. Whatever search finds is checked like any other proof.

### `exact?`

**Find a checked fact that closes the goal.** The Workbench shows the suggestions and executes the first deterministic result.

The query tactics search the current checked import environment, including axioms and generated definition properties such as `V.history.membership.backward`, show up to eight readable commands in the Workbench Info drawer, and execute the first result. A finished proof should replace a `?` tactic with the suggested explicit command. Search is bounded: when it finds nothing, name the theorem yourself.

```g17
-- goal: ¬Finite(ω)
exact?
-- finds: exact omega.infinite
```

Rule schema:

```text
search finds an available fact establishing P
─────────────────────────────────────────────  exact?
Γ ⊢ P
the kernel checks the chosen fact
```

### `apply?`

**Find a theorem whose conclusion matches.** The selected theorem may leave its premises as new goals.

```g17
-- goal: x ∈ {x}
apply?
-- proposes a singleton membership direction
```

Rule schema:

```text
search finds Γ ⊢ P₁ → … → Pₙ → Q    Γ ⊢ P₁    …    Γ ⊢ Pₙ
─────────────────────────────────────────────────────────  apply?
Γ ⊢ Q
the kernel checks the chosen application
```

### `rw?`

**Find one checked rewrite that changes the goal.** Search includes local equalities and imported definition properties.

Rewrite search also considers local equalities.

```g17
-- hxy : x = y, goal: f(x) = f(y)
rw?
rfl
```

Rule schema:

```text
search finds Γ ⊢ s = t    Γ ⊢ P(s)
──────────────────────────────────  rw?
Γ ⊢ P(t)
the kernel checks the chosen rewrite
```

### `settle with rules`

**An older spelling of simp [rules].** settle and settle with rules mean simp and simp [rules]: the same normalization, the same ground reasoning with the automatic membership lemmas, and the same logical search. New proofs should write simp.

`settle` and `settle with rules` are older spellings of `simp` and `simp [rules]` and behave identically: normalization with the supplied equations and induction hypotheses, ground reasoning with the automatic membership lemmas, and the bounded logical search that introduces conjunctions, disjunctions, implications, and universal binders, instantiates named rules, chooses a direction through `↔`, and synthesizes bounded witnesses.

```g17
-- goal: x ∈ insert(x, A)
simp
```

Rule schema:

```text
bounded search constructs a derivation from Γ
─────────────────────────────────────────────  settle
Γ ⊢ P
only named rules, local facts, and standard checked reductions are used
```

### `typecheck`

**Reconstruct a routine soft-type or closure fact.** Use this for goals such as Nat(a * b + c) when the required Nat facts are already local, or a * b ∈ G under Group(G) with (a b : G), the closure theorems of the area being refinement rules, and so is each predicate conjunct of a conjunctive conclusion that mentions an applied term, as the selection law of a defunique value is for realSqrt(X) ∈ ℝ under 0 ≤ X; the zero and one of a ring over separate pieces are read off a local IsRing or IsCommRing fact. The elaborator searches the registered refinement rules and builds a proof from them; the structure premise of a closure rule is met by an instance as well as by a local fact, so X(K, 4, 1) ^ 2 ∈ Ring.carrier(polynomialRing(K, 4)) closes under CommRing(K) alone, with polynomialRing.comm_ring supplying the ring and X.mem the variable. Several instances proving one and the same fact are not an ambiguity: the first in specificity order stands for it, as CommRing(complexRing) is proved by its own instance before the field-to-ring bridge. A numeral literal of any length is typed at once, Nat(k) and k ∈ ℕ alike: above 64 it is typed by the closure rules of successor, addition, and multiplication, two steps per binary digit, and above 128 binary digits by splitting it in halves of its digits, each step closed by a computation certificate. A membership m ∈ n of literal naturals, 2 ∈ 4, is decided by the successor laws of the ordinals, and a disequality of distinct literals, 1 ≠ 0, by the zero and successor laws, in any module. A membership fact in a set-builder, `x ∈ H ∩ K`, gives the conjuncts its definition states as typing facts, and a membership goal whose definition is a conjunction, `G.one ∈ H ∩ K`, is typed part by part.

Tau indexes checked propositions of the forms `P(x) → Q(x)`, `P(x) → Q(y) → R(f(x, y))`, `(P(x) ∧ Q(x)) → R(x)`, `Q(constant)`, constructor closure facts, atomic predicate equivalences such as `Nat(n) ↔ n ∈ ω`, and each predicate conjunct of a conjunctive conclusion that mentions an applied term, `P(x) → Q(f(x)) ∧ …` typing `f(x)` by its first conjunct as the selection law of a `defunique` value does, including local induction hypotheses. Refinement search is bounded by depth 256, 4,096 visited goals, 100,000 rule attempts, and 4,096 expanded term nodes per goal; exhaustion returns no evidence, and an explicit proof can still discharge the obligation.

```g17
-- aNat : Nat(a), bNat : Nat(b), cNat : Nat(c)
-- goal: Nat(a * b + c)
typecheck
```

Rule schema:

```text
registered refinement rules derive T(t) from Γ
──────────────────────────────────────────────  typecheck
Γ ⊢ T(t)
each step applies a registered rule
```

### `synthesize`

**Construct registered instance evidence.** Exact local evidence wins. Otherwise it searches the visible instance declarations, rejects ambiguity, and applies the instance theorem.

```g17
-- source : Source(x), goal: Target(x)
synthesize
```

Rule schema:

```text
visible instance declarations derive C(args) from Γ
───────────────────────────────────────────────────  instance
Γ ⊢ C(args)
search is indexed, tabled, cycle-checked, and bounded
```

### `cc  /  congruence  /  cc [facts]`

**Finish a ground equality or predicate congruence.** Congruence closure by union-find, then an equality proof assembled from the facts it used. A disequality goal, or a denied predicate, is assumed and refuted from the conflict it creates with the local equalities. cc [h, k] uses the listed facts alone, with the opened guard facts; an entry may be a theorem instance, thm at a, b with facts or (thm with h), as a rw or simp list accepts it, and its statement joins the equalities.

`cc [h, k]` chains the listed facts alone, with the opened guard facts, instead of every local fact: a listed entry is a local fact, a theorem, or a theorem instance `thm at a, b with facts` or `(thm with h)` as a `rw` or `simp` list accepts it, and an instantiated theorem's statement joins the equalities. A listed name that is neither a local fact nor a theorem is an error. Bare `cc` keeps its meaning.

`cc` chains local equalities, closes function congruences, transports positive predicate facts across congruent arguments, and derives arbitrary goals from a congruent disequality or a positive/negative predicate conflict. A disequality goal `s ≠ t`, or a denied predicate `¬P(t)`, is assumed and refuted: the equation or predicate joins the facts and ⊥ follows from the conflict it creates, so `rightEnd(e) ≠ v` follows from `leftEnd(e) = rightEnd(e)` and `leftEnd(e) ≠ v`. The explanation is built from the original equalities, equality transitivity and symmetry, function congruence, and equality elimination. `cc` does no quantifier instantiation and no conditional rewriting; use `specialize`, `rw`, and `simp` for those.

```g17
-- h : x = y, goal: f(g(x)) = f(g(y))
cc
-- loop : leftEnd(e) = rightEnd(e), atV : leftEnd(e) ≠ v
-- goal: rightEnd(e) ≠ v
cc
-- xy : x = y, goal: twice(x) = pair(y, y)
cc [xy, double at x]
```

Rule schema:

```text
equalities in Γ, or the listed facts, place s and t in one congruence class
───────────────────────────────────────────────────────────────────────────  cc
Γ ⊢ s = t
the equality explanation is checked
```

### `decide`

**Decide a closed statement about finite sets.** For goals x ∈ A, x ∉ A, A ⊆ B, A = B, A ≠ B, and cardinality(A) = n whose terms are set literals, numerals, ∪, ∩, ∖, 𝒫, insert, and ∅, decide evaluates the statement and, when it holds, writes a proof from the Cumulus membership lemmas (pair.membership, union2.membership, insert.membership, intersection.membership, difference.membership, powerset.membership_iff, set.empty) and the counting lemmas, which the elaborator then checks step by step. Numerals are atoms: 2 ∈ 5 goes through the natural-number lemmas, but a numeral is never unfolded into the set of its predecessors, so {0} = 1 is outside the fragment, as is a powerset on the left of ⊆ or =. A false statement is reported as false rather than left open.

```g17
theorem union_example
  shows {1, 2} ∪ {2, 3} = {1, 2, 3}
proof
  decide
```

Rule schema:

```text
evaluation finds the closed finite-set statement P true    a generated script proves P from the membership lemmas
─────────────────────────────────────────────────────────────────────────────────────────────────────────────────  decide
Γ ⊢ P
every step of the generated script is checked
```

### `compute`

**Finish a supported closed computation.** The proof is a computation certificate: the equation and the list of definitions used. The kernel reruns the evaluation. A closed order goal over ℕ, a < b, a ≤ b, or a ≠ b, is accepted too: both sides are evaluated, the gap between them is the witness of the order's definition, and a ≠ b goes through Less.irreflexive; a false comparison is reported with the two values. Natural subtraction, predecessor, remainder, and quotient evaluate natively, like addition and multiplication, so 365 ^ 23 - (2 * fallingFactorial(365, 23) + 1) is one step.

`compute` accepts only closed terms. Its proof node stores the equality and the exact sorted list of admitted function definitions used during normalization; the kernel re-runs the trusted closed-value evaluator on both sides and compares normal forms, so the proof stays small however long the computation runs. Fuel or host resource exhaustion can only reject a certificate. A top-level `eval term` inspects a computation without adding a theorem.

```g17
theorem factorial.five
  shows 5! = 120
proof
  compute

theorem powers.apart
  shows 2 ^ 10 < 3 ^ 7
proof
  compute
```

Rule schema:

```text
evaluator emits a checked certificate
─────────────────────────────────────  compute
Γ ⊢ s = value
the kernel reruns the evaluation
```

## Arithmetic

These tactics do the algebraic bookkeeping so the proof can stay about its idea. See the arithmetic guide (docs/arithmetic.md) for choosing among ring, linear_combination, linarith, and omega, with checked examples.

### `ring`

**Prove Nat or commutative-ring polynomial identities.** For a registered CommRing or OrderedRing, ring builds checked certificates for signed sums, products, distributivity, cancellation, zero, and one. The carrier and operation graphs come from type-class evidence: under a bundled hypothesis CommRing(R) or Field(R), or a closed instance such as CommRing(integerRing), they are read off the projections through CommRing.parts, so (x : R) and R[2] need no further setup, and under a notation ring scope they are the scope's pieces. The registered quotient integers support signed arithmetic and subtraction directly. Checked .notation equations can connect value functions to the selected operation graphs; their carrier hypotheses must be proved. Nat has its own normalizer, in which numerals are coefficients: 2 * a and a + a share the normal form 2 * a, and coefficient arithmetic is a computation certificate. A power with a literal exponent, t ^ k for k ≤ 16, is expanded into its product over ℕ, ℤ, ℚ, ℝ, and bundled rings, with the certificate built from the power's defining equations, so (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 is ring alone; a larger exponent stays an atom. ring at h and ring_nf use the same certificates, and ring_nf closes an equality whose sides normalize to the same term. A quotient t / k by a term proved nonzero is cleared, as Lean's field_simp then ring would; when the divisor is not proved nonzero, ring says which one, and you state it as a fact. `field` is the same tactic under the name a Lean user looks for.

`ring` proves polynomial identities by normalizing with checked semiring or commutative-ring theorems from the import environment. The Nat rule set covers zero and one, successor as `n + 1`, additive rearrangement, multiplication, associativity, annihilation, and distributivity. For a registered `CommRing` or `OrderedRing` instance it builds certificates over that carrier's operation graphs, expands transparent wrappers such as real subtraction, and bounds polynomial expansion at 256 monomials. Opaque terms need checked membership in the selected carrier; polynomial atoms such as `x(a)` for a point `a` are typed through Tau.

When several ring structures are in scope, the shallowest visible operations across the goal and named equations select the ring: in `f(call1(neg, x)) = call1(minus, f(x))` the target-ring `minus` controls normalization. An operation named through a definition counts the same way, read through its defining body at the goal's arguments: `a - b` is `Ring.sub(R, a, b)`, whose body names `Ring.add(R)`, a numeral `R[2]` names it through `ringNat`, and `x ^ 2` names `Ring.mul(R)` through the power's recursion, so `a - a = Ring.zero(R)`, `complexRing[2] - complexRing[2] - complexRing.one = -complexRing.one`, and `(a ^ 2) ^ 3 = a ^ 6` select their ring whether `R` is a variable, a declared constant such as `complexRing`, or a compound such as `polynomialRing(B, 1)`, and whether a hypothesis or an instance supplies it. An atom defined over that ring, such as `cuspS(D, h, u, v, w)`, is placed in its carrier by its membership instance, so the ring of a goal is the ring of the goal's operations, never the first ring hypothesis in the context. `ring` admits only nontrivial equality hypotheses connected to the goal and reuses a prepared, root-indexed rewrite program.

In a commutative semiring, `CommSemiring(A, add, zero, mul, one)` from a hypothesis or an instance, `ring` builds the same certificates from the semiring's laws (`CommSemiring.add_comm`, `.mul_add`, `.zero_mul`, and the rest in `Algebra.Ring.Semiring`); a term with negation has no normal form there. A sum `∑ k < n, f(k)`, a numeral `R[n choose k]` at a natural that is not a literal, and a power `x ^ k` at a symbolic exponent are placed in the carrier by closure, so they enter a certificate as atoms with no membership fact written. The same closure proves `t ∈ A` and `∀ k ∈ n, t ∈ A` for `typecheck`, and the summand premise of a sum law under `rw`.

In a field, a quotient by a nonzero numeral literal is multiplication by the literal's inverse: the division law `a / b = a * b⁻¹` and the cancellation law `b ≠ 0 → b * b⁻¹ = 1` are found in scope by their shape, the nonzero premise is proved by a local fact or by `linarith` and never assumed, and the sides are compared through a combination of the cancellation laws, scaled by the divisors when a coefficient does not divide, so `x / 2 + x / 2 = x` and `-(3:R) / (4:R) * x = -(6:R) / (8:R) * x` close.

A quotient by a term is cleared the same way when the term is proved nonzero: by a fact `t ≠ 0` in context, by `linarith` from `0 < t` or `t < 0`, or, for a product or a literal power, from its factors through a law of the shape `a ≠ 0 → b ≠ 0 → a * b ≠ 0` found in scope (`realMulValue.nonzero`). An inverse written out, `realInvValue(t)`, counts as well. With `d` the difference of the sides, `u₁, …, uₖ` the inverses, and `t₁, …, tₖ` their divisors, `ring` multiplies `d` by the product of the `tᵢ` to the highest powers of the `uᵢ` in `d`, checks that the numerator so obtained is a ring identity, and proves the goal from the cancellation laws `tᵢ * uᵢ = 1` with polynomial cofactors that make the identity exact; nothing is assumed. So, with `x ≠ 0` in context,

```g17
theorem square.add_inverse (x : Real)
  requires nonzero : x ≠ 0
  shows (x + 1 / x) ^ 2 = x ^ 2 + 2 + 1 / x ^ 2
proof
  field
```

and `ε / k * k = ε` closes from `0 < k`. When a divisor is not proved nonzero, the error names it (`ring could not prove y ≠ 0, so it does not clear that division`); when the sides are not equal, it gives the cleared difference (`with the denominators cleared the difference is -x, not 0`).

```g17
-- goal: succ(k) * n = k * n + n
ring
```

Rule schema:

```text
normalization certificate from Γ
────────────────────────────────  ring
Γ ⊢ lhs = rhs
each step is a semiring equality
```

### `ring [h₁, h₂]`

**Close an equation using equations as rewrite rules, modulo the ring axioms.** Each named equation is normalized and its left side is used as a rewrite rule wherever a multiple of it fits inside the normal form of a side of the goal; the rules first reduce one another, so a law stated with (n + 1)! applies after the factorial law has been used inside it. The sides are then compared by ring. This is how a step law is applied several times at once: multiply both sides by what the laws need and finish with ring [s1, s2, s3, s4]. Natural-number goals for now.

`ring [h₁, …]` closes a natural-number equation using the named equations as rewrite rules modulo the semiring axioms. Each rule is normalized; wherever a monomial multiple of a rule's left side fits inside the normal form of a side of the goal, that multiple is exposed by a checked normalization step and replaced through equality elimination by the same multiple of the right side; the rules reduce one another first; the sides are then compared by ring. Every step is a kernel-checked equality, and a goal the rules do not close reports the two residual normal forms.

```g17
-- step : x * (c + 1) = y * (2 * c + 2), expand : y = c + 1
ring [step, expand]
```

Rule schema:

```text
h₁ : p₁ = q₁ ∈ Γ    h₂ : p₂ = q₂ ∈ Γ    normalization certificates from Γ
─────────────────────────────────────────────────────────────────────────  ring
Γ ⊢ lhs = rhs
each rule rewrites an exposed multiple of its normal form by equality elimination
```

### `ring (monomials := N)`

**Raise the normalizer's expansion budget for one call.** ring expands products into sums of monomials with checked certificates and refuses an expansion past 256 monomials, so routine identities stay cheap and a mistaken goal fails fast. An identity that needs more states its budget, ring (monomials := 4096); the option applies to that call only, and the failure message names the budget a call ran out of.

```g17
-- a composite polynomial identity in four variables, fully unfolded
ring (monomials := 65536)
```

Rule schema:

```text
normalization certificate from Γ, at most N monomials per product
─────────────────────────────────────────────────────────────────  ring
Γ ⊢ lhs = rhs
the same semiring steps; only the expansion budget changes
```

### `ring_nf`

**Normalize polynomial expressions inside an equality or predicate.** On a goal, ring_nf rewrites every polynomial argument to canonical form and leaves the normalized goal open. The ring_nf at h form does the same to a local equality or predicate fact, including inequalities and ideal membership. In p ∈ I only p is normalized; I and any relation graph are left alone.

`ring at h` normalizes a proved polynomial equality in place; `ring_nf` and `ring_nf at h` normalize every polynomial argument of an equality or predicate without closing it, so `(a + b) * c < d` becomes `a * c + b * c < d`. Equality elimination transports each normalized fact back to its authored form.

```g17
-- h : (a + b) * c < d
ring_nf at h
-- h : a * c + b * c < d
```

Rule schema:

```text
checked polynomial equalities for each argument
───────────────────────────────────────────────  ring_nf
Γ ⊢ P(normal forms)
equality elimination transports the original goal or fact
```

### `linear_combination 2 * h1 - h2`

**Combine checked polynomial equalities.** Expressions scale equalities, read as the goal is: a bare numeral coefficient is the ring's numeral, so 2 * h scales a real equation by the real two, a numeral under the ring's own operations is the ring's too, so (-1) * h is the opposite of h and R[2] * h is as written, and a coefficient the notation in scope cannot type is read in the ring the goal selects. A quotient by a nonzero numeral literal, (1:R) / (8:R), is read as multiplication by the literal's inverse, with k * k⁻¹ = 1 known once k ≠ 0 is proved by a local fact or by linarith. A minus sign reverses that equality, and a parenthesized combination under a coefficient is distributed, c * (h₁ - h₂) being c * h₁ - c * h₂ with an inner coefficient multiplying the outer one; if the normalized result has a common polynomial remainder, Grace17 removes it with checked natural-number cancellation.

A parenthesized combination under a coefficient is distributed before the pieces are read: `c * (h₁ - h₂)` is `c * h₁ - c * h₂`, a bare `(h₁ - h₂)` is `h₁ - h₂`, and a coefficient inside the parentheses multiplies with the one outside, so `(3:R) * ((2:R) * h₁ - h₂)` scales `h₁` by six and `h₂` by three.

The tactic selects the commutative-ring interface used by the goal and the named equations, so real and abstract-ring coefficients work as well as Nat coefficients. In a ring, cancellation is normalization with additive inverses; the Nat semiring path keeps its checked additive cancellation. A coefficient must be a term the elaborator can type in that ring. If `2` has no numeral instance in the carrier, write `identity + product + product`; `identity + 2 * product` fails. Missing carrier evidence and incorrect combinations are rejected. The combination is written by hand; there is no search.

```g17
theorem combine (a b c d e : Nat)
  requires h1 : a + c = b + c
  requires h2 : d = e
  shows a + e = b + d
proof
  linear_combination h1 - h2
```

Rule schema:

```text
h₁ : p₁ = q₁ ∈ Γ    h₂ : p₂ = q₂ ∈ Γ
────────────────────────────────────  lincomb
Γ ⊢ 2p₁ + q₂ = 2q₁ + p₂
```

### `wu`

**Prove a polynomial equation from the polynomial equations in context, by Wu's method.** wu is the Wu–Ritt characteristic-set method, which Wen-Tsün Wu introduced in 1978 for proving theorems of elementary geometry, building on J. F. Ritt's characteristic sets. It reads the goal l = r and every local equation the ring normalizer reads as polynomials over their atoms, orders the atoms (free ones low, constructed ones high), triangulates the hypotheses by pseudo-division, and pseudo-divides the goal by the triangular set. A zero remainder gives c · (l − r) = q₁ · (l₁ − r₁) + ⋯ + qₙ · (lₙ − rₙ), where c is a product of powers of the initials, the leading coefficients of the triangular set. The search is untrusted: the identity is checked by ring as linear_combination checks its combination, and each factor f of c is cancelled by the field law f · f⁻¹ = 1, whose premise f ≠ 0 is a non-degeneracy condition. A condition is met by a local disequality ¬(a = b) whose difference divides the initial, by the numeral prover (a local fact or linarith), or else it becomes a new goal A ≠ B, printed with the coordinates. A goal side that applies a definition the hypotheses never mention, directionCross(a, g, a, m) after unfold Collinear, is opened by its definition, so the hypotheses can be left as the library states them, distanceSquared(o, a) = (x(a) - x(o)) * (x(a) - x(o)) + ⋯ among them. When the goal does not follow, wu says what it reduces to in the order it used. wu works in a commutative ring whose field laws are in scope, ℝ in particular, with integer coefficients.

On paper, with the variables ordered u₁ < ⋯ < x₁ < ⋯ < xᵣ, triangulation leaves polynomials T₁, …, Tᵣ in which Tⱼ brings in xⱼ, with initial Iⱼ; the successive pseudo-remainder of g by Tᵣ, …, T₁ is 0 exactly when I₁^{k₁} ⋯ Iᵣ^{kᵣ} · g is a combination of the Tⱼ, and so of the hypotheses. For a construction linear in the dependent coordinates, wu also tries the triangular set reduced by fraction-free elimination, whose initials are the determinants Cramer's rule divides by, ¬Collinear(a, b, c) for the circumcentre and the orthocentre, rather than the pivots a first triangulation happened to divide by.

A hypothesis with an atom that no other hypothesis and not the goal mentions only constructs that atom, as 3G = A + B + C does for a goal without G, and is left out. The certificate grows with the multiplier, and ring checks it term by term: the Euler line proved in one wu step multiplies by the square of the triangle's cross product, and takes about ten times as long as the same proof in three steps, x(h), then y(h), then the collinearity, each of which multiplies by the cross product at most once.

```g17
-- first : u * p = v, second : u * q = v, nonzero : u ≠ 0
-- goal: p = q
wu
-- u * (p - q) = first - second, and nonzero cancels u
```

Rule schema:

```text
hᵢ : lᵢ = rᵢ ∈ Γ    ring certificate c · (l − r) = Σ qᵢ · (lᵢ − rᵢ)    Γ ⊢ f ≠ 0 for each factor f of c
───────────────────────────────────────────────────────────────────────────────────────────────────────  wu
Γ ⊢ l = r
each f is cancelled by the field law f · f⁻¹ = 1
```

### `wu (nondegenerate := [h₁, h₂])`

**Name the facts that discharge Wu's non-degeneracy conditions, and insist that they do.** Each named fact says ¬(a = b), or ¬P(…) for a predicate P defined by an equation, as ¬Collinear(a, b, c) is defined by directionCross(a, b, a, c) = 0; it is opened through its definitions until it is a polynomial disequality. A condition whose polynomial such a fact's difference divides, up to a numeral, is discharged by it. With the option given, a condition the facts do not discharge is an error, wu needs a non-degeneracy condition, naming it, rather than a new goal; (nondegenerate := []) makes every condition an error.

```g17 fragment
-- triangle : ¬Collinear(a, b, c); the circumcentre and two altitudes in context
have eulerX : x(h) = x(a) + x(b) + x(c) - (x(o) + x(o)) by wu (nondegenerate := [triangle])
```

Rule schema:

```text
hᵢ : lᵢ = rᵢ ∈ Γ    ring certificate c · (l − r) = Σ qᵢ · (lᵢ − rᵢ)    hⱼ : ¬(aⱼ = bⱼ) ∈ Γ with aⱼ − bⱼ dividing each factor of c
─────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────  wu
Γ ⊢ l = r
a factor no named fact divides is an error, not a goal
```

### `wu (order := [x₁, x₂])`

**Fix the dependent variables of Wu's method and their order.** The listed atoms are placed last, in the order written, so the last is eliminated first: list the coordinates of the constructed points in the order the construction introduces them. By default wu tries a few orders: atoms defined by a hypothesis t = p highest, then the atoms that occur in fewer hypotheses higher, as a constructed point's coordinates do, and it keeps the order that leaves the fewest conditions; when every order leaves one, it tries again without each hypothesis in turn. (monomials := N) sets the budget of the search and of the ring certificate, 4096 monomials by default.

```g17 fragment
wu (order := [x(o), y(o), x(h), y(h)])
```

Rule schema:

```text
hᵢ : lᵢ = rᵢ ∈ Γ    ring certificate c · (l − r) = Σ qᵢ · (lᵢ − rᵢ), triangulated with x₁ < x₂ last    Γ ⊢ f ≠ 0 for each factor f of c
───────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────────  wu
Γ ⊢ l = r
only the search changes
```

### `arith`

**Finish supported natural equalities and affine order goals.** This includes cancellation, weakening, mixed strict and weak bounds, and checked Fourier-Motzkin elimination with integer tightening: exact eliminations are preferred, and a comparison whose coefficients share a factor is divided through with a rounded constant, each step a checked quotient lemma, so parity and divisibility contradictions close. On a ⊥ goal arith refutes the hypotheses, and keeps the real and rational procedures of linarith behind the natural refutation, so (4:R) ≠ 0 closes by arith; on a disequality it introduces the equation and refutes; on a conjunction it splits and settles each conjunct, so a list of index inequalities is one line; and when the goal itself is out of reach, contradictory bounds among the hypotheses close it. A disequality of distinct literals, 1 ≠ 0, and a hypothesis equating distinct literals need no order theory: they close in any module. Two equations meeting through succ or a common summand cancel, so cardinality(F) = succ(cardinality(F ∖ {e})) and cardinality(F) = succ(k) give cardinality(F ∖ {e}) = k. A cardinality is a natural atom from Finite(X) in context, and the right side of a bound a ≤ b or a < b from its typed left side, so k ≤ cardinality(X) needs no further typing. An equality whose sides bound each other is closed by antisymmetry with the bounds the comparison search finds, local equations such as c = 1 substituted, and succ(t) is read as t + 1 inside comparisons. When the bounds alone are consistent, a disequality a ≠ b among the hypotheses whose sides are literals or atoms of the bounds is a case split by trichotomy, the equal case closed by the disequality and the strict cases refuted as bounds, so d ≠ 0 and d ≠ 1 give 2 ≤ d; at most three splits nest.

For equalities `arith` combines goal-relevant hypotheses with the semiring normalizer, applies antisymmetry to matching opposite bounds, and keeps an indexed equality graph for repeated nested cancellation. Within one class of that graph two successors cancel by injectivity and two sums with a common summand by the cancellation laws, so `cardinality(F) = succ(cardinality(F ∖ {e}))` and `cardinality(F) = succ(k)` give `cardinality(F ∖ {e}) = k`, and a hypothesis stated with `succ` meets one stated with `+ 1`. A truncated subtraction `m - n` whose subtrahend the minuend contains, the monomials of `n` among those of `m` with no larger coefficients, is its exact difference: `4 + k - 1` is `3 + k`, `a + b - b` is `a`, and `2 * k + 3 - k` is `k + 3`, inside a goal side or a hypothesis, each by the lemma `sub.of_add_eq` of `Grace.Cumulus.Nat.SubtractionLemmas` applied to a normalization certificate of `y + n = m`, when that module is imported; a subtraction that is not exact, `k - 3`, stays an atom. When no bound on the goal sides matches verbatim, each side is bounded by the other through the comparison search, which substitutes local equations such as `c = 1` into the bounds, so `cardinality(T) + c ≤ cardinality(V)`, `cardinality(V) ≤ cardinality(T) + c`, and `c = 1` give `cardinality(T) + 1 = cardinality(V)` by antisymmetry. Inside comparisons `succ(t)` is read as `t + 1`, so `k < succ(n)` serves as `k + 1 ≤ n + 1`. For comparisons it normalizes each side to a sparse affine form and runs exact Fourier–Motzkin elimination: strict Nat order is converted by the checked equivalence `a < b ↔ a + 1 ≤ b`, equalities enter as two weak comparisons, and every Nat atom receives `0 ≤ x`. The procedure is complete for inconsistency over the nonnegative rationals with Nat's unit gap; it is narrower than Presburger arithmetic, since a contradiction that depends only on a congruence obstruction needs cuts it does not perform. It reports exhaustion above 16,384 projected constraints or a scalar expansion above 4,096.

`arith` makes one linear context pass, shares an indexed soft-type prover across operand checks, and partitions constraints into independent atom components, searching the goal component first.

An opaque term such as `cardinality(X)` is a natural atom when `Nat(t)`, `t ∈ ℕ`, or a library typing rule settles it from the local facts: `Finite(X)` in context types `cardinality(X)` through `cardinality.nat`, with no `have` needed. The right side of a local bound `a ≤ b` or `a < b` is typed from its left side by `LessEqual.natural_right` and `Less.natural_right`, chased through chains of bounds, so `k ≤ cardinality(X)` with `k : Nat` admits `cardinality(X)` without a finiteness fact. `linarith` on naturals types its atoms the same way, and a goal atom placed nowhere is named in the failure, with the fact that would place it. When the bounds alone are consistent, a disequality `a ≠ b` among the hypotheses is a case split: by `Less.trichotomy`, `a < b ∨ a = b ∨ b < a`, the equal case closed by the disequality and the strict cases refuted as bounds, so `d ≠ 0` and `d ≠ 1` give `2 ≤ d`, and `a ≤ b`, `b ≤ a + 1`, and `a ≠ b` give `b = a + 1`. Only a disequality whose sides are literals or atoms of the bounds in play takes part, the denied goal included, at most three splits nest, and a denied bound in the context, `¬(a ≤ b)`, is read as the opposite bound.

```g17
-- hx : x > 3, hy : y > 2
-- goal: x + y > 4
arith
-- goal: a ≠ a + 1 ∧ a + 1 ≠ 2 * a
arith
-- removed : cardinality(F) = succ(cardinality(F ∖ {e})), size : cardinality(F) = succ(k)
-- goal: cardinality(F ∖ {e}) = k
arith
```

Rule schema:

```text
affine facts in Γ    Fourier–Motzkin certificate for P
──────────────────────────────────────────────────────  arith
Γ ⊢ P
the certificate is built from the ordered-additive lemmas
```

### `linarith`

**Decide linear inequalities over the reals and rationals, and Nat or ordered-ring affine goals.** Over the reals, linarith negates the goal, runs Fourier-Motzkin elimination over the atoms of the local comparisons, and emits a certificate from the checked order laws (realLe.add, realLess.add and their mixed forms) and one commutative-ring identity, closed by irreflexivity. Goals may be ≤, <, =, a negated comparison, or ⊥. Facts may be comparisons, real equalities, and conjunctions of them, and 0 < 1 is supplied whenever 1 occurs. Over the rationals the same elimination runs on the strict order: facts are rational comparisons s < t and equalities, goals may be <, =, ¬(s < t), or ⊥, and comparison or equality goals are settled by trichotomy with each remaining case refuted. Addition, subtraction, negation, scaling by a numeral, and division by a nonzero numeral are interpreted, the last through the identity t = k * (t / k) proved from the field laws, so 0 < x gives 0 < x / 2; every other term, including a product, is an atom, so state nonlinear facts such as 0 ≤ x * y first. Nat uses the same checked affine elimination as arith, with the same refutation of the hypotheses and disequality splits when a natural bound is out of direct reach, and ordered-ring instances use their OrderedAdditiveGroup laws.

Over the reals, `linarith` accepts goals `s ≤ t`, `s < t`, `s = t` (by antisymmetry), `¬(s ≤ t)`, `¬(s < t)`, and `⊥`, and uses local comparisons, real equalities, and conjunctions of them, plus `0 < 1` whenever `1` occurs. It negates the goal, eliminates atoms by Fourier–Motzkin with integer multipliers, and emits a certificate from `realLe.add`, `realLess.add`, their mixed forms, one ring identity, and irreflexivity. Products are atoms: establish `0 ≤ x * y` first with a library lemma when a goal needs it. An atom is real when a local fact, a binder, or a library typing rule places it, the rule's side conditions proved from the local facts: `abs(A)` for `A : Real`, and `u(n)` or `∑ i < n, u(i)` under `RealSequence(u)`, need no `have … ∈ ℝ` line. An atom placed nowhere is named in the failure, with the fact that would place it.

Over `Nat`, `linarith` is the same checked affine elimination as `arith`. For an abstract carrier it queries the instance registry for `OrderedAdditiveGroup(A, add, zero, neg, le)`, projecting from an `OrderedRing` instance or hypothesis through a checked theorem; the carrier, operation graphs, and relation are read from that proof. On a natural bound in a natural context, `linarith` falls back to the refutation of the hypotheses with the denied goal among them, disequality splits included, as `arith` does.

An absolute value `|t|` is read through its bounds `t ≤ |t|`, `-t ≤ |t|`, and `0 ≤ |t|`, and when they do not suffice by cases on the sign of `t`, `|t| = t` or `|t| = -t`, for up to four such atoms; each step is an instance of the laws of `Real.AbsoluteValue`, so `|x + y| ≤ |x| + |y|` and `|x| - |y| ≤ |x - y|` are `linarith` alone. `min(a, b)` and `max(a, b)` of `Real.MinMax` are read the same way, through their bounds `min(a, b) ≤ a`, `min(a, b) ≤ b` and the cases `a ≤ b` or not, so `|x - a| < min(1, d)` gives `|x - a| < 1` and `0 < min(1, d)` follows from `0 < d`. Products and powers with a literal exponent are expanded into monomials when the facts are compared, so `y * x ≤ z` follows from `x * y ≤ z`, and `4 * x * y ≤ (x + y) ^ 2` from `0 ≤ (x - y) * (x - y)`; the certificate's final identity is checked by `ring`.

`linarith [p, thm at t]` adds the listed proofs to the context for this call, as in Lean. `nlinarith` is `linarith` with the products of its hypotheses: every comparison `a ≤ b` or `a < b`, the negated goal among them, gives `0 ≤ b - a`, and every pair of them a product `0 ≤ (b - a) * (d - c)`, strict when both comparisons are; the bounds of `|t|`, `min` and `max` in the goal and the facts join the comparisons. So `a * c ≤ b * d` follows from `0 ≤ a ≤ b` and `0 ≤ c ≤ d`, and `nlinarith [realMulValue.square_nonnegative at x - y]` proves the two-variable AM–GM inequality. For the continuity of `x²` at `a`, with `δ = min(1, ε / k)` and `k = 1 + 2|a|`,

```g17
have cancel : ε / (1 + 2 * abs(a)) * (1 + 2 * abs(a)) = ε by field
...
have sumBound : abs(x + a) ≤ 1 + 2 * abs(a) by linarith
rw [factor, abs.mul]
nlinarith
```

closes `|x - a| * |x + a| < ε` from `|x - a| < min(1, ε / k)`.

The arithmetic tactics `arith`, `linarith`, `nlinarith` and `omega` also add the facts that `register arith` declarations give for the terms they meet: a theorem whose conclusion is a comparison, such as `factorial.positive : 0 < n!` or `Prime.greater_than_one : Prime(p) → 1 < p`, is instantiated at each term of the goal and the facts its conclusion matches, and at each fact its predicate premises match, and the instance joins the context when all its premises are in hand. So `1 < n! + 1` is `arith`, and with `prime : Prime(p)` and `small : ¬(n < p)` in context, `0 < p` and `p ≤ n` are `arith`. A module declares its own with `register arith thm`.

```g17
-- ab : a ≤ b, bound : c ≤ a - b
-- goal: c ≤ 0
linarith
```

Rule schema:

```text
linear facts in Γ    linear certificate for P
─────────────────────────────────────────────  linarith
Γ ⊢ P
the certificate is built from the carrier's order lemmas
```

### `positivity`

**Prove 0 < e, 0 ≤ e, or e ≠ 0 for a real e from the shape of e.** A sum is positive when one side is and the other is nonnegative, a product or quotient of positives is positive, a square, an absolute value, an even power, and a square root of a nonnegative are nonnegative, exp is positive, `min(a, b)` is positive when both are and `max(a, b)` when either is, and a variable or a numeral takes its sign from a fact in context or from linarith. A membership in a set-builder is read through its conjuncts, both as a fact and as a goal: under `ε ∈ ℝ⁺`, positivity proves `ε / 2 ∈ ℝ⁺` and `min(δ₁, δ₂) ∈ ℝ⁺`, typing the member and proving it positive. The laws of the field operations are in Grace.Cumulus.Real.PositivityCore, which Real.MinMax imports; those of exp and the square root are in Grace.Cumulus.Real.Positivity.

```g17
-- hx : 0 < x
positivity   -- proves x * realExp(x) + 2 ≠ 0
```

Rule schema:

```text
sign facts in Γ
───────────────  positivity
Γ ⊢ 0 < e
the sign laws of Grace.Cumulus.Real.Positivity, along the shape of e
```

### `omega`

**Decide linear arithmetic over ℤ and ℕ, with the case splits it needs.** omega proves a goal of linear equalities, comparisons, and disequalities over the integers and the naturals, and their conjunctions, disjunctions, negations, and implications, from the facts in context. Facts about naturals move to ℤ through the cast, which is pushed through +, *, succ, and numerals, each natural atom being at least 0; a truncated difference a - b splits into the case b ≤ a, where it is a minus b, and the case a < b, where it is 0; a remainder n % k by a literal k brings n % k < k and n = k * q + n % k for a fresh quotient q. A disjunction fact is split into its cases, a disequality into its two strict sides, and a conjunction taken apart; a negated or disjunctive goal is argued by contradiction. Each case is decided by linear arithmetic over ℤ, which uses that the integers are discrete: a < b gives a + 1 ≤ b. It needs Grace.Cumulus.Int. Divisibility that is not linear, 2 * x = 2 * y + 1 being impossible, is not yet decided.

```g17
-- sum : a + b = 10, small : b ≤ 3, ne : a ≠ 7
omega   -- proves 8 ≤ a
```

Rule schema:

```text
linear facts over ℤ and ℕ in Γ    a certificate in each case of the splits
──────────────────────────────────────────────────────────────────────────  omega
Γ ⊢ P
facts about naturals move to ℤ through the cast; each case is a linear certificate from the order laws of ℤ
```

## Shaping a development

These forms mark unfinished work and lay out finished work.

### `sorry`

**Admit the current goal.** The goal becomes a named axiom, with its source line recorded. The theorem shows amber, the admitted state.

A check containing `sorry` succeeds so downstream work can continue, and its source line, goal, theorem, and axiom name are retained in results and axiom audits. Nothing with a `sorry` belongs in Cumulus.

```g17
theorem future_result (x y : Set)
  shows x = y
proof
  sorry
```

Rule schema:

```text
(no premises)
─────────────  sorry
Γ ⊢ P
a synthetic axiom is introduced and recorded
```

### `. tactic`

**Start the next focused subgoal branch, and finish it there.** Indent the following steps beneath the dot. A bullet focuses the first open goal, and that goal, with every subgoal its steps create, must be proved before the branch ends; the sibling goals become available only after it. A step written in a branch whose goal an earlier step already closed is reported as no goals remain in this case, naming the line that closed the branch and the next goal, which belongs to a sibling bullet. A branch that ends, by a dedent or a sibling bullet, with its goal still open is reported at the bullet, with the goal left. So a change to a lemma that adds or removes a premise is reported at the bullet that proves it.

For multi-step branches, put `.` at the branch boundary and indent the tactics beneath it; a `have` block may begin right after the bullet.

```g17
constructor
. exact hP
. exact hQ
```

Rule schema:

```text
each focused goal, with the subgoals its branch creates, is solved within its branch under Γ
────────────────────────────────────────────────────────────────────────────────────────────  branches
Γ ⊢ every goal produced by the parent command
```

### `t <;> u`

**Run u on every goal t leaves.** induction xs <;> simp [defs, *] proves a list law in one line: each constructor case runs the simp, as if every case header carried it after its arrow. constructor <;> omega proves both sides of a conjunction. u runs on the goals t produced, in order, and the goals it leaves stay open for the steps that follow.

```g17
induction xs <;> simp [app, *]
```

Rule schema:

```text
Γ ⊢ P via t gives Γᵢ ⊢ Pᵢ    u on each Γᵢ ⊢ Pᵢ
──────────────────────────────────────────────  <;>
Γ ⊢ P
the proofs u builds close the goals t left
```

### `all_goals t`

**Run t on every open goal.** The goals are taken in order; a goal t leaves open stays for the next step.

```g17
constructor
all_goals omega
```

Rule schema:

```text
t on each open goal
───────────────────  all_goals
Γᵢ ⊢ Pᵢ for every i
each goal is closed or replaced as t does it
```

### `try t`

**Run t, and do nothing if it fails.** When t fails, the goal and the local facts stand as they were before it. With no goal left, try t does nothing. A goal that try did not prove still has to be proved by the steps that follow.

```g17
try omega
```

Rule schema:

```text
t, when it succeeds
───────────────────  try
Γ ⊢ P
a failed t leaves the goal unchanged
```

### `tactic1; . tactic2`

**Sequence compact moves on one line.** Semicolons preserve the same focused-goal order as the multiline form: the pieces after the first continue at its column, so `. left; arith` keeps `arith` in the bullet's branch and `. rcases h with a | b; . cc; . cc` nests both `. cc` beneath the first bullet.

Tactics normally occupy one line; a semicolon gives the same sequence on one line.

```g17
constructor; . assumption; . rfl
```

Rule schema:

```text
tactic1 produces focused goals    tactic2 solves the next selected goal under Γ
───────────────────────────────────────────────────────────────────────────────  ;
Γ ⊢ the composed tactic result
```

### `tactic solve(rule) := simp [$rule]`

**Declare a small module-scoped tactic macro.** A macro is shorthand. It expands, with bounded depth, to built-in tactics before checking. Cumulus declares its rewrite sets this way: group_simp, lattice_simp, topology_simp, metric_simp, category_simp, and functor_simp are simp with the laws of the area, each applied where its operands lie in the carrier.

Macros are module-scoped, imported and resolved like other declarations, expanded with a depth limit, and retained under their source spelling in proof traces.

```g17
tactic finish(rule) := settle with $rule

proof
  finish(pair.membership)
```

Rule schema:

```text
macro expands to built-in tactic commands    expanded commands construct a derivation from Γ
────────────────────────────────────────────────────────────────────────────────────────────  macro
Γ ⊢ P
expansion happens before checking
```

## Induction

Four forms of induction, one for each kind of structure that decreases: a datatype, a finite set, set membership, or a well-founded relation.

### `induction n [generalizing s ...] [with]`

**Follow the constructors of an inductive datatype and optionally strengthen the hypothesis.** The successor case of a natural number may be written | k + 1 using ih =>, and its goal is then stated with k + 1 rather than succ(k). Steps written before it run first, and each fact they prove that mentions neither n nor a generalized variable stays available by name in every case; a fact mentioning one is reported at its line; recursive fields receive hypotheses named by using. Requirements depending on the induction variable are automatically moved into the motive, even without generalizing; introduce them in each branch, and supply them when using the recursive hypothesis. Generalized declared variables may occur before or after n. Their soft types, dependent binders, and dependent requirements move into the motive, so each recursive hypothesis works for every new value. The optional with changes nothing; an internal auxiliary theorem restores the public binder order. A case that names no hypotheses, `| y :: rest =>`, leaves them unnamed, as Lean's does, for a proof by cases that does not recur.

Place `induction n` first in the proof block. Requirements depending on `n` or on a generalized variable are moved into the motive, even without `generalizing`; introduce them at the start of each branch, and the recursive hypothesis takes the corresponding requirements for the smaller argument. Independent requirements stay available by name. Steps written between `proof` and `induction n` run first, against the theorem's premises: each fact they prove that mentions neither `n` nor a generalized variable is kept in every case under its name when a case names it (a case declaring the name again proves its own fact), as a premise of the motive discharged by its proof and admitted through an auxiliary theorem reported with the theorem; a fact mentioning one is reported at its `have` line: prove such a fact inside the cases instead.

Each constructor is a branch `| C(fields) using ih₁, ih₂ => tactics`, with one hypothesis per recursive field in field order and a full tactic sequence allowed after `=>`. A field typed by a datatype parameter adds membership in that carrier to the branch.

```g17 fragment
theorem walk (s : Set, es : List)
  shows P(es, s)
proof
  induction es generalizing s with
  | List.nil =>
    intro s
    exact base at s
  | List.cons(x, xs) using ih =>
    intro s
    exact step at x, xs, s with ih
```

Rule schema:

```text
Γ ⊢ P(zero)    Γ, k : Nat, ih : ∀ s, P(k, s) ⊢ ∀ s, P(succ(k), s)
─────────────────────────────────────────────────────────────────  Nat-ind
Γ, n : Nat ⊢ ∀ s, P(n, s)
```

### `induction finite with G a`

**Build a finite set from ∅ by adjoining one element at a time.** finite proves Finite(F); the goal P(F) becomes P(∅) and the step P(G ∪ {a}) from ih : P(G), for G ⊆ E finite and a ∈ E outside G, where E is the ambient set of a fact F ⊆ E in context, else F itself. The case | empty => opens the first goal; | insert using ih => opens the second with G, GSubset, GFinite, a, aMember, aFresh, and ih introduced, or names all five facts: | insert using subset, finite, member, fresh, ih =>. Plain bullets with intros work as well. The family { G ∈ 𝒫(E) | P(G) } is a separation helper per use, and the proof applies Finite.induction.

The hypothesis `finite : Finite(F)` names the set, and a fact `F ⊆ E` in context makes `E` the ambient set; without one the induction runs inside `F` itself, so the step's `G ⊆ F` carries the facts about `F` down to `G`. The family `{ G ∈ 𝒫(E) | P(G) }` is a separation helper `name.family` defined per use, hidden from the proof; its membership law unpacks membership to `P(G)`, and the proof applies the library's `Finite.induction`.

`| empty =>` opens the goal `P(∅)`. `| insert using ih =>` opens `P(G ∪ {a})` with `G`, `GSubset : G ⊆ E`, `GFinite : Finite(G)`, `a`, `aMember : a ∈ E`, `aFresh : a ∉ G`, and `ih : P(G)` introduced; `| insert using subset, finite, member, fresh, ih =>` names all five facts in that order. Plain bullets take the two goals as well, the second as `∀ G ⊆ E, Finite(G) → ∀ a ∈ E, a ∉ G → P(G) → P(G ∪ {a})` for `intros`. Assumptions about `F` stay in context, and the names after `with` must be fresh.

```g17 fragment
theorem count_exists (F : Set)
  requires finite : Finite(F)
  shows ∃ n, Nat(n) ∧ cardinality(F) = n
proof
  induction finite with G a
  | empty =>
    refine ⟨zero, Naturals.constructor.zero, ?_⟩
    exact cardinality.empty
  | insert using ih =>
    obtain ⟨n, natural, size⟩ := ih
    have same : insert(a, G) = G ∪ {a}
      ext y
      simp
    have counted := cardinality.insert with GFinite, aFresh
    rw [same, size] at counted
    refine ⟨succ(n), Naturals.constructor.succ with natural, counted⟩
```

Rule schema:

```text
Γ ⊢ P(∅)    Γ, G ⊆ E, Finite(G), a ∈ E, a ∉ G, ih : P(G) ⊢ P(G ∪ {a})
─────────────────────────────────────────────────────────────────────  Finite-ind
Γ, finite : Finite(F), F ⊆ E ⊢ P(F)
the family { G ∈ 𝒫(E) | P(G) } is a separation helper per use
```

### `induction x using membership`

**Descend through the members of an arbitrary set.** Introduce the current set, then ih. The hypothesis proves the motive for every member of the current set. Revert assumptions that depend on x before starting. The expansion names the Foundation library's lemmas in full, so another closure in scope, as the topology library declares, is no ambiguity.

The tactic builds the transitive closure of `x` by Replacement, proves membership on it well-founded from Foundation, and uses well-founded induction. An assumption that mentions `x` cannot stay fixed while `x` changes, so `revert` it first.

```g17
theorem membership.irreflexive (x : Set)
  shows ¬x ∈ x
proof
  induction x using membership
  intros current ih hSelf
  have impossible := ih at current with hSelf, hSelf
  exact impossible
```

Rule schema:

```text
Γ, current : Set, ih : ∀ y, y ∈ current → P(y) ⊢ P(current)
───────────────────────────────────────────────────────────  ∈-ind
Γ, x : Set ⊢ P(x)
well-foundedness comes from set-theoretic Foundation
```

### `induction x over A ordered by r certified by founded`

**Descend through any certified well-founded relation.** The goal must be ∀ x, x ∈ A → P(x), and founded must prove wellFoundedOn(r, A). The introduced ih maps a predecessor y with y ∈ A ∧ relates(r, y, x) to P(y).

Inside the body, `hx : x ∈ A` and `ih : ∀ y, y ∈ A ∧ relates(r, y, x) → P(y)`. Use `ih` by specializing it at the predecessor and supplying the membership and relation facts. The relation, carrier, and certificate stay explicit so the proof state shows why recursion is legal.

```g17
theorem relation_reflexive (A r : Set)
  requires founded : wellFoundedOn(r, A)
  shows ∀ x, x ∈ A → x = x
proof
  induction x over A ordered by r certified by founded
  intros x hx ih
  rfl
```

Rule schema:

```text
Γ ⊢ wellFoundedOn(r, A)    Γ, x : Set, hx : x ∈ A, ih : ∀ y, y ∈ A ∧ relates(r, y, x) → P(y) ⊢ P(x)
───────────────────────────────────────────────────────────────────────────────────────────────────  WF-ind
Γ ⊢ ∀ x, x ∈ A → P(x)
```
