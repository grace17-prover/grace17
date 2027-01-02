# Finding Your Way in Cumulus

*Appendix A of [Mathematics in Grace17](mathematics.md).*

Every chapter of this book uses theorems it did not prove: `lagrange`,
`Equipotent.of_mutual_dominance`, `GroupHom.map_inv`, and hundreds of
smaller facts. All of them live in Cumulus, the Grace17 library, and much
of the skill of proving in Grace17 is knowing how to find the one you need.
This appendix covers the tools for that, from browsing by subject to asking
the prover which lemma closes the goal in front of you. I suggest using
them in roughly that order: browse to learn what an area offers, search
when you know what you are looking for, and ask the prover when you are
stuck inside a proof.

## Browsing by area

The [Cumulus browser](../cumulus/) on the Grace17 website lists the library
by area: sets, natural numbers, groups, rings and ideals, fields, real
analysis, logic, and more. Each area has a sentence saying what it covers,
and each module opens in the Workbench. The [Cumulus guide](cumulus.md) explains how the library is
organized and, under *Getting started*, which module to import for each
kind of mathematics. When you start on a subject new to you, read the
guide's section on it, then open the area's root module, for example
`Grace.Cumulus.Algebra.Group`. It is a list of imports, one per topic, and
the names of the imported modules are a table of contents.

Names in Cumulus are dotted and descriptive. The part before the last dot
is the subject, usually a predicate or a definition, and the part after is
what the theorem says about it: `Subset.transitive`, `leftCoset.eq_iff`,
`GroupHom.kernel_subgroup`, `Zorn.theorem`. The basic laws of an algebraic
structure keep their standard names: `mul_assoc`, `one_mul`, `inv_inv`. So
a good first guess at a name is often right, and when it is not, the guess
is a good search query.

## Searching the library

`g17 search` searches every module of Cumulus and every file you have
loaded. Each result shows the qualified name, the statement, the section
hypotheses it assumes, and where its source is:

```sh
g17 search 'name:kernel module:Group'
```

(In the Workbench the same search is **Search** in the toolbar, or
Ctrl/⌘ Shift F, and it runs locally in your browser.)

A query is a list of criteria, all of which must hold:

| Query | Finds |
|---|---|
| `Zorn` | declarations mentioning Zorn in their name, statement, or comments |
| `name:kernel module:Group` | names containing `kernel` in the group modules |
| `name:mul_eq_zero` | names with the pieces `mul`, `eq`, `zero` in order, such as `mul.eq_zero_iff` |
| `kind:theorem symbol:Dominated` | theorems whose statements mention `Dominated` |
| `conclusion: _ = 0 ∨ _ = 0` | theorems concluding that one of two things is zero |
| `pattern:"f(?x * ?y)"` | statements containing that shape, with ?x and ?y matched |
| `name:helper visibility:all` | private declarations too |

A `-` before a criterion excludes it, so `-module:Core` leaves out the core
modules. The `conclusion:` and `pattern:` criteria match the shape of a
statement. `_` matches any expression, and a named wildcard such as `?x`
matches the same expression wherever it appears. A `conclusion:` value
with no wildcard matches a piece of the conclusion's text instead, so
`conclusion: ∈ ω` finds the conclusions that contain `∈ ω`. These are the most useful
queries, because you usually know what you want to conclude before you
know what it is called.

Search reads source text. It does not unfold definitions or resolve
notation: a statement written `a * b` under a group hypothesis is found by
the pattern `_ * _`, not by `call2(G.mul, _, _)`. It also says nothing
about whether a declaration is proved. For that, check it and audit it, as
in [chapter 15](math-settheory.md#axiom-audits).

*Try it.* Search for `conclusion: ∣ order(G)` and see which theorems
conclude that something divides the order of a group; Lagrange's theorem,
`lagrange.theorem`, is among them. Then search for the pattern
`conclusion: _ ∣ order(G)` and compare the two lists.

## Reading a declaration

When you have a name, `g17 declaration` prints its statement:

```sh
g17 declaration GroupHom.first_isomorphism
```

The answer includes the section the theorem was declared in, with its
variables and hypotheses. That matters, because a theorem from a section
takes those hypotheses as premises when it is used outside it. If the name
is not imported by your file, the answer says so and names the import to
add. (In the Workbench, hovering over a name shows the same statement, and
clicking it opens the source.)

Reading a whole module is often faster than searching it. A Cumulus module
begins with a comment saying what it proves, declares its predicates and
notation, and then proceeds in sections, each opening with the variables
and hypotheses its theorems share. The section headers are the best
summary of a module. `section Lagrange` with `hypothesis subgroup :
Subgroup(H, G)` tells you that every theorem inside assumes a subgroup,
before you read any of them.

## The order of at and with

A library theorem is used as `theorem at a, b with h1, h2`: the `at` list
supplies parameters and the `with` list supplies premises. Often `with *`
finds every premise by itself, but when it cannot, or when a parameter
appears only in the conclusion, you need to know the order. `g17 signature`
gives it:

```sh
g17 signature lagrange --file MyGroups.g17
```

It lists the parameters and premises in the order `at` and `with` take
them, section variables and hypotheses first. For `lagrange` that is the
group G and the subgroup H, then the hypotheses `group`, `subgroup`, and
`finite`. It reads only the header of a declaration, so it works while the
file you are editing still fails to check.

## Asking the prover: exact?, apply?, rw?

Inside a proof the most direct search is the goal itself. Three query
tactics search the imported library for a theorem that fits:

- `exact?` looks for a theorem that closes the goal outright, with its
  premises found from the hypotheses in scope.
- `apply?` looks for a theorem whose conclusion matches the goal, leaving
  its premises as new goals.
- `rw?` looks for an equation or equivalence that rewrites the goal.

Write the query tactic where the next step should go, and Grace17 reports
what it found as complete lines, such as
`exact Subset.transitive with *`. Paste the one you want in place of the
query. A finished proof should not contain a `?` tactic: the written line
is faster to check, stays stable as the library grows, and tells a reader
what was used. From the command line, `g17 suggest` runs a query tactic at
a line of a file without editing it:

```sh
g17 suggest MyGroups.g17 --line 12 --tactic 'exact?'
```

The search is bounded, so it can miss a theorem that applies. When it finds
nothing, go back to library search with the symbols of the goal, or to
the module you expect the fact to live in. And sometimes the honest answer is
that the lemma is not in the library yet. Then the right move is to state
it, prove it, and use it, and once it reads well, to
[contribute it to Cumulus](../CONTRIBUTING.md) so that the next person
who needs it finds it.

*Try it.* In a section that assumes `Group(G)`, as the sections of
[chapter 13](math-groups.md) do, state `(x⁻¹)⁻¹ = x` for `(x : G)` and prove
it with `exact?`. Compare what it suggests with `inv_inv`, and with
`Group.inv_involutive`, which says the same thing.

## A search workflow

Putting these together, here is how to find what you need for a new proof:

1. Read the Cumulus guide's section on the subject, and open the area's
   root module to see its topics.
2. Search with `module:` set to the area and `name:` or `conclusion:` set
   to what you expect.
3. Read the declarations you find, with their sections, and check the order
   of their premises with `g17 signature` if `with *` is not enough.
4. Inside the proof, try `exact?`, `apply?`, or `rw?` at each step you cannot
   name, and paste the line it suggests.
5. When nothing is found, prove the lemma yourself: state it, prove it,
   and use it, keeping it `private` if it is only a step.

## Glossary

Each entry gives the meaning of a term in this book, the chapter where it
first does real work, and the Cumulus name where there is one.

**at, with.** In `T at a, b with p, q`, the `at` list supplies terms for the
parameters of the theorem `T` and the `with` list supplies proofs of its
premises, in the order `g17 signature` prints. `with *` fills each
remaining premise from a fact in context. Chapter 1.

**Axiom audit.** The report of what a checked proof rests on: the axioms it
cites directly or through its dependencies, the schema instances and
definition mechanisms, classical logic, large cardinal hypotheses, and the
axiom of every `sorry`. It reports what the recorded proof used, not what
is necessary. Chapter 15 and Appendix B.

**Binder.** The part `(x y : T)` of a theorem's header, naming the objects
the theorem is about. With `Set` it only names them; with any other soft
type it also assumes it, so `(x : Integer)` assumes `Integer(x)`.
Chapter 1.

**Categorical in ℵ₀.** A theory is categorical in ℵ₀ when all its
countable models are isomorphic. With no finite models, such a theory in a
countable signature is complete (the Łoś–Vaught test). Chapter 20.

**Coset.** For a subgroup `H` of `G` and `g ∈ G`, the left coset `g • H`
is the set of products `g * h` with `h ∈ H`; in Cumulus,
`leftCoset(G, g, H)`. Chapter 13.

**Countable signature.** A signature with countably many symbols. The
downward Löwenheim–Skolem theorem needs it: the substructure it builds is
countable because only countably many formulas ask for witnesses.
Chapter 20.

**Elementary embedding.** A map `h` from a structure `M` to a structure `N`
such that every formula true in `M` of some elements is true in `N` of
their images, and conversely. Chapter 20 (`ElementaryEmbedding`).

**Elementary equivalence.** `M ≡ N`: the structures `M` and `N` satisfy the
same sentences. Chapter 20.

**Elementary substructure.** A substructure `M` of `N` whose inclusion map
is an elementary embedding. Chapter 20 (`ElementarySubstructure`).

**Embedding of number systems.** A named injective function that carries
one number system into another and respects its arithmetic, such as
`integerOfNat` from ℕ to ℤ or `realNat` from ℕ to ℝ. Chapter 4.

**Field(R) and IsField.** `Field(R)` says that the ring `R`, a structure
with its carrier and operations bundled together, is a field.
`IsField(A, add, zero, neg, mul, one)` states the same axioms of a carrier
and operations given separately; `Field(R)` is defined from it, applied to
the fields of `R`. Chapters 13 and 22.

**Goal.** The statement still to be proved at a point of a proof, with the
facts available for it. Chapter 1.

**Guard.** A predicate written as notation, such as `f : G →* H`, declared
so that a hypothesis of that form is opened into its parts: here the two
groups, the function, and the law it obeys. A guard therefore supplies the
notation of every structure it mentions. Chapter 13.

**Hypernatural.** An element of the ultrapower of ℕ, the nonstandard
natural numbers of the hyperreals. It is *unlimited*, or infinite, when it
is larger than every standard natural number; in Cumulus,
`InfiniteHypernatural(U, N)` for the ultrafilter `U`. Chapter 21.

**Implicit argument.** Braces after a function name, as in
`monicValue{A}(…)`, give an implicit argument of the function, here the set
`A` of the coefficients. They never name a type. Chapter 22.

**Instance.** A checked theorem registered for the bounded search that
`typecheck` and `with *` run, such as `Group.mul_mem`, that a product of
elements of a group lies in its carrier. Chapter 13.

**Kernel.** The small checker that replays every inference of a proof from
the axioms before a theorem is admitted. Everything else, from the parser
to the tactics, produces proofs for it to check. Appendix B.

**Lambda.** `(x ∈ A ↦ e)`, or `fun x => e` where the context fixes the
domain: the function on `A` sending `x` to `e`, an ordinary set of pairs
defined by Replacement. Chapter 2.

**Łoś's theorem.** A formula holds in an ultraproduct exactly when it holds
in the factors indexed by a set in the ultrafilter. Chapter 20.

**M ⊨ φ[s] and M ⊨ σ.** Two predicates. `M ⊨ φ[s]`, `Satisfies(M, φ, s)`,
says that the formula `φ` holds in `M` under the assignment `s` of
elements to its variables. `M ⊨ σ`, `Models(M, σ)`, says that `σ` holds in
`M` under every assignment; for a sentence, with no free variables, one
assignment is as good as another. Chapter 20.

**Numeral annotation.** `(1:R)`, `(3:Z)`, `(2:Q)`, `(2:N)`: a numeral with
its number system written out, where the context does not decide it.
Chapter 4.

**R[p].** In a ring `R`, the numeral `p` of `R`, the sum of `p` copies of
the ring's one. So `R[p] = R[0]` says that `R` has characteristic dividing
`p`. Chapter 22.

**Section hypothesis.** A `hypothesis` line at the start of a `section`,
assumed by every theorem inside it; used from outside the section, such a
theorem takes the hypothesis as a premise. Chapter 13.

**Skolem hull.** The smallest substructure that contains a given set and a
witness for every existential formula it satisfies, chosen by fixed
witness functions. By the Tarski–Vaught test it is an elementary
substructure. Chapter 20.

**Soft type.** A predicate used like a type in a binder, such as
`Integer`, `Real`, or `RealSequence`. It is a hypothesis about a set, not a
second kind of object. Chapter 1.

**starSequence(U, u).** The extension `*u` of a real sequence `u` to the
hypernatural indices, in the ultrapower by `U`. Chapter 21.

**Tarski–Vaught test.** A substructure `M` of `N` is elementary exactly
when every existential formula with parameters from `M` that holds in `N`
has a witness in `M`. Chapter 20.

**Ultrafilter.** A collection `U` of subsets of an index set `I`, closed
under intersections and supersets, not containing `∅`, and containing one
of each set and its complement. It is *nonprincipal* when it contains no
finite set. Chapter 20.

**Ultraproduct.** The product of a family of structures indexed by `I`,
with two elements identified when they agree on a set in the ultrafilter
`U`. When every factor is the same structure, it is an *ultrapower*.
Chapter 20.

Previous: [Finite Fields and Ax–Grothendieck](math-fields.md). Next: [Axiomatic Foundations and Trust](math-foundations.md).
