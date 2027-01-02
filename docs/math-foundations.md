# Axiomatic Foundations and Trust

*Appendix B of [Mathematics in Grace17](mathematics.md).*

After a few chapters a careful reader asks the question I would ask: when
Grace17 says a theorem is proved, what exactly is being trusted? This appendix
answers it. The short answer is: classical first-order logic with equality,
the axioms of the foundation you chose (ZF, ZFC, or ZFG), the rules by which
definitions extend that theory, and a small checker that replays every
inference. Everything else, from the parser to `ring` to `exact?`, is a
proof producer whose output is checked before a theorem is admitted. The
rest of this appendix makes each part of that answer precise, points to
the document that specifies it, and shows how to check it yourself.

![The foundation as a tower: first-order logic, the ZF axioms, Choice and Global Choice, definitions, and Cumulus on top.](images/book/appB-axioms.svg "The foundation from the logic up. The axioms of ZF, Choice, and Global Choice rest on classical first-order logic, definitions add no axioms, and large cardinal hypotheses enter Cumulus only as premises.")

## The language

Grace17's logic is classical first-order logic with equality over one sort.
There is one universe of sets, and every variable ranges over it. `Set` in a
binder names this domain of discourse; it does not assert that there is a
set of all sets. The one primitive predicate is membership, `∈` (in the
kernel, `in/2`). Equality and the connectives belong to the logic itself.
Soft types such as `(n : Nat)` or `(f : A → B)` are hypotheses, as the
[introduction](math-introduction.md#mathematics-in-sets) explains, not a second
layer of types.

The foundation also fixes a few primitive function symbols: `empty`, `pair`,
`union`, `powerset`, `omega`, `apply`, and `epsilon0`, and in ZFG `choose`.
In the library's notation the first five are `∅`, `{x, y}`, `⋃ A`, `𝒫(A)`,
and `ω`; `apply(f, x)` is function application, written `f(x)`. This is a
Skolemized presentation of ZF. Where a textbook says
"there is a set whose members are exactly x and y", Grace17 has a term
`{x, y}` and a law saying what its members are. Together with
Extensionality each law determines its set uniquely, so the symbols name
the sets the textbook axioms say exist, and a theorem can mention `𝒫(A)`
directly instead of carrying an existential witness around. A term never
binds a variable; the quantifiers are the only binders.

`epsilon0`, written `ε₀`, is different: it is a constant reserved for the
ordinal notations below ε₀, in Cantor normal form, that Grace17 implements
for comparing ordinals by computation. No axiom mentions it. It is a new
constant about which the theory assumes nothing, so adding it proves
nothing new about the sets the other symbols describe. The bootstrap
defines its membership order, `ε₀.less`, by Separation, and that is all; a
bridge from the notations to the von Neumann ordinals is planned, and no
theorem in this book uses `ε₀`.

## The axioms

Here are the axioms as the foundation states them, in ordinary notation,
with the names the kernel and the axiom audit use. The canonical statements
are constructed in `src/zfg.ts`, and the independent checkers build the same
formulas themselves; the [foundation bootstrap](foundation-bootstrap.md)
lists them as a table.

- `set.extensionality`: ∀x ∀y, (∀z, z ∈ x ↔ z ∈ y) → x = y.
- `set.empty`: ∀x, x ∉ ∅.
- `set.pairing`: ∀x ∀y ∀z, z ∈ {x, y} ↔ (z = x ∨ z = y).
- `set.union`: ∀A ∀x, x ∈ ⋃A ↔ ∃y, y ∈ A ∧ x ∈ y.
- `set.powerset`: ∀x ∀y, x ∈ 𝒫(y) ↔ ∀z, z ∈ x → z ∈ y.
- `set.infinity`: ∅ ∈ ω ∧ ∀n, n ∈ ω → n ∪ {n} ∈ ω.
- `set.infinity.minimal`: ω is contained in every set that contains ∅ and
  is closed under n ↦ n ∪ {n}.
- `set.foundation`: ∀x, x ≠ ∅ → ∃y, y ∈ x ∧ ∀z, z ∈ y → z ∉ x.
- `function.apply`: if f is a function on A with values in B, x ∈ A, and
  (x, y) ∈ f, then apply(f, x) = y.

The two Infinity laws say that ω is the least inductive set, the von
Neumann naturals. `function.apply` ties the primitive application `f(x)` to
the graph of a function: on its domain, the value is the unique `y` with
`(x, y) ∈ f`. Ordered pairs are not primitive: `(x, y)` is defined as the
Kuratowski pair `{{x}, {x, y}}`, and its injectivity is a theorem.

Separation and Replacement are schemas, one axiom per formula, so they
cannot be a finite list of sentences. The foundation has them as
*capabilities*, and each instance is admitted as a definition event (see
[Definitions extend the theory](#definitions-extend-the-theory)); the axiom
audit reports their uses separately.

Ordinary work never cites these names. `Grace.Bootstrap`, a small
prelude checked before any library module, restates the laws under plain
names. Its source, `lib/Grace/Bootstrap/Aliases.g17`, reads:

```g17 fragment
theorem extensionality
  shows ∀ x, ∀ y, (∀ z, z ∈ x ↔ z ∈ y) → x = y
proof
  exact set.extensionality

theorem powerset.membership
  shows ∀ x, ∀ y, x ∈ 𝒫(y) ↔ (∀ z ∈ x, z ∈ y)
proof
  exact set.powerset

theorem foundation
  shows ∀ x, x ≠ ∅ → (∃ y ∈ x, ∀ z ∈ y, z ∉ x)
proof
  exact set.foundation
```

Each alias is a theorem whose proof cites its axiom, not a second copy of
the axiom. The bootstrap, which also proves the injectivity of Kuratowski
pairs, is replayed like any module: the checkers check it rather than
trust it.

## Choice and global choice

Two more axioms are available, depending on the foundation.

- `set.choice`, in ZFC and ZFG: every set A of nonempty sets has a choice
  function, an f that is a function on A with values in ⋃A such that
  f(x) ∈ x for every x ∈ A.
- `set.globalChoice`, in ZFG only: ∀A, A ≠ ∅ → choose(A) ∈ A, for a new
  primitive symbol `choose`.

`set.choice` is the Axiom of Choice in its usual set-sized form.
`set.globalChoice` is stronger in form: one selector works for every
nonempty set at once, so a proof can write `choose(A)` without first
producing a family and a choice function for it. I call ZF with this
selector ZFG. It contains ZFC, since `set.choice` is among its axioms, and
as the [introduction](math-introduction.md) notes, it is a conservative
extension of ZFC: a sentence in the language of ZFC that ZFG proves is
already a theorem of ZFC. The classical reference for global choice over
ZFC is Felgner (1971). That is a fact about the two theories, not
something the kernel checks, and I lean on it only for convenience. For
any single theorem there is no need to lean on it at all: its axiom audit
says whether `set.globalChoice` was used. The
Workbench checks under ZFG, and so does the command line unless told
otherwise.

Cumulus reaches global choice through `Grace.Cumulus.Set.Choice`:

```g17 fragment
theorem choose.member (A : Set)
  requires Nonempty(A)
  shows choose(A) ∈ A
proof
  simp [Nonempty.ne_empty, set.globalChoice]
```

and set-sized choice through `Grace.Cumulus.Set.ChoiceFunctions`, whose
`SubsetChoice.exists` cites `set.choice` directly. `defchoose`, which names
a selected witness, needs `Set.Choice`; `defunique`, which names a uniquely
determined value, needs no choice. The import graph is a coarse guide to
where choice can enter, and the axiom audit is the exact one.

## Profiles, and how a check selects one

| Profile | Set axioms | Choice |
|---|---|---|
| `ZF` | Extensionality, Empty, Pairing, Union, Power Set, Infinity, Foundation, Separation, Replacement | none |
| `ZFC` | all of `ZF` | `set.choice` |
| `ZFG` | all of `ZFC` | also `set.globalChoice` and the symbol `choose` |

A module's source does not name its foundation. A *run* does: the
`--foundation ZF|ZFC|ZFG` flag, then the `G17_FOUNDATION` environment
variable, then a `foundation` entry in the project's `g17.json`, then the
default, ZFG. `g17 settings` prints what a run resolved
([machine interface](machine-interface.md#settings)). So the same file can
be checked under ZF and under ZFG:

```sh
g17 check --foundation ZF --module-root lib examples/Introduction.g17
```

Paths such as `examples/Introduction.g17` and `lib` are relative to a
checkout of the Grace17 repository, github.com/grace17-prover/grace17.

A module whose import closure reaches none of `Set.Choice`,
`Set.ChoiceFunctions`, and `Set.WellOrdering` is *choice-free* and loads
under ZF; `g17 closure` reports this and, for a module that is not, the
shortest import chain to the choice module. Large parts of Cumulus are
checked under ZF by the test suite. Once compiled, a module names the digest of the foundation it
was checked over, and a checker must rebuild that same foundation to
replay it.

## Large cardinals as hypotheses

No profile has a large cardinal axiom. Cumulus defines Grothendieck
universes, inaccessible cardinals (as the heights of universes), and the
sentences `TarskiGrothendieck()` and `ExistsInaccessible()`, and registers
each as a large cardinal hypothesis:

```g17 fragment
register largecardinal TarskiGrothendieck "every set lies in a Grothendieck universe"
```

A theorem that needs one takes it as a premise, usually a section
hypothesis `hypothesis TG : TarskiGrothendieck()`. Its certificate is then
a certificate, in the chosen profile, of the implication: the theorem holds
in every model of the foundation in which the hypothesis holds. The axiom
audit reports every hypothesis a result relies on, through its statement or
through a lemma its proof uses. [Large cardinals](large-cardinals.md)
explains the mathematics, with pictures.

## From axioms to proofs

### The rules

A proof the kernel accepts is a natural-deduction derivation of a judgment
Γ ⊢ A: under the assumptions Γ, the formula A. The rules are the ones in
any logic text, each with its side conditions checked:

- **Hypotheses and the environment.** An assumption in Γ; an axiom by
  name; a theorem already admitted; a named property of a definition, such
  as its defining equation.
- **Equality.** Reflexivity, symmetry, transitivity, congruence for a
  function symbol, and equality elimination: from a = b and M[x := a],
  conclude M[x := b].
- **Connectives.** Introduction and elimination for →, ∧, ∨, and ↔, and ⊥
  elimination. Negation ¬A is A → ⊥.
- **Quantifiers.** ∀ introduction, when the variable is not free in Γ; ∀
  elimination at any term; ∃ introduction from a witness; ∃ elimination
  with a fresh variable.
- **Classical logic.** Double negation elimination, from ¬¬A conclude A.
  It is the only classical rule.
- **Induction.** Induction over a declared datatype, and induction along a
  relation proved well-founded on a set.
- **Computation.** Ground computation, which I come back to at the end of
  this section, and a rule for equations between rational numbers.

[Checker semantics](checker-semantics.md) states all thirty rules as a
transition system, and [natural deduction certificates](natural-deduction.md)
shows derivations drawn in Fitch and Gentzen style. The kernel stores a
derivation as a graph of judgments in which a shared subproof appears
once, and it admits a theorem only when the root judgment has an empty
context and is exactly the statement being admitted.

The one rule that is not a textbook inference is ground computation. It
derives s = t for closed terms whose normal forms, computed from an exact
list of admitted defining equations, are identical. The certificate stores
the equation and that list, not the steps, and the kernel reruns the
evaluation. This is how a long closed computation is one step of a proof
instead of a tree of thousands of rewrites, and it is why the evaluator is
inside the trusted base.

### Definitions extend the theory

A new symbol never comes with a new axiom. Each declaration is an
*environment event* that the kernel checks before it records the symbol
and its defining law, and the [definitions guide](definitions.md) gives
each mechanism with its justification. In outline:

- `def f (x̄) : Set := t` records the equation ∀x̄, f(x̄) = t, after
  checking that every free variable of t is a parameter and that f does
  not occur in t. `predicate P (x̄) := A` records ∀x̄, P(x̄) ↔ A under the
  same checks, and `class` is a predicate with membership notation. These
  are explicit definitions, conservative and eliminable in the textbook
  sense.
- A bounded set-builder `{x ∈ A | P(x)}` is a Separation instance. The
  kernel checks the bound and the free variables and records the
  membership law t ∈ S ↔ t ∈ A ∧ P(t). An unbounded comprehension is never
  admitted as a set.
- An image `{f(x) | x ∈ A}`, and `defimage` in general, is a Replacement
  instance. It requires a proof, which the kernel checks, that the relation
  is functional on A, and then records the membership law of the image.
- `defunique` checks proofs of existence and uniqueness, forms the
  candidates by Separation, and defines the value as the union of that
  one-element set. It is ZF reasoning, with no new rule and no choice.
- A lambda `(x ∈ A ↦ e)` inside a statement or proof is lifted to a
  Replacement definition, the set of pairs {(x, e) | x ∈ A}, named `λ`
  followed by sixteen hexadecimal digits of a digest of its content. An
  inline set-builder is lifted the same way by Separation, under a name
  starting with `σ`. ZF proves that for all values of the parameters there
  is exactly one such set, so the symbol is a conservative, eliminable
  definitional extension, and the theory stays first-order ZF. β reduction
  is a theorem about the lifted symbol, registered as a computation rule,
  not a rule of the logic ([notation](notation.md#how-a-lambda-stays-in-first-order-zfc)).
- A `datatype` is admitted with its set encoding, constructor laws, and
  induction principle. A `structure` is a datatype with one constructor
  and named fields, and every theorem it generates is a kernel proof from
  the datatype's laws ([datatypes](datatypes.md#structures)).
- Recursive definitions are admitted only after their decrease or
  well-foundedness obligations are proved.

There is an honest boundary here. The checks that admit datatypes and
recursion are syntactic guards, counted in the trusted base until their
soundness is formalized, and the least fixed point behind a datatype is an
audited capability, not yet constructed from Infinity, Separation, and
Replacement ([foundation contract](foundations.md#what-remains-above-the-kernel)).

### Tactics are untrusted

A tactic changes the goal in front of you and, behind the scenes, builds a
proof term. The kernel checks that term from scratch before the theorem is
admitted. As the [tactic reference](tactics.md) puts it, a broken or
hostile tactic can fail, exhaust its budget, or produce a rejected proof;
it cannot prove a false statement. Each entry of that reference ends with
the inference its proof term reduces to. For the tactics this book uses
most:

- `rw h` is equality elimination with `h`.
- `simp` rewrites with checked equations and equivalences and closes the
  residue by a logical search whose result is an ordinary derivation.
- `cc` finds a congruence by union-find, then builds the equality proof
  from transitivity, symmetry, congruence, and equality elimination.
- `ring` normalizes both sides by a chain of ring laws proved in Cumulus.
- `linarith` and `arith` find a Fourier–Motzkin refutation and emit it as
  a derivation from the order laws of ℕ, ℤ, ℚ, or ℝ.
- `exact?`, `apply?`, and `rw?` search the library; the kernel checks only
  the step they choose, as if you had typed it.
- `compute` emits a ground-computation certificate.

`sorry` is the one exception, and it is loud about it: it closes a goal by
a new, uniquely named axiom, the check reports the theorem as admitted (the
Workbench shows the proof amber), and the audit names it in every theorem
that depends on it.

### One proof, followed down

Here is a four-line proof that x belongs to {x, y}:

```g17 import=Grace.Cumulus.Set
theorem pair_left (x y : Set)
  shows x ∈ {x, y}
proof
  have membership := pair.membership at x, y, x
  apply membership.backward
  left
  reflexivity
```

`have … at x, y, x` instantiates the Pairing law, giving
x ∈ {x, y} ↔ (x = x ∨ x = y); `apply membership.backward` leaves
x = x ∨ x = y; `left` and `reflexivity` finish. The kernel never sees these
words. It sees the derivation they elaborate
to ([architecture](architecture.md#stepwise-tactic-proofs)): three universal
eliminations, which instantiate the three quantifiers of
`pair.membership`; an equivalence elimination, for the backward direction;
a reflexivity step and a disjunction introduction, for x = x ∨ x = y;
an implication elimination, which applies the backward direction to that
disjunction; and two universal introductions, which generalize over x and
y, so that the root of the derivation is the closed statement
∀x ∀y, x ∈ {x, y} with an empty context. The kernel computes each step's
conclusion from its premises and compares it with the elaborator's claim.

Automation leaves longer derivations behind, built from the same rules.
The one-line proof of (x + y)(x − y) = x² − y² by `ring` in the
introduction's examples is a derivation of a few hundred steps, each a rule
of logic or a ring law, and the principle of induction in Cumulus is about
nine hundred kernel lines
([natural deduction certificates](natural-deduction.md#what-automation-leaves-behind)).

*Try it.* Open `pair_left` in the Workbench, open the **Kernel proof**
drawer, and match its lines to the kernel steps just listed. Change `left` to `right`
and read what Grace17 reports: the tactic is happy to try, and the goal
x = y that remains cannot be closed. Then open the kernel proof of
`Introduction.subset_step` in `examples/Introduction.g17`, proved by a
single `simp`, and compare its length with the line that produced it.

## The trusted base

![A small trusted core of proof rules, axioms, definition checks, the ground evaluator, and canonical decoding, surrounded by large untrusted layers.](images/book/appB-trust.svg "The trusted base is the small core; everything around it is checked or untrusted, and three independent checkers reimplement the core.")

[Soundness](soundness.md) and the
[foundation bootstrap](foundation-bootstrap.md#trust-and-efficiency) list
what is trusted:

1. the first-order proof rules of *The rules*, as implemented by the
   checker;
2. the axioms of the selected profile;
3. the checks that admit definitions, Separation and Replacement instances,
   datatypes, and recursive definitions;
4. the ground evaluator used by the computation rule, including its exact
   recognition of the addition, multiplication, and factorial equations
   and the host's big-integer arithmetic;
5. canonical decoding of the proof formats and SHA-256.

Outside it are the parser, the elaborator, soft-type inference, every
tactic, proof search and the `?` tactics, library search, the compiler,
the Workbench, caches, and the audit records in the artifact store. Nor is
the bootstrap prelude: its definitions (`subset`, `orderedPair`,
`functionOn`, and the rest) pass the same checks as any other.

The parser of definitions deserves a sentence of its own. It is untrusted
in the sense that matters for soundness: whatever it produces, only a
checked event can add a symbol, and no event adds an axiom. But soundness
says only that what is proved follows from the axioms. Whether the
statement means what you intend is yours to check: read definitions and
statements as Grace17 prints them back. The introduction says plainly
that humans remain responsible for choosing the definitions and statements
that capture what they mean.

Nor is there yet a machine-checked proof that the rules are sound for
first-order semantics, or a checker verified against them. Soundness lists
the path toward both. What stands in their place today is a small,
specified proof language and several independent implementations of it.

## Proof tapes and their replay

![A .g17 source file is elaborated by untrusted tactics into kernel steps, checked by the kernel, exported as G17M and G17C, and replayed by independent checkers in Python, OCaml, and Rust.](images/book/appB-pipeline.svg "From source to independent replay. Only the kernel and the checkers, which build the foundation themselves, are trusted.")

When a module is checked, each theorem's derivation is recorded in a
portable form that any checker can replay without running Grace17.

- A **G17M proof tape** carries derivations as a numeric
  program: tables of symbols, terms, formulas, and contexts, then a forward
  list of instructions, each an opcode from 0 to 29 with its claimed
  conclusion and its premises. Its header holds the SHA-256 digest of the
  environment it is checked against. For each instruction the checker
  computes the only formula the rule can derive and rejects the tape if it
  differs from the claim. A theorem may be cited only after its own proof
  has checked, so none can be used in its own proof.
- A **G17C compiled module** carries a whole module as a
  sequence of events: the definitions and other admissions, with their
  proof obligations, and the theorem batches as G17M programs. It names
  the environment digest it starts from and the digest it must end at. A
  checker replays every event through the same checks as the kernel and
  accepts only if the final digest matches. A correct digest grants
  nothing; only replay does.

The strict checker never reads an environment from a file and believes it.
It constructs the foundation itself, checks that its digest is the one the
module names, then replays `Grace.Bootstrap`, each dependency in order, and
the module. The [kernel format](kernel-format.md),
[compiled module format](compiled-module-format.md), and
[checker semantics](checker-semantics.md) specify all of this precisely
enough to implement from scratch.

## The independent checkers

| Checker | Language | Role |
|---|---|---|
| Reference kernel | TypeScript | the kernel Grace17 itself runs |
| `checkers/python` | Python, standard library only | the readable reference, written to be compared with the specification |
| `checkers/ocaml` | OCaml, with Zarith | the first compiled checker |
| `checkers/rust` | Rust | the fastest; replays Cumulus in continuous integration on every push |

The three independent checkers share no code with the TypeScript kernel or
with each other, and each covers every G17M opcode and every G17C event
([the checkers](../checkers/README.md)). Each has two entry points.
`g17check` checks a proof tape against a supplied `.g17env` environment,
whose definitions and earlier theorems it takes as given. `g17c_check` is
the strict check: it builds the foundation from the bare axioms, replays
every admission and proof, and requires the final digest. Each checker's
`g17c_check` rebuilds the complete Cumulus environment this way.

To export one of your own files and check it with the Python checker, from a
checkout of the repository:

```sh
g17 compile examples/Arithmetic.g17 \
  --out Arithmetic.g17m --environment Arithmetic.g17env
python3 checkers/python/g17check.py Arithmetic.g17m \
  --environment Arithmetic.g17env
```

To replay the whole library from the ZFG axioms (the Rust line needs
`npm run build:rust` first):

```sh
npm run compile:cumulus
npm run check:g17c:python
npm run check:g17c:rust
```

Exit status 0 means accepted and 1 means rejected or unable to finish; a
resource limit, such as the default budget of one million evaluation steps
per computation, rejects rather than accepts.

The [conformance corpus](conformance.md) is the checkers' shared contract:
66 authenticated tapes. Sixty are one accepted and one falsely claimed tape
for each of the thirty opcodes. The other six are focused attacks: an
eigenvariable hidden beneath a sibling binder, two datatype inductions
whose constructor fields collide with the motive or a parameter, a
computation with an inexact list of the definitions it unfolds, and two
attempts to export a theorem with open assumptions. `npm run conformance`, `npm run conformance:python`,
`npm run conformance:ocaml`, and `npm run conformance:rust` run it, and
every checker must accept and reject exactly the same vectors. Passing it
is necessary, not sufficient: the specification, not the corpus, defines a
correct checker. A certificate that one checker accepts and another
rejects is treated as a soundness report, ahead of everything else.

## Axiom audits

[Chapter 15](math-settheory.md#axiom-audits) showed the axiom audit
answering one question: which theorems of this book need Choice? Here is
what the report contains in general ([axiom audits](axiom-audit.md)):

- **Direct** axioms, cited in the proof itself, and **hereditary** ones,
  reached through what it depends on, with one dependency path to each.
- **Definition and schema mechanisms**: Separation, Replacement,
  datatypes, recursion, and unique description.
- **Classical logic**: whether double negation elimination was used.
- **Large cardinal hypotheses** the result relies on, with where the
  reliance starts.
- **Unavailable** provenance, which makes the report incomplete; an
  incomplete audit on the command line exits with status 1 and cannot
  certify the absence of Choice.

Every named axiom is listed, including the synthetic axiom of each `sorry`.
So the audit of a theorem is the precise form of this appendix's question
for that theorem. An audit reports what the recorded proof used, not what
is necessary: another proof might use less.

```sh
g17 axiom-audit --foundation ZF --module-root lib examples/Introduction.g17 \
  --theorem Introduction.difference_of_squares
```

`g17 check --json --audit` audits every theorem of a file in one run (in
the Workbench, the **Axioms** action beside QED opens the same report).

*Try it.* Audit `pair_left`. Expect Pairing among its axioms and
no Choice, no schema mechanism, and no classical logic; check the report
before relying on that. Then audit a theorem of yours that uses `by_contra`
and find the classical-logic entry.

## Why this design

I built Grace17 on first-order set theory because I believe it is the
canonical foundation of mathematics, and it is the foundation most
mathematicians already hold in their heads. The axioms of this appendix
are the familiar axioms of ZFC, whose core Zermelo published in 1908 and
which have been taught and studied for over a century, and every
object in this book, from the integers to groups to the hyperreals, is a
set built from them by definitions that add no new assumptions. When a
reader asks what a theorem rests on, the answer is a list of axioms they
already know, and the audit says which ones.

I want that answer to be checkable by someone who does not trust me or my
code. So the trusted part is kept small: a few dozen inference rules, a
short list of axioms, the checks for definitions, and one evaluator, all
specified in documents written to be implemented from. Everything clever,
the elaborator, the tactics, the search, and in time the AI systems that
propose proofs, sits outside it and hands the kernel derivations it can
check line by line. The cleverness can grow without the trust growing
with it.

Independent replay is the second half of that bargain. A single checker,
however small, has its author's blind spots. Three more, in Python, OCaml,
and Rust, written from the specification and sharing no code, each rebuild
the whole library from the bare axioms and must agree on every vector of
the conformance corpus. That is not yet a proof of soundness, and I say so
plainly in [soundness](soundness.md), along with the path toward one. But
it means that a theorem of Cumulus can be checked by four programs that
share nothing but the rules of logic and the axioms of set theory.

Previous: [Finding Your Way in Cumulus](math-library.md).
