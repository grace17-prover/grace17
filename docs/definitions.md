# Defining mathematical objects in Grace17

A definition in Grace17 is a conservative extension of the set theory it is
made in. Each one introduces a new symbol together with a defining law that
the kernel checks and records.

Mathematical objects come in a few kinds, and each has its own declaration:

- **Sets** are the values of the theory. `def f (...) : Set := term` names a
  term built from existing symbols; it introduces a function symbol `f`
  whose defining equation is the law `f(...) = term`. A `def` does not
  construct the set of pairs that represents the function as an object.
- **Classes** are collections that may be too large to be sets, such as the
  ordinals or the collection of all groups. `class C (...) := formula` is a
  predicate with membership notation, so `x ∈ C` is written as for a set
  while no claim is made that `C` is one.
- **Predicates** are propositions about sets: `predicate P (...) := formula`
  names a property or relation, and its defining law is the equivalence
  `P(...) ↔ formula`.
- **Functions as sets** are graphs, sets of ordered pairs with a domain and a
  codomain. `defgraph` builds one from a displayed value and a proof that the
  value lies in the codomain, so the function can be quantified over, passed
  to theorems about `FunctionBetween`, and applied with `f(x)`.
- **Sets collected by a relation** come from `defimage`, the Replacement
  schema by a formula: it needs a proof that the relation has at most one
  value for each element of the set it ranges over.
- **Values determined by a property** come from `defunique`, which needs a
  proof of existence and uniqueness and no Choice, and from `defchoose`,
  which selects a witness of a bounded existence and retains its hypotheses.
- **Inductive data** such as lists and trees are `datatype` declarations with
  validated set encodings, and functions over them are defined by structural
  recursion whose clauses, coverage, and decrease are checked.
- **Recursive constructions** along the ordinals, along membership, or along
  a certified well-founded relation are `noncomputable` definitions justified
  by the corresponding recursion theorem.

Sets built by Separation and Replacement are written as terms:
`{x ∈ A | P(x)}` is a bounded subset, and `{term(x) | x ∈ A}` is an image,
whose functionality certificate the elaborator constructs and checks. A
bounded subset may also be written inline, inside any statement or proof
(see [set-builders inside statements and proofs](#set-builders-inside-statements-and-proofs)). An
unbounded comprehension is never admitted as a set, which is what keeps the
proper classes above honest.
A lambda `(x ∈ A ↦ e)` written inside a statement or a proof is such an
image too. The elaborator lifts it to a Replacement definition named by its
content, as [Notation](notation.md#how-a-lambda-stays-in-first-order-zfc)
explains, so terms never bind variables and the theory stays first-order
ZFC.

## Choose the mechanism

| Need | Form | What justifies it |
| --- | --- | --- |
| A name for a term | `def f (...) : Set := term` | A checked defining equation |
| A property or relation | `predicate P (...) := formula` | A defining equivalence |
| A mathematical collection, possibly a proper class | `class C (...) := formula` | A predicate, also usable as `x ∈ C` |
| A bounded subset | `def S (...) : Set := {x ∈ A \| P(x)}` | Separation over the existing set A |
| The image of a set | `def S (...) : Set := {term(x) \| x ∈ A}` | Replacement with a checked functionality certificate |
| The values of a relation over a set | `defimage S (...) := {y \| x ∈ A, R(x, y)}` | Replacement with a proved functionality obligation |
| A function represented by a set of pairs | `defgraph` | A codomain proof and generated function/value laws |
| A uniquely determined value | `defunique` | Checked existence and uniqueness, using only ZF |
| A selected witness | `defchoose` | A proof of bounded existence; selection retains the hypotheses |
| Finite constructor data | `datatype` | Validated set encodings and inductive-definition laws |
| Executable structural recursion | Equation-style `def`, or legacy `define` | Checked clauses, coverage, and structural decrease |
| Well-founded recursion | `def`, with `measure μ by tactic` after the body when it is not inferred | A proved decrease of an ordinal-valued measure at every recursive call |
| Recursion along ordinals | `noncomputable transfinite def` | Checked zero, successor, and limit schema |
| Recursion along membership | `noncomputable foundation def` | Foundation and a member-history graph |
| Recursion along a certified set relation | `noncomputable well-founded def` | A checked `wellFoundedOn` certificate and predecessor history |

A `def` introduces a function symbol. It does not construct the set graph of
that function. The distinction matters when a theorem expects
`FunctionBetween(f, A, B)`, or when functions are quantified over as sets.

## Result annotations

A return annotation such as `: Integer` is a checked obligation. A `def` runs
bounded type inference and publishes `f.type`, with the declaration's
parameters and input type guards. For example:

```g17 import=Grace.Cumulus.Int
def chineseCombination (m n a b u v : Integer) : Integer := a * v * n + b * u * m
-- chineseCombination.type proves Integer(chineseCombination(m, n, a, b, u, v)).
```

The annotation takes the forms a binder's type takes, spelled as in a
binder: the kernel sorts `Set` and `Nat`; a predicate with its carrier
arguments in parentheses, `: Real`, `: List(A)`, `: List(R.carrier)`; a
carrier the facts in scope supply, `: R` under `hypothesis comm :
CommRing(R)` or `: polynomialRing(R, I)`, which states membership in that
carrier; and a mixfix type such as `: A → B`. The braces of `length{A}(cs)`
name an implicit argument of a function and never a type, so a list result
is `: List(A)`, as the binder is `(cs : List(A))`. The definition is the same
set-theoretic function under any annotation; what changes is the theorem
owed. Under `: List(A)` the obligation `f.type` states `List(A, f(…))`
under the binder guards, and under `: R` it states `f(…) ∈ R.carrier`:

```g17 import=Grace.Cumulus.Algebra.Polynomial.HornerArithmetic
def fullList {A : Set} (leading ∈ A) (cs : List(A)) : List(A) :=
  append{A}(leading :: [], cs)
-- fullList.type proves ∀ A, ∀ leading ∈ A, ∀ cs, List(A, cs) →
--   List(A, fullList(A, leading, cs)), by inference from append.type.
```

A typed result places the value for the notation around it and for the
typing rules, as a binder of that type places a variable:
`length(fullList{A}(leading, cs))` reads its implicit carrier from the
result, `listMap{A}(h, fullList{A}(leading, cs))` and `typecheck` have
`fullList.type`, and a theorem about the value needs no `requires
coefficients : List(A, fullList{A}(leading, cs))`. A value whose typing
needs a fact the parameters do not carry takes a guarded binder,
`(leading ∈ A)` above, or is defined in a section whose hypotheses supply
the fact; see
[definitions in a section](modules.md#definitions-in-a-section).

When inference needs help, attach a `proof` block. Its goal is the declared
result predicate applied to the defined function, so the proof begins by
unfolding it; input guards and section hypotheses are available:

```g17
predicate EqualZero (x : Set) := x = 0
def zeroValue (x : Set) : EqualZero := 0
proof
  unfold EqualZero
  unfold zeroValue
  rfl
```

An equation-style definition, `def f {A : Set} (zero : Set) (xs : List(A))
→ List(A)`, is typed by a checked induction over its decreasing argument
when the typing rules in scope close every clause; otherwise its `proof`
block follows the `descends` clause and proves `f.type` by `induction`
itself. Foundational definitions may establish closure later in the same
module, including by an explicit theorem named `f.type`. Pending annotations
supply no proof evidence, and the module fails if any obligation remains
unproved. A hand-written `f.type` must have the declared guards and
conclusion. `Set` is the kernel sort and needs no type theorem. Datatype
predicates are not carrier sets: `List(List(A))` needs a set of lists, which
the datatype declaration does not construct. Executable Set-valued functions
can still use exhaustive constructor patterns for structural recursion.

## Function graphs: `defgraph`

Here is an inclusion map, with its domain and codomain explicit:

```g17
defgraph inclusionMap (A B : Set) (x ∈ A) : B := x
requires subset : A ⊆ B
proof
  unfold Subset at subset
  exact subset with x, member
```

The parameterized result `inclusionMap(A, B)` is a set of ordered pairs.
Inside the closure proof, `member : x ∈ A` is available, and the goal is
`x ∈ B`. The binder variable x is the function input; it is not a parameter
of the graph construction.

The generated interface includes:

| Law | Meaning |
| --- | --- |
| `.closed` | The displayed value belongs to the codomain |
| `.relates` | The input and its displayed value form an entry of the graph |
| `.function` | The graph is a `FunctionBetween` the declared domain and codomain |
| `.value` | Set-function application returns the displayed value |

These laws retain `requires` hypotheses and any applicable input guard. For
example, this checked use appears in `examples/Definitions.g17`:

```g17
theorem inclusion_value (A B x : Set)
  requires subset : A ⊆ B
  requires member : x ∈ A
  shows inclusionMap(A, B)(x) = x
proof
  exact inclusionMap.value with subset, member
```

The graph is a bounded Replacement image. Each output is a term, so its
functionality certificate can be constructed from equality and checked. A
relation does not become functional by being declared; `defimage` is the
form whose functionality is proved.

The shorter form `defgraph g (n : Nat) : Real := value` also supports Nat/Real
input and output combinations. It uses `typecheck` to prove output closure,
without a user-written proof block. The bounded form supports explicit Set,
Nat, and Real parameters and named, potentially multiline `requires` clauses.
For domains ℕ and ℝ, the generated input laws can use the corresponding
Nat/Real guard. A codomain that is the carrier of a sort, `: ℝ` or `:
Real`, places the values `g(x)` in that sort for the notation around them,
as a declared result sort does, so `g(X) + 1` is the real sum under
`defgraph g (X ∈ ℝ) : ℝ := …`; the closure law is the evidence a proof
then supplies. A graph over an infinite domain is not an executable table,
and these laws say nothing about behavior outside its domain.

A graph may take two arguments, `(x y ∈ A)` or `(x ∈ A) (y ∈ B)`, as a
binary operation on a set does:

```g17
defgraph pairSum (R : Set) (x y ∈ Ring.carrier(R)) : Ring.carrier(R) := x + y
requires ring : Ring(R)
proof
  exact Ring.add_mem with *
```

It is a graph on `A × B`. The codomain proof sees `leftMember : x ∈ A` and
`rightMember : y ∈ B`. Besides the laws above, stated at the pair, it has
`pairSum.apply`, `pairSum(R)(x, y) = x + y` for members of the domains, and
the instance `pairSum.apply_closed`, which places `pairSum(R)(x, y)` in the
codomain. A module needs `Grace.Cumulus.Set.Tuple` for this form.

## Unique values: `defunique`

Use this for a canonical value described by a bounded predicate. It needs no
Choice axiom, including when the value is an equivalence class.

```g17
defunique identityValue (A : Set) (x ∈ {A}) := x = A
proof
  witness A
  refine ⟨singleton.self at A, rfl⟩
uniqueness
  intro x
  intro xMember
  intro xValue
  intro y
  intro yMember
  intro yValue
  cc
```

The `proof` block proves `∃ x ∈ A, P(x)`. The `uniqueness` block proves
`∀ x ∈ A, P(x) → ∀ y ∈ A, P(y) → x = y`, under the same `requires` clauses.
Introduce the two values, their membership assumptions, and their properties
in that order. The generated laws are `.exists`, `.unique`, and `.selected`.
The last states that the defined value lies in A and satisfies P.

The parameters are explicit binders, `(x : Set)`, `(n : Nat)`, or a typed
one such as `(cs : List(A))`, which is a set parameter whose typing is a
premise of the laws, as a theorem's binder is; an implicit binder `{A :
Set}` is not accepted, since the laws are applied with an `at` list. A
bound that is the carrier of a sort, `(m ∈ ℕ)` or `(x ∈ ℝ)`, places the
value in that sort for the notation around it, as a declared result sort
does: under `defunique rootMultiplicity (cs r : Set) (m ∈ ℕ) := …` the
statement `2 ≤ rootMultiplicity(cs, r)` is the natural order with the
natural two, inside a ring section too, and `.selected` is the evidence a
proof supplies. The same holds of `defchoose`.

The implementation forms `.candidates` by Separation and defines the value
as `union(candidates)`. Existence and uniqueness make that set a singleton;
the union of `{z}` is z. The generated selection proof is ZF reasoning, with
no new kernel rule or axiom. The definition is total, but its selected law
keeps the stated hypotheses.

Integer addition, multiplication, negation, their set-function graphs, and
natural magnitude use this mechanism. Finite cardinality, set indicators,
Cartesian coordinates, matrix indices, and diagonal coefficients do too.
Use their laws or `ring`; there is no need to unfold the set construction.

## Images by a relation: `defimage`

The Replacement schema of ZF says: if a formula R(x, y) has at most one y
for each x in a set A, the values form a set. A term image
`{term(x) | x ∈ A}` is the special case where R(x, y) is `y = term(x)`, and
its functionality is immediate. `defimage` is the general case, where the
value is described by a formula and its functionality is a proof.

The term image `{x ∪ {x} | x ∈ A}` written this way:

```g17
defimage successors (A : Set) := {y | x ∈ A, y = x ∪ {x}}
proof
  intros x member y first y' second
  rw first
  rw second
```

The `proof` block proves the obligation

```text
∀ x ∈ A, ∀ y, y = x ∪ {x} → ∀ y', y' = x ∪ {x} → y = y'
```

that is, for R the relation after the comma,
`∀ x ∈ A, ∀ y, R(x, y) → ∀ y', R(x, y') → y = y'`. Introduce the input,
its membership, the two values, and their relations in that order. The
second value is named by the first with a prime; the goal is stated in the
proof state like any theorem's.

A value given by a formula, and not by a term, is where the form earns its
place. This one picks, for each x in A, the ⊆-least member of a family F
that includes x:

```g17
defimage leastCovers (A F : Set) := {m | x ∈ A, m ∈ F ∧ x ⊆ m ∧ ∀ n ∈ F, x ⊆ n → m ⊆ n}
proof
  intros x member m first m' second
  obtain ⟨mF, xm, mLeast⟩ := first
  obtain ⟨m'F, xm', m'Least⟩ := second
  have forward := mLeast at m' with m'F, xm'
  have backward := m'Least at m with mF, xm
  ext z
  simp
```

Two least covers include each other, so they are equal. An x with no cover
in F has no value and contributes nothing: the obligation is at most one
value, not exactly one, as in the ZF schema.

The declaration generates:

| Name | Meaning |
| --- | --- |
| `S.membership` | `y ∈ S(…) ↔ ∃ x, x ∈ A ∧ R(x, y)`, for every y |
| `S.functional` | The proved obligation |
| `S.domain` | `{x ∈ A \| ∃ y, R(x, y)}`, the inputs that have a value |

`unfold S`, `rw S`, and `simp [S]` open S by `S.membership`, and
`obtain ⟨x, member, related⟩ := S.membership.forward with h` takes a
member apart:

```g17
theorem leastCovers.subset (A F : Set)
  shows leastCovers(A, F) ⊆ F
proof
  intros m member
  obtain ⟨x, _, mF, _⟩ := leastCovers.membership.forward with member
  exact mF
```

The parameters are sets, `(A F : Set)`, and there are no `requires`
clauses: a Replacement instance is admitted for every value of the
parameters, so a hypothesis or a typing belongs inside the relation, as
`R(x, y) ∧ H`. The image binder names the value first and the input second,
`{y | x ∈ A, …}`, and both must differ from the parameters.

Underneath, the kernel's Replacement event asks for exactly one value at
each point of its domain. I take its domain to be `S.domain`: there,
existence is the Separation condition and uniqueness is `S.functional`, so
the kernel's functionality certificate is assembled from the two, and
`S.membership` is proved from the kernel's membership law over `S.domain`.
The kernel gains no rule, and the independent checkers replay the
Separation, the Replacement, and both theorems as they replay any other.

### Scott's trick

A proof of compactness collects, for each finite part Δ of a theory T, the
least ordinal α such that Δ has a model of rank below α. The collection of
models of Δ is a proper class, so the least rank cannot be selected by a
bounded `defunique`: it has no set to be bounded by. The relation "α is the
least such ordinal" is functional, though, since two least ordinals include
each other, and that is all Replacement needs. So I define a predicate
`LeastModelRank(L, Δ, α)` stating that α is an ordinal, that Δ has a model
of rank below α, and that α is included in every ordinal with that property,
and collect the ranks:

```text
defimage leastRanks (L T : Set) := {α | Δ ∈ finiteParts(T), LeastModelRank(L, Δ, α)}
```

Its obligation is proved as for `leastCovers`, by antisymmetry of ⊆. A Δ
with no model has no least rank and drops out, so the definition needs no
hypothesis that every Δ is satisfiable. The union of `leastRanks(L, T)` is
an ordinal β that bounds every least rank, so every model the argument
chooses lives in the set `V(β)`; from there a bounded `defunique` or
`defchoose` over `V(β)` selects what the proof needs, and the union of their
candidates is a set by Separation. I do not provide an unbounded
`defunique`: its candidates would form a class, and a value selected from a
class is exactly what `defimage` followed by a bounded selection replaces.

## Selected witnesses: `defchoose`

```g17
defchoose selected (A : Set) (x ∈ A) := x ∈ A
requires inhabited : ∃ x, x ∈ A
proof
  obtain ⟨x, member⟩ := inhabited
  witness x
  refine ⟨member, member⟩
```

Import `Grace.Cumulus.Set.Choice` to use this mechanism.
The general obligation is `∃ x ∈ A, P(x)`. The declaration constructs
`selected.candidates` by bounded Separation and selects an element of that
candidate set using the foundation's choice interface. It checks `.exists`
and `.selected`; the latter provides both membership in the bound and the
chosen property, under the declaration's hypotheses.

The generated candidate set is named `selected.candidates`. Its defining law
characterizes membership. Unfolding it can
expand a statement `z ∈ selected.candidates(A)`, but does not replace a bare
set term inside `choose(selected.candidates(A))` with a term equation.
Use `.selected` to reason about the chosen value.

This mechanism does not prove uniqueness, and it does not compute a witness.
For a canonical mathematical value, prefer `defunique` and supply its
uniqueness proof. The selection property depends on the existence
hypothesis.

## Predicates, classes, and bounded sets

`predicate FixedBy (f x : Set) := f(x) = x` names a proposition. Soft-typed
parameters are part of the predicate's extension: `predicate P (x : Nat) := Q(x)`
means `Nat(x) ∧ Q(x)`. Thus a proved P(x) can provide its domain information.

`class Natural (x : Set) := Nat(x)` makes collection notation available. It
is a view of a predicate and makes no claim that the collection is a set. The
mathematical `class` keyword has nothing to do with type-class registration.

Subset and image definitions, `defimage` among them, are bounded by an
existing set. They generate membership characterizations usable in proofs. The predicate in a subset may
be undecidable; an arbitrary unbounded comprehension is not admitted as a set.

### Set-builders inside statements and proofs

I need not name a bounded subset to use it. A set-builder `{x ∈ A | P(x)}`
may stand anywhere a term may, in a statement or a proof:

```g17 import=Grace.Cumulus.Set,Grace.Cumulus.Nat
theorem nonempty_members (A : Set)
  shows {x ∈ A | Nonempty(x)} ⊆ A
proof
  intros y hy
  obtain ⟨yA, ne⟩ := hy
  exact yA

theorem above (k : Nat)
  shows k + 1 ∈ {n ∈ ℕ | k < n}
proof
  simp
  arith
```

`simp` opens the set-builder into `k + 1 ∈ ℕ ∧ k < k + 1`, settles the
typing fact `k + 1 ∈ ℕ` itself, and leaves `k < k + 1` to `arith`.

ZFC has no binders in terms, so Grace17 reads a set-builder as a
definitional extension, as it reads a lambda (see
[notation](notation.md#lambdas)). The parts of `A` and `P` that mention
neither `x` nor a variable `P` binds become parameters, here `k`, and the
set is defined by Separation over them, under a name made from the digest
of that content: `σ` and sixteen hexadecimal digits. The same set-builder is
therefore the same term in every statement and module, whatever its bound
variables are called, so `{x ∈ A | ∃ y, y ∈ x} ⊆ {z ∈ A | ∃ w, w ∈ z}` holds
by `exact` from its own hypothesis. Its one law is the membership property
every Separation definition has, `t ∈ {x ∈ A | P(x)} ↔ t ∈ A ∧ P(t)`, so
`obtain`, `ext`, `rcases`, and `unfold` treat it as they treat a named
set-builder. `simp` opens it by itself, since it is notation rather than
an abstraction I chose to name; a set named by `def` stays closed under
plain `simp` and opens with `simp [name]`. It prints back as written, and
its name never appears in search results or suggestions.

This keeps the theory first-order ZFC for the reason a lambda does: ZFC
proves, by Separation and Extensionality, that for all values of the
parameters there is exactly one set with those elements, so a symbol for
it is a conservative and eliminable definitional extension (see
[how a lambda stays in first-order ZFC](notation.md#how-a-lambda-stays-in-first-order-zfc)).

Two modules that do not import each other may each use the same
set-builder, and so each define it; a module importing both meets the
definition twice. The kernel and the independent checkers accept an
identical Separation definition of such a name again as a no-op, and reject
any other repeated definition (see
[checker semantics](checker-semantics.md#lifted-set-builders)).

A `def` whose body is a set-builder still introduces a named symbol with
its own membership law, which is the better choice for a set the library
refers to by name.

## Datatypes and executable recursion

A `datatype` introduces set-encoded constructors. Fields marked `self` are
recursive; a field typed by a carrier A requires membership in A. Validated
schema products include constructor closure, injectivity, disjointness,
cases, and the induction interface. See `datatypes.md` for representations.

Equation-style `def` supplies constructor clauses. The checker verifies
coverage, pattern linearity, arity, fixed parameters, and permitted structural
recursive calls. This is the executable recursion interface used by `compute`;
unrestricted self-reference is rejected. `define` is its legacy spelling.
The header, `def f {A : Set} (add zero : Set) (cs : List(A)) → Set`, may
break after a binder group or before the arrow, the continuation more
indented, as a theorem header may; the equations follow it. A name bound in
the header is a variable in every equation, whatever constructor shares its
spelling, so `(add zero : Set)` keeps `zero` a parameter in `| add, zero,
List.nil => …`. Constructors are matched in the position of the decreasing
parameter only; a constructor pattern elsewhere is an error that names the
parameter and the decreasing one.
The complete examples include a two-parameter recursion with one fixed Set
parameter and one decreasing natural argument.

A clause may choose its value by cases. Insertion into a sorted list reads
as on paper:

```g17 fragment
def ins (x : Nat, xs : List(ℕ)) -> List(ℕ)
  | x, [] => [x]
  | x, y :: rest => if x ≤ y then x :: y :: rest else y :: ins(x, rest)
```

The condition can be any proposition: a comparison, an equation, a
membership, a predicate such as `Even(n)`, a quantified statement such as
`∀ y ∈ A, y ∈ x`, or a combination of these by `¬`, `∧`, and `∨`. It may
mention the function being defined, as `length(f(rest)) = 0` does in a
clause of `f`. A Boolean term `t` can stand there too, `if t then a else b`.
Import `Grace.Cumulus.List.IfThenElse` for the laws. The declared result type is proved with the definition, since
both branches are lists of naturals. In a proof, `simp [ins]` reads the `if`
when its condition or the negation is a fact in context, and `split` proves a
goal that contains it by cases on the condition, as written. A goal shows the
term as `if x ≤ y then … else …`. Underneath, it is the Boolean choice on a
membership test: `x ≤ y` is `x ∈ succ(y)`, and a proposition `P` that is
not a comparison, an equation, or a membership is `∅ ∈ {z ∈ {∅} | P}`, a
set defined for the condition with its two laws for `simp`. Nothing new is
trusted: the set is a separation, its laws are theorems, and `split` and
`simp` build natural-deduction proofs from them, so the independent checkers
replay all of it from the axioms. A recursive call in a condition is held to
the same rules as any other: it must be on a structurally smaller argument,
and it may not depend on a variable the condition binds.

## Well-founded recursion

Structural recursion covers the definitions whose calls peel a constructor.
Many do not: Euclid's algorithm calls itself on `a % b`, which is no
constructor of anything. For these Grace17 has well-founded recursion, with
termination proved by a decreasing ordinal-valued measure: after the body, I
say what gets smaller at every recursive call, the way a mathematician says
why a definition makes sense.

```g17 fragment
import Grace.Cumulus.Set.Ordinal.Recursion

def gcd (a b : Nat) : Nat :=
  if b = 0 then a else gcd(b, a % b)
measure b by omega
```

`measure b` names the measure and `by omega` proves that it decreases at
every recursive call. Each call is proved under the conditions of the
branches above it, so the obligation here is `¬(b = 0) ⊢ a % b < b`.
When the calls need different arguments, I write `measure μ` and then a
`proof` with one bullet per recursive call, in the order the calls appear,
an outer call before the calls inside its arguments:

```g17 fragment
def countdown (m n : Nat) : Nat :=
  if n = 0 then (if m = 0 then 0 else countdown(m - 1, 5)) else countdown(m, n - 1)
measure 6 * m + n
proof
. omega
. omega
```

A measure is any ordinal-valued term. Most are natural numbers. A pair
`(m, n)` of naturals is the ordinal ω·m + n, smaller when `m` gets smaller,
whatever happens to `n`, or when `m` stays and `n` gets smaller, and its
decrease is stated as `m' < m ∨ (m' = m ∧ n' < n)`, which `omega` decides.
Any other ordinal can be written out, `measure ordinalAdd(ordinalMul(ω, m),
n)`, and its decreases are then memberships, the order of the ordinals.

Often I need not write the measure at all. Without one, Grace17 tries each
natural parameter and then each pair of them, and takes the first whose
decrease `omega` proves at every call. Ackermann's function checks as
written, with a call inside a call:

```g17 fragment
def ack (m n : Nat) : Nat :=
  if m = 0 then n + 1
  else if n = 0 then ack(m - 1, 1)
  else ack(m - 1, ack(m, n - 1))
```

The measure found is `(m, n)`. A definition for which nothing decreases,
such as `loop(n) := if n = 0 then 0 else loop(n + 1)`, is refused, and a
decrease that fails is reported with the call and its conditions:

```text
the recursive call gcd(b, a % b), where ¬(b = 0), must have a smaller
measure than gcd(a, b): omega could not prove b < a
```

What comes out is the function as written: the theorem `gcd.equation`
states `gcd(a, b) = if b = 0 then a else gcd(b, a % b)`, `unfold gcd` and
`rw gcd` open that equation once at each call, and the declared result type
is proved, so `typecheck` knows `Nat(gcd(a, b))`. Each decrease is a
theorem of its own, `gcd.decreasing_1`.

### What the results ensure

Sometimes a call decreases only because of what an inner call returns.
McCarthy's 91 function is the classic case:

```g17 fragment
def f91 (n : Nat) : Nat :=
  if 100 < n then n - 10 else f91(f91(n + 11))
measure 101 - n
ensures n < f91(n) + 11
```

The outer call is on `f91(n + 11)`, and `101 - f91(n + 11) < 101 - n`
holds only because `f91(n + 11)` is larger than `n`. That is a fact about
the function being defined. `ensures P` states it of every result; it is
proved, and each decrease may assume it of the values of the calls inside
its arguments. It stays afterwards as the theorem `f91.ensures`.

Using the function's own values to justify its definition looks circular,
and I want to be precise about why it is not. The function is constructed
first, and nothing about it is assumed:

1. **The construction assumes nothing.** `f91` is defined by the kernel's
   well-founded recursion along the order of smaller measure. That order
   is well-founded because the measure's values are ordinals, which is
   proved once, as `measureOrder.wellFounded`. The recursion's step never
   mentions `f91`: each recursive call reads `history`, the graph of the
   function's values at the points of strictly smaller measure, which the
   kernel's recursion theorem supplies. Reading `history` at any point is
   some set, so the step is a total operation, and the function exists and
   is unique whether or not any decrease holds and whether or not `P` is
   true. No decrease and no `ensures` is an axiom or a premise of the
   definition.
2. **The invariant is proved by induction along the measure.** The theorem
   `f91.invariant` states that every result has the declared type and
   satisfies `P`. It is proved by `measureOrder.induction`: at a point x I
   may assume the invariant at every point of smaller measure. The step at
   x reads `history` at its calls, the innermost first. The inner call's
   point is shown smaller by its decrease theorem, so there `history`
   agrees with the function, and the induction hypothesis gives its value's
   type and `P`. Only then is the outer call's decrease used, and the `P` it
   assumes of the inner value is the one just obtained from the induction
   hypothesis. Its point is smaller too, so the hypothesis covers it as
   well. What remains is the branch's own obligation, to show the invariant
   at x, which I prove with `by tactic` or `omega` by default.
3. **The equation is proved last.** With the invariant proved everywhere,
   the equation `f91(n) = if 100 < n then n - 10 else f91(f91(n + 11))`
   follows: each `history` lookup is at a smaller point and so equals the
   function there.

So `P` is assumed only of values at smaller points, where the induction
hypothesis already establishes it, and `P` itself is proved. An `ensures`
that is false makes the proof of the invariant fail and the definition is
refused, with nothing admitted. Isabelle's function package treats nested
recursion in the same spirit, with a property of the function's values,
proved by induction over its domain, justifying the outer calls. Here the
argument is carried out by the kernel, event by event, so the independent
checkers replay it from the axioms.

### Parameters

A parameter that changes from call to call ranges over a set: its type is
`Nat`, `Integer`, `Real`, or `List(A)`, ranging over ℕ, ℤ, ℝ, or `lists(A)`,
the set of all lists with entries in A. The recursion runs on the tuple of
these. A parameter that every call passes along unchanged may
have any type at all; it is a parameter of the whole construction. So the
n-th powerset of an arbitrary set is

```g17 fragment
def tower (A : Set) (n : Nat) : Set :=
  if n = 0 then A else 𝒫(tower(A, n - 1))
```

Merge sort recurses on lists, and reads as it does on paper:

```g17 fragment
import Grace.Cumulus.List.Halves

def merge (xs ys : List(ℕ)) : List(ℕ)
  | [], ys => ys
  | x :: xt, [] => x :: xt
  | x :: xt, y :: yt => if x ≤ y then x :: merge(xt, y :: yt) else y :: merge(x :: xt, yt)

def msort (xs : List(ℕ)) : List(ℕ) :=
  if length(xs) < 2 then xs
  else merge(msort(listTake(length(xs) / 2, xs)), msort(listDrop(length(xs) / 2, xs)))
```

Neither needs a measure or a proof. For `merge` Grace17 finds
`length(xs) + length(ys)`, and for `msort` it finds `length(xs)`; each
decrease is proved by `omega`, after `simp` with the length of a cons and
the laws `listTake.half_shorter` and `listDrop.half_shorter`, which say
that both halves of a list of length at least 2 are shorter. `typecheck`
knows `List(ℕ, msort(xs))`, and `n / d` is the quotient of naturals,
rounded down.

A definition by clauses gives a pattern for each parameter: a variable or
`_`, `[]` or `x :: xs` for a list, `0` or `succ(k)` or `k + 1` for a
natural. The first clause that matches applies, and the clauses must cover
every case: a missing one is reported, `the clauses do not cover the case
xs = _ :: _, ys = []`. Each clause becomes an equation, `merge.equation_3`
states `merge(x :: xt, y :: yt) = if x ≤ y then …`, and `simp [merge]`,
`rw merge`, and `unfold merge` use them. A decrease is stated over the
clause's own variables, `length(xt) + length(y :: yt) < length(x :: xt) +
length(y :: yt)`, and when it needs a proof the `proof` bullets name the
conditions of the clause's `if`s `h1`, `h2`, …. Underneath, the clauses are
compiled to tests of `xs = []` and destructors, which the equations and
decreases never show. A definition by clauses whose recursion is
structural, on the tail of a pattern at every call, is still the
equation-style definition described above.

The set `lists(A)` that a list parameter ranges over is itself built by
this recursion: `listsUpTo(A, n)`, the lists of length at most n, recurses
on n with A fixed, and `lists(A)` is their union.

The body's `if`s stand at the top of it or in its branches, and a recursive
call may not appear in a condition.

### Underneath

The construction is the explicit form described next: a
`noncomputable well-founded def` over the tuple of changing parameters,
ordered by the order of smaller measure, `measureOrder`, and certified by
`measureOrder.wellFounded`. Every piece, from that order to the equation
and the result type, is a definition or a theorem the kernel checks, and
the independent checkers replay them from the axioms.

## Noncomputable recursion

These forms define set constructions; none of them traverses an infinite
set. "Noncomputable" does not mean admitted: the defining events and laws are
validated and independently replayable.

- **Transfinite:** provide the supported `0`, `succ β`, and `limit λ` clauses.
  The final index is Ordinal and the result is currently Set. Recursion
  positions and fixed parameters are checked. `Set/Hierarchy.g17` defines V
  this way.
- **Foundation:** `| x using history => step` receives the graph of values on
  members of x. The final argument and result are currently Set. The history
  membership law and defining equation expose the construction for proofs.
  Recursive calls are restricted to the history.
- **Well-founded:** provide `over A ordered by r`, `certified by theorem`, and
  a predecessor-history clause. The certificate must establish the required
  `wellFoundedOn` statement. Generated laws include `.solution.existsUnique`,
  `.history.membership`, `.equation`, and `.outside`; inspect the laws when
  reasoning about arguments outside A. The final argument and result are Set.

The corresponding complete examples, including the certificate for membership
restricted to a set, are in `examples/Definitions.g17`.

## Declarations that organize reasoning

`notation` changes how existing symbols are written; it adds no mathematical
object or axiom. `instance` proves a theorem and registers it as candidate
type-class evidence; registry search is untrusted. `tactic` declares a
bounded-expansion macro built from existing tactics. These declaration
keywords have contextual hovers too.

Bounded `defgraph` bodies may use infix expressions, for example
`defgraph arithmeticTerms (A D : Real) (n ∈ ℕ) : ℝ := A + (realNat(n):R) * D`.
The generated graph entry groups the entire value expression, preserving its
precedence in both the definition and the generated membership proof.

## Theorem sections

A theorem section shares parameters and hypotheses without adding a
namespace; each theorem in the section exports the shared variables as
parameters and the shared hypotheses as premises. A definition may stand in
a section too: `def`, `predicate`, `class`, `structure`, `defgraph`,
`defunique`, and `defchoose` take the section variables as their leading
parameters, the forms with proof obligations take the section hypotheses as
the premises of their laws, and inside the section the definition is
applied without the section variables. See
[definitions in a section](modules.md#definitions-in-a-section) for the
rules and [modules, namespaces, and sections](modules.md) for nested
contexts, exported signatures, applications, and a runnable example.

## Scoped ring operations

Inside a theorem section, write `notation ring R := (A, add, zero, neg, mul, one)`
to use algebra syntax for those operation graphs. Several rings can coexist,
with `R[expression]` picking one, and polynomial rings, quotients, and
restrictions are named `R[I]`, `P ⧸ J`, and `R ↾ T`. The declaration adds no
hypotheses, axioms, or kernel operations, and continues on more indented
lines when it is long. With several rings in scope, an operation whose
operands no fact or numeral places in one carrier is read in the ring whose
carrier is the operands' sort, `-b` under `(b : Real)` in the ring over `ℝ`;
when that settles nothing either, the error lists the rings and the
`R[…]` spelling that selects one. See
[ring scopes over separate pieces](algebra.md#ring-scopes-over-separate-pieces).
