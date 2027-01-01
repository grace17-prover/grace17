# The natural numbers

*Chapter 3 of [Mathematics in Grace17](mathematics.md).*

In Grace17 the natural numbers are the finite von Neumann ordinals: `0` is
the empty set, and `n + 1` is `n ∪ {n}`. You rarely need to know this. The
library gives the naturals their arithmetic, order, and induction, and this
chapter uses them as a number theorist would. The last section turns to data
built the same way, and shows how to declare a datatype of your own, define
functions on it by recursion, and prove theorems about it by induction.

## Arithmetic and order

`arith` proves goals of linear arithmetic over the naturals: sums,
multiples by numerals, `≤`, `<`, and `≠`, from the facts in context.

```g17 import=Grace.Cumulus.Nat
theorem order.step (a b c : Nat)
  requires a ≤ b
  requires b < c
  shows a + 1 ≤ c
proof
  arith
```

It treats a product of variables as a single unknown, evaluates closed
arithmetic such as `2 ^ 3`, and when a fact or the goal multiplies sums,
`(m + 1) * (m + 1)`, it expands it first, so the induction steps of this chapter close
with `arith` once the sums are in place.

## Induction

![A row of dominoes labelled 0, 1, 2, 3, …, n, n + 1; the first domino, in red, is pushed by an arrow labelled P(0) and leans on the second, and a curved arrow labelled P(n) → P(n + 1) runs from the falling domino n to domino n + 1](images/book/ch3-nat.svg "Induction as falling dominoes. The first one falls, P(0), and each one that falls knocks over the next, P(n) → P(n + 1), so every one falls.")

`induction n` splits a goal about a natural `n` into the case `0` and the
case `m + 1`, where the hypothesis `ih` holds for `m`:

```g17 import=Grace.Cumulus.Nat
theorem below.power (n : Nat)
  shows n < 2 ^ n
proof
  induction n
  | zero =>
    arith
  | succ(m) using ih =>
    rw pow.succ
    arith
```

In the base case `arith` evaluates `2 ^ 0` and sees `0 < 1`. In the step, `pow.succ`
rewrites `2 ^ (m + 1)` as `2 * 2 ^ m`, and `arith` concludes from
`ih : m < 2 ^ m`, treating `2 ^ m` as one unknown.

*Try it.* Put the cursor on `arith` in the step and read the goal and `ih`
in the goal pane. Then delete `rw pow.succ`: `arith` fails, and says it
treated `2 ^ m` and `2 ^ (m + 1)` as unknowns unrelated to the rest. The law
that relates them is exactly the one the rewrite supplied.

## Sums

`∑ k ≤ n, f(k)` is the sum `f(0) + f(1) + … + f(n)`, and `∑ k < n, f(k)`
stops before `n`. Gauss's formula, proved by induction:

```g17 import=Grace.Cumulus.Nat,Grace.Cumulus.Nat.BigSum
theorem gauss (n : Nat)
  shows 2 * (∑ k ≤ n, k) = n * (n + 1)
proof
  induction n
  | zero =>
    rw [bigSum.nat_succ, bigSum.zero]
    arith
  | succ(m) using ih =>
    rw bigSum.nat_succ
    arith
```

`bigSum.nat_succ` splits off the last term of a sum of naturals,
`∑ k < n + 1, f(k) = (∑ k < n, f(k)) + f(n)`, and `bigSum.zero` says the
empty sum is `0`. After the rewrite the step's goal is
`2 * (∑ k ≤ m, k + (m + 1)) = (m + 1) * (m + 1 + 1)`, and `arith` finishes
from `ih`.

*Try it.* Put the cursor on `arith` in the step and compare the goal with
`ih`: the sum `∑ k ≤ m, k` occurs in both, and `arith` treats it as one
unknown. Then state and prove the formula for `∑ k ≤ n, k * k` the same way.

## Strong induction

Sometimes the step needs the statement for every smaller number, not just
the one before. `induction n using strong` gives the hypothesis `ih` for
every `m < n`, and `generalizing q` lets `ih` hold for every `q` too. Here is
the classical descent behind the irrationality of √2: no square is twice a
nonzero square. On paper: if `p * p = 2 * (q * q)` with `q ≠ 0`, then
`p * p` is even, so `p` is even, `p = j + j`. Then `q * q = 2 * (j * j)`,
with `j ≠ 0` and `q < p`, a smaller counterexample, and strong induction on
`p` rules it out.

```g17 import=Grace.Cumulus.NumberTheory.RootTwo,Grace.Cumulus.Nat.OrderLemmas
theorem root_two (p q : Nat)
  requires q ≠ 0
  shows p * p ≠ 2 * (q * q)
proof
  induction p using strong generalizing q
  intro equation
  have evenSquare : Even(p * p) := ⟨q * q, by arith⟩
  obtain ⟨j, jNat, rfl⟩ := Even.of_square with evenSquare
  have smaller : q < j + j by nlinarith
  have halved : q * q = 2 * (j * j) by arith
  have jPositive : j ≠ 0 by nlinarith
  exact ih with q, smaller, j, jPositive, halved
```

The goal pane shows `ih : ∀ m < p, ∀ q : ℕ, q ≠ 0 → m * m ≠ 2 * (q * q)`.
The steps follow the paper proof line by line.
`obtain ⟨j, jNat, rfl⟩` replaces `p` by `j + j` everywhere. `nlinarith`
multiplies the comparisons in context in pairs, the negated goal among
them, and then reasons linearly as `arith` does: it proves `q < j + j`
from `(j + j) * (j + j) = 2 * (q * q)` and `q ≠ 0`, which is not linear.

*Try it.* Replace `nlinarith` in `smaller` by `arith` and see that the linear
procedure alone cannot do it. Then step to the last line and read `ih`: which
`m` and which `q` does the proof use it at?

## Primes

A prime is a natural above one whose only divisor below it is one:

```g17 fragment
predicate Prime (p : Nat) := 1 < p ∧ (∀ d < p, d ∣ p → d = 1)
```

Euclid's proof that there is a prime above every `n` looks at a prime factor
`p` of `n! + 1`: if `p ≤ n`, then `p` divides `n!`, so it divides `1`.

```g17 import=Grace.Cumulus.NumberTheory.Prime,Grace.Cumulus.NumberTheory.DivisibilityMore,Grace.Cumulus.Combinatorics.Binomial
theorem euclid (n : Nat)
  shows ∃ p, Prime(p) ∧ n < p
proof
  have big : 1 < n! + 1 by arith
  obtain ⟨p, prime, divides⟩ := natural.exists_prime_divisor with big
  refine ⟨p, prime, ?_⟩
  by_contra small
  have factorialDivides := divides.factorial_of_le at p, n with (by arith), (by arith)
  have one := divides.add_cancel_left with factorialDivides, divides
  have pOne := divides.one_only with one
  arith
```

`arith` knows that `n!` is positive and that a prime is above one: the
library registers these facts for it, so `1 < n! + 1` and the two premises
`0 < p` and `p ≤ n` are each one `arith`. `refine ⟨p, prime, ?_⟩` gives the
witness and leaves `n < p`; `by_contra small` assumes `¬(n < p)` and asks for
a contradiction, which `arith` finds once `p = 1` is known.

## Defining your own datatypes

The naturals are the simplest inductive data: every natural is `0` or the
successor of a natural, and induction says that nothing else is. A binary
tree is built the same way: it is a leaf, or a node with a left and a right
subtree. On paper you count its leaves and its nodes by
recursion,

```text
leaves(leaf) = 1          leaves(node(l, r)) = leaves(l) + leaves(r)
nodes(leaf)  = 0          nodes(node(l, r))  = nodes(l) + nodes(r) + 1
```

and prove `leaves(t) = nodes(t) + 1` by induction on `t`. A leaf has one
leaf and no nodes. If the equation holds for `l` and `r`, then `node(l, r)`
has `nodes(l) + 1 + nodes(r) + 1` leaves, one more than its
`nodes(l) + nodes(r) + 1` nodes.

In Grace17 the tree is a `datatype` with one line per constructor, each
function has one equation per constructor, and `induction t` opens one
branch per constructor, as `induction n` opened `zero` and `succ(m)`:

```g17 import=Grace.Cumulus.Nat
datatype BinaryTree
  | leaf
  | node(left right : self)

def leaves (t : BinaryTree) -> Nat
  | BinaryTree.leaf => 1
  | BinaryTree.node(l, r) => leaves(l) + leaves(r)

def nodes (t : BinaryTree) -> Nat
  | BinaryTree.leaf => 0
  | BinaryTree.node(l, r) => nodes(l) + nodes(r) + 1

theorem leaves.sample
  shows leaves(BinaryTree.node(BinaryTree.leaf, BinaryTree.node(BinaryTree.leaf, BinaryTree.leaf))) = 3
proof
  compute

theorem leaves.nodes (t : BinaryTree)
  shows leaves(t) = nodes(t) + 1
proof
  induction t
  | BinaryTree.leaf =>
    rw [leaves, nodes]
    arith
  | BinaryTree.node(l, r) using ihLeft, ihRight =>
    rw [leaves, nodes]
    arith
```

`self` marks a field that is itself a tree, and a recursive call is allowed
only on such a field: `leaves` calls itself on `l` and `r`, never on the tree
it was given. The definitions also run: `compute` proves `leaves.sample` by evaluating `leaves`, and the
kernel checks the evaluation as one step of ground computation
([Appendix B](math-foundations.md#the-rules)). In `leaves.nodes` each `self`
field contributes an induction hypothesis, named after `using` in field
order, so the `node` branch has `ihLeft : leaves(l) = nodes(l) + 1` and
`ihRight`, the same for `r`. `rw [leaves, nodes]` unfolds one equation of
each definition, and `arith` finishes, treating `leaves(l)` and `nodes(l)` as
unknowns.

*Try it.* Put the cursor on `arith` in the `node` branch and read the goal
and both hypotheses. Then change `leaves(l)` in the definition of `leaves`
to `leaves(BinaryTree.node(l, r))`: Grace17 rejects the definition, because
the call is not on a structurally smaller value.

Cumulus already has binary trees with a value at each leaf:
`Grace.Core.Data` declares `datatype Tree(A : Set)` with the constructors
`leaf(value : A)` and `node(left right : self)`, where a field typed by the
parameter `A` says that its value belongs to `A`, and defines `size`, the
number of leaves, and `mirror`, which swaps the subtrees of every node. In
your own work import a library datatype like this one or `List` rather than
declare a copy: the library's theorems are about its one datatype.

### Sets all the way down

A tree, like everything else in Grace17, is a set. A constructor value is an
ordered pair of a tag and the tuple of its fields: `BinaryTree.leaf` is
`(tag, ∅)` and `BinaryTree.node(l, r)` is `(tag′, (l, (r, ∅)))`, where each
tag is a hereditarily finite set that spells the constructor's fully
qualified name, so the two tags are distinct sets. The naturals are the one
exception: `0` is `∅` and `n + 1` is `n ∪ {n}`, with no tag, as at the start
of this chapter.

The kernel admits the declaration as one inductive-definition event, and
records with it the laws of each constructor: a constructor applied to trees
is a tree; equal nodes have equal subtrees,
`BinaryTree.inductive.injective.node`; a leaf is never a node,
`BinaryTree.inductive.disjoint.leaf.node`; the set equation above,
`BinaryTree.inductive.representation.node`; every tree is a leaf or a node,
`BinaryTree.inductive.cases`; and the induction principle that `induction`
uses. None of them is an axiom. They are consequences of the one inductive
definition and its set representation. Appendix B, in
[Definitions extend the theory](math-foundations.md#definitions-extend-the-theory),
states the boundary precisely: the least fixed point behind a datatype is an
audited capability of the kernel, not yet constructed from Infinity,
Separation, and Replacement, and the checks that admit a declaration are
counted in the trusted base until their soundness is formalized.

### Structures

A datatype with one constructor whose fields have names is a `structure`: a
bundle of sets read back by projections, with laws. A pointed set is a set
with a chosen element:

```g17 import=Grace.Cumulus.Set.Function
structure Pointed
  | carrier : Set
  | point : Set
  where
    member : point ∈ carrier

theorem Pointed.of_member (A x : Set)
  requires xIn : x ∈ A
  shows Pointed(Pointed.mk(A, x))
proof
  exact Pointed.intro with xIn
```

The declaration produces the constructor `Pointed.mk(carrier, point)`, the
projections `P.carrier` and `P.point`, and the predicate `Pointed(P)`: `P` is
a value of the structure and its fields satisfy the `where` laws.
`Pointed.intro` takes the laws and concludes the predicate. Every theorem the declaration generates is
a kernel proof from the datatype's own laws, so nothing new is trusted. A
structure may also extend others, naming each parent with `as`:
`structure Ring extends AbelianGroup as additive (…), Monoid as
multiplicative (…)` takes the fields of both parents, and its additive group
`R.additive` satisfies `AbelianGroup` as a law of the ring.

*Try it.* State `P.point ∈ P.carrier` for `P` with `Pointed(P)`, and prove it
with `obtain ⟨shape, member⟩ := pointed` and `exact member`.

Structures carry the rest of the book's algebra and logic.
[Groups and Rings](math-groups.md) opens with `structure Group`, whose fields
are the carrier, the multiplication, the unit, and the inverse, and whose
`where` laws are the group axioms. [Logic and Model Theory](math-logic.md)
declares `structure Signature` for the symbols of a language and the
datatypes `Term` and `Formula` for its syntax, so a formula is a set and a
theorem about every formula is an induction with one branch per constructor.

## Exercises

```g17 import=Grace.Cumulus.Nat,Grace.Cumulus.Nat.BigSum exercise
theorem exercise.odd_sum (n : Nat)
  shows ∑ k < n, (2 * k + 1) = n * n
proof
  sorry
```

```g17 import=Grace.Cumulus.Nat,Grace.Cumulus.Nat.BigSum exercise
theorem exercise.powers_of_two (n : Nat)
  shows (∑ k < n, 2 ^ k) + 1 = 2 ^ n
proof
  sorry
```

```g17 import=Grace.Cumulus.Nat,Grace.Core.Data exercise
theorem exercise.size_mirror (A : Set) (tree : Tree(A))
  shows size(mirror(tree)) = size(tree)
proof
  sorry
```

## Solutions

```g17 import=Grace.Cumulus.Nat,Grace.Cumulus.Nat.BigSum
theorem solution.odd_sum (n : Nat)
  shows ∑ k < n, (2 * k + 1) = n * n
proof
  induction n
  | zero =>
    rw bigSum.zero
    arith
  | succ(m) using ih =>
    rw bigSum.nat_succ
    arith
```

```g17 import=Grace.Cumulus.Nat,Grace.Cumulus.Nat.BigSum
theorem solution.powers_of_two (n : Nat)
  shows (∑ k < n, 2 ^ k) + 1 = 2 ^ n
proof
  induction n
  | zero =>
    rw bigSum.zero
    arith
  | succ(m) using ih =>
    rw [bigSum.nat_succ, pow.succ]
    arith
```

The step combines the two rewrites of the chapter: `bigSum.nat_succ` splits
off the last term `2 ^ m`, and `pow.succ` writes `2 ^ (m + 1)` as
`2 * 2 ^ m`. Then the goal is `(∑ k < m, 2 ^ k) + 2 ^ m + 1 = 2 * 2 ^ m`,
and `arith` finishes from `ih`, treating the sum and `2 ^ m` as unknowns.

```g17 import=Grace.Cumulus.Nat,Grace.Core.Data
theorem solution.size_mirror (A : Set) (tree : Tree(A))
  shows size(mirror(tree)) = size(tree)
proof
  induction tree
  | Tree.leaf(value) =>
    settle with mirror
  | Tree.node(left, right) using ihLeft, ihRight =>
    rw [mirror, size, size]
    arith
```

In the `leaf` branch `mirror` changes nothing, and `settle with mirror`
closes the goal from its defining equation. In the `node` branch, `mirror`
swaps the subtrees and mirrors each, and
`size` splits both sides, so the goal is
`size(mirror(right)) + size(mirror(left)) = size(left) + size(right)`.
`arith` finishes from the two hypotheses, treating each `size` as an
unknown; the order of the sum does not matter to it.

Previous: [Sets and Functions](math-sets.md). Next: [Integers and rationals](math-int.md).
