# Theory of Computation

*Chapter 19 of [Mathematics in Grace17](mathematics.md).*

This chapter covers computability, a little complexity, and the
fixed-point semantics of recursion. Its thread is diagonalization. In
chapter 10 Cantor showed that no set maps onto its power set, by building
the set of points that are not in their own image. Turing's halting
problem is the same argument run on machines, and Gödel's incompleteness,
in the next chapter, runs it once more on sentences.

Everything here is a set: a program is a value of a datatype, a machine a
list of numbers, a recursive definition's meaning a least fixed point.
Recursion by a measure, Cantor's theorem, Knaster–Tarski, and every
theorem of this chapter are in Cumulus, in `Grace.Cumulus.Computation`,
and checked here.

## Recursion and termination

Chapter 3 defined functions by one clause per constructor, each recursive
call on a field of the value being taken apart, so termination was obvious.
Ackermann's function is not like that: it calls itself on a smaller first
argument but an enormous second one:

```text
ack(0, n)         = n + 1
ack(m + 1, 0)     = ack(m, 1)
ack(m + 1, n + 1) = ack(m, ack(m + 1, n))
```

Why does this define a function on all of ℕ × ℕ? Order the pairs
lexicographically: (m′, n′) is below (m, n) when m′ < m, whatever n′ is, or
when m′ = m and n′ < n. Every call is on a smaller pair: the inner call
ack(m + 1, n) lowers the second argument, and the outer call lowers the
first, however large ack(m + 1, n) is. The order has no infinite descending
sequence, since the first coordinate falls only finitely often and between
its falls the second does too. So the recursion stops.

In Grace17 the definition is written as on paper, and it checks:

```g17 import=Grace.Cumulus.Set.Ordinal.Recursion
def ack (m n : Nat) : Nat :=
  if m = 0 then n + 1
  else if n = 0 then ack(m - 1, 1)
  else ack(m - 1, ack(m, n - 1))

theorem ack.zero (n : Nat)
  shows ack(0, n) = n + 1
proof
  unfold ack
  simp

theorem ack.typed (m n : Nat)
  shows Nat(ack(ack(m, n), n))
proof
  typecheck
```

No measure is written. As
[Defining mathematical objects](definitions.md#well-founded-recursion)
explains, Grace17 tries each natural parameter and then each pair, and
takes the first whose decrease `omega` proves at every call; for `ack` it
finds `(m, n)`. The three decreases, one per call, become theorems,
`ack.decreasing_1` to `ack.decreasing_3`. `unfold ack` opens the equation
once, and the declared result `Nat` is proved with the definition, so
`typecheck` knows that even `ack(ack(m, n), n)` is a natural number.

*Try it.* Change the second line of the body to `else if n = 0 then
ack(m, 1)`. Now the call from `(m, 0)` goes to `(m, 1)`, a larger pair, and
no parameter or pair decreases at every call. Read how Grace17 refuses the
definition. Then restore the line and write the measure yourself, with
`measure (m, n) by omega` on a line after the body.

### Why the measure is an ordinal

A measure in Grace17 is ordinal-valued, and the pair `(m, n)` is the
ordinal ω·m + n of chapter 15 (`lexMeasure` in
`Grace.Cumulus.Set.Ordinal.Recursion`). No linear measure a·m + b·n works:
the outer call would need b·ack(m, n − 1) < a + b·n, and already
ack(2, n − 1) = 2n + 1 breaks it for large n. The drop in the first
argument must outweigh every natural number, and that is what ω does:
ω·(m − 1) + k < ω·(m − 1) + ω = ω·m for every natural k. The ordinals
below ω² are the lexicographic pairs, written as numbers.

The library proves this step once, as `lexMeasure.first`, and you can use
it directly:

```g17 import=Grace.Cumulus.Set.Ordinal.Recursion
theorem ack.outer_call_smaller (m n k : Nat)
  requires positive : m ≠ 0
  shows lexMeasure(m - 1, k) ∈ lexMeasure(m, n)
proof
  have smaller : m - 1 < m by omega
  exact lexMeasure.first at m - 1, k, m, n with smaller
```

The conclusion is a membership because the order of the ordinals is
membership: ω·(m − 1) + k is an element of ω·m + n, for every k and n.
Underneath, a definition by a measure is well-founded recursion along "has
smaller measure", which is well-founded because the ordinals are
(`measureOrder.wellFounded`).

## Primitive recursion and Ackermann's function

<!-- VERIFY: blocks checked on grant/cumulus-computation (PR #105); recheck after merge -->

`ack` is total, and computable by anyone with patience. Yet it is not
*primitive recursive*: it is not built from the simplest functions by
composition and recursion on one argument.

### Programs as sets

Cumulus makes the *programs* the objects. A code is a
value of one datatype, with constructors for zero, successor, the
projection to the i-th argument, composition, primitive recursion, and
`nil` and `cons` to build the list of inner programs that a composition
feeds to the outer one (a field cannot be a list of the datatype itself).

Every code denotes a function from lists of naturals to lists of naturals,
with no arity bookkeeping. zero returns [0], succ returns [x₀ + 1], and the
projection to i returns [xᵢ]. A composition applies the outer code to the
list its inner codes produce, and primitive recursion on n :: ys starts
from the base code at ys and applies the step code to r :: k :: ys at
k + 1. Missing arguments read as 0 and extra ones are ignored, which gives
exactly the usual class. So "f is primitive recursive" becomes "f is the
value of some code", and the denotation is a structural recursion, one
clause per constructor, as in chapter 3. Addition recurses on its first
argument, with the projection to the second as base and successor as step.

In `Grace.Cumulus.Computation.PrimRec` the datatype is `PrimRec(Index)`,
the codes are `PrimRec(ℕ)`, `denote(c)` is the function on lists, and
`evalCode(c, xs)` is the first entry of its output, the number the program
computes. Addition is `addCode`:

```g17 import=Grace.Cumulus.Computation.AckermannNotPrimRec
theorem two_plus_three
  shows evalCode(addCode, 2 :: 3 :: []) = 5
proof
  rw primRec.add at 2, 3
  arith
```

### Ackermann dominates every program

The proof that `ack` escapes the class follows Paulson's Isabelle theory of
primitive recursion, after Péter and Szasz. It rests on a few growth
properties of `ack`, each by induction on m with an inner induction on n:

- n < ack(m, n), and `ack` is strictly increasing in each argument;
- ack(m, n + 1) ≤ ack(m + 1, n);
- ack(1, n) = n + 2 and ack(2, n) = 2n + 3;
- nesting: ack(i, ack(j, n)) < ack(max(i, j) + 2, n);
- sums: ack(i, n) + ack(j, n) < ack(max(i, j) + 4, n).

**Majorization.** For every code c there is a k such that, for every list
xs, the sum of the output of c on xs is below ack(k, sum(xs)). The proof is
by induction on the code. The basic codes raise the sum by at most 1, and
n + 1 < ack(1, n). For `cons` the sums lemma combines two bounds; for a
composition the bounds nest, and the nesting lemma flattens them. The
recursion case is the long one: by induction on n, the value plus the sum
of the arguments stays below ack(k, sum) for k a fixed distance above the
bounds of the base and step codes.

**The diagonal.** Suppose some code c computed `ack(m, n)` from [m, n].
Composing c with the inner list [x₀, x₀] gives a code d with d([n]) =
ack(n, n). Majorization gives k with ack(n, n) < ack(k, n) for every n,
and at n = k this says ack(k, k) < ack(k, k). Every program is dominated by
a row ack(k, ·), and the diagonal escapes each row at its own index.

The library states majorization as `primRec.majorized` and the theorem as

```g17 import=Grace.Cumulus.Computation.AckermannNotPrimRec
theorem ack.escapes
  shows ¬∃ c, PrimRec(ℕ, c) ∧ ∀ m ∈ ℕ, ∀ n ∈ ℕ, evalCode(c, m :: n :: []) = ack(m, n)
proof
  exact ack.not_primitive_recursive
```

*Try it.* Prove the first row, ack(1, n) = n + 2, from the two recursion
equations `ack.succ_zero` and `ack.succ_succ` and `ack.zero_left`, by
induction on n. Cumulus has it as `ack.one`.

## Machines and the halting problem

<!-- VERIFY: blocks checked on grant/cumulus-computation (PR #105); recheck after merge -->

![A six by six grid of blue and yellow squares with rows M0 to M5 and columns for the inputs 0 to 5, followed by ellipses; blue means halts and yellow means loops, and the diagonal squares are outlined in red; below a rule, a row D holds the diagonal with every colour flipped, above the statement D halts on n ⟺ Mₙ loops on n](images/book/computation.svg "The halting problem as Cantor's diagonal. D does the opposite of Mₙ on input n, so D differs from every machine in the list at its diagonal square.")

Primitive recursive programs always halt; Turing's machines can run
forever. The machines of `Grace.Cumulus.Computation.Turing` are Sipser's,
with a one-way tape.

### A machine is a list of numbers

The tape is a function from ℕ to {0, 1, 2}, with 0 the blank, and the head
is a natural number; moving left at cell 0 stays at 0. A *configuration*
is a triple (q, t, h) of state, tape and head, and a run is a recursion on
time: run(M, c, 0) = c and run(M, c, t + 1) = step(M, run(M, c, t)).
A machine is a list of natural numbers. If its length is L, it has
n = ⌊L/3⌋ working states 0, …, n − 1; state n accepts and n + 1 rejects.
The entry at index 3q + a, coded as 6q′ + 2b + d, is the instruction for
state q reading a: go to state q′ (clipped to n + 1), write b, and move
right if d = 1, left otherwise. A halted configuration steps to itself, so
a machine that halts stays halted.

The point of the coding is that *every list of naturals is a machine*,
with no well-formedness predicate. A state too large clips to reject, and a
missing instruction reads as 0: "go to state 0, write a blank, move left".
So the machines are exactly `lists(ℕ)`, and numbering machines is
numbering lists: [] codes 0 and x :: xs codes 2ˣ · (2c + 1), where c is
the code of xs. A nonempty list has a nonzero code, and the code splits
back into x and c, so the numbering is one-to-one (`listCode.injective`),
and decoding the number of M gives M back (`decodeMachine.code`).

A machine *halts* on a word w when some run from the start configuration
on w reaches a halting state. It *decides* a set K of naturals when, on
the unary code 1ᵉ of every e, it halts, and accepts exactly when e ∈ K.

### The diagonal machine

Let K be the set of e such that the machine with number e halts on 1ᵉ.

**Theorem (Turing).** No machine decides K.

*Proof.* Suppose H decides K, and let n be the number of working states of
H. Build D from H's instructions for its n working states, followed by
three instructions for a new state n. Those three go back to state n,
write the symbol just read, and move right, whatever the symbol. In D,
state n is a working state and loops forever, and D's halting states are
n + 1 and n + 2. So where H would accept, D enters its loop. Where H would
reject, D halts, because a target of n + 1 or beyond lands in one of D's
halting states. Until H halts, D takes exactly H's steps, which is a short
induction on time. Therefore, for every input w on which H halts,

  D halts on w ⟺ H rejects w.

Let d be the number of D. H halts on 1ᵈ, so

  D halts on 1ᵈ ⟺ H rejects 1ᵈ ⟺ d ∉ K ⟺ D does not halt on 1ᵈ,

the last step by the definition of K, since the machine with number d is
D. This is a contradiction. ∎

In `Grace.Cumulus.Computation.Halting`, D is `diagonalMachine(H)`, the
short induction on time is `diagonalMachine.run_before`, the displayed
equivalence is `diagonalMachine.halts_iff`, and K is `selfHalting`:

```g17 import=Grace.Cumulus.Computation.Halting
theorem turing
  shows ¬∃ H ∈ lists(ℕ), DecidesNat(H, selfHalting)
proof
  exact halting.undecidable

theorem diagonal.flip (H : List(ℕ)) (w : List(3))
  requires halts : Halts(H, w)
  shows Halts(diagonalMachine(H), w) ↔ Rejects(H, w)
proof
  exact diagonalMachine.halts_iff with halts
```

*Try it.* Prove that a machine that accepts a word does not also reject
it, from `Halts.accepts_or_rejects`. You first need `Halts(M, w)`: obtain
the time t at which M accepts, and show that the accept state is a halting
state.

### Side by side with Cantor

Here is Cantor's theorem from chapter 10, which Cumulus proves as
`Cantor.no_surjection_onto_powerset`:

```g17 import=Grace.Cumulus.Cardinal
theorem cantor.again (f A : Set)
  shows ¬(f : A ↠ 𝒫(A))
proof
  intro onto
  exact Cantor.no_surjection_onto_powerset with onto
```

The library's diagonal set is `cantorDiagonal(f, A)`, {x ∈ A | x ∉ f(x)}.
Here are the two proofs side by side:

| | Cantor | Turing |
|---|---|---|
| the listing | x ↦ f(x), a subset of A | e ↦ the machine numbered e, and what it halts on |
| the diagonal | D = {x ∈ A \| x ∉ f(x)} | D halts on 1ᵉ exactly when machine e does not |
| D is listed | D = f(d), by surjectivity | D has a number d, since every list is a machine |
| the contradiction | d ∈ D ⟺ d ∉ f(d) = D | D halts on 1ᵈ ⟺ D does not halt on 1ᵈ |

The one real difference is in the second row. Cantor's diagonal is a set,
and Separation builds it for free. Turing's diagonal has to be a *machine*,
and no axiom hands you machines: D is built from H, and that is where the
hypothesis is used. In the next chapter Gödel's diagonal has to be a
sentence, and the work is to express provability by one.

*Try it.* Replace the proof of `cantor.again` by the chapter 10 proof that
builds the diagonal by hand, and compare its two cases with the last line
of Turing's proof.

## A little complexity

<!-- VERIFY: blocks checked on grant/cumulus-computation (PR #105); recheck after merge -->

Complexity asks how many steps a machine takes. **Polynomial time.** Write
p(n) = c·(n + 1)ᵏ for a polynomial bound; it is monotone, and sums and
composites of such bounds are bounded by a third. A machine runs in
polynomial time when some such p bounds its steps: on every input x it
halts within p(|x|). A language L, a set of words over {1, 2}, is in
**P** when some polynomial-time machine accepts exactly the words of L.
In `Grace.Cumulus.Computation.Complexity` the bound is
`polyBound(c, k, n)`, the words are `inputWords`, and the definitions are
`PolyTime`, `InP`, `InNP` and `PolyReducible`.

Cumulus already has the asymptotic comparison of sequences, `NatBigO` in
`Grace.Cumulus.Nat.BigO`, with laws for sums, products and composition.
For polynomials its eventual bound and a bound at every input agree:

```g17 fragment
predicate NatBigO (f g : Set) :=
  ∃ C ∈ ℕ, ∃ N ∈ ℕ, ∀ n ∈ ℕ, N ≤ n → f(n) ≤ C * g(n)
```

**NP by verifiers.** L is in **NP** when there are a polynomial-time machine
V and a polynomial q such that w ∈ L exactly when some certificate y with
|y| ≤ q(|w|) makes V accept the input w, a blank, then y.

**Reductions.** L *reduces* to L′ when there is a function f on words,
computed by a polynomial-time machine that leaves f(w) on its tape with the
head back at cell 0, such that w ∈ L ⟺ f(w) ∈ L′.

**Theorem.** P ⊆ NP.

*Proof.* If M decides L in polynomial time, take V = M and certificate
bound 0, so the only certificate is the empty word. The input "w, a blank"
has the same tape as w, since a tape is a function ℕ → {0, 1, 2} that is
blank past the input anyway. So V's run is M's run on w. ∎

```g17 import=Grace.Cumulus.Computation.Complexity
theorem p.in_np (L : Set)
  requires inP : InP(L)
  shows InNP(L)
proof
  exact P.subset_NP with inP
```

**Theorem.** Reductions compose. If L₁ reduces to L₂ and L₂ to L₃, then L₁
reduces to L₃.

*Proof.* Run the first transducer, then the second, re-pointing the first
machine's accept state at the second's start. On w the first halts within
p₁(|w|) steps with f(w) on its tape, and it writes one cell per step, so
|f(w)| ≤ |w| + p₁(|w|). The second halts within p₂(|w| + p₁(|w|)) steps,
again a polynomial bound. The subtle point is that the composite must halt
in time on *every* input, not only on words. That is why a transducer must
return its head to cell 0: whatever the first machine leaves, the second
starts from a genuine start configuration, and its bound applies. ∎

The composite machine is `sequence(M₁, M₂)`, and `sequence.run` says how
it runs. The theorem is `reduction.transitive`. The same composition, with
a decider in second place, shows that P is closed under reductions: if L
reduces to L′ and L′ ∈ P, then L ∈ P (`P.closed_under_reduction`, which
also asks that L be a set of words, since a reduction says nothing about
anything else in L).

*Try it.* Chain three reductions with `reduction.transitive`: from
reductions of L₁ to L₂, L₂ to L₃ and L₃ to L₄, prove that L₁ reduces to L₄.

## Domain theory: recursion as a least fixed point

What does a recursive definition *mean*? Read the factorial program
fact(n) = if n = 0 then 1 else n · fact(n − 1) as an equation whose unknown
is a function. Write F for the operation that
turns a candidate graph g into the graph {(0, 1)} ∪ {(n + 1, (n + 1)·v) |
(n, v) ∈ g}. The program asks for a g with F(g) = g: a *fixed point* of F.
A definition can have many fixed points; the intended meaning is the
smallest, which contains only the pairs the recursion forces.

### Knaster–Tarski, in Cumulus

Chapter 18 used least fixed points for the Gale–Stewart theorem. If F maps
subsets of X to subsets of X monotonically, the intersection of all A ⊆ X
with F(A) ⊆ A is a fixed point below every other. Cumulus proves this in
`Grace.Cumulus.FixedPoint.KnasterTarski`, with `leastFixedPoint(F, X)` that
intersection:

```g17 import=Grace.Cumulus.FixedPoint.KnasterTarski
theorem least_fixed.characterized (F X A : Set)
  requires monotone : MonotoneOnSubsets(F, X)
  requires hA : A ⊆ X
  requires fixed : F(A) = A
  shows F(leastFixedPoint(F, X)) = leastFixedPoint(F, X) ∧ leastFixedPoint(F, X) ⊆ A
proof
  have isFixed := leastFixedPoint.fixed with monotone
  have isLeast := leastFixedPoint.least with hA, fixed
  exact ⟨isFixed, isLeast⟩
```

`MonotoneOnSubsets(F, X)` says that F is a function from 𝒫(X) to 𝒫(X)
and that A ⊆ B gives F(A) ⊆ F(B). `leastFixedPoint.least` needs no
monotonicity: the intersection lies below every prefixed point by
definition. The library also has the theorem on an abstract complete
lattice, `latticeLeastFixed` in `Grace.Cumulus.Lattice.Tarski`.

*Try it.* Prove the dual for `greatestFixedPoint(F, X)`, using
`greatestFixedPoint.fixed` and `greatestFixedPoint.greatest`. Then drop
the hypothesis `monotone` from the statement, and see which of the two
`have` lines still goes through.

### Partial functions do not form a lattice

<!-- VERIFY: blocks checked on grant/cumulus-computation (PR #105); recheck after merge -->

The factorial operation F is monotone on the subsets of ℕ × ℕ, so
Knaster–Tarski applies there. But the natural home of a program's meaning
is smaller: the *partial functions* ℕ ⇀ ℕ, the subsets g of ℕ × ℕ that are
functional (no two pairs with the same first coordinate), ordered by
inclusion. This order is not a complete lattice. The partial functions
{(0, 0)} and {(0, 1)} have no common upper bound at all, since any set
containing both pairs is not functional. So Knaster–Tarski on a complete
lattice does not apply.

What they do have is the completeness that computation needs. A set D of
partial functions is *directed* when it is nonempty and any two members lie
below a common member. The union of a directed family is functional: pairs
(x, y) ∈ g and (x, z) ∈ h with g, h ∈ D lie in one member of D, so y = z.
An order with a least element in which every directed set has a least
upper bound is a *pointed dcpo* (directed-complete partial order). The
partial functions form one, with ∅ least and union as supremum.

A map f on a dcpo is *Scott continuous* when it is monotone and f(sup D)
is the supremum of f's values on every directed D. For partial functions
this says that each pair of F(g) depends on finitely many pairs of g: a
program consults finitely many values of the function it calls.

**Theorem (Kleene).** In a pointed dcpo, a Scott continuous f has a least
fixed point, the supremum of ⊥ ≤ f(⊥) ≤ f(f(⊥)) ≤ ….

*Proof.* ⊥ ≤ f(⊥), and monotonicity carries fⁿ(⊥) ≤ fⁿ⁺¹(⊥) up, so the
iterates form a chain, which is directed and has a supremum x*. By
continuity f(x*) is the supremum of the iterates from f(⊥) on, which have
the same upper bounds as the whole chain, so f(x*) = x*. If f(x) ≤ x, then
fⁿ(⊥) ≤ x by induction (fⁿ⁺¹(⊥) ≤ f(x) ≤ x), so x* ≤ x: x* is the least
prefixed point, and so the least fixed point. ∎

In `Grace.Cumulus.Computation.Kleene` the iterates are
`functionIterate(f, dbot(P), n)`, the fixed point is `kleeneFix(P, f)`,
and the theorem is `kleene.fixed` with `kleene.least`. The bottom `dbot(P)`
and the supremum `dsup(P, D)` are `defunique`s: each is defined by its
characterization, and nothing is chosen.

```g17 import=Grace.Cumulus.Computation.FactorialSemantics
theorem kleene.theorem (P f x : Set)
  requires dcpo : PointedDCPO(P)
  requires continuous : ScottContinuous(f, P)
  requires hx : x ∈ points(P)
  requires fixed : f(x) = x
  shows f(kleeneFix(P, f)) = kleeneFix(P, f) ∧ relates(le(P), kleeneFix(P, f), x)
proof
  have isFixed := (kleene.fixed with dcpo, continuous).right
  have isLeast := kleene.least_fixed with dcpo, continuous, hx, fixed
  exact ⟨isFixed, isLeast⟩
```

### The factorial as a least fixed point

F is continuous: each pair of F(g) comes from at most one pair of g. Its
iterates from ∅ build the factorial a piece at a time: F(∅) = {(0, 1)},
F²(∅) = {(0, 1), (1, 1)}, and by induction Fⁿ(∅) is the graph of
`factorial` (`Grace.Core.Nat`, written n!) restricted to {0, …, n − 1}
(`factorialStep.iterate`, with `factorialBelow(n)`). The union over n is
the whole graph, so by Kleene's theorem the meaning of the factorial
program is the factorial function:

```g17 import=Grace.Cumulus.Computation.FactorialSemantics
theorem factorial.meaning
  shows kleeneFix(partialFunctionOrder(ℕ, ℕ), factorialStep) = (k ∈ ℕ ↦ factorial(k))
proof
  exact factorial.least_fixed_point
```

*Try it.* Prove that {(0, 0)} and {(0, 1)} have no common upper bound
among the partial functions `partialFunctions(ℕ, ℕ)`. Cumulus has it as
`partialFunctions.incompatible`.

Here the least fixed point is total. For a program that loops on some
inputs it is not: those inputs are exactly the ones missing from its
domain, so the least fixed point records divergence too. On the power set
of ℕ × ℕ, Knaster–Tarski gives the same set, because F is continuous and
the same iterates reach its least fixed point (`factorial.tarski`).

## Where Choice stands

Nothing in this chapter needs Choice. Recursion by a measure chooses
nothing; Cantor's theorem is a Separation and a case split; the least fixed
point of Knaster–Tarski is an intersection; codes, machines and runs are
lists and recursions on ℕ; and the supremum of a dcpo is defined by its
unique characterization, not selected. The audits, in the sense of
chapter 15, confirm it: `ack.not_primitive_recursive`,
`halting.undecidable`, `P.subset_NP`, `P.closed_under_reduction`,
`kleene.fixed`, `factorial.least_fixed_point` and every other theorem of
`Grace.Cumulus.Computation` are theorems of ZF.
<!-- VERIFY: also audit the chapter's own blocks (ack, ack.outer_call_smaller, cantor.again, least_fixed.characterized) -->

## Exercises

```g17 import=Grace.Cumulus.Set.Ordinal.Recursion exercise
def ack (m n : Nat) : Nat :=
  if m = 0 then n + 1
  else if n = 0 then ack(m - 1, 1)
  else ack(m - 1, ack(m, n - 1))

theorem exercise.ack_succ_zero (m : Nat)
  shows ack(m + 1, 0) = ack(m, 1)
proof
  sorry
```

```g17 import=Grace.Cumulus.Cardinal exercise
theorem exercise.naturals_not_equipotent
  shows ¬(ℕ ≃ 𝒫(ℕ))
proof
  sorry
```

For the second, do not use the library's `powerset.not_equipotent`: take a
bijection apart and reach Cantor's theorem.

## Solutions

```g17 import=Grace.Cumulus.Set.Ordinal.Recursion
def ack (m n : Nat) : Nat :=
  if m = 0 then n + 1
  else if n = 0 then ack(m - 1, 1)
  else ack(m - 1, ack(m, n - 1))

theorem solution.ack_succ_zero (m : Nat)
  shows ack(m + 1, 0) = ack(m, 1)
proof
  have step := ack.equation at m + 1, 0
  have nonzero : m + 1 ≠ 0 by arith
  have back : m + 1 - 1 = m by arith
  simp [nonzero, back] at step
  exact step
```

`ack.equation` is the defining equation at (m + 1, 0). `unfold ack` would
open the `ack` on the right-hand side too, so the proof instantiates the
equation on the left only. `arith` proves m + 1 ≠ 0 and m + 1 − 1 = m; with
`nonzero`, `simp` takes the second branch of the definition (0 = 0 it sees
itself), and with `back` it turns ack(m + 1 − 1, 1) into ack(m, 1).

```g17 import=Grace.Cumulus.Cardinal
theorem solution.naturals_not_equipotent
  shows ¬(ℕ ≃ 𝒫(ℕ))
proof
  intro equivalent
  obtain ⟨f, bijective⟩ := equivalent
  have surjective := Bijective.surjective with bijective
  exact Cantor.no_surjection_onto_powerset with surjective
```

`obtain` names the bijection `f`, `Bijective.surjective` keeps only that it
is onto, and Cantor's theorem refutes that. This is the library's proof of
`powerset.not_equipotent`, for every set A.

Previous: [Games](math-games.md). Next: [Logic and Model Theory](math-logic.md).
