# Introduction

*The Introduction to [Mathematics in Grace17](mathematics.md).*

Grace17 is a proof assistant for mathematics based on set theory. My aim is
for formally verified mathematics to feel like ordinary mathematical
practice: define a set, give it structure, construct maps, form subsets,
products, and quotients, and prove what follows using the familiar rules of
first-order logic and the ZF(C) axioms. Everything you build stays
available to everything you build next.

The question I am investigating is whether set theory in first-order logic,
the foundation with which mathematicians are most familiar, can support a
modern, efficient, ergonomic proof assistant for people and AI systems
alike. That means "Mathematics 1.0," the everyday mathematics we write and
teach, and also "Mathematics 2.0" in Tao's sense: mathematics increasingly
discovered with AI, where a proof may arrive from a machine and the human
work shifts to understanding it, questioning it, and building the tools
that make that understanding possible.

Formal proof is an essential component of trust in this new world, and it
would be a fine thing if new discoveries were formalized in both type
theory and set theory, each foundation illuminating the other. For that to
happen, set theory needs a modern, efficient, mainstream prover, and that
is what Grace17 aims to be: a system beautiful and powerful enough that
set-theoretic formalization becomes standard practice. This book is my
attempt to show what that looks like, one area of mathematics at a time.

## A place in a pluralistic mathematical world

Mathematics is better for having many foundations, tools, and habits of
thought. Grace17 draws on several traditions: readable formal proofs, small
checkers with explicit certificates, executable definitions, set-theoretic
formalisms with soft typing, and strong automation whose output can be
checked independently. What is particular here is bringing them together
around set theory, with human and AI participation designed in from the
start. If you come from Lean, Mizar, ACL2, Isabelle, Rocq, PVS, Agda,
Metamath, HOL Light, HOL4, Naproche, or another system, your experience is
useful here, and I hope ideas and examples travel in both directions.

## Mathematics in sets

Mathematical objects in Grace17 inhabit one universe of sets. A group has a
carrier set and operations, a function is a set of ordered pairs, a quotient
is a set of equivalence classes, and membership and equality are
propositions you use in proofs. `(A B x : Set)` introduces three arbitrary
sets, and `x ∈ A` says that one belongs to another. `Set` names the domain
of discourse; it does not assert that there is a set of all sets. Proper
classes are described by predicates.

Annotations such as `(x : Integer)` are **soft types**: the annotation is a
hypothesis that `Integer(x)` holds. Carrier conditions are inferred, proved,
and passed to theorems like any other mathematics, and automation
discharges them when the evidence at hand suffices.

Functions show the same idea at work. A function is a set of ordered pairs,
and `FunctionBetween(f, A, B)` says that `f` is one with domain `A` and
values in `B`. The binder `(f : A → B)` is soft-typing sugar for that
hypothesis, and `f : A → B` can also stand on its own wherever a formula
can. The automation makes the sugar seamless: `with *` finds the function
hypothesis when a library theorem needs it, and `unfold FunctionBetween`
exposes the set of pairs whenever a proof wants to reason about it
directly. Chapter 2, [Sets and Functions](math-sets.md), goes further.

```g17
theorem value_in_codomain (A B x : Set) (f : A → B)
  requires hx : x ∈ A
  shows f(x) ∈ B
proof
  exact FunctionBetween.apply_closed with *
```

You write `x + y`, `A ⊆ B`, `f(x)`, and `∃ x ∈ A, P(x)` as usual. Scoped
notation lets the algebraic context fix which operations are meant.
Definitions and notation keep the underlying set constructions out of
everyday proofs while leaving them open to inspection.

A design question I care about is how to bring efficient computation into a
set-theoretic system in a fully foundational way, so that computing inside
a proof is natural and its correctness rests on the foundations. Matt
Kaufmann's ACL2(zf) has been a major influence on my approach.

## Checked from the axioms

Every proof in this book is checked by the Grace17 kernel, a small program
that accepts a step only when it follows by the rules of first-order logic
from the axioms, the definitions, and theorems already proved. Proofs are
natural deduction derivations, exported as certificates that independent
checkers in Python, OCaml, and Rust verify again, each able to rebuild the
whole library from the bare axioms.

Grace17 works in three foundations: **ZF**, **ZFC** (ZF with the Axiom of
Choice), and **ZFG** (with a global choice selector, a conservative
extension of ZFC). A theorem checked under ZFG may still have a proof that
uses no choice axiom, and the *axiom audit* reports exactly which axioms a
proof relies on. The book uses the audit throughout, because which theorems
need Choice is part of the mathematics. Appendix B,
[Axiomatic Foundations and Trust](math-foundations.md), gives the details.

## Humans and AI working on the same mathematics

Humans and AI agents should be able to work together on the same
mathematics in a foundation that helps facilitate human intuition and
understanding. Agents should be able to inspect proof states, propose local
changes, search a library, and get precise feedback from a checker, and
human readers should be able to follow and review what comes out. Grace17
offers all of these through its command line and its machine interface,
and different tools and model providers can work with the same checked
mathematics. Humans remain responsible for choosing the definitions and
statements that capture what they mean.

## Cumulus

The mathematics in this book lives in **Cumulus**, the library of Grace17,
named for the cumulative hierarchy. It grows alongside the language and the
automation, so real proofs shape the system, and a single development can
still change how it feels to use. When a theorem you need is not there yet,
prove it and contribute it: the library is built by its community, and I
would love you to be part of it.

## Acknowledgements

Grace17 grows out of longstanding work in automated reasoning and formal
verification and a wish to bring set theory into the mainstream of formal
proof. I have been inspired by many friends and collaborators, including
Bob Boyer, J Moore, Leo de Moura, Jeremy Avigad, Matt Kaufmann, Jared
Davis, Larry Paulson, Natarajan Shankar, Sam Owre, Paul Jackson, Wenda Li,
Marijn Heule, Yves Bertot, Assia Mahboubi, Bas Spitters, André Platzer,
Larry Wos, Michael Beeson, Yuri Gurevich, Nikolaj Bjorner, Denis
Ignatovich, András Salamon, Christoph Wintersteiger, Simon Cruanes, Thomas
Forster, Peter Koepke, Norm Megill, John Harrison, Mike Gordon, Magnus
Myreen, Rob Arthan, Roger Bishop Jones, Robin Milner, Vladimir Lifschitz,
Jay Misra, Tony Hoare, Alan Bundy, Alan Smaill, and many others. My design
decisions would not be the same without their work and ideas (though I
must take credit for all decisions they would disagree with! :-)).

Previous: [About the book](mathematics.md). Next: [Statements and proofs](math-statements.md).
