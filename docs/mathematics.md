# Mathematics in Grace17

This book teaches you how to do mathematics in the Grace17 proof assistant.
Each chapter states theorems as they appear on paper, proves them
formally in Grace17, and ends with exercises. Every example is
proved by the Grace17 kernel using the axioms of set theory, and each one
opens in the Workbench, so you can explore it interactively: step through
the proof and watch the goals change, modify a step and see what the kernel
says, and extend the example with your own theorems as you learn.

**Before you begin.** The [Introduction](introduction.md) explains why
Grace17 is built on set theory and tours what has been done in it so far. If
you haven't read it yet, I suggest starting there.

The [tactic reference](tactics.md) and [Proving theorems](proving.md) are
organized by tactic and by feature; this book is organized by mathematics. I
suggest reading the first two chapters in order, and then whichever chapter
covers the mathematics you care about.

## Chapters

1. [Statements and proofs](math-statements.md): how a theorem is written,
   checked, and read, and the loop of writing a proof against the goals
2. [Sets](math-sets.md): inclusion, equality by extensionality, unions,
   intersections, families, and power sets
3. [The natural numbers](math-nat.md): arithmetic and order, induction,
   sums, strong induction, and primes
4. [Integers and rationals](math-int.md): ring arithmetic, order, absolute
   value, and the density of the rationals
5. [The real numbers and inequalities](math-reals.md): identities and
   inequalities in the ordered field ℝ, squares, absolute value, minimum and
   maximum, and square roots
6. [Sequences and limits](math-limits.md): sequences as functions, the ε–N
   definition of a limit, and the first theorems about limits proved from it
7. [Functions and cardinality](math-functions.md): functions as sets of
   pairs, lambdas, composition, injections and surjections, images, Cantor's
   theorem, and countability
8. [Elementary number theory](math-numbers.md): divisibility, gcd and
   Bézout, Euclid's lemma, unique factorization, the Chinese remainder
   theorem, and the theorems of Fermat and Wilson

More chapters arrive as I go through each area of Cumulus: counting and
finite sets, groups and rings, linear algebra, topology, calculus and
integration, logic and models (with the hyperreals and calculus done with
infinitesimals), and set theory itself.

## Conventions

A code block that shows a complete theorem has a **Try in Workbench** button.
It opens the theorem inside a small scratch module with the imports it
needs. A block marked as an exercise ends in `sorry`: replace the `sorry`
with a proof, and the Workbench tells you when the kernel accepts it.
Solutions are at the end of each chapter.

## Copyright

*Mathematics in Grace17* is © 2027 Grant Olney Passmore. It is free to
read here, and you are warmly invited to link to it, share it, and quote it
with attribution. The book's text and figures are not under the Apache
License that covers Grace17's code, because I hope one day to publish a
finished edition in print.

The Grace17 code in the examples is a different matter: it is released
under the Apache License 2.0, like the rest of Grace17, so copy it, adapt
it, and build on it freely.

## Citing this book

If the book helps your teaching or your work, please cite it:

```bibtex
@misc{passmore2027mathematicsgrace17,
  author = {Passmore, Grant Olney},
  title  = {Mathematics in {Grace17}},
  year   = {2027},
  url    = {https://grace17.org/docs/mathematics.html},
  note   = {Source at \url{https://github.com/grace17-prover/grace17/tree/main/docs}}
}
```

To cite Grace17 itself, see [Citing Grace17](community.md#citing-grace17).
