# Mathematics in Grace17

*Proving Beautiful Theorems in a Universe of Sets*

<div class="book-hero">
<img src="images/book/cover.png" alt="The cover of Mathematics in Grace17: an equilateral triangle with a blue, a yellow, and a red side, in the manner of Oliver Byrne's Euclid, with the striped ∈ of Grace17 inscribed as its circle" width="300">
{{book.get}}
</div>

<a id="about-the-book"></a>
This book teaches you how to do mathematics in the Grace17 proof assistant.
Each chapter focuses on an area of mathematics, shows how to define its
core concepts and state some of its beautiful theorems set-theoretically,
proves them formally in Grace17, and ends with exercises. Every example is
proved by the Grace17 kernel using the axioms of set theory, and each one
opens in the Workbench, so you can explore it interactively: step through
the proof and watch the goals change, modify a step and see what the kernel
says, and extend the example with your own theorems as you learn.

This is an early draft of this book, and I expect it will grow and improve with Grace17
itself, as chapters are added and revised alongside the library and the
language. I would love your feedback, whether it is a passage that confused
you, a proof that could read better, an error, or a theorem you wish were
here. You can tell me on the [Grace17 Zulip](https://grace17.zulipchat.com),
in an issue on [GitHub](https://github.com/grace17-prover/grace17/issues),
or by email at <a class="profile mail" href="http://www.cl.cam.ac.uk/~gp351/" data-name="Grant Olney Passmore" data-photo="images/profiles/grant-passmore.jpg" data-line="www.cl.cam.ac.uk/~gp351" data-contact="Z3JhbnRAZ3JhY2UxNy5vcmc=" data-user="grant" data-host="grace17.org">grant at grace17.org</a>.

## Why a universe of sets

Set theory gives mathematics a singular ontology: every object lives in one
universe, and membership is the basic relation. The iterative conception
organizes this universe and gives us an intuitive picture of its structure.
Start from the empty set, form new sets from what is already there, and
continue through the transfinite. The result is the cumulative hierarchy, a
common setting for numbers, functions, spaces, structures and morphisms that
leaves mathematicians free to study each through its own properties. That
combination of unity and freedom is beautiful and powerful, and is to me a
gold standard foundation of classical mathematics.

![The cumulative hierarchy V: V₀ = ∅, each successor stage is the powerset of the stage before it, and a limit stage is the union of all earlier stages](images/cumulative-hierarchy.svg "The cumulative hierarchy. Every set appears at some stage V(α); the stages are indexed by the ordinals.")

This book is written in that one universe, and its chapters show the unity
at work. There is one universe and one equality, so everything built in one
chapter stays available to the next. The integers of chapter 4 are the same
objects in the number theory of chapter 11. The natural numbers of chapter 3
are the finite ordinals of chapter 15, where Grace17 proves that every set
appears at some stage of the hierarchy. Each number system is its own set,
so where the naturals meet the integers or the reals, a named embedding
carries one into the other, and chapter 4 shows exactly which. The
ultraproducts of chapter 20 are sets like any other, and two independent
applications of them close the book: in chapter 21 one of them is the
hyperreal line of calculus with infinitesimals, and in chapter 22 they
carry a theorem about finite fields all the way to the complex numbers:
a polynomial map from ℂⁿ to itself that is injective is also surjective.
That is the Ax–Grothendieck theorem, and the book culminates in a proof of
it, built on ultrafilters, ultraproducts and Łoś's theorem: counting in
finite fields, carried by logic to the complex numbers.

**Before you begin.** The [Introduction](math-introduction.md) tells the
rest of the story: why I am building Grace17, its place among the other
proof assistants, how mathematics lives in sets, and how humans and AI can
work on the same mathematics. If you haven't read it yet, I suggest starting
there.

## How to read this book

The first two chapters teach the logical foundations that every later
chapter builds on: statements and proofs, then sets and functions. Appendix
B, [Axiomatic Foundations and Trust](math-foundations.md), gives the full
details: the axioms themselves and how Grace17 checks proofs against them.
The later chapters depend on each other only where they say so:

| Chapter | Builds on |
|---|---|
| 3. The natural numbers | 1, 2 |
| 4. Integers and rationals | 3 |
| 5. The real numbers and inequalities | 4 |
| 6. Sequences and limits | 2, 5 |
| 7. Calculus | 5, 6 |
| 8. Trigonometry | 5, 6, 7 |
| 9. Geometry | 2, 5, 8 |
| 10. Cardinality | 2 |
| 11. Elementary number theory | 3, 4 |
| 12. Counting and Combinatorics | 3, 10 |
| 13. Groups and Rings | 2 |
| 14. Linear Algebra | 2, 5, 13 |
| 15. Ordinals, Cardinals, and Choice | 3, 10 |
| 16. Topology | 5, 6, 12, 15 |
| 17. Complex Analysis | 6, 7, 8, 16 |
| 18. Games | 5, 12, 16 |
| 19. Theory of Computation | 3, 10, 15 |
| 20. Logic and Model Theory | 15 |
| 21. Calculus with Infinitesimals | 5, 6, 20 |
| 22. Finite Fields and Ax–Grothendieck | 3, 10, 11, 12, 13, 15, 20 |

Chapter 16 uses chapter 12 only in its Brouwer section (the room-and-door
count) and chapter 15 only in its Cantor–Bendixson section (transfinite
recursion, Hartogs); its first five sections need only 5 and 6. Chapter 18
uses chapter 16 only for Brouwer's theorem, in its Nash section. Chapter 22
uses chapter 12 for the pigeonhole principle. Chapter 9 borrows subfields
from chapter 13 in its last two sections, and chapter 14 needs chapter 5
only for its inner products.

Chapters 21 and 22 are two independent applications of chapter 20, one in
analysis and one in algebra. So you can choose a path by what you care
about:

- **New to proof assistants.** Read chapters 1 to 4 in order. They teach
  how to state a theorem, read a goal, and take a proof one step at a time.
  Then forge a path through the book based on your own mathematical
  interests.
- **Algebraist.** Chapters 1 and 2, then [Cardinality](math-functions.md)
  (10), the pigeonhole principle in
  [Counting and Combinatorics](math-combinatorics.md) (12),
  [Groups and Rings](math-groups.md) (13), and
  [Linear Algebra](math-linear.md) (14), with the last two sections of
  [Geometry](math-geometry.md) (9) as a short application of fields, then
  Zorn's lemma and the axiom audits in
  [Ordinals, Cardinals, and Choice](math-settheory.md) (15), ultrafilters,
  ultraproducts, and Łoś's theorem in
  [Logic and Model Theory](math-logic.md) (20), and finally
  [Finite Fields and Ax–Grothendieck](math-fields.md) (22).
- **Combinatorialist.** Chapters 1 and 2, then
  [The natural numbers](math-nat.md) (3), [Cardinality](math-functions.md)
  (10), and [Counting and Combinatorics](math-combinatorics.md) (12). Then
  Brouwer's fixed point theorem at the end of [Topology](math-topology.md)
  (16), where the room-and-door count of chapter 12 proves a theorem of
  topology, and Nash's theorem in [Games](math-games.md) (18), where it
  proves a theorem of economics.
- **Logician or set theorist.** Chapters 1, 2, and 10, then
  [Ordinals, Cardinals, and Choice](math-settheory.md) (15), with the
  section on bases and Choice in [Linear Algebra](math-linear.md) (14)
  beside its Zorn's lemma, the Cantor–Bendixson theorem in
  [Topology](math-topology.md) (16), where the ordinals are put to work,
  then [Theory of Computation](math-computation.md) (19), where Cantor's
  diagonal becomes the halting problem, and
  [Logic and Model Theory](math-logic.md) (20), followed by 21 and 22,
  where model theory is used in analysis and in algebra. The infinite
  Ramsey theorem in chapter 12 is a short argument about infinite sets with
  a Choice question of its own, and the straightedge-and-compass section
  of [Geometry](math-geometry.md) (9) defines the constructible points as a
  least closed set, as ω is the least inductive set.
- **Computer scientist.** Chapters 1 to 3, then
  [Cardinality](math-functions.md) (10) for Cantor's diagonal, the ordinals
  of [Ordinals, Cardinals, and Choice](math-settheory.md) (15), and
  [Theory of Computation](math-computation.md) (19); then
  [Logic and Model Theory](math-logic.md) (20).
- **Analyst.** Chapters 1 and 2, then [The real numbers](math-reals.md) (5)
  and [Sequences and limits](math-limits.md) (6), then
  [Calculus](math-calculus.md) (7), [Trigonometry](math-trig.md) (8), and
  [Geometry](math-geometry.md) (9), then [Topology](math-topology.md) (16)
  through compactness and connectedness and
  [Complex Analysis](math-complex.md) (17), the mixed strategies and
  Nash's theorem of [Games](math-games.md) (18), then ultrafilters and
  ultraproducts in [Logic and Model Theory](math-logic.md) (20), and
  [Calculus with Infinitesimals](math-infinitesimals.md) (21).
- **Topologist.** Chapters 1, 2, 5, and 6, then
  [Topology](math-topology.md) (16), adding
  [Counting and Combinatorics](math-combinatorics.md) (12) for Brouwer's
  theorem and [Ordinals, Cardinals, and Choice](math-settheory.md) (15) for
  Cantor–Bendixson, and then [Games](math-games.md) (18), where Brouwer's
  theorem proves Nash's.
- **Number theorist.** Chapters 1 and 2, then chapters 3, 4, and 11, and
  [Counting and Combinatorics](math-combinatorics.md) (12). For
  [Finite Fields and Ax–Grothendieck](math-fields.md) (22), add chapters
  10, 13, 15, and 20 as the algebraist does.

When a theorem you need is not in a chapter, Appendix A,
[Finding Your Way in Cumulus](math-library.md), shows how to find it in the
library. If it is not there yet, prove it and
[contribute it to Cumulus](../CONTRIBUTING.md), so that the next reader
finds it: the library is built by its community, and I would love you to
be part of it. The [tactic reference](tactics.md) and
[Proving theorems](proving.md) on the Grace17 website cover the same ground
organized by tactic and by feature; this book is organized by mathematics.

## Chapters

1. [Statements and proofs](math-statements.md): how a conjecture is
   stated, proved step by step against its goals, and checked, with a
   comparison for users of Lean, Isabelle and ACL2
2. [Sets and Functions](math-sets.md): inclusion, equality by
   extensionality, unions, intersections, families, and power sets;
   functions as sets of pairs, lambdas, composition, injections, and
   surjections
3. [The natural numbers](math-nat.md): arithmetic and order, induction,
   sums, strong induction, and primes; defining your own datatypes, with
   recursion and induction over them, and structures
4. [Integers and rationals](math-int.md): ring arithmetic, order, absolute
   value, the density of the rationals, and where the numbers live: the
   embeddings between the number systems, numerals, and division by zero
5. [The real numbers and inequalities](math-reals.md): identities and
   inequalities in the ordered field ℝ, squares, absolute value, minimum and
   maximum, and square roots
6. [Sequences and limits](math-limits.md): sequences as functions, the ε–N
   definition of a limit, and the first theorems about limits proved from it
7. [Calculus](math-calculus.md): continuity by ε and δ, the intermediate
   value theorem and a one-dimensional fixed point theorem, the derivative
   from its definition, the product and chain rules, Rolle and the mean
   value theorem, Taylor's theorem and L'Hôpital's rule, the Riemann
   integral, and the fundamental theorem of calculus, with ∫₀¹ x² dx = 1/3
8. [Trigonometry](math-trig.md): the exponential as a power series, sine
   and cosine from it, Euler's formula and e<sup>iπ</sup> = −1, the Pythagorean
   identity and the addition formulas, π as twice the least positive zero
   of the cosine, periodicity and the zeros of the sine, the unit circle,
   the derivatives of sine and cosine, and the law of cosines
9. [Geometry](math-geometry.md): points as pairs of reals, distance and
   Pythagoras, Thales's theorem, the centroid, circumcentre and orthocentre
   and the Euler line, straightedge-and-compass constructions as a least
   closed set, and the impossibility of doubling the cube and trisecting
   the angle
10. [Cardinality](math-functions.md): images and preimages, Cantor's
    theorem, comparing sizes by injections, Cantor–Schröder–Bernstein, and
    countability
11. [Elementary number theory](math-numbers.md): divisibility, gcd and
    Bézout, Euclid's lemma, unique factorization, the Chinese remainder
    theorem, and the theorems of Fermat and Wilson
12. [Counting and Combinatorics](math-combinatorics.md): finite sets as
    sets equipotent to a natural number, the pigeonhole principle, binomial
    coefficients and Pascal's and Vandermonde's identities,
    inclusion–exclusion and derangements, graphs as sets, the bridges of
    Königsberg, double counting, and Ramsey's theorem, finite and infinite
13. [Groups and Rings](math-groups.md): groups as sets with structure,
    subgroups, cosets and Lagrange's theorem, homomorphisms, kernels,
    normal subgroups, quotients and the first isomorphism theorem, rings,
    ideals, and quotient rings
14. [Linear Algebra](math-linear.md): vector spaces as modules over a
    field, linear maps and kernels, span, independence, bases and
    dimension, why every vector space having a basis is the axiom of
    Choice while finite-dimensional linear algebra is ZF, matrices as
    functions on pairs of indices, the determinant, its multilinearity and
    alternating law, det(MN) = det M · det N, Cramer's rule and
    Cayley–Hamilton, and the inner product of ℝⁿ with Cauchy–Schwarz,
    orthogonal projection, and the first steps of Gram–Schmidt
15. [Ordinals, Cardinals, and Choice](math-settheory.md): von Neumann
    ordinals, transfinite recursion, the cumulative hierarchy,
    Cantor–Schröder–Bernstein, Zorn's lemma and the well-ordering theorem,
    and axiom audits
16. [Topology](math-topology.md): topologies as families of sets, open and
    closed sets, the real line and metric spaces, continuity by preimages
    beside ε–δ, compactness and Heine–Borel, connectedness, the
    Cantor–Bendixson theorem by transfinite iteration of derived sets, and
    Brouwer's fixed point theorem by Kuhn's combinatorial lemma
17. [Complex Analysis](math-complex.md): complex derivatives and
    holomorphic functions, integrals around rectangles and Goursat's lemma
    without choice, a primitive on a disk and Cauchy's theorem, Cauchy's
    integral formula, holomorphic functions as power series and the
    identity theorem, the fundamental theorem of algebra by the minimum of
    |p| and d'Alembert's lemma, and Euler's Gamma function, with
    Γ(1/2) = √π and the reflection formula
18. [Games](math-games.md): strategic games as sets, pure and mixed
    equilibria, the Prisoner's Dilemma and Matching Pennies, Nash's theorem
    through Brouwer's fixed point theorem, and, on paper, Zermelo's theorem,
    open games, a game that Choice leaves undetermined, and Nim
19. [Theory of Computation](math-computation.md): recursion and
    termination by an ordinal measure, with Ackermann's function as
    written; primitive recursive programs as sets and why Ackermann's
    function is not one; Turing machines as lists of numbers and the
    halting problem beside Cantor's diagonal; P, NP, and reductions; and
    recursion as a least fixed point, from Knaster–Tarski to Kleene
20. [Logic and Model Theory](math-logic.md): formulas as sets, structures
    and satisfaction, elementary equivalence, back and forth,
    ultraproducts and Łoś's theorem, compactness, and a nonstandard model
    of arithmetic
21. [Calculus with Infinitesimals](math-infinitesimals.md): the
    hyperreals, infinitesimals and the standard part, derivatives,
    continuity, and integrals done with infinitesimals, side by side with
    the ε–δ versions
22. [Finite Fields and Ax–Grothendieck](math-fields.md): the Frobenius
    map, finite fields of every prime power order, pseudofinite fields,
    and the Ax–Grothendieck theorem from finite fields to ℂ
<!-- 23. [Conclusion](math-conclusion.md) — to be written by Grant -->

Appendix A. [Finding Your Way in Cumulus](math-library.md): the Cumulus
browser, library search, reading declarations and signatures, and the query
tactics `exact?`, `apply?`, and `rw?`

Appendix B. [Axiomatic Foundations and Trust](math-foundations.md): the
axioms of ZF, ZFC, and ZFG, definitions as conservative extensions, the
trusted kernel, and independent checkers

## Conventions

Every example in the book is checked, and every one is online in the
edition at grace17.org/docs/mathematics.html, on its chapter's page and
under the same theorem name. There a code block that shows a complete
theorem has a **Try in Workbench** button, which opens the theorem inside a
small scratch module with the imports it needs. The *Try it* prompts after
the examples are meant to be done there: step through a proof, change a
line, and read what Grace17 says. A block marked as an exercise ends in
`sorry`: replace the `sorry` with a proof, and the Workbench tells you when
the kernel accepts it. Solutions are at the end of each chapter.

## Copyright

*Mathematics in Grace17* is © 2027 Grant Olney Passmore. It is free to
read here, and you are warmly invited to link to it, share it, and quote it
with attribution. The book's text and figures are not under the Apache
License that covers Grace17's code, because I hope one day to publish a
finished edition in print.

The Grace17 code in the examples is a different matter: it is released
under the Apache License 2.0, like the rest of Grace17, so copy it, adapt
it, and build on it freely.

This is version {{book.version}} of the book, last revised {{book.revised}}.
The book grows with Grace17 and Cumulus: the date moves with every change,
and the version number with each new edition.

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
