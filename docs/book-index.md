# Index of Mathematics in Grace17

<!--
The terms of the book's index. The site build (scripts/book-index.ts) finds
each term in the chapters, links it from the web page docs/book-index.html,
and marks it for the PDF build, which prints its page numbers.

One term per line:

  - heading | find: phrase; /regex/; `tactic` | in: chapters | def: chapter | max: n | also: term; term
    - subentry | find: ...

- The heading is printed as written: `code` is set in code font and *words*
  in italics.
- find: where the term occurs, separated by semicolons; the heading itself
  when left out. A phrase matches whole words, with a plural s or es, and
  ignores case when it is written in lower case. /regex/ is a JavaScript
  regular expression. `name` matches inline code that begins with the word
  name or with name. (a declaration in its namespace), and a heading that
  names it in words.
- in: the chapters to search, by the name of the page without math- and
  .md (settheory, games, introduction, library, foundations); all when left
  out.
- def: the chapter where the term is defined, when an italic or bold
  occurrence, or a heading, does not show it.
- max: how many places to list; 3 when left out. The place where the term is
  defined comes first, then the sections that use it most. A chapter's
  opening summary, its Exercises, its "Where Choice stands", the comparison
  with other provers, and the glossary count only when nothing else does.
- see: another entry, for a term with no places of its own; also: entries
  to see as well.

Code blocks and Solutions are never searched.
-->

## A

- absolute value | find: absolute value | in: int reals limits numbers | def: int
- Ackermann's function | find: Ackermann's function; /Ackermann/ | in: computation | def: computation
  - dominates every program | find: /Ackermann dominates|dominates every/ | in: computation
- Ackermann, Wilhelm | find: Ackermann | in: computation | max: 1
- addition formulas | find: addition formula | in: trig
- algebraic closure | find: algebraic closure | in: fields reals | also: algebraically closed field
- algebraically closed field | find: algebraically closed | in: reals complex fields
- alternating (determinant) | find: alternating | in: linear
- analytic geometry | find: analytic | in: geometry | max: 1
- analytic function | find: /analytic|power series/ | in: complex | max: 2 | also: power series
- `apply` | find: `apply`
- `apply?` | find: `apply?` | also: library search
- `arith` | find: `arith` | def: nat
- arithmetic, fundamental theorem of | see: fundamental theorem of arithmetic
- assumption, named | see: hypothesis
- `assumes` | find: `assumes`
- `at` and `with` | find: `at`; `with` | in: library statements introduction | def: library
- Ax, James | find: /\bAx\b/ | in: fields | max: 1
- Ax–Grothendieck theorem | find: Ax–Grothendieck | in: fields combinatorics complex | def: fields | max: 4
  - over ℂ | find: Over ℂ | in: fields
  - over finite fields | find: Ax–Grothendieck over finite fields; finite fields | in: fields | max: 1
- axiom audit | find: axiom audit; audit | in: settheory foundations statements introduction | def: settheory | max: 4 | also: Choice, axiom of
- axiom of Choice | see: Choice, axiom of
- axiom of determinacy | find: axiom of determinacy | in: games
- axiom of Foundation | see: Foundation, axiom of
- axioms of ZF | see: ZF
- axioms, list of | find: The axioms | in: foundations | max: 1

## B

- back and forth | find: back and forth; back-and-forth | in: logic
- backward induction | find: backward induction | in: games
- Banach–Tarski paradox | find: Banach–Tarski | max: 2
- basis (of a topology) | find: basis | in: topology | max: 1
- basis (of a vector space) | find: basis; bases | in: linear | def: linear
  - existence of, and Choice | find: Bases and the axiom of Choice; every vector space has a basis | in: linear | also: Choice, axiom of
- Bessel's inequality | find: Bessel | in: linear
- Bézout's identity | find: Bézout | in: numbers introduction
- bijection | find: bijection; bijective | in: sets functions settheory combinatorics | max: 3
- binders | find: binder | in: statements library | def: statements
- binomial coefficient | find: binomial coefficient | in: combinatorics | also: Pascal's rule; Vandermonde's identity
- binomial theorem | find: binomial theorem; binomial expansion | in: fields combinatorics trig nat
- Bouton's theorem | find: Theorem (Bouton, 1901); Bouton | in: games | also: Nim
- British flag theorem | find: British flag theorem | in: geometry
- Brouwer's fixed point theorem | find: Brouwer's fixed point theorem; Brouwer | in: topology games calculus | def: topology | max: 4
  - in one dimension | find: fixed point theorem | in: calculus
  - Nash's theorem from | find: Brouwer | in: games
- Brouwer, L. E. J. | see: Brouwer's fixed point theorem
- `by_contra` | find: `by_contra`

## C

- `calc` | find: `calc`; Calculations | in: reals introduction | def: reals
- calculus, fundamental theorem of | see: fundamental theorem of calculus
- Cantor's diagonal argument | find: Cantor's diagonal; diagonal argument; Side by side with Cantor | in: functions computation | max: 3
- Cantor's theorem | find: Cantor's theorem | in: functions settheory computation sets | def: functions | max: 4
- Cantor, Georg | find: /\bCantor\b(?![–-])/ | in: functions settheory topology computation | max: 3
- Cantor–Bendixson theorem | find: Cantor–Bendixson | in: topology
- Cantor–Schröder–Bernstein theorem | find: Cantor–Schröder–Bernstein | in: functions settheory games introduction | def: settheory
- cardinality | find: cardinality | in: functions settheory combinatorics | max: 4
  - of a finite set | find: cardinality; has n elements | in: combinatorics
- cardinal numbers | find: cardinal | in: settheory | max: 2
- Cardano's formula | find: Cardano | in: complex
- Cauchy's integral formula | find: Cauchy's integral formula; Cauchy's formula | in: complex
- Cauchy's theorem | find: Cauchy's theorem | in: complex | def: complex
- Cauchy–Schwarz inequality | find: Cauchy–Schwarz | in: linear geometry introduction | def: linear
- Cayley–Hamilton theorem | find: Cayley–Hamilton | in: linear
- `cc` | find: `cc`
- centroid | find: centroid; medians; `Centroid`; `centroid.concurrency` | in: geometry
- chain rule | find: chain rule | in: calculus infinitesimals
- checkers, independent | find: independent checker; checker | in: foundations introduction | def: foundations | max: 4 | also: kernel, trusted
- Chinese remainder theorem | find: Chinese remainder theorem | in: numbers
- Choice, axiom of | find: Choice; axiom of choice | max: 6 | def: foundations | also: Zorn's lemma; well-ordering theorem; axiom audit; global choice
  - bases and | find: Choice | in: linear
  - in Brouwer's theorem | find: Choice | in: topology | max: 2
  - in calculus | find: Choice | in: calculus | max: 1
  - in combinatorics | find: Where Choice enters; Choice | in: combinatorics | max: 1
  - in games | find: Choice | in: games | max: 2
  - in geometry | find: Where Choice stands | in: geometry
  - in logic | find: Where Choice enters | in: logic
  - in the theory of computation | find: Where Choice stands | in: computation
  - in trigonometry | find: Where Choice stands | in: trig
  - ultrafilters and | find: Choice | in: logic fields | max: 2
  - Zorn's lemma and | find: Zorn's lemma | in: settheory | max: 1
- circle, unit | see: unit circle
- circumcentre | find: circumcentre; circumcenter | in: geometry
- `class` | find: `class` | in: introduction settheory foundations
- class, proper | see: proper class
- closed set | find: closed set; closed | in: topology | max: 2
- closure (topology) | find: closure | in: topology | max: 2
- `compute` | find: `compute` | def: numbers
- compactness (topology) | find: compact; Compactness | in: topology calculus complex | def: topology | also: Heine–Borel theorem
- compactness theorem (logic) | find: compactness; Compactness | in: logic | def: logic
- complex numbers | find: complex numbers; The plane as a field | in: reals complex trig | max: 3
- complex derivative | find: complex derivative; Complex derivatives | in: complex | also: holomorphic function
- composition of functions | find: composition; Composition; composite | in: sets | def: sets
- configuration (of a machine) | find: configuration | in: computation
- congruence | find: congruence | in: numbers
- connectedness | find: connected; Connectedness | in: topology complex | def: topology
- conservative extension | find: conservative extension; conservative | in: foundations introduction | def: foundations
- constructible numbers | find: constructible number; constructible | in: geometry
- continuity | find: continuous; continuity | in: calculus topology infinitesimals | max: 4 | def: calculus
  - by infinitesimals | find: continuity; continuous | in: infinitesimals | max: 1
  - by preimages | find: continuity; Continuity | in: topology | max: 1
- `constructor` | find: `constructor`
- contradiction, proof by | find: by contradiction; `by_contra` | max: 2
- coset | find: coset | in: groups library | def: groups
- cosines, law of | see: law of cosines
- countable set | find: countable | in: functions logic topology | def: functions | also: uncountable set
- Cramer's rule | find: Cramer | in: linear geometry
- cube, doubling the | see: doubling the cube
- cumulative hierarchy | find: cumulative hierarchy; The cumulative hierarchy | in: settheory introduction | def: settheory | also: rank (of a set)
- Cumulus | find: Cumulus | in: introduction library statements | max: 3 | also: library search

## D

- d'Alembert's lemma | find: Alembert | in: complex
- `datatype` | find: `datatype`; Defining your own datatypes | in: nat foundations | def: nat
- dcpo | find: dcpo | in: computation
- Dedekind cut | find: Dedekind cut | in: int reals trig
- `def` | find: `def` | in: trig foundations
- `defchoose` | find: `defchoose`
- `defgraph` | find: `defgraph`
- `defimage` | find: `defimage`
- definitions, as conservative extensions | find: Definitions extend the theory | in: foundations
- `defthm` | find: `defthm`
- `defunique` | find: `defunique` | max: 4
- dense linear order | find: dense linear order; DLO | in: logic
- density of the rationals | find: The rationals are dense; dense | in: int
- derangement | find: derangement | in: combinatorics
- derivative | find: derivative | in: calculus | def: calculus | max: 3 | also: complex derivative; differentiation rules
  - as a standard part | find: The derivative as a standard part | in: infinitesimals
  - of sine and cosine | find: Derivatives | in: trig
- derived set | find: derived set | in: topology
- determinacy | find: determined; determinacy | in: games
- determinant | find: determinant; Determinants | in: linear | def: linear
  - of a product | find: The product theorem | in: linear
- diagonal argument | see: Cantor's diagonal argument
- differentiation rules | find: product rule; chain rule; The rules of differentiation | in: calculus infinitesimals | max: 3
- dimension | find: dimension | in: linear | def: linear
- divisibility | find: Divisibility; divides | in: numbers
- division by zero | find: Division by zero; division by zero | in: int reals
- domain theory | find: Domain theory; dcpo | in: computation | max: 2
- doubling the cube | find: doubling the cube; Doubling the cube | in: geometry

## E

- e^{iπ} = −1 | find: /e\^\{iπ\}|Euler's identity/ | in: trig
- elementary embedding | find: elementary embedding | in: logic library
- elementary equivalence | find: elementary equivalence; elementarily equivalent; Elementary equivalence | in: logic library | def: logic
- elementary substructure | find: elementary substructure | in: logic library
- empty set | find: empty set | in: sets settheory foundations | max: 3
- equality | find: Equality by extensionality | in: sets
- equilibrium, Nash | find: equilibrium; equilibria | in: games | def: games | also: Nash's theorem
  - mixed | find: mixed equilibri; Mixed strategies | in: games
  - pure | find: pure equilibri; pure | in: games | max: 1
- equipotent sets | find: equipotent | in: combinatorics functions settheory
- Euclid's lemma | find: Euclid's lemma | in: numbers
- Euclid's theorem (infinitude of primes) | find: Euclid's theorem; infinitely many primes; Infinitude of primes | in: geometry nat numbers introduction
- Euclid's algorithm | find: Euclid's algorithm | in: numbers
- Euclid | find: Euclid | in: geometry nat numbers | max: 2
- Euler line | find: Euler line; Euler's line | in: geometry
- Euler's formula | find: Euler's formula | in: trig complex
- Euler, Leonhard | find: /\bEuler\b/ | in: combinatorics complex trig geometry | max: 3
- `exact` | find: `exact` | in: statements sets | def: statements
- `exact?` | find: `exact?` | max: 4 | def: library | also: library search
- exchange lemma | find: exchange lemma | in: linear
- exponential function | find: exponential | in: trig complex | def: trig
- `ext` | find: `ext`
- extensionality | find: extensionality; Extensionality | in: sets foundations | def: sets

## F

- families of sets | find: Families of sets; family | in: sets | max: 2
- Fermat's little theorem | find: Fermat's little theorem; Fermat and Wilson; Fermat | in: numbers | max: 2
- Fermat's theorem (extreme values) | find: Fermat | in: calculus
- `field` (tactic) | find: `field` | in: statements int reals calculus | def: reals
- field | find: field | in: groups fields linear | def: groups | max: 3
  - finite | see: finite field
  - ordered | find: ordered field | in: reals infinitesimals
  - real closed | see: real closed field
- `field_simp` | find: `field_simp`
- finite field | find: finite field; fields with pⁿ elements | in: fields | def: fields
- finite set | find: finite set; finite | in: combinatorics | def: combinatorics | max: 2
- first isomorphism theorem | find: first isomorphism theorem | in: groups introduction | def: groups
- Fitch-style proof | find: Fitch | in: introduction foundations
- fixed point | find: fixed point | in: computation calculus topology games | max: 4 | also: Brouwer's fixed point theorem; Knaster–Tarski theorem; least fixed point
- Foundation, axiom of | find: Foundation; foundation | in: settheory foundations | def: foundations
- foundations of Grace17 | find: Foundations; foundation | in: introduction foundations | max: 3 | also: ZF; ZFC; ZFG
- Frobenius map | find: Frobenius | in: fields
- function | find: Functions are sets of pairs; function | in: sets | def: sets | max: 2
  - as a set of pairs | find: Functions are sets of pairs | in: sets
  - composition of | see: composition of functions
  - injective | see: injection
  - surjective | see: surjection
- fundamental theorem of algebra | find: fundamental theorem of algebra | in: complex reals introduction | def: complex
- fundamental theorem of arithmetic | find: fundamental theorem of arithmetic; unique factorization | in: numbers
- fundamental theorem of calculus | find: fundamental theorem of calculus | in: calculus infinitesimals introduction | def: calculus

## G

- G17C compiled module | find: G17C | in: foundations
- G17M proof tape | find: G17M; proof tape | in: foundations introduction | def: foundations
- Gale–Stewart theorem | find: Gale–Stewart | in: games computation | def: games
- games | find: game | in: games | def: games | max: 2
  - infinite | find: Infinite games; infinite game | in: games
  - of perfect information | find: perfect information | in: games
  - open | find: open game; open | in: games | max: 1
  - strategic | find: strategic game; Strategic games | in: games
  - undetermined | find: A game that no one wins; undetermined | in: games
- Gamma function | find: Gamma function; Gamma; Γ | in: complex | def: complex
- gcd | see: greatest common divisor
- geometry, analytic | see: analytic geometry
- global choice | find: global choice; Global Choice; globalChoice | in: foundations introduction settheory | def: foundations | also: ZFG
- glossary | find: Glossary | in: library
- goal | find: goal | in: statements | def: statements | max: 3
- Gödel, Kurt | find: Gödel | max: 2
- Goursat's lemma | find: Goursat | in: complex
- Gram–Schmidt process | find: Gram–Schmidt | in: linear
- graph (combinatorics) | find: graph; Graphs as sets | in: combinatorics | max: 2
- greatest common divisor | find: greatest common divisor; gcd | in: numbers
- Grothendieck, Alexander | see: Ax–Grothendieck theorem
- group | find: group | in: groups | def: groups | max: 2
  - quotient | see: quotient group
- `group_simp` | find: `group_simp`
- Grundy value | find: Grundy | in: games

## H

- halting problem | find: halting problem; halts; Machines and the halting problem | in: computation
- Hartogs's theorem | find: Hartogs | in: settheory topology introduction | def: settheory
- Hausdorff space | find: Hausdorff | in: topology
- `have` | find: `have` | max: 3
- Heine–Borel theorem | find: Heine–Borel | in: topology
- Heine–Cantor theorem | find: Heine–Cantor | in: calculus
- Heron's formula | find: Heron | in: geometry
- holomorphic function | find: holomorphic | in: complex | def: complex
  - is analytic | find: The miracle: holomorphic functions are analytic; analytic | in: complex
- homomorphism | find: homomorphism | in: groups | def: groups
- hyperreal numbers | find: hyperreal | in: infinitesimals | def: infinitesimals | also: infinitesimal; standard part
- hypothesis | find: hypothesis; hypotheses | in: statements | def: statements | max: 2
  - section | find: section hypothesis; Section hypothesis | in: library linear groups fields

## I

- ideal | find: ideal | in: groups | def: groups
  - maximal | find: maximal ideal; maximal | in: groups fields settheory
- identity theorem | find: identity theorem | in: complex
- images and preimages | find: image; preimage | in: functions | def: functions
- inclusion (of sets) | find: Inclusion; inclusion | in: sets statements | def: sets
- inclusion–exclusion | find: inclusion–exclusion; Inclusion and exclusion | in: combinatorics
- independence, linear | find: linear independence; independent | in: linear
- indifference principle | find: indifference principle | in: games
- `induction` | find: `induction`; `induct` | def: nat
- induction | find: induction | in: nat | def: nat | also: strong induction; transfinite recursion
  - on a datatype | find: induction | in: nat | max: 1
  - strong | see: strong induction
- infinitesimal | find: infinitesimal | in: infinitesimals | def: infinitesimals
- infinite sum theorem | find: infinite sum theorem; The integral as an infinite sum | in: infinitesimals
- injection | find: injection; injective; Injections | in: sets functions settheory | def: sets
- inner product | find: inner product; Inner products | in: linear
- `instance` | find: `instance`
- integers | find: integer | in: int | def: int | max: 2
- integral, Riemann | see: Riemann integral
- intermediate value theorem | find: intermediate value theorem; The intermediate value theorem | in: calculus topology | def: calculus
- `intro` | find: `intro`
- `intros` | find: `intros`
- isomorphism theorem | see: first isomorphism theorem

## K

- Keisler, H. Jerome | find: Keisler | in: infinitesimals | max: 2
- kernel (of a homomorphism) | find: kernel | in: groups linear | def: groups
- kernel, trusted | find: trusted kernel; kernel; The trusted base | in: foundations introduction | def: foundations | also: checkers, independent
- Kleene's fixed point theorem | find: Kleene | in: computation
- Knaster–Tarski theorem | find: Knaster–Tarski | in: computation games | def: computation
- Königsberg, bridges of | find: Königsberg | in: combinatorics
- Kuhn's lemma | find: Kuhn | in: topology games | def: topology
- Kuratowski pair | find: Kuratowski | in: foundations

## L

- Lagrange's theorem | find: Lagrange's theorem; Lagrange | in: groups library introduction | def: groups
- lambda | find: lambda; Lambdas | in: sets limits statements foundations | def: sets
- large cardinals | find: large cardinal; Large cardinals as hypotheses | in: foundations library
- lattice | find: lattice | in: computation
- law of cosines | find: law of cosines | in: trig
- least fixed point | find: least fixed point | in: computation | def: computation
- `left` | find: `left`
- L'Hôpital's rule | find: Hôpital | in: calculus
- library | see: Cumulus
- library search | find: library search; Searching the library; Search | in: library statements limits reals introduction | def: library | also: `exact?`; `apply?`; `rw?`
- limit (of a sequence) | find: limit; The definition of a limit | in: limits | def: limits | max: 3
  - by infinitesimals | find: Limits and continuity, side by side | in: infinitesimals
  - of a sum | find: The limit of a sum | in: limits
  - uniqueness of | find: Limits are unique | in: limits
- limited and unlimited numbers | find: limited; unlimited | in: infinitesimals | def: infinitesimals
- `linarith` | find: `linarith` | def: reals | max: 4
- `linear_combination` | find: `linear_combination` | def: geometry
- linear inequalities | find: Linear inequalities | in: reals
- linear map | find: linear map | in: linear
- Liouville's theorem | find: Liouville | in: complex
- locally finite field | find: locally finite | in: fields
- Łoś's theorem | find: /Łoś(?!–)/ | in: logic fields infinitesimals library | def: logic
- Löwenheim–Skolem theorem | find: Löwenheim–Skolem | in: logic library

## M

- machine | see: Turing machine
- Matching Pennies | find: Matching Pennies | in: games
- matrix | find: matrix; matrices | in: linear | def: linear
- maximum modulus principle | find: maximum modulus principle | in: complex
- mean value theorem | find: mean value theorem; Mean value | in: calculus | def: calculus
- `measure` | find: `measure`; measure | in: statements computation | def: computation
- metric space | find: metric space; metric | in: topology
- mex | find: mex | in: games
- minimum and maximum | find: Minimum and maximum; minimum | in: reals | max: 1
- mixed strategy | find: mixed strategy; mixed strategies | in: games
- model | find: model | in: logic | def: logic | max: 2
  - nonstandard | see: nonstandard model of arithmetic
- module (algebra) | find: module | in: linear | def: linear
- module (Grace17) | find: `module`; module | in: statements library | max: 2
- Muchnik, Albert | find: Muchnik | in: fields

## N

- Nash's theorem | find: Nash's theorem; Theorem (Nash, 1951) | in: games topology introduction | def: games
- Nash's map | find: Nash's map | in: games
- Nash, John | find: Nash | in: games topology | max: 2
- natural deduction | find: natural deduction | in: introduction foundations
- natural numbers | find: natural number | in: nat | def: nat | max: 2
  - as von Neumann ordinals | find: von Neumann | in: nat int introduction settheory | max: 2
- Nim | find: Nim | in: games
- `nlinarith` | find: `nlinarith` | def: reals
- `noncomputable` | find: `noncomputable`
- nonstandard analysis | see: infinitesimal
- nonstandard model of arithmetic | find: nonstandard model; A nonstandard model of arithmetic | in: logic
- normal subgroup | find: normal subgroup; normal | in: groups
- NP | find: NP | in: computation
- numerals | find: Numerals; numeral | in: int library | def: int

## O

- `obtain` | find: `obtain` | max: 3
- `omega` | find: `omega`
- open set | find: open set; open | in: topology | def: topology | max: 2
- ordinal | find: ordinal | in: settheory computation | def: settheory | max: 4 | also: cumulative hierarchy; transfinite recursion
  - arithmetic | find: ordinal arithmetic; ordinal addition | in: settheory
  - as a termination measure | find: Why the measure is an ordinal | in: computation
  - von Neumann | find: The von Neumann ordinals | in: settheory
- orthocentre | find: orthocentre; orthocenter | in: geometry
- orthogonal projection | find: orthogonal projection; projection | in: linear

## P

- P and NP | find: A little complexity; NP | in: computation
- pair, ordered | find: ordered pair; pair | in: sets foundations | max: 2
- partial functions | find: partial function | in: computation
- Pascal's rule | find: Pascal | in: combinatorics
- perfect set | find: perfect set; perfect | in: topology
- pi (π) | find: /\bπ\b/ | in: trig | def: trig | max: 3
- pigeonhole principle | find: pigeonhole | in: combinatorics fields | def: combinatorics
- polynomial time | find: polynomial time; polynomial-time; Polynomial time | in: computation
- `positivity` | find: `positivity`
- power series | find: power series | in: complex trig
- power set | find: power set; Power sets | in: sets functions | def: sets
- `predicate` | find: `predicate`
- prime numbers | find: prime; Primes | in: nat numbers | def: nat | max: 3
  - infinitely many | see: Euclid's theorem (infinitude of primes)
- primitive recursion | find: primitive recursive; Primitive recursion | in: computation
- Prisoner's Dilemma | find: Prisoner's Dilemma | in: games
- `private` | find: `private` | def: functions
- product rule | find: product rule | in: calculus infinitesimals
- profile (foundation) | find: profile; Profiles | in: foundations introduction | def: foundations
- profile (game) | find: profile | in: games | max: 1
- `proof` | find: `proof`
- proof tape | see: G17M proof tape
- proper class | find: proper class; `class` | in: introduction settheory | max: 2
- pseudofinite field | find: pseudofinite | in: fields
- Pythagoras's theorem | find: Pythagoras; pythagorean | in: geometry trig linear
- Pythagorean identity | find: Pythagorean identity | in: trig

## Q

- quotient group | find: quotient group; Quotients and the first isomorphism theorem | in: groups
- quotient ring | find: quotient ring; Quotient rings | in: groups

## R

- Ramsey's theorem | find: Ramsey | in: combinatorics
  - infinite | find: infinite Ramsey; Ramsey | in: combinatorics | max: 1
- rank (of a set) | find: rank | in: settheory | def: settheory
- rational numbers | find: rational | in: int | max: 2
  - are dense | see: density of the rationals
- real closed field | find: real closed | in: infinitesimals geometry introduction | def: infinitesimals
- real numbers | find: real numbers; ℝ | in: reals | max: 2
- recursion | see: transfinite recursion; primitive recursion
  - termination of | find: Recursion and termination; termination | in: computation statements
- reduction (complexity) | find: reduce; Reductions | in: computation
- `refine` | find: `refine`
- Replacement, axiom schema of | find: Replacement | in: foundations sets settheory nat | def: foundations
- `requires` | find: `requires` | def: statements
- `rfl` | find: `rfl`
- Riemann integral | find: Riemann integral; Riemann | in: calculus infinitesimals | def: calculus
- ring | find: ring | in: groups | def: groups | max: 2
  - quotient | see: quotient ring
- `ring` | find: `ring` | def: int | max: 4
- Rolle's theorem | find: Rolle | in: calculus trig
- `rw` | find: `rw` | max: 3
- `rw?` | find: `rw?` | also: library search
- `rwa` | find: `rwa`

## S

- satisfaction | find: satisfaction; Satisfaction | in: logic
- Schröder–Bernstein theorem | see: Cantor–Schröder–Bernstein theorem
- Scott continuous | find: Scott continuous | in: computation
- `section` | find: `section` | def: library
- sentence | find: sentence | in: logic | def: logic
- Separation, axiom schema of | find: Separation | in: foundations | def: foundations
- sequence | find: sequence | in: limits | def: limits | max: 2
- `set.choice` | find: `set.choice` | also: Choice, axiom of
- `shows` | find: `shows` | def: statements
- signature | find: signature | in: logic | def: logic
- `simp` | find: `simp` | max: 3
- sine and cosine | find: sine; cosine; Sine and cosine | in: trig | def: trig
  - derivatives of | find: Derivatives | in: trig
  - zeros of | find: zeros of the sine; Periodicity and the zeros of the sine | in: trig
- Skolem's paradox | find: Skolem's paradox | in: logic
- soft type | find: soft type; Soft types | in: sets statements introduction library | def: sets
- `sorry` | find: `sorry` | def: statements
- span | find: span | in: linear
- splitting field | find: splitting field; Splitting fields | in: fields
- square root | find: square root; Square roots | in: reals | def: reals
- standard part | find: standard part; The standard part | in: infinitesimals | def: infinitesimals
- Steinitz's theorem | find: Steinitz | in: fields
- straightedge and compass | find: straightedge and compass; Straightedge and compass | in: geometry
- strategy | find: strategy; strategies | in: games | max: 2
  - mixed | see: mixed strategy
- strong induction | find: strong induction; Strong induction | in: nat | def: nat
- `structure` | find: `structure`; Structures | in: nat foundations | def: nat
- structure (model theory) | find: structure | in: logic | def: logic
- subgroup | find: subgroup | in: groups | def: groups
  - normal | see: normal subgroup
- subspace | find: subspace; submodule | in: linear
- sums | find: Sums; bigSum; ∑ | in: nat | def: nat | max: 2
- surjection | find: surjection; surjective; Surjections | in: sets functions | def: sets
- synthetic geometry | find: synthetic | in: geometry

## T

- tactics | find: tactic | in: statements foundations | max: 3
  - untrusted | find: Tactics are untrusted | in: foundations
- Tarski, Alfred | find: Tarski | in: logic geometry computation | max: 3
- Tarski–Vaught test | find: Tarski–Vaught | in: logic library
- Taylor's theorem | find: Taylor | in: calculus trig | def: calculus
- Thales's theorem | find: Thales | in: geometry
- `theorem` | find: `theorem` | in: statements library | def: statements
- termination | find: termination; `termination_by` | in: statements computation | def: computation
- topology | find: topology | in: topology | def: topology | max: 2
- transfer principle | find: transfer | in: infinitesimals
- transfinite recursion | find: transfinite recursion; Transfinite recursion | in: settheory topology introduction | def: settheory
- transitive set | find: transitive | in: settheory | def: settheory
- trisecting the angle | find: /[Tt]risect/ | in: geometry
- true arithmetic | find: true arithmetic; True arithmetic | in: logic
- Turing machine | find: machine; Turing | in: computation | def: computation
- Turing, Alan | find: Turing | in: computation | max: 2
- `typecheck` | find: `typecheck` | def: sets

## U

- ultrafilter | find: ultrafilter | in: logic library settheory fields | def: logic
- ultrapower | find: ultrapower | in: logic library infinitesimals
- ultraproduct | find: ultraproduct | in: logic fields library | def: logic
- uncountable set | find: uncountable | in: functions topology | def: functions
- `unfold` | find: `unfold`
- union | find: union; Unions and cases | in: sets | def: sets
- unique factorization | see: fundamental theorem of arithmetic
- unit circle | find: unit circle; The unit circle | in: trig

## V

- Vandermonde's identity | find: Vandermonde | in: combinatorics
- vector space | find: vector space | in: linear | def: linear
- von Neumann ordinals | see: ordinal

## W

- well-ordering theorem | find: well-ordering theorem; well-order | in: settheory | def: settheory | also: Zorn's lemma; Choice, axiom of
- `where` | find: `where`
- Wilson's theorem | find: Wilson | in: numbers
- `witness` | find: `witness`
- `with` | see: `at` and `with`
- Wu's method | find: Wu's method; Wu | in: geometry
- `wu` | find: `wu` | also: Wu's method
- Wu, Wen-Tsün | find: Wen-Tsün | in: geometry

## Z

- Zermelo's theorem (games) | find: Theorem (Zermelo); Zermelo's theorem | in: games
- Zermelo, Ernst | find: Zermelo | max: 3
- ZF | find: /\bZF\b/ | in: foundations introduction settheory linear | def: foundations | max: 4 | also: ZFC; ZFG
- ZFC | find: /\bZFC\b/ | in: foundations introduction settheory | def: foundations
- ZFG | find: /\bZFG\b/ | in: foundations introduction settheory | def: foundations | also: global choice
- Zorn's lemma | find: Zorn's lemma; Zorn | in: settheory linear groups fields logic introduction | def: settheory | max: 4 | also: Choice, axiom of; well-ordering theorem

## More

- ACL2 | find: ACL2 | in: introduction statements | def: statements
- AI and proof | find: /\bAI\b/; agents | in: introduction | max: 2
- antiderivative | find: antiderivative; primitive | in: calculus infinitesimals complex | max: 3
- Archimedean property | find: Archimedean | in: limits infinitesimals | def: limits
- Archimedes | find: Archimedes | in: calculus
- best response | find: best response | in: games
- Blass, Andreas | find: Blass | in: linear
- Cauchy, Augustin-Louis | find: /\bCauchy\b(?!['’]s|–)/ | in: calculus complex infinitesimals trig | max: 2
- Cauchy–Riemann equations | find: Cauchy–Riemann | in: complex
- characteristic zero | find: characteristic 0; characteristic zero; ACF0 | in: fields
- classical logic | find: classical logic; Classical logic | in: foundations library | def: foundations
- collinear points | find: collinear | in: geometry
- colouring | find: colour; coloring | in: combinatorics | max: 2
- comparison with Lean, Isabelle and ACL2 | find: Coming from Lean, Isabelle or ACL2 | in: statements
- countably categorical | find: categorical in ℵ₀; categorical | in: logic library | def: logic
- cube root | find: cube root | in: complex
- declaration | find: declaration | in: library | def: library
- Dedekind, Richard | find: Dedekind | in: int reals trig | max: 2
- degree of a vertex | find: degree | in: combinatorics
- disk | find: disk | in: complex | max: 2
- dominance (of cardinality) | find: /dominat\w*/; ≼ | in: functions settheory | def: functions
- double counting | find: double counting; /count(ing|s)? .{0,20}two ways/ | in: combinatorics
- element order | find: order of an element; `elementOrder` | in: groups
- embedding of number systems | find: Where the numbers live; embedding | in: int library | def: int
- entire function | find: entire | in: complex | max: 2
- environment event | find: environment event | in: foundations
- epsilon–delta | find: ε–δ; ε and δ | in: calculus topology infinitesimals complex | def: calculus
- epsilon–N definition of a limit | find: ε–N | in: limits infinitesimals | def: limits
- Erdős, Paul | find: Erdős | in: combinatorics introduction | max: 2
- expected payoff | find: expected payoff | in: games
- extreme value theorem | find: extreme value; Extreme values | in: calculus trig
- factorial | find: factorial | in: computation | max: 2
- first-order logic | find: first-order | in: foundations logic introduction | max: 3 | def: foundations
- formulas as sets | find: Terms and formulas as data; formula | in: logic | max: 2
- free variable | find: free variable | in: logic foundations
- freshman's dream | find: freshman | in: fields
- Gauss, Carl Friedrich | find: Gauss | in: complex nat geometry | max: 2
- Gentzen, Gerhard | find: Gentzen | in: introduction foundations
- guard | find: guard | in: library linear groups foundations | max: 2
- Hausdorff's paradox | find: Hausdorff's paradox | in: introduction
- hypernatural numbers | find: hypernatural | in: infinitesimals library | def: infinitesimals
- hyperfinite sum | find: hyperfinite | in: infinitesimals
- implicit argument | find: implicit argument | in: library
- increment theorem | find: increment | in: infinitesimals | max: 2
- Infinity, axiom of | find: Infinity | in: foundations nat | def: foundations
- Isabelle | find: Isabelle | in: introduction statements | def: statements
- isomorphism | find: isomorphism | in: groups logic | max: 2
- Lean | find: Lean | in: introduction statements | def: statements
- Leibniz, Gottfried Wilhelm | find: Leibniz | in: infinitesimals linear
- lexicographic order | find: lexicographic; lexicographically | in: computation games
- linear combination | find: linear combination | in: linear complex
- logarithm, complex | find: logarithm | in: complex
- Łoś–Vaught test | find: Łoś–Vaught | in: logic library | def: logic
- Metamath | find: Metamath | in: introduction
- midpoint | find: midpoint | in: geometry
- Mizar | find: Mizar | in: introduction
- Muchnik's method | find: Muchnik method; Muchnik | in: fields | also: quantifier elimination
- multiplicity of a root | find: /multiplicit\w*/ | in: fields complex
- non-Archimedean field | find: non-Archimedean | in: infinitesimals
- non-degeneracy conditions | find: non-degeneracy | in: geometry
- nonprincipal ultrafilter | find: nonprincipal | in: logic settheory fields infinitesimals library | def: logic
- OCaml, Python and Rust checkers | find: OCaml; Python; Rust | in: foundations introduction | def: foundations | max: 2
- order (of reals and integers) | find: Order; order | in: int | max: 1
- Pairing, axiom of | find: Pairing | in: foundations
- payoff | find: payoff | in: games
- periodicity (of sine and cosine) | find: periodic; Periodicity | in: trig
- permutation | find: permutation | in: linear combinatorics
- polymatrix game | find: polymatrix | in: games
- Power set, axiom of | find: /Power [Ss]et/ | in: foundations
- prime field | find: prime field; 𝔽ₚ | in: fields
- primitive (complex analysis) | find: primitive | in: complex
- product of simplices | find: product of simplices; simplex product | in: games
- programs as sets | find: Programs as sets; program | in: computation
- quantifier elimination | find: quantifier elimination | in: fields | also: Muchnik's method
- quasi-strategy | find: /quasi-strateg\w*/ | in: games
- rational roots test | find: Rational roots | in: geometry
- reciprocals tend to zero | find: The reciprocals tend to zero | in: limits
- reflection formula | find: reflection formula | in: complex
- Riemann sum | find: Riemann sum | in: calculus infinitesimals
- Riemann, Bernhard | see: Riemann integral; Riemann sum
- Robinson, Abraham | find: Robinson | in: infinitesimals
- root diagram | find: root diagram | in: fields
- simplex | find: simplex; simplices | in: games topology | max: 3
- Skolem hull | find: Skolem hull | in: logic library
- Skolem, Thoralf | find: Skolem | in: logic | max: 2
- soundness | find: soundness; sound | in: foundations | max: 2
- Sperner's lemma | find: Sperner | in: topology
- successor | find: successor; `next` | in: settheory sets nat | max: 2
- Swierczkowski's argument | find: Swierczkowski | in: introduction
- `synthesize` | find: `synthesize`
- Szekeres, George | find: Szekeres | in: combinatorics
- tagged partition | find: tagged; δ-fine | in: calculus | def: calculus
- Tau (soft-type engine) | find: Tau | in: sets
- theory (model theory) | find: theory; theories | in: logic | def: logic | max: 2
- Top 100 theorems | find: Top 100 | in: introduction geometry | max: 2
- towers of fields | find: Towers; tower | in: geometry
- `transfer` | find: `transfer`
- triangle inequality | find: triangle inequality | in: int reals limits geometry topology | max: 4
- uniform continuity | find: uniformly continuous; Heine–Cantor | in: calculus
- Union, axiom of | find: Union | in: foundations
- universe of sets | find: universe of sets; universe | in: introduction settheory | max: 2
- von Neumann, John | find: von Neumann | in: settheory nat int games introduction | max: 3
- Wallis product | find: Wallis | in: complex
- Weierstrass, Karl | find: Weierstrass | in: complex infinitesimals topology | max: 2
- well-founded relation | find: well-founded | in: computation foundations games settheory
- Woodin, W. Hugh | find: Woodin | in: games
- Zermelo–Fraenkel set theory | see: ZF
- ω (first infinite ordinal) | find: ω | in: settheory computation | max: 2
- ℵ₀ | find: ℵ₀ | in: logic games library | max: 2
