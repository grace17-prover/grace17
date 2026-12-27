# The Generalized Riemann Hypothesis for Dirichlet L-functions: blueprint

Every zero of a Dirichlet L-function in the critical strip lies on the
line re s = 1/2; in particular the Riemann Hypothesis. This blueprint plans
a native formalization in Cumulus, checked by the Grace17 kernel from the
axioms of ZFC, with a certificate the independent checkers replay. It
follows a Lean 4 proof, ported rather than translated: the Lean text is a
guide to the mathematics and to the order of the work, and every
definition and proof is written in Grace17.

As with the other blueprints, each module states its definitions in final
form and its theorems in full, admitted with `sorry` until proved; the
import graph is the dependency graph of the proof; and a module whose last
admission goes is promoted into Cumulus under the home named in its
header. The module root is `blueprints/`; the modules are `GRH.*`.

```sh
npm run blueprint:status    # theorems per module, proved and admitted
```

## The source

The proof is Levent Alpöge's, written in Lean 4 with Claude, in the compact
edition of `lsernau/grh-lean` (directory `grh-compact`, commit `72fead1`,
Apache License 2.0), built on Mathlib at commit `56a00585`. That project
reports that its five theorems compile and replay in Lean's kernel using
only `propext`, `Classical.choice`, and `Quot.sound`, and that the proof
has been machine-checked only: no mathematician has read it through and
no paper accompanies it. A check by a second kernel from different
foundations is one reason to port it; the port is also where a reader
meets the argument one checked step at a time.

What the port faithfully states is the subject of [layer 1](#layer-1-the-statements);
what it proves follows `src/Lib` (background, about 51,000 lines of code)
and `src/New` (the argument, about 25,000), read in the order of
`GUIDE.md` in the source.

## Size

A static measurement of the source against Mathlib at the pinned commit
(identifiers resolved by name; spot checks put the matching at about 95%):

| quantity | size |
|---|---|
| the proof | 76,000 lines of code in 794 files, about 12,000 declarations |
| Mathlib declarations it uses directly | 13,000–15,000 |
| Mathlib it needs, declaration-level closure | about 250,000–400,000 lines |
| what the statements alone need | about 300 definitions; 10,000–60,000 lines with the facts they rest on |

The areas the closure falls in, largest first: commutative algebra, general
algebra, analysis, measure theory, topology, number theory, linear algebra,
category theory, algebraic geometry. Cumulus has real analysis through
Riemann integration and Taylor's theorem, algebra through polynomial rings
and quotients, metric and general topology, and cardinals; it has no
exponential, logarithm, or trigonometric function yet, no complex
differentiation, and no measure theory.

## Universes and large cardinals

All of `src/New` uses ordinary sets only. The Lean proof relies on universe
levels in one region, the functor-of-points étale and Hodge cohomology of
`src/Lib/Cohomology`, `src/Lib/PadicComparison`, and parts of
`src/Lib/General`, where spaces are functors on the category of all rings
and Ext groups live a level higher. Schemes in `src/Lib/Shimura` are used at
the lowest level.

The port needs no large cardinal: the region is written over a set of rings
that ZFC proves exists, as [Universes](#universes) below describes. The
certificate of GRH is meant to be a certificate from ZFC alone, and the
axiom audit (`docs/axiom-audit.md`) would show any reliance on a large
cardinal hypothesis all the way to the main theorems.

## Plan

The work proceeds in layers, each a set of blueprint modules that check as
they stand. A layer's statements are written, and reviewed for
faithfulness, before its proofs. Statements are then frozen: a module's
proofs may go ahead against the admitted statements of the modules it
imports, a change to another module's statement is an explicit request to
its owner, and promotion into Cumulus follows the import order.

1. **The statements** (complete; see [Layer 1](#layer-1-the-statements)).
2. **Analysis and general foundations**, in four independent tracks:
   A, linear algebra (modules, bases and dimension, duals, tensor products,
   exterior powers; matrices, determinants, GLₙ, SLₙ, unitary and
   symplectic groups, spectral facts); B, topology and analysis (filters and
   limits, compactness, topological groups, unconditional sums; normed,
   Banach and inner-product spaces; derivatives in several variables,
   analyticity, special functions); C, measure (σ-algebras, Lebesgue measure
   on ℝⁿ, the integral of nonnegative and of complex- and Banach-valued
   functions, dominated convergence, Fubini, change of variables; Haar
   measure; Fourier analysis on finite abelian groups, ℝⁿ and the torus);
   D, the L-series facts the proof uses about ζ and L(s, χ) (Euler
   products, nonvanishing on re s = 1, the von Mangoldt series, completed
   L-functions), proved for Layer 1's definitions.
3. **Algebra and number theory**, beside Layer 2: commutative algebra
   (ideals, local rings, finiteness, integral closure, DVRs, completions,
   flat and étale algebras), polynomials and power series, Galois theory and
   finite fields, cyclotomic fields and multiplicative characters, number
   fields (rings of integers, Dedekind domains, discriminants, places, CM
   fields, adeles), p-adic numbers, valuations, ℂ_p, Witt vectors and tilts,
   representations; and, for the cohomology region and Shimura varieties
   only, categories, abelian categories, Ext, and schemes.
4. **`src/Lib`.** Its folders import one another in cycles, so it is ported
   not by folder but in 83 module groups, each a set of source files whose
   imports form no cycle, built in stages S1 to S4 of the source's import
   order.
5. **`src/New`, the argument**, in 49 groups: `Main` and `Endgame` stated
   first, then the definitions (`Data`, `Seesaw.IndexTypes`,
   `Trace.GoodIdempotent`), then the groups serving the three main theorems
   A (short forms), B (enough forms), and C (integral forms are long), and
   the main inequality `star_inequality` that combines them. `Data` is a
   hypothesis bundle whose existence is proved once. The last step
   connects `New.grh` to `LFunction.nonzero_right_of_half`.

The module groups, their imports, the declarations each layer-2/3 theory is
used through, and the risks are recorded in the planning notes kept beside
the source measurement (`grh/plan/layers-2-5.md` in the campaign's scratch
directory). Estimated size: about 650,000 lines of Grace17 (450,000 to
1,100,000), from the measured 76,000 lines of Lean and the 182,000 lines of
Mathlib background Cumulus lacks.

### Universes

The cohomology region (`Lib/Cohomology`, `Lib/PadicComparison`, and the
parts of `Lib/General` they use, about 11,400 lines of Lean) works with
categories of rings and of algebras, which in Lean are categories of all
rings and so live one universe up. No construction in the region needs a
universe: there is no product, colimit, or sheafification over a proper
class, and every ring it builds has fewer than ℶ_ω elements. The rest of
the proof uses the region through theorems whose statements mention no
universe, chiefly `Model.exists_galois_rep`.

The port therefore needs no large cardinal. The region is written over the
set 𝒰 of rings whose carrier lies in V(ω·2), a stage of the cumulative
hierarchy that ZFC proves exists and in which Zermelo set theory holds.
Every category the region uses is cut from 𝒰: the test rings and their
over-categories, the Hodge, crystalline, and perfectoid test sites, and
the base rings (ℤ, ℚ̄, ℂ, ℂ_p, O_C, A_inf, A_max, B_cris). 𝒰 is closed under
the constructions the region performs, on the nose where they preserve
rank and up to isomorphism where they preserve only size: quotients,
localizations, residue fields, polynomial, Laurent, and monoid algebras,
finite and étale algebras, tensor products, products over sets built from
the inputs, subrings and unions of chains of subrings, algebraic closures,
valuation subrings and Galois hulls, p-adic completion and ultrapowers over
ℕ, Witt vectors, tilts, perfect closures and period thickenings,
square-zero extensions, rings of locally constant functions, and bounded
filtered colimits.

The values of the region's functors need room above 𝒰. The canonical free
cover of a functor and its injective envelope are a sum and a product
indexed by the whole site, which leave V(ω·2) and every V(ω·n). Spaces and
coefficients therefore take values in a second stage V(θ), where θ is the
Hartogs ordinal of V(ω·2), the least ordinal that does not inject into it.
Under ZFC θ is the successor cardinal of |V(ω·2)| = ℶ_ω, so it is regular,
and V(θ) is closed under unions of families indexed by subsets of V(ω·2).
V(θ) plays the part of Lean's `Type 1`; like V(ω·2) it is a set that ZFC
proves exists, so the functor categories on 𝒰 and their Ext groups are
sets, and no large cardinal enters (`GRH.Category`, `GRH.Scheme`).

Writing the region over 𝒰 asks for a few changes to the Lean text: the
continuity condition ranges over diagrams of bounded size, as every use of
it already does; the ω-branching index type of the test envelopes is
encoded as a set of bounded rank; the `tangent` field of `Model` is
restated in terms of points rather than a functor category; one Zorn
argument over perfect algebras is bounded so that its chain lives in a set;
and Ext, defined by projective resolutions in functor categories on 𝒰,
comes with the comparison theorem, the horseshoe lemma, and enough
injectives. The read-only audit behind this paragraph, with file and line
references, is in the campaign's planning notes (`grh/plan/universe-audit.md`).

`Grace.Cumulus.LargeCardinal` remains available, and the audit would
report any reliance on its hypotheses, but the GRH certificate is meant to
use none.

## Layer 1: the statements

Layer 1 is proved except for the half-plane form of GRH,
`LFunction.nonzero_right_of_half`, which the later layers prove. Every
other theorem of its modules is proved, from the exponential series through
Cauchy's integral formula, Euler–Maclaurin summation, the Hurwitz and
Riemann zeta functions, Γ, Dirichlet characters and their L-functions,
Dirichlet's L(1, χ) ≠ 0, ζ(1 + it) ≠ 0, and the functional equations of ζ
and of L(s, χ). The five theorems below follow from the half-plane form,
and their audits list only the axioms of ZF and that one admission.
`GRH.Statements` and its whole import closure check under
`--foundation ZFC`.

The five theorems, as the source's `src/Statements.lean` and
`src/Main.lean` state them:

1. **`riemannHypothesis`.** Every zero s of ζ with s ≠ 1 and s not one of
   −2, −4, −6, … has re s = 1/2.
2. **`zeta.zeros_on_line`.** The same, stated with the trivial zeros as
   s = −2(n + 1).
3. **`LFunction.nonzero_right_of_half`.** For N ≥ 1, a Dirichlet
   character χ modulo N, and re s > 1/2: L(s, χ) ≠ 0, unless χ is the
   principal character and s = 1.
4. **`LFunction.zeros_on_line`.** For 0 < re s < 1, L(s, χ) = 0 implies
   re s = 1/2.
5. **`LFunction.zeros_on_line_primitive`.** The same for primitive χ.

All moduli and all characters are covered, primitive or not.

### The definitions

Mathlib defines ζ as the even Hurwitz zeta function at 0, through the
Mellin transform of a Jacobi theta function and a Bochner integral over
Lebesgue measure; that route needs measure theory before ζ can be written
down. The port defines the same functions by the Euler–Maclaurin
continuation, which needs only Riemann integrals over bounded intervals and
their limits, both in Cumulus already:

- For 0 < a ≤ 1 and s ≠ 1, the Hurwitz zeta function ζ(s, a) is the
  Euler–Maclaurin expression of order K for the series Σₙ (n + a)^(−s),
  with K taken large enough for re s (re s > 1 − 2K); a theorem shows the
  value does not depend on K. At s = 1 the Hurwitz function has a pole; its
  constant term at the pole is recorded separately as `hurwitzZeta.regular`.
- ζ(s) = ζ(s, 1).
- For a Dirichlet character χ modulo N, as Mathlib defines it,
  L(s, χ) = N^(−s) Σ_{j mod N} χ(j) ζ(s, j/N), the term j ≡ 0 read with
  a = 1. For χ other than the principal character the poles cancel, and
  L(1, χ) is the same sum with each ζ replaced by its regular part, which
  is the value of the continuous extension.

Faithfulness is then a matter of theorems, not of reading definitions:

- **`zeta.series`**, **`LFunction.series`**: for re s > 1, ζ(s) = Σ n^(−s)
  and L(s, χ) = Σ χ(n) n^(−s), absolutely convergent.
- **`zeta.holomorphic`**, **`LFunction.holomorphic`**: ζ is holomorphic on
  ℂ ∖ {1}; L(·, χ) is holomorphic on ℂ for χ not principal, and on ℂ ∖ {1}
  for χ principal.
- **`holomorphic.identity`**: two functions holomorphic on a connected
  open set that agree on a nonempty open subset agree everywhere.

Together these say that ζ and L(·, χ) are the analytic continuations of
their Dirichlet series, which determine them; a reader checks the
statements and these facts, not the Euler–Maclaurin formula. The value of
the principal L(·, χ) at s = 1, a pole, plays no part in the theorems.

### Modules

| module | contents | home in Cumulus (relative to `Grace.Cumulus`) |
|---|---|---|
| `GRH.Exp` | the exponential series on ℂ; exp(z + w) = exp z exp w; e^x on ℝ, increasing, onto (0, ∞) | Complex/Exp |
| `GRH.Trig` | sin, cos from exp; π as twice the least positive zero of cos; periodicity; e^(iθ) on the unit circle | Complex/Trig |
| `GRH.Log` | log on (0, ∞); the principal argument and logarithm on ℂ ∖ (−∞, 0]; x^s = exp(s log x) for x > 0, s ∈ ℂ, with its laws | Complex/Log, Complex/Power |
| `GRH.Holomorphic` | complex differentiability on open sets; sums, products, quotients, composition; power series are holomorphic; uniform limits on compact sets; the identity theorem | Complex/Holomorphic |
| `GRH.Integral` | improper Riemann integrals over [1, ∞) of complex-valued functions dominated by x^(−σ), σ > 1; differentiation under the integral sign for the parameter s | Real/Analysis/Integration/Improper |
| `GRH.Bernoulli` | Bernoulli numbers and polynomials, the periodic Bernoulli functions, and their bounds | NumberTheory/Bernoulli |
| `GRH.EulerMaclaurin` | the Euler–Maclaurin formula for Σ f(n + a) of order K, for f smooth on [a, ∞) | Real/Analysis/EulerMaclaurin |
| `GRH.Hurwitz` | ζ(s, a) by Euler–Maclaurin; independence of K; the series for re s > 1; holomorphy on ℂ ∖ {1}; the regular part at 1 | NumberTheory/Zeta/Hurwitz |
| `GRH.Zeta` | ζ(s) = ζ(s, 1); `zeta.series`, `zeta.holomorphic`; the trivial zeros | NumberTheory/Zeta/Riemann |
| `GRH.DirichletCharacter` | characters of (ℤ/Nℤ)ˣ extended by 0, the principal character, the conductor and primitivity, and orthogonality | NumberTheory/DirichletCharacter |
| `GRH.LFunction` | L(s, χ) through Hurwitz; `LFunction.series`, `LFunction.holomorphic`; the value at 1 | NumberTheory/Zeta/Dirichlet |
| `GRH.Gamma` | Γ on ℂ ∖ {0, −1, −2, …} through the entire 1/Γ of Gauss's limit; Γ(s + 1) = sΓ(s), Γ(n + 1) = n!, Γ(1/2) = √π; holomorphy, no zeros; reflection, duplication, Euler's integral | Complex/Gamma |
| `GRH.FunctionalEquation` | ξ(s) = ξ(1 − s) and the asymmetric form for ζ; Hurwitz's formula; Gauss sums, \|τ(χ)\|² = N; Λ(s, χ) = ε(χ) Λ(1 − s, χ̄) for χ primitive; the trivial zeros; zeros in the strip reflect to 1 − s | NumberTheory/Zeta/FunctionalEquation |
| `GRH.Statements` | the five theorems, admitted until layer 5 proves them | NumberTheory/GRH |

```mermaid
graph TD
  Exp --> Trig --> Log --> Holomorphic
  Exp --> Holomorphic
  Integral --> EulerMaclaurin
  Bernoulli --> EulerMaclaurin
  Log --> Integral
  Holomorphic --> Hurwitz
  EulerMaclaurin --> Hurwitz
  Hurwitz --> Zeta
  Hurwitz --> LFunction
  DirichletCharacter --> LFunction
  Hurwitz --> Gamma
  Gamma --> FunctionalEquation
  LFunction --> FunctionalEquation
  FunctionalEquation --> Statements
  Zeta --> Statements
  LFunction --> Statements
```

## Conventions

- Complex numbers are those of `Complex/Core`; a complex function on an
  open set is a set-theoretic function with its domain named, and
  holomorphy is a predicate on the function and the set, so each lemma
  says where it holds.
- A definition that needs a choice of parameter (the order K of the
  Euler–Maclaurin expansion) makes it explicitly and proves independence,
  rather than choosing it with a selector.
- No theorem takes a large cardinal hypothesis: the universe-polymorphic
  parts of the source are written over the sets 𝒰 ⊆ V(ω·2) and V(θ)
  (Universes above), and the axiom audit would show any reliance.
- Statements of layer 5 keep the source's names where they read well, so
  the Lean text can be followed beside the port, and say in a comment which
  source declaration they correspond to.
- Proofs follow the Cumulus style: readable steps, Unicode notation, lines
  within 80 columns where practical. Helper lemmas belong beside the
  statement they serve.
- Each agent works through the machine interface on one module at a time,
  keeps one `g17` process at a time, never edits another module's
  statements, and reports ergonomic friction rather than working around it
  in the proof.

## Status

<!-- blueprint-status -->
| module | theorems | proved | admitted |
|---|---:|---:|---:|
| GRH.Adelic.Adeles | 99 | 92 | 7 |
| GRH.Adelic.Adeles.AdditiveCharDefs | 73 | 70 | 3 |
| GRH.Adelic.Adeles.AdelicModulus | 15 | 1 | 14 |
| GRH.Adelic.Adeles.CoprimeValuation | 39 | 21 | 18 |
| GRH.Adelic.Adeles.FinCharTrace | 23 | 23 | 0 |
| GRH.Adelic.Adeles.FinitePlaceDensity | 11 | 0 | 11 |
| GRH.Adelic.Adeles.IdeleHilbert90 | 12 | 0 | 12 |
| GRH.Adelic.Adeles.LocalComponents | 32 | 15 | 17 |
| GRH.Adelic.Adeles.OneSidedPoisson | 5 | 0 | 5 |
| GRH.Adelic.Adeles.RationalPoints | 23 | 10 | 13 |
| GRH.Adelic.Cartan.ProjectiveModules | 5 | 0 | 5 |
| GRH.Adelic.CuspForms | 97 | 92 | 5 |
| GRH.Adelic.CuspForms.AlgebraicForms | 15 | 0 | 15 |
| GRH.Adelic.CuspForms.ClassReps | 20 | 10 | 10 |
| GRH.Adelic.CuspForms.Definite | 22 | 12 | 10 |
| GRH.Adelic.CuspForms.DeltaForms | 9 | 1 | 8 |
| GRH.Adelic.CuspForms.LevelForms | 7 | 0 | 7 |
| GRH.Adelic.CuspForms.Petersson | 13 | 0 | 13 |
| GRH.Adelic.CuspForms.RealConvolution | 8 | 0 | 8 |
| GRH.Adelic.CuspForms.SmoothFormPairing | 7 | 0 | 7 |
| GRH.Adelic.Hecke.ClassMean | 17 | 2 | 15 |
| GRH.Adelic.Hecke.ClassSumBounds | 2 | 0 | 2 |
| GRH.Adelic.Hecke.HeckeBasic | 5 | 0 | 5 |
| GRH.Adelic.Landherr.Landherr | 8 | 0 | 8 |
| GRH.Adelic.Poincare.BesselSubgroup | 8 | 0 | 8 |
| GRH.Adelic.QuotientMeasure | 132 | 125 | 7 |
| GRH.Adelic.QuotientMeasure.CocompactIntegrable | 9 | 0 | 9 |
| GRH.Adelic.QuotientMeasure.Packing | 12 | 0 | 12 |
| GRH.Adelic.QuotientMeasure.PeriodicMean | 4 | 0 | 4 |
| GRH.Adelic.QuotientMeasure.Unimodular | 19 | 0 | 19 |
| GRH.Adelic.Reduction.Defs | 65 | 61 | 4 |
| GRH.Adelic.Reduction.MahlerForms | 5 | 0 | 5 |
| GRH.Adelic.Reduction.MinkowskiSecond | 30 | 19 | 11 |
| GRH.Adelic.Transference.MassBasic | 11 | 0 | 11 |
| GRH.Adelic.Unitary.CongruenceLevel | 55 | 41 | 14 |
| GRH.Adelic.Unitary.SpaceBasic | 9 | 0 | 9 |
| GRH.Adelic.Unitary.SpaceDefs | 52 | 46 | 6 |
| GRH.Adelic.Witt.FrameAction | 13 | 1 | 12 |
| GRH.Adelic.Witt.SpaceOperations | 17 | 10 | 7 |
| GRH.Adelic.Witt.tkL3abBlockDiag | 2 | 2 | 0 |
| GRH.Adelic.Witt.tkL3agOrthonormal | 11 | 11 | 0 |
| GRH.Adelic.Witt.tkL3ahProfinite | 7 | 7 | 0 |
| GRH.Algebra.CharacterExtension | 23 | 23 | 0 |
| GRH.Algebra.Completion | 75 | 50 | 25 |
| GRH.Algebra.Divisibility | 108 | 108 | 0 |
| GRH.Algebra.DVR | 54 | 46 | 8 |
| GRH.Algebra.Finiteness | 108 | 77 | 31 |
| GRH.Algebra.Flat | 31 | 1 | 30 |
| GRH.Algebra.Ideals | 220 | 218 | 2 |
| GRH.Algebra.Integral | 61 | 50 | 11 |
| GRH.Algebra.IntegrallyClosed | 3 | 3 | 0 |
| GRH.Algebra.Localization | 88 | 88 | 0 |
| GRH.Algebra.LocalRings | 53 | 53 | 0 |
| GRH.Algebra.NoetherianTower | 11 | 11 | 0 |
| GRH.Algebra.PidSubmodules | 12 | 12 | 0 |
| GRH.Algebra.QuotientCount | 11 | 11 | 0 |
| GRH.Analytic.Background | 18 | 16 | 2 |
| GRH.Analytic.Landau | 32 | 32 | 0 |
| GRH.Analytic.Landau.tkE2Window | 10 | 10 | 0 |
| GRH.Analytic.Landau.TkL2gMoments | 13 | 13 | 0 |
| GRH.Analytic.Landau.TkL2pLaplace | 15 | 15 | 0 |
| GRH.Analytic.LandauCore | 11 | 11 | 0 |
| GRH.Analytic.LandauMoments | 89 | 89 | 0 |
| GRH.Analytic.LandauTools | 12 | 12 | 0 |
| GRH.Analytic.Legendre | 17 | 17 | 0 |
| GRH.Analytic.PolyaVinogradov | 3 | 3 | 0 |
| GRH.Analytic.Primes | 4 | 4 | 0 |
| GRH.Analytic.QuadraticTwist | 28 | 28 | 0 |
| GRH.Analytic.QuadraticTwist.Counting | 4 | 4 | 0 |
| GRH.Analytic.QuadraticTwist.Jacobi | 13 | 13 | 0 |
| GRH.Analytic.QuadraticTwist.PrimeCount | 11 | 11 | 0 |
| GRH.Analytic.QuadraticTwist.TkJ2Reciprocity | 12 | 12 | 0 |
| GRH.Analytic.QuadraticTwist.TkJ3TailSum | 19 | 19 | 0 |
| GRH.Analytic.QuadraticTwist.TkL2acBilinear | 47 | 47 | 0 |
| GRH.Analytic.QuadraticTwist.TkL2acJacobiChar | 31 | 31 | 0 |
| GRH.Analytic.QuadraticTwist.TkL2acJacobiMul | 11 | 11 | 0 |
| GRH.Analytic.QuadraticTwist.TkL2acMeanSquare | 25 | 25 | 0 |
| GRH.Analytic.QuadraticTwist.TkL2acRowBound | 42 | 42 | 0 |
| GRH.Analytic.QuadraticTwist.TkL2acSquarePairs | 80 | 80 | 0 |
| GRH.Analytic.QuadraticTwist.TkL2jThreeLines | 33 | 33 | 0 |
| GRH.Analytic.QuadraticTwist.Twist | 12 | 12 | 0 |
| GRH.Analytic.Theta | 123 | 123 | 0 |
| GRH.Analytic.TkJ3GaussMellin | 91 | 91 | 0 |
| GRH.Analytic.TkKQuadraticResidues | 4 | 4 | 0 |
| GRH.Analytic.TkL2acPolyaTools | 33 | 33 | 0 |
| GRH.Analytic.TkL2adNearOne | 23 | 23 | 0 |
| GRH.Analytic.TkL2adPrimeWindow | 123 | 123 | 0 |
| GRH.Analytic.TkL2aeDeriv | 22 | 22 | 0 |
| GRH.Analytic.TkL2afPolya | 44 | 44 | 0 |
| GRH.Analytic.TkL2bRpowMellin | 9 | 9 | 0 |
| GRH.Analytic.TkL2nPoissonSums | 47 | 47 | 0 |
| GRH.Analytic.TkL2sMaxModulus | 34 | 34 | 0 |
| GRH.Analytic.TkL2uKernels | 34 | 34 | 0 |
| GRH.Bernoulli | 176 | 176 | 0 |
| GRH.Calculus.Analytic | 94 | 89 | 5 |
| GRH.Calculus.Frechet | 71 | 55 | 16 |
| GRH.Calculus.TkMIntegrals | 33 | 33 | 0 |
| GRH.Calculus.TkMSeries | 2 | 2 | 0 |
| GRH.Calculus.TkO2RayIntegrals | 39 | 39 | 0 |
| GRH.Category.Abelian | 46 | 11 | 35 |
| GRH.Category.Basic | 179 | 121 | 58 |
| GRH.Category.Ext | 39 | 1 | 38 |
| GRH.Characters.Mul | 47 | 14 | 33 |
| GRH.ClassField.AlgebraicHecke | 4 | 3 | 1 |
| GRH.ClassField.Chebotarev | 19 | 0 | 19 |
| GRH.ClassField.Cohomology | 21 | 1 | 20 |
| GRH.ClassField.Galois | 53 | 1 | 52 |
| GRH.ClassField.Global | 31 | 0 | 31 |
| GRH.ClassField.HeckeCharacter | 150 | 137 | 13 |
| GRH.ClassField.HeckeL | 24 | 0 | 24 |
| GRH.ClassField.Ideles | 118 | 93 | 25 |
| GRH.ClassField.LocalArtin | 18 | 0 | 18 |
| GRH.ClassField.LocalDuality | 16 | 0 | 16 |
| GRH.ClassField.Places | 25 | 0 | 25 |
| GRH.ClassField.SplittingChar | 84 | 72 | 12 |
| GRH.ClassField.TameCharacters | 6 | 0 | 6 |
| GRH.ClassField.tkL3abNormUnits | 5 | 5 | 0 |
| GRH.ClassField.tkL3acLocalNorm | 21 | 21 | 0 |
| GRH.ClassField.tkL3adLocalResidue | 4 | 4 | 0 |
| GRH.ClassField.tkL3adResidueNorm | 6 | 6 | 0 |
| GRH.ClassField.tkL3zHilbert90 | 9 | 9 | 0 |
| GRH.CM.CurveTheta | 15 | 0 | 15 |
| GRH.CM.FormalGroup | 6 | 0 | 6 |
| GRH.CM.Lattice | 19 | 10 | 9 |
| GRH.CM.LocalHeight | 11 | 0 | 11 |
| GRH.CM.MainTheorem | 4 | 0 | 4 |
| GRH.CM.Reciprocity | 2 | 0 | 2 |
| GRH.CM.Sigma | 7 | 0 | 7 |
| GRH.Cohomology.AlgSpaces | 7 | 0 | 7 |
| GRH.Cohomology.EigenQuotient | 4 | 0 | 4 |
| GRH.Cohomology.Etale | 17 | 1 | 16 |
| GRH.Cohomology.PointClass | 32 | 28 | 4 |
| GRH.Cohomology.TestSpaces | 16 | 0 | 16 |
| GRH.Cyclotomic.Stickelberger | 5 | 0 | 5 |
| GRH.Cyclotomic.Voronoi | 4 | 0 | 4 |
| GRH.Cyclotomy.Fields | 43 | 39 | 4 |
| GRH.Cyclotomy.RootsOfUnity | 110 | 109 | 1 |
| GRH.DirichletCharacter | 188 | 188 | 0 |
| GRH.DiscreteSeries.Basic | 13 | 7 | 6 |
| GRH.DiscreteSeries.CayleyMeasure | 11 | 0 | 11 |
| GRH.DiscreteSeries.Character | 13 | 0 | 13 |
| GRH.DiscreteSeries.CuspKernel | 19 | 0 | 19 |
| GRH.DiscreteSeries.FlenstedJensen | 17 | 0 | 17 |
| GRH.DiscreteSeries.Holomorphic | 17 | 0 | 17 |
| GRH.DiscreteSeries.JointHarmonic | 184 | 175 | 9 |
| GRH.DiscreteSeries.KernelFixes | 9 | 0 | 9 |
| GRH.DiscreteSeries.RegularRep | 7 | 0 | 7 |
| GRH.DiscreteSeries.Representation | 11 | 9 | 2 |
| GRH.DiscreteSeries.RightDerivatives | 8 | 2 | 6 |
| GRH.DiscreteSeries.Rigidity | 25 | 5 | 20 |
| GRH.DiscreteSeries.Theta | 5 | 0 | 5 |
| GRH.DiscreteSeries.tkL3aaDetDerivation | 32 | 32 | 0 |
| GRH.DiscreteSeries.Unitary | 22 | 17 | 5 |
| GRH.DiscreteSeries.WeylTrace | 1 | 0 | 1 |
| GRH.EulerMaclaurin | 51 | 51 | 0 |
| GRH.Exp | 217 | 217 | 0 |
| GRH.Field.AlgebraicLift | 21 | 21 | 0 |
| GRH.Field.Finite | 165 | 161 | 4 |
| GRH.Field.Galois | 217 | 210 | 7 |
| GRH.Field.InfiniteGalois | 29 | 21 | 8 |
| GRH.Field.PrimitiveElement | 37 | 37 | 0 |
| GRH.Fourier.Euclidean | 26 | 0 | 26 |
| GRH.Fourier.FiniteAbelian | 30 | 6 | 24 |
| GRH.Fourier.Torus | 21 | 0 | 21 |
| GRH.FunctionalEquation | 493 | 493 | 0 |
| GRH.GaloisRep.Attached | 13 | 7 | 6 |
| GRH.GaloisRep.Hilbert90 | 49 | 48 | 1 |
| GRH.GaloisRep.Hilbert90Finite | 52 | 52 | 0 |
| GRH.GaloisRep.Hilbert90Frame | 53 | 53 | 0 |
| GRH.GaloisRep.Hilbert90Limits | 25 | 25 | 0 |
| GRH.GaloisRep.HodgeTate | 1 | 0 | 1 |
| GRH.GaloisRep.Places | 13 | 3 | 10 |
| GRH.GaloisRep.Pseudocharacter | 23 | 1 | 22 |
| GRH.GaloisRep.PseudoLimits | 7 | 0 | 7 |
| GRH.GaloisRep.Spherical | 7 | 1 | 6 |
| GRH.Gamma | 229 | 229 | 0 |
| GRH.General.Algebra.AdicRingHomExt | 26 | 9 | 17 |
| GRH.General.Algebra.CountableModules | 11 | 11 | 0 |
| GRH.General.Algebra.CountableSpectrum | 6 | 6 | 0 |
| GRH.General.Algebra.EmbeddingCount | 10 | 10 | 0 |
| GRH.General.Algebra.FaithfulChar | 28 | 28 | 0 |
| GRH.General.Algebra.FiniteSumSwap | 6 | 6 | 0 |
| GRH.General.Algebra.FittingDuality | 30 | 0 | 30 |
| GRH.General.Algebra.FrobeniusFixed | 11 | 11 | 0 |
| GRH.General.Algebra.GeneralisedIndex | 13 | 2 | 11 |
| GRH.General.Algebra.InertResidue | 6 | 5 | 1 |
| GRH.General.Algebra.IntegralTrace | 6 | 6 | 0 |
| GRH.General.Algebra.IntValued | 4 | 4 | 0 |
| GRH.General.Algebra.IntValuedLaws | 9 | 9 | 0 |
| GRH.General.Algebra.LinearFormSum | 3 | 3 | 0 |
| GRH.General.Algebra.PolyReduction | 8 | 8 | 0 |
| GRH.General.Algebra.ProductSums | 3 | 3 | 0 |
| GRH.General.Algebra.QuotientIsomorphism | 1 | 1 | 0 |
| GRH.General.Algebra.RingActions | 16 | 4 | 12 |
| GRH.General.Algebra.RootMultiplicityProduct | 3 | 3 | 0 |
| GRH.General.Algebra.TangentNakayama | 4 | 3 | 1 |
| GRH.General.Algebra.UfdMultiplicative | 29 | 29 | 0 |
| GRH.General.Algebra.ZerosCostDegree | 28 | 1 | 27 |
| GRH.General.AlgebraicCount | 27 | 27 | 0 |
| GRH.General.Analysis.CircleAverage | 21 | 21 | 0 |
| GRH.General.Analysis.ConjugateExpBound | 2 | 2 | 0 |
| GRH.General.Analysis.ConjugateSumBound | 2 | 2 | 0 |
| GRH.General.Analysis.ExpPowerBound | 3 | 3 | 0 |
| GRH.General.Analysis.FundamentalDomain | 11 | 0 | 11 |
| GRH.General.Analysis.HolomorphicIntegral | 10 | 0 | 10 |
| GRH.General.Analysis.OstrowskiTaussky | 10 | 0 | 10 |
| GRH.General.Analysis.RealComplexCast | 1 | 1 | 0 |
| GRH.General.Analysis.ZpowSum | 8 | 0 | 8 |
| GRH.General.ClosureCount | 6 | 6 | 0 |
| GRH.General.ClosureTransport | 20 | 20 | 0 |
| GRH.General.Combinatorics.Average | 22 | 22 | 0 |
| GRH.General.Combinatorics.Behrend | 1 | 1 | 0 |
| GRH.General.Combinatorics.BehrendSphere | 36 | 36 | 0 |
| GRH.General.Combinatorics.IncreasingMaps | 3 | 3 | 0 |
| GRH.General.ComplexEmbedding | 1 | 1 | 0 |
| GRH.General.ComplexTranscendence | 4 | 4 | 0 |
| GRH.General.ContinuumBound | 14 | 14 | 0 |
| GRH.General.CpIndependence | 2 | 2 | 0 |
| GRH.General.CpRoots | 4 | 4 | 0 |
| GRH.General.CpTransport | 24 | 24 | 0 |
| GRH.General.FractionMap | 14 | 14 | 0 |
| GRH.General.Geometry.ConstantFunctions | 3 | 0 | 3 |
| GRH.General.Geometry.Lefschetz | 7 | 0 | 7 |
| GRH.General.Geometry.LocalTerms | 6 | 0 | 6 |
| GRH.General.Geometry.PointFunctions | 29 | 2 | 27 |
| GRH.General.Geometry.ProjectiveSpace | 45 | 0 | 45 |
| GRH.General.Geometry.ReducedClosure | 26 | 8 | 18 |
| GRH.General.Geometry.SeparatingPoints | 7 | 0 | 7 |
| GRH.General.Geometry.SerreSaturation | 2 | 0 | 2 |
| GRH.General.Geometry.SmoothnessCriterion | 1 | 0 | 1 |
| GRH.General.Geometry.TensorPowers | 13 | 0 | 13 |
| GRH.General.Groups.ArtinDefs | 18 | 0 | 18 |
| GRH.General.Groups.CompactMean | 14 | 2 | 12 |
| GRH.General.Groups.ExponentElement | 9 | 9 | 0 |
| GRH.General.Groups.FiniteOrderEigen | 22 | 22 | 0 |
| GRH.General.Groups.IrreducibleIdempotents | 6 | 6 | 0 |
| GRH.General.Groups.ResidualIrreducibility | 1 | 0 | 1 |
| GRH.General.Groups.ValuationPair | 22 | 1 | 21 |
| GRH.General.Groups.VirtualCharacters | 155 | 144 | 11 |
| GRH.General.LinearAlgebra.AdelicRingDefs | 37 | 20 | 17 |
| GRH.General.LinearAlgebra.BlockCharpoly | 6 | 6 | 0 |
| GRH.General.LinearAlgebra.BlockDeterminant | 96 | 96 | 0 |
| GRH.General.LinearAlgebra.CharpolyTrace | 32 | 32 | 0 |
| GRH.General.LinearAlgebra.CommonEigenvectors | 14 | 0 | 14 |
| GRH.General.LinearAlgebra.ComplementaryMinor | 10 | 10 | 0 |
| GRH.General.LinearAlgebra.DetBound | 8 | 8 | 0 |
| GRH.General.LinearAlgebra.ExpSurjective | 35 | 1 | 34 |
| GRH.General.LinearAlgebra.ExtendColumns | 30 | 7 | 23 |
| GRH.General.LinearAlgebra.FiniteFieldModules | 3 | 3 | 0 |
| GRH.General.LinearAlgebra.HaarUnique | 45 | 8 | 37 |
| GRH.General.LinearAlgebra.Hadamard | 9 | 9 | 0 |
| GRH.General.LinearAlgebra.InvariantCharpoly | 15 | 15 | 0 |
| GRH.General.LinearAlgebra.LatticeIndex | 63 | 63 | 0 |
| GRH.General.LinearAlgebra.MatrixRangeStable | 3 | 3 | 0 |
| GRH.General.LinearAlgebra.MatrixSingularFactor | 12 | 12 | 0 |
| GRH.General.LinearAlgebra.PairBasis | 10 | 10 | 0 |
| GRH.General.LinearAlgebra.PartialDerivComm | 22 | 0 | 22 |
| GRH.General.LinearAlgebra.QuotientSection | 2 | 2 | 0 |
| GRH.General.LinearAlgebra.RestrictScalars | 58 | 58 | 0 |
| GRH.General.LinearAlgebra.UnitaryDensity | 69 | 69 | 0 |
| GRH.General.LinearAlgebra.WeightNorms | 15 | 15 | 0 |
| GRH.General.ListCount | 26 | 26 | 0 |
| GRH.General.Measure.CutoffUnfolding | 45 | 45 | 0 |
| GRH.General.Measure.DiscreteCutoff | 2 | 2 | 0 |
| GRH.General.Measure.HaarModulus | 10 | 0 | 10 |
| GRH.General.Measure.MapInvariant | 1 | 1 | 0 |
| GRH.General.Measure.PiBorel | 20 | 20 | 0 |
| GRH.General.Measure.PiMeasure | 1 | 0 | 1 |
| GRH.General.Measure.PiSigmaFinite | 15 | 15 | 0 |
| GRH.General.Measure.Place | 17 | 0 | 17 |
| GRH.General.Measure.ProductBorel | 9 | 9 | 0 |
| GRH.General.Measure.ProductInvariant | 6 | 6 | 0 |
| GRH.General.Measure.RealFiniteSumIntegral | 14 | 14 | 0 |
| GRH.General.Measure.SigmaFiniteCover | 5 | 5 | 0 |
| GRH.General.Measure.SubgroupIntegral | 4 | 0 | 4 |
| GRH.General.NumberTheory.ArithFrobenius | 36 | 36 | 0 |
| GRH.General.NumberTheory.ClassPigeonhole | 7 | 7 | 0 |
| GRH.General.NumberTheory.CoefficientBox | 1 | 1 | 0 |
| GRH.General.NumberTheory.Embeddings | 5 | 1 | 4 |
| GRH.General.NumberTheory.FundamentalDomains | 2 | 0 | 2 |
| GRH.General.NumberTheory.LocalProduct | 2 | 1 | 1 |
| GRH.General.NumberTheory.ProcyclicImage | 1 | 0 | 1 |
| GRH.General.NumberTheory.QuadCycloCoprimePlaces | 7 | 7 | 0 |
| GRH.General.NumberTheory.QuadCycloDifferent | 32 | 32 | 0 |
| GRH.General.NumberTheory.QuadCyclotomicGalois | 45 | 45 | 0 |
| GRH.General.NumberTheory.QuadField | 63 | 55 | 8 |
| GRH.General.NumberTheory.QuadFieldSplitting | 12 | 0 | 12 |
| GRH.General.NumberTheory.ReducedForms | 5 | 5 | 0 |
| GRH.General.NumberTheory.SplitArith | 1 | 1 | 0 |
| GRH.General.NumberTheory.StableLattice | 9 | 0 | 9 |
| GRH.General.NumberTheory.TkL2auTwoOrder | 6 | 6 | 0 |
| GRH.General.NumberTheory.TotientPrimeMul | 6 | 6 | 0 |
| GRH.General.NumberTheory.UnitRootPrimitive | 6 | 6 | 0 |
| GRH.General.NumberTheory.UpsilonValues | 5 | 0 | 5 |
| GRH.General.NumberTheory.Valuation | 12 | 1 | 11 |
| GRH.General.NumberTheory.ZeroSymmetry | 2 | 0 | 2 |
| GRH.General.PadicContinuum | 22 | 22 | 0 |
| GRH.General.PadicPlace | 5 | 5 | 0 |
| GRH.General.PadicPlaceProduct | 2 | 2 | 0 |
| GRH.General.PadicPlaceSum | 8 | 8 | 0 |
| GRH.General.StageRank | 9 | 9 | 0 |
| GRH.General.TestRingTransport | 15 | 15 | 0 |
| GRH.General.Topology.ClopenPiecewise | 2 | 2 | 0 |
| GRH.General.Topology.CoordinateGroup | 11 | 11 | 0 |
| GRH.General.Topology.FiniteProducts | 32 | 32 | 0 |
| GRH.General.Topology.LocalDefs | 4 | 1 | 3 |
| GRH.General.Topology.MetricSecondCountable | 5 | 5 | 0 |
| GRH.General.Topology.ProductSecondCountable | 5 | 5 | 0 |
| GRH.General.Topology.SecondCountable | 9 | 9 | 0 |
| GRH.General.Topology.SecondCountableProducts | 32 | 32 | 0 |
| GRH.General.TranscendenceBasis | 6 | 6 | 0 |
| GRH.GLn.Branching | 37 | 36 | 1 |
| GRH.GLn.BranchingSpan | 48 | 48 | 0 |
| GRH.GLn.Commutant | 11 | 11 | 0 |
| GRH.GLn.DetRegular | 22 | 22 | 0 |
| GRH.GLn.Dual | 50 | 49 | 1 |
| GRH.GLn.DualityMatrix | 87 | 87 | 0 |
| GRH.GLn.FockAdjoint | 33 | 33 | 0 |
| GRH.GLn.GramEval | 25 | 25 | 0 |
| GRH.GLn.GramNorm | 4 | 4 | 0 |
| GRH.GLn.GramProduct | 62 | 62 | 0 |
| GRH.GLn.InducedExtension | 32 | 32 | 0 |
| GRH.GLn.InducedPlace | 5 | 5 | 0 |
| GRH.GLn.MinorLeading | 29 | 29 | 0 |
| GRH.GLn.MinorWeight | 9 | 9 | 0 |
| GRH.GLn.PlaceSplit | 129 | 129 | 0 |
| GRH.GLn.SchurExpansion | 10 | 10 | 0 |
| GRH.GLn.SchurMap | 63 | 63 | 0 |
| GRH.GLn.SchurModule | 293 | 288 | 5 |
| GRH.GLn.Tableaux | 0 | 0 | 0 |
| GRH.GLn.TopMonomial | 25 | 25 | 0 |
| GRH.GLn.TopSpan | 26 | 26 | 0 |
| GRH.GLn.UnitaryCommutant | 6 | 6 | 0 |
| GRH.GLn.WeightRep | 129 | 128 | 1 |
| GRH.GLn.WeylExt | 20 | 20 | 0 |
| GRH.Holomorphic | 515 | 515 | 0 |
| GRH.Hurwitz | 198 | 198 | 0 |
| GRH.Integral | 153 | 153 | 0 |
| GRH.LFunction | 229 | 229 | 0 |
| GRH.Linear.Dimension | 163 | 162 | 1 |
| GRH.Linear.Dual | 81 | 81 | 0 |
| GRH.Linear.Exterior | 187 | 181 | 6 |
| GRH.Linear.Modules | 315 | 315 | 0 |
| GRH.Linear.Tensor | 214 | 206 | 8 |
| GRH.LocalGL.BrauerFrobenius | 15 | 15 | 0 |
| GRH.LocalGL.Concentrated | 2 | 2 | 0 |
| GRH.LocalGL.Crapo | 10 | 10 | 0 |
| GRH.LocalGL.Cuspidal | 72 | 70 | 2 |
| GRH.LocalGL.CuspidalSupport | 41 | 41 | 0 |
| GRH.LocalGL.Green | 40 | 39 | 1 |
| GRH.LocalGL.GroupChars | 160 | 157 | 3 |
| GRH.LocalGL.Hall | 40 | 40 | 0 |
| GRH.LocalGL.HallBlocks | 20 | 20 | 0 |
| GRH.LocalGL.HallComm | 13 | 13 | 0 |
| GRH.LocalGL.HallFlags | 17 | 17 | 0 |
| GRH.LocalGL.HallMoebius | 18 | 18 | 0 |
| GRH.LocalGL.HallRing | 27 | 27 | 0 |
| GRH.LocalGL.HallTranspose | 52 | 52 | 0 |
| GRH.LocalGL.Iwahori | 19 | 3 | 16 |
| GRH.LocalGL.LabelCharExistence | 19 | 19 | 0 |
| GRH.LocalGL.LabelIdempotents | 3 | 3 | 0 |
| GRH.LocalGL.LabelOrthonormal | 57 | 56 | 1 |
| GRH.LocalGL.Labels | 24 | 14 | 10 |
| GRH.LocalGL.Mackey | 58 | 58 | 0 |
| GRH.LocalGL.PadicGL | 3 | 0 | 3 |
| GRH.LocalGL.Reciprocity | 76 | 76 | 0 |
| GRH.LocalGL.Shintani | 47 | 33 | 14 |
| GRH.LocalGL.TraceFormula | 1 | 0 | 1 |
| GRH.Log | 108 | 108 | 0 |
| GRH.LSeries.Completed | 101 | 80 | 21 |
| GRH.LSeries.Dirichlet | 262 | 262 | 0 |
| GRH.LSeries.NonVanishing | 81 | 80 | 1 |
| GRH.LSeries.TkL2abFourier | 61 | 61 | 0 |
| GRH.LSeries.TkL2abPoisson | 34 | 34 | 0 |
| GRH.LSeries.TkL2abUnfold | 45 | 45 | 0 |
| GRH.LSeries.TkL2cEuler | 22 | 22 | 0 |
| GRH.LSeries.TkL2pMellinBounds | 22 | 22 | 0 |
| GRH.LSeries.TkL2uIntSums | 30 | 30 | 0 |
| GRH.LSeries.TkL2vPoisson | 105 | 105 | 0 |
| GRH.LSeries.TkL4Mellin | 1 | 1 | 0 |
| GRH.LSeries.Values | 36 | 28 | 8 |
| GRH.LSeries.VonMangoldt | 150 | 148 | 2 |
| GRH.Matrix.Basic | 239 | 239 | 0 |
| GRH.Matrix.Determinant | 169 | 168 | 1 |
| GRH.Matrix.Groups | 111 | 110 | 1 |
| GRH.Matrix.Spectral | 116 | 115 | 1 |
| GRH.Measure.Bochner | 245 | 231 | 14 |
| GRH.Measure.ChangeOfVariables | 32 | 10 | 22 |
| GRH.Measure.Gaussian | 23 | 23 | 0 |
| GRH.Measure.Haar | 95 | 64 | 31 |
| GRH.Measure.Lebesgue | 209 | 189 | 20 |
| GRH.Measure.LIntegral | 234 | 228 | 6 |
| GRH.Measure.Product | 45 | 10 | 35 |
| GRH.Measure.Spaces | 380 | 379 | 1 |
| GRH.Measure.TkL2bSubstitution | 53 | 53 | 0 |
| GRH.Measure.TkL2gExpSubstitution | 7 | 7 | 0 |
| GRH.Measure.TkL2oInversion | 2 | 2 | 0 |
| GRH.Measure.TkL2pParametric | 17 | 17 | 0 |
| GRH.Measure.TkL2qSeries | 3 | 3 | 0 |
| GRH.Measure.TkO2Rays | 11 | 11 | 0 |
| GRH.Normed.Groups | 224 | 223 | 1 |
| GRH.Normed.InnerProduct | 141 | 140 | 1 |
| GRH.Normed.Spaces | 67 | 63 | 4 |
| GRH.NumberField.Adeles | 90 | 78 | 12 |
| GRH.NumberField.Basic | 147 | 142 | 5 |
| GRH.NumberField.CM | 49 | 41 | 8 |
| GRH.NumberField.CompletionDVR | 33 | 33 | 0 |
| GRH.NumberField.Dedekind | 168 | 153 | 15 |
| GRH.NumberField.DifferentSquare | 14 | 14 | 0 |
| GRH.NumberField.Discriminant | 55 | 49 | 6 |
| GRH.NumberField.Places | 198 | 191 | 7 |
| GRH.NumberField.QuadCyclotomicSplitting | 28 | 28 | 0 |
| GRH.Padic.Cp | 64 | 54 | 10 |
| GRH.Padic.Cp.TkL2aaIntegral | 56 | 56 | 0 |
| GRH.Padic.Cp.TkL2aaLimits | 4 | 4 | 0 |
| GRH.Padic.Cp.TkL2afCardinals | 1 | 1 | 0 |
| GRH.Padic.Cp.TkL2afCount | 17 | 17 | 0 |
| GRH.Padic.Cp.TkL2afTranscendental | 18 | 18 | 0 |
| GRH.Padic.Cp.TkL2agLists | 6 | 6 | 0 |
| GRH.Padic.Cp.TkL2agPullback | 7 | 7 | 0 |
| GRH.Padic.Cp.TkL2akBalanced | 14 | 14 | 0 |
| GRH.Padic.Cp.TkL2akClosure | 10 | 10 | 0 |
| GRH.Padic.Cp.TkL2akExtension | 26 | 26 | 0 |
| GRH.Padic.Cp.TkL2akFractions | 12 | 12 | 0 |
| GRH.Padic.Cp.TkL2akSteps | 3 | 3 | 0 |
| GRH.Padic.Cp.TkL2fDominance | 10 | 10 | 0 |
| GRH.Padic.Cp.TkL2gUltra | 5 | 5 | 0 |
| GRH.Padic.Cp.TkL2hNorm | 5 | 5 | 0 |
| GRH.Padic.Cp.TkL2hShift | 11 | 11 | 0 |
| GRH.Padic.Cp.TkL2mCharpoly | 24 | 24 | 0 |
| GRH.Padic.Numbers | 124 | 101 | 23 |
| GRH.Padic.Tilt | 39 | 9 | 30 |
| GRH.Padic.tkL3Roots | 4 | 4 | 0 |
| GRH.Padic.Valuation | 148 | 135 | 13 |
| GRH.Padic.Witt | 48 | 15 | 33 |
| GRH.PadicComparison.Comparison | 3 | 0 | 3 |
| GRH.PadicHodge.Crystalline | 6 | 0 | 6 |
| GRH.PadicHodge.PeriodRings | 19 | 3 | 16 |
| GRH.Polynomial.Multivariate | 114 | 114 | 0 |
| GRH.Polynomial.PowerSeries | 181 | 179 | 2 |
| GRH.Polynomial.Univariate | 154 | 154 | 0 |
| GRH.Proof.Columns.ChainValuation | 17 | 13 | 4 |
| GRH.Proof.Columns.ColumnDefs | 3 | 3 | 0 |
| GRH.Proof.Columns.JetExponentBound | 49 | 48 | 1 |
| GRH.Proof.Columns.LocalStatement | 31 | 26 | 5 |
| GRH.Proof.Columns.MarkedPrimeType | 1 | 0 | 1 |
| GRH.Proof.Columns.SizeEstimates | 46 | 45 | 1 |
| GRH.Proof.Columns.tkC2BudgetArith | 18 | 18 | 0 |
| GRH.Proof.Columns.tkE2ModuleIndex | 21 | 21 | 0 |
| GRH.Proof.Columns.TkL2ahIntegral | 6 | 6 | 0 |
| GRH.Proof.Columns.TkL2aoRestrict | 53 | 53 | 0 |
| GRH.Proof.Columns.TkL2apChain | 5 | 3 | 2 |
| GRH.Proof.Columns.TkL2aqIndex | 38 | 38 | 0 |
| GRH.Proof.Columns.TkL2arMarkType | 19 | 19 | 0 |
| GRH.Proof.Columns.TkL2arServed | 9 | 9 | 0 |
| GRH.Proof.Columns.TkL2arTops | 13 | 13 | 0 |
| GRH.Proof.Columns.TkL2atJetGauge | 5 | 5 | 0 |
| GRH.Proof.Columns.TkL2auServed | 3 | 3 | 0 |
| GRH.Proof.Columns.TkL2avRestrictLinear | 23 | 23 | 0 |
| GRH.Proof.Columns.TwistedHeckeType | 0 | 0 | 0 |
| GRH.Proof.Curve.CmTypeCount | 2 | 2 | 0 |
| GRH.Proof.Curve.ConjugateGenerator | 12 | 10 | 2 |
| GRH.Proof.Curve.ConjugatesOfJets | 4 | 0 | 4 |
| GRH.Proof.Curve.DepthPairs | 8 | 7 | 1 |
| GRH.Proof.Curve.EllipticLiouville | 6 | 6 | 0 |
| GRH.Proof.Curve.FormalParameter | 3 | 1 | 2 |
| GRH.Proof.Curve.FrameSections | 3 | 1 | 2 |
| GRH.Proof.Curve.IntegralVacuum | 4 | 1 | 3 |
| GRH.Proof.Curve.JetDivisibility | 1 | 0 | 1 |
| GRH.Proof.Curve.KatzDivisibility | 1 | 0 | 1 |
| GRH.Proof.Curve.LatticeSums | 31 | 31 | 0 |
| GRH.Proof.Curve.LiveSum | 13 | 13 | 0 |
| GRH.Proof.Curve.p1wIdeleIndex | 3 | 3 | 0 |
| GRH.Proof.Curve.PeriodChoice | 5 | 5 | 0 |
| GRH.Proof.Curve.PeriodDefs | 8 | 7 | 1 |
| GRH.Proof.Curve.RootsSplit | 42 | 42 | 0 |
| GRH.Proof.Curve.ThetaKernel | 0 | 0 | 0 |
| GRH.Proof.Curve.ThetaProducts | 1 | 0 | 1 |
| GRH.Proof.Curve.TightFrameExists | 15 | 11 | 4 |
| GRH.Proof.Curve.tkS3KernelBase | 0 | 0 | 0 |
| GRH.Proof.Curve.UnitLattice | 142 | 142 | 0 |
| GRH.Proof.Curve.VacuumExpansionValues | 2 | 2 | 0 |
| GRH.Proof.Curve.VacuumScaleExpansion | 1 | 1 | 0 |
| GRH.Proof.Curve.VacuumScaleSteps | 1 | 1 | 0 |
| GRH.Proof.Data.AdmissibleData | 31 | 31 | 0 |
| GRH.Proof.Data.DataConstruct | 42 | 42 | 0 |
| GRH.Proof.Data.DataExist | 2 | 2 | 0 |
| GRH.Proof.Data.DataInputs | 0 | 0 | 0 |
| GRH.Proof.Data.Different | 17 | 17 | 0 |
| GRH.Proof.Data.Magnitudes | 93 | 93 | 0 |
| GRH.Proof.Data.TkD2Roots | 27 | 27 | 0 |
| GRH.Proof.Data.tkLScales | 35 | 35 | 0 |
| GRH.Proof.Data.TwoAdic | 7 | 7 | 0 |
| GRH.Proof.Endgame.CriterionTools | 17 | 17 | 0 |
| GRH.Proof.Endgame.FamilyTools | 8 | 8 | 0 |
| GRH.Proof.Endgame.LongForms | 8 | 8 | 0 |
| GRH.Proof.Endgame.OneSidedCriterion | 1 | 1 | 0 |
| GRH.Proof.Endgame.PolarLaplace | 44 | 44 | 0 |
| GRH.Proof.Endgame.PolarLocal | 22 | 22 | 0 |
| GRH.Proof.Endgame.PolarMeasure | 41 | 41 | 0 |
| GRH.Proof.Endgame.PolarReal | 33 | 33 | 0 |
| GRH.Proof.Endgame.PolarTools | 74 | 74 | 0 |
| GRH.Proof.Endgame.PrimeError | 17 | 17 | 0 |
| GRH.Proof.Endgame.ShortAndEnough | 92 | 92 | 0 |
| GRH.Proof.Endgame.tkA2Padic | 8 | 8 | 0 |
| GRH.Proof.Endgame.tkA2Totient | 5 | 5 | 0 |
| GRH.Proof.Endgame.tkAShortTools | 35 | 34 | 1 |
| GRH.Proof.Endgame.tkE2Glue | 0 | 0 | 0 |
| GRH.Proof.Endgame.tkE2ShortGlue | 0 | 0 | 0 |
| GRH.Proof.Endgame.tkLStar | 3 | 3 | 0 |
| GRH.Proof.Endgame.tkLWindow | 1 | 1 | 0 |
| GRH.Proof.Endgame.tkMHBounds | 24 | 24 | 0 |
| GRH.Proof.Exchange.DefiniteChain | 22 | 20 | 2 |
| GRH.Proof.Exchange.GridMatch | 34 | 34 | 0 |
| GRH.Proof.Exchange.GridParameters | 0 | 0 | 0 |
| GRH.Proof.Exchange.tkP1fBranchArith | 30 | 30 | 0 |
| GRH.Proof.Exchange.tkS3ChainAlgebra | 0 | 0 | 0 |
| GRH.Proof.Exchange.tkS3ChainBase | 0 | 0 | 0 |
| GRH.Proof.Filling.FillingTheorem | 33 | 32 | 1 |
| GRH.Proof.Filling.p2oRamifyingInsert | 17 | 17 | 0 |
| GRH.Proof.Filling.p2pGramTools | 21 | 21 | 0 |
| GRH.Proof.Filling.p2qBesselFrame | 34 | 34 | 0 |
| GRH.Proof.Filling.p2sProductSums | 12 | 12 | 0 |
| GRH.Proof.Filling.p2sWeylPlaces | 24 | 24 | 0 |
| GRH.Proof.Filling.p2tBesselUnitary | 8 | 8 | 0 |
| GRH.Proof.Filling.p2uCountableCutoff | 14 | 14 | 0 |
| GRH.Proof.Filling.p2wConjugation | 21 | 21 | 0 |
| GRH.Proof.Filling.PoincareSeries | 265 | 262 | 3 |
| GRH.Proof.Filling.tkH4ColumnForms | 36 | 36 | 0 |
| GRH.Proof.Forward | 2 | 2 | 0 |
| GRH.Proof.Forward.Automorphic | 1 | 1 | 0 |
| GRH.Proof.Forward.Characters | 0 | 0 | 0 |
| GRH.Proof.Forward.Jets | 0 | 0 | 0 |
| GRH.Proof.Forward.Lifts | 0 | 0 | 0 |
| GRH.Proof.Forward.Theta | 0 | 0 | 0 |
| GRH.Proof.Forward.tkS4SeesawCongr | 77 | 77 | 0 |
| GRH.Proof.Heights.Heights | 43 | 43 | 0 |
| GRH.Proof.Heights.OneDeterminant | 7 | 7 | 0 |
| GRH.Proof.Heights.tkH3FewTranslates | 7 | 7 | 0 |
| GRH.Proof.Heights.TkL2aeAlgebraic | 50 | 48 | 2 |
| GRH.Proof.Main | 13 | 13 | 0 |
| GRH.Proof.Rows.LiftVolumeHeight | 1 | 0 | 1 |
| GRH.Proof.Rows.p2yE0Integral | 2 | 2 | 0 |
| GRH.Proof.Rows.p2yPlaceNorm | 10 | 10 | 0 |
| GRH.Proof.Rows.p2zNormSq | 38 | 37 | 1 |
| GRH.Proof.Rows.RowVolume | 16 | 12 | 4 |
| GRH.Proof.Rows.tkE2MonomialVector | 17 | 16 | 1 |
| GRH.Proof.Rows.tkE2RatioAlgebra | 7 | 7 | 0 |
| GRH.Proof.Rows.tkE2VolumeHeights | 33 | 32 | 1 |
| GRH.Proof.Seesaw.BesselGeneric | 35 | 35 | 0 |
| GRH.Proof.Seesaw.CentralTranslate | 62 | 62 | 0 |
| GRH.Proof.Seesaw.ColumnLevel | 17 | 17 | 0 |
| GRH.Proof.Seesaw.GradingsOfY | 0 | 0 | 0 |
| GRH.Proof.Seesaw.IndexTypes | 85 | 85 | 0 |
| GRH.Proof.Seesaw.LatticeAndTorsionDefs | 0 | 0 | 0 |
| GRH.Proof.Seesaw.LiftChains | 8 | 6 | 2 |
| GRH.Proof.Seesaw.p1agLiftLinear | 18 | 17 | 1 |
| GRH.Proof.Seesaw.p1ahHCParam | 33 | 33 | 0 |
| GRH.Proof.Seesaw.p1aiChosenPlaces | 3 | 3 | 0 |
| GRH.Proof.Seesaw.p1aiNeatLevel | 13 | 13 | 0 |
| GRH.Proof.Seesaw.p1amSecondCountable | 9 | 9 | 0 |
| GRH.Proof.Seesaw.p1anHaarBorel | 10 | 10 | 0 |
| GRH.Proof.Seesaw.p1aoInfHaar | 6 | 6 | 0 |
| GRH.Proof.Seesaw.p1aoPairHaar | 16 | 16 | 0 |
| GRH.Proof.Seesaw.p1aoSpaceHaar | 1 | 1 | 0 |
| GRH.Proof.Seesaw.p1arHaarFactors | 3 | 3 | 0 |
| GRH.Proof.Seesaw.p1arSpaceHaar | 1 | 1 | 0 |
| GRH.Proof.Seesaw.RowLifts | 6 | 5 | 1 |
| GRH.Proof.Seesaw.tkE2LevelExcess | 8 | 8 | 0 |
| GRH.Proof.Seesaw.tkE2LevelSetting | 26 | 26 | 0 |
| GRH.Proof.Seesaw.tkE2LiftTyping | 12 | 12 | 0 |
| GRH.Proof.Seesaw.UnitaryTame | 7 | 7 | 0 |
| GRH.Proof.Seesaw.UnitaryWeights | 5 | 5 | 0 |
| GRH.Proof.Selmer.AuxPairs | 22 | 19 | 3 |
| GRH.Proof.Selmer.FitFamily | 10 | 7 | 3 |
| GRH.Proof.Selmer.FitTwistsExist | 1 | 0 | 1 |
| GRH.Proof.Selmer.GoodLift | 24 | 22 | 2 |
| GRH.Proof.Selmer.SignedSpace | 23 | 23 | 0 |
| GRH.Proof.Trace.AlgFormIso | 2 | 1 | 1 |
| GRH.Proof.Trace.GoodIdempotent | 145 | 143 | 2 |
| GRH.Proof.Trace.LiftStandIns | 0 | 0 | 0 |
| GRH.Proof.Trace.p1acLatticeGram | 21 | 21 | 0 |
| GRH.Proof.Trace.p1adSpaceY | 11 | 11 | 0 |
| GRH.Proof.Trace.p1afAlgForms | 6 | 6 | 0 |
| GRH.Proof.Trace.p1anRatDiscrete | 20 | 20 | 0 |
| GRH.Proof.Trace.RowHarmonics | 32 | 32 | 0 |
| GRH.Proof.Trace.SpaceYFrames | 0 | 0 | 0 |
| GRH.Proof.Trace.tkE2ChosenIdele | 11 | 11 | 0 |
| GRH.Proof.Trace.tkP1dPick | 5 | 5 | 0 |
| GRH.Proof.Trace.tkVHecke | 2 | 1 | 1 |
| GRH.Proof.Trace.tkVLiftBase | 0 | 0 | 0 |
| GRH.Scheme.Basic | 63 | 12 | 51 |
| GRH.Scheme.Morphisms | 56 | 0 | 56 |
| GRH.Scheme.Points | 27 | 0 | 27 |
| GRH.Shimura.GoodReduction | 7 | 0 | 7 |
| GRH.Shimura.GroupSchemes | 32 | 12 | 20 |
| GRH.Shimura.IntegralModel | 19 | 10 | 9 |
| GRH.Shimura.Model | 28 | 20 | 8 |
| GRH.Shimura.NeatLevel | 74 | 70 | 4 |
| GRH.Shimura.NormalGeneration | 12 | 0 | 12 |
| GRH.Shimura.p1aqIsometry | 27 | 27 | 0 |
| GRH.Shimura.p1aqRoots | 13 | 13 | 0 |
| GRH.Shimura.PEL | 69 | 49 | 20 |
| GRH.Shimura.ThetaCoords | 22 | 4 | 18 |
| GRH.Shimura.ThetaFunctions | 45 | 10 | 35 |
| GRH.Shimura.ThetaTorus | 23 | 6 | 17 |
| GRH.Shimura.TorusModels | 27 | 14 | 13 |
| GRH.Shimura.Uniformisation | 33 | 8 | 25 |
| GRH.SiegelWeil.MassRatio | 1 | 0 | 1 |
| GRH.SpecialFunctions.More | 124 | 119 | 5 |
| GRH.Statements | 7 | 6 | 1 |
| GRH.Topology.Compactness | 118 | 118 | 0 |
| GRH.Topology.Density | 6 | 6 | 0 |
| GRH.Topology.Filters | 117 | 117 | 0 |
| GRH.Topology.Groups | 87 | 87 | 0 |
| GRH.Topology.Induced | 6 | 6 | 0 |
| GRH.Topology.MatrixMaps | 37 | 37 | 0 |
| GRH.Topology.ProductMaps | 2 | 2 | 0 |
| GRH.Topology.RealNaturals | 3 | 3 | 0 |
| GRH.Topology.Subspaces | 12 | 12 | 0 |
| GRH.Topology.Sums | 149 | 149 | 0 |
| GRH.Topology.tkL3abDiscreteFinite | 8 | 8 | 0 |
| GRH.Topology.Tychonoff | 12 | 12 | 0 |
| GRH.Topology.Units | 35 | 35 | 0 |
| GRH.Trig | 128 | 128 | 0 |
| GRH.Weil.AdelePatch | 5 | 5 | 0 |
| GRH.Weil.Construction | 77 | 42 | 35 |
| GRH.Weil.Construction.FiniteHeisenberg | 16 | 15 | 1 |
| GRH.Weil.Construction.Local | 28 | 14 | 14 |
| GRH.Weil.Construction.ModelLaws | 2 | 0 | 2 |
| GRH.Weil.Construction2 | 46 | 41 | 5 |
| GRH.Weil.DualPair.Flip | 4 | 0 | 4 |
| GRH.Weil.DualPair.FourierCoefficient | 4 | 0 | 4 |
| GRH.Weil.DualPair.Lift | 15 | 7 | 8 |
| GRH.Weil.DualPair.PairSplitting | 24 | 11 | 13 |
| GRH.Weil.DualPair.PairSumNegation | 11 | 0 | 11 |
| GRH.Weil.FinitePartVacuum | 12 | 12 | 0 |
| GRH.Weil.Fock | 34 | 11 | 23 |
| GRH.Weil.Fock.RealVacBasic | 6 | 6 | 0 |
| GRH.Weil.Fock.RealVacBeta | 5 | 5 | 0 |
| GRH.Weil.Fock.RealVacContinuous | 6 | 6 | 0 |
| GRH.Weil.GaussSum.ShearInvariance | 16 | 0 | 16 |
| GRH.Weil.MixedModel.AdelicSum | 16 | 0 | 16 |
| GRH.Weil.MixedModel.NameWeilAction | 23 | 6 | 17 |
| GRH.Weil.MixedModel.ZeroTerm | 34 | 8 | 26 |
| GRH.Weil.ModelNorm | 5 | 5 | 0 |
| GRH.Weil.ModelNormed | 8 | 8 | 0 |
| GRH.Weil.ModelSubmodule | 5 | 5 | 0 |
| GRH.Weil.Operators | 9 | 0 | 9 |
| GRH.Weil.Periods.DegreeAndUnipotent | 12 | 8 | 4 |
| GRH.Weil.Periods.UnfoldingStep | 1 | 0 | 1 |
| GRH.Weil.Projections | 8 | 2 | 6 |
| GRH.Weil.QuadCycloWeil | 92 | 91 | 1 |
| GRH.Weil.RatBeta | 14 | 14 | 0 |
| GRH.Weil.RealData | 19 | 9 | 10 |
| GRH.Weil.StdGram | 1 | 1 | 0 |
| GRH.Weil.ThetaAverage | 40 | 40 | 0 |
| GRH.Weil.ThetaBound | 8 | 8 | 0 |
| GRH.Weil.ThetaNonzero | 4 | 4 | 0 |
| GRH.Weil.ThetaPeriod | 13 | 13 | 0 |
| GRH.Weil.ThetaSeries | 16 | 16 | 0 |
| GRH.Weil.ThetaSlot | 7 | 7 | 0 |
| GRH.Weil.Unramified | 50 | 49 | 1 |
| GRH.Weil.Unramified.AdelicBeta | 80 | 80 | 0 |
| GRH.Weil.Unramified.HeckeGL | 21 | 0 | 21 |
| GRH.Weil.Unramified.SphericalHecke | 23 | 0 | 23 |
| GRH.Weil.Unramified.VacuumBasic | 19 | 19 | 0 |
| GRH.Weil.Unramified.VacuumSetting | 22 | 22 | 0 |
| GRH.Weil.Unramified.VacuumSplit | 49 | 49 | 0 |
| GRH.Zeta | 97 | 97 | 0 |
| **total** | **24007** | **21020** | **2987** |
<!-- /blueprint-status -->
