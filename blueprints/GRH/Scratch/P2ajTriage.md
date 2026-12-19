# P2 triage (pass p2aj, 2026-12-19)

The New.grh audit entries in the P2 area are unchanged by this pass: 12 sorry sites (11 theorems) at the
start and 12 (11) at the end. None was closed and none was added. Nothing proved here is wired into the
New.grh path; the pass worked on the leaves under `p2ab.labelCharLaws.exists`.

## Correction to the p2ai triage

The p2ai note said that `greenTau.eq` (τ_P does not depend on the root) needs Green's theory, namely that the
cuspidal character vanishes off the elliptic classes. That is wrong. The source (GreenTau.lean, greenTau_eq)
proves it in a few lines from two other lemmas: `greenCuspidal_congr` (CuspidalSupport.lean) and the
Frobenius invariance of the Brauer lift.

- **`greenCuspidal_congr`.** C_η in dimension d depends only on η at the z with z^(q^d) = z. It rests on
  `IsCuspidal.exists_charpoly_eq_pow` (cuspidal functions live on the primary classes, where χ = P^j) and
  on `charpoly_endOnSub_mul_endOnQuot`.
- **Frobenius invariance of the Brauer lift.** The Frobenius power permutes the roots of a polynomial over
  k and preserves their multiplicity.

Both are elementary. This pass carries the argument out in the blueprint (below).

## Proved in this pass (all off the New.grh path)

- **`GRH.General.LinearAlgebra.InvariantCharpoly`** (new module, nothing admitted). For g on a
  finite-dimensional V and a g-stable U, bases of U and V/U give a basis of V indexed by the disjoint union.
  In that basis the matrix of g is block upper triangular, with the matrices of g|U and of g on V/U on the
  diagonal.
- **`GRH.General.LinearAlgebra.BlockCharpoly`** (new module, nothing admitted): the characteristic
  polynomial of a block upper triangular matrix is the product of the characteristic polynomials of its
  diagonal blocks, and the characteristic polynomial of an endomorphism is the same in any two bases.
- **`endCharpoly.sub_mul_quot`** (GRH.LocalGL.Hall): χ(g|U) χ(g on V/U) = χ(g). Its proof needs no
  admitted lemma. The theorem was moved below the `p2ad.endOnSub`/`endOnQuot` linearity helpers it uses;
  its statement is unchanged. Hall now has 1 admitted theorem (`hallFunctions.transpose`).
- **`greenTau.cuspidal`** (GRH.LocalGL.Green), proved from `greenTau.eq` and `greenCuspidal.cuspidal`. Two
  new lemmas carry it: `p2aj.irreducible.root_exists` (an irreducible P has a root in K) and
  `p2aj.blockAverageAt.smul_rankPart` (c · rankPart_d F has zero block averages when F does).
- **`greenTau.eq`** (GRH.LocalGL.Green). It rests on the admitted `IsCuspidal.primary_support` and
  `greenCuspidal.cuspidal` and on nothing else admitted. The Frobenius invariance of the Brauer lift is
  `p2aj.brauerLift.frobenius` in the new module GRH.LocalGL.BrauerFrobenius (nothing admitted): the Frobenius
  power permutes the roots of a polynomial over k and preserves their multiplicities.
- **`charName.spec`** (GRH.LocalGL.Green), proved outright. Two lemmas carry it:
  `p2aj.unitChar.onto` (u ↦ T(u) maps the units of k onto the (q−1)-th roots of unity, by counting) and
  `p2aj.theta.base`.
- **`charName.mul`, `charName.onto` and `charName.pow_eq_one`** (GRH.LocalGL.Green), proved from
  `charName.spec` with the `p2ajx` helpers. None of them rests on an admitted lemma.
- **`HasFixedField.prime_degree`** (GRH.LocalGL.Shintani), proved outright: the fixed field of σ is an
  intermediate field, the tower law applies, and `extensionDegree.eq_one_iff` finishes it.
- **Admitted theorems per module after the pass**: Green 10 → 4, Hall 2 → 1, Shintani 15 → 14. The new
  modules InvariantCharpoly, BlockCharpoly and BrauerFrobenius have none.
- **Helpers in GRH.LocalGL.Green for `greenTau.eq`**:
  - `p2aj.greenCuspidal.congr` is greenCuspidal_congr. It rests on the admitted `IsCuspidal.primary_support`
    and `greenCuspidal.cuspidal`.
  - `p2aj.thetaChar.frobenius`: θ_{x^(q^i)}(z) = θ_x(z^(q^i)) when z^(q^d) = z.
  - `p2aj.primary.root_fixed`: a root of a factor of P^j is fixed by the d-th Frobenius power.
  - `p2aj.root.unit`: a root w of P with P(0) ≠ 0 satisfies w^(Q−1) = 1, Q ≥ 2.
  - Degree lemmas for characteristic polynomials and powers.
  - `p2aj.rankPart.congr` and `p2aj.brauerTerms.congr`.

## What `p2ab.labelCharLaws.exists` still needs

The rewiring through `p2ad.labelCharLaws.exists_of_green` is still not made, because it would add these
admitted leaves to the New.grh path:

- `hallFunctions.transpose` (a matrix is similar to its transpose: rational canonical form or the PID
  structure theorem).
- `greenCuspidal.cuspidal`, which needs `blockAverage.mulMu`, which needs `hallMoebius.semisimple`
  (Crapo complementation).
- `IsCuspidal.primary_support` (the Fitting decomposition ker P(g)^N ⊕ range P(g)^N, together with
  `endCharpoly.nilpotent_power`).

## Off-path false statement (unchanged from p2ai)

`normDetSq.eq_of_basis` (Proof/Rows/RowVolume.g17:60) has no premise that u is linear. See the p2ai note
for the counterexample.
