# P2 triage (pass p2ak, 2026-12-19)

The New.grh audit entries in the P2 area are unchanged by this pass: 12 sorry sites (11 theorems) at the
start and at the end. None was closed and none was added. The work went into the leaves under
`p2ab.labelCharLaws.exists` (the entry with the fewest missing facts, per the p2ai/p2aj triage).

## The leaves under `p2ab.labelCharLaws.exists` (through `p2ad.labelCharLaws.exists_of_green`)

Audit of `p2ad.labelCharLaws.exists_of_green` at the start of this pass: three admitted leaves,
`IsCuspidal.primary_support`, `greenCuspidal.cuspidal`, `hallFunctions.transpose`.

After this pass: `greenCuspidal.cuspidal` is proved and its audit shows no sorry (global choice only).
Two leaves remain:

- **`hallFunctions.transpose`** (GRH.LocalGL.Hall): a matrix is similar to its transpose. Needs the
  rational canonical form or the structure theorem for torsion modules over k[X] (or Smith normal form of
  X − A). Nothing in Cumulus or the blueprint provides it.
- **`IsCuspidal.primary_support`** (GRH.LocalGL.Cuspidal): a cuspidal F vanishes at g unless χ_g = P^j.
  Source (CuspidalSupport.lean): take a monic irreducible factor P of χ_g and N with
  V = ker P(g)^N ⊕ range P(g)^N (Fitting); C = ker P(g)^N is g-stable; every block triangular extension
  of (g|C, g on V/C) is conjugate to g (the blocks have coprime characteristic polynomials: a Sylvester
  equation); so blockAverage F (g|C, g on V/C) = F(g) ≠ 0 and cuspidality forces V/C = 0, i.e. P(g)
  nilpotent; then `endCharpoly.nilpotent_power` (also admitted) gives χ_g = P^j.
  The p2ak tools help with the conjugacy step: `p2ak.semisimple.block_split` already turns a stable
  complement into a conjugacy with the block diagonal map (the shear `p2akShear` by the graph of the
  complement); `p2ak.lowSpace.*` identify {0} × U and (W × U)/({0} × U).

Rewiring p2ab through exists_of_green now would replace one entry by these two, so it was not done.

## Proved in this pass (all off the New.grh path)

- **GRH.LocalGL.Crapo** (new, nothing admitted): Crapo's complementation theorem on the lattice of
  g-stable subspaces (`p2ak.crapo`): if m sums to zero below every nonzero stable X and m(V) ≠ 0, every
  stable W has a stable complement. Helpers: lattice operations on stable subspaces, the modular law,
  a ⊆-maximal disjoint stable subspace (least count), `p2ak.groupFiniteSum.single_support`.
- **GRH.General.Algebra.RootMultiplicityProduct** (new, nothing admitted): over a field, the root
  multiplicity of pq is the sum (`p2ak.polyRootMultiplicity.mul`) and the root set of pq is the union
  (`p2ak.polyRootSet.mul`).
- **GRH.LocalGL.Cuspidal**: 7 → 4 admitted.
  - `hallMoebius.semisimple` (Hall.isSemisimple_of_mu_ne_zero) from `p2ak.crapo` and
    `hallMoebius.sum_stable`. Moved below `hallMoebius.sum_stable`, statement unchanged.
  - `blockAverage.mulMu` (δ(B·μ)(a, b) = μ(a) μ(b) B(b ⊕ a)), through
    `p2ak.blockAverageAt.mulMu` (the same at an endomorphism a of any V),
    `p2ak.semisimple.block_split` (a semisimple block triangular map has the values of its block diagonal
    part) and `p2ak.blockSlice.moebius` (δμ(a, ·) = μ(a) μ, by least counterexample on dim V with the
    Mackey formula and `p2ae.cancel_constOne`). Moved below `p2ad.mulMu.hall`, statement unchanged.
  - `greenCuspidal.cuspidal` (Hall.isCuspidal_greenCuspidal) from the Mackey formula,
    `p2ak.blockSlice.mulMu_additive`, `p2ak.brauerLift.directSum` (β(b ⊕ u) = β(u) + β(b), from
    `endCharpoly.sub_mul_quot`, `p2ak.brauerLift.hallAt` and `p2ak.rootSum.mul`) and
    `hallMoebius.sum_stable`. Moved below the helpers, statement unchanged.
  - The module's single section `Cuspidal` was split into `Cuspidal`, `CuspidalBlocks` (no ℂ ring
    notation: `arith` on naturals misreads under it) and `CuspidalTail` (the same two notations as before).
  - Audits: `greenCuspidal.cuspidal`, `blockAverage.mulMu`, `hallMoebius.semisimple` rest on no sorry.
- Remaining admitted in Cuspidal: `greenCuspidal.mul_constOne` (unused), `endCharpoly.nilpotent_power`,
  `IsCuspidal.primary_support`, `invertibleMatrices.card` (unused).

## Off-path false statement (unchanged from p2ai)

`normDetSq.eq_of_basis` (Proof/Rows/RowVolume.g17:60) has no premise that u is linear.

# Pass p2al (2026-12-19): hereditary sorry list of `p2ab.labelCharLaws.exists`

At the start of p2al `p2ab.labelCharLaws.exists` (LocalGL/Green.g17:2728) is itself a bare `sorry`, so its
audit is the single entry `sorry.GRH.LocalGL.Green.p2ab.labelCharLaws.exists`. Its intended proof is
`p2ad.labelCharLaws.exists_of_green` (LocalGL/LabelCharExistence.g17:551, which imports Green), whose
hereditary sorry list is:

1. `hallFunctions.transpose` (LocalGL/Hall.g17:629): a matrix is similar to its transpose (needs the
   cyclic decomposition / rational canonical form; nothing in Cumulus or the blueprint).
2. `IsCuspidal.primary_support` (LocalGL/Cuspidal.g17:4952), whose planned proof also uses
   3. `endCharpoly.nilpotent_power` (LocalGL/Cuspidal.g17:4935).

Order of work (deepest first): 2 (with 3 kept as the existing admitted lemma if needed), then 3, then 1.
P2 sorry sites on the New.grh path at the start (AUDIT.md): 12.

# Pass p2al, second session (2026-12-26)

Start of this session (branch grant/grh-cloud-audit-p2al, head 23f8b4d0): `p2ab.labelCharLaws.exists`
(LocalGL/Green.g17:2729) is a bare `sorry`; its intended proof `p2ad.labelCharLaws.exists_of_green`
(LocalGL/LabelCharExistence.g17:551) rests hereditarily on exactly two sorries:

1. `sorry.GRH.LocalGL.CuspidalSupport.p2al.cyclic.charpoly.1882.1` (the last step of the cyclic
   subspace lemma: the characteristic polynomial of A on the Krylov span is P);
2. `sorry.GRH.LocalGL.Hall.hallFunctions.transpose.636.1` (a matrix is similar to its transpose).

(`IsCuspidal.primary_support` and `endCharpoly.nilpotent_power` were proved in the first p2al session,
from `p2al.cyclic.charpoly`.) P2 sorry sites on the New.grh path at the start (AUDIT.md): 12.

## Second p2al session: what was done

- `p2al.cyclic.charpoly` (LocalGL/CuspidalSupport.g17) proved: the characteristic polynomial of A on the
  Krylov span of c is a monic multiple of P of degree ≤ deg P, hence P (new helpers
  `p2al.monic.eq_of_multiple`, `p2al.mulVec.zero_rect`). CuspidalSupport now has no admitted theorem.
- `p2ab.labelCharLaws.exists` is now proved from `p2ad.labelCharLaws.exists_of_green`; it moved with
  `labelCharMap.spec` from LocalGL/Green.g17 to the end of LocalGL/LabelCharExistence.g17 (statements
  unchanged; LabelCharExistence imports Green, so the proof could not live in Green). LocalGL/Labels.g17
  now imports GRH.LocalGL.LabelCharExistence instead of GRH.LocalGL.Green (this adds HallComm,
  LabelCharExistence and UfdMultiplicative to the New.grh closure; no theorem or definition name of
  those three modules collides with a name elsewhere in the closure).
- `hallFunctions.transpose` is proved. It moved from LocalGL/Hall.g17 to LocalGL/HallComm.g17 (after
  `p2ad.dualMatrix`) and gained the premise `finiteK : FiniteField(K)`: the source states
  simClassOf_eq_dualMap under `variable [Finite k]` (MackeyFormula.lean:139). The premise is threaded
  through `p2ad.hallAt.dual`, `p2ad.hallAt.ann_quot`, `p2ad.hallAt.ann_sub` (HallComm helpers, all
  called only under FiniteField). HallComm imports the new module GRH.LocalGL.HallTranspose.
- GRH.LocalGL.HallTranspose (new, nothing admitted): every endomorphism of a finite-dimensional space
  over a finite field is self-dual (`P2alSelfDual`: a linear isomorphism V → V* intertwining g with
  φ ↦ φ ∘ g), by strong induction on the dimension (`p2al.selfDual.upTo`):
  - cyclic case (`p2al.selfDual.cyclic`): ψ(A^i c) = f ∘ A^i for the dual form f of the Krylov basis;
  - Fitting split by an irreducible factor P of the characteristic polynomial (`p2al.fitting.split`);
  - primary case: c with P(A)^k c ≠ 0 = P(A)^(k+1) c has a Krylov span of dimension (k+1) deg P
    (`p2al.primary.indep`, `p2al.krylov.finrank`) with an A-stable complement, the kernel of
    w ↦ (f(A^j w))_j (`p2al.krylov.split`);
  - direct sums of self-dual pieces are self-dual (`p2al.selfDual.directSum`), transport along
    coordinates (`p2al.selfDual.transport`, `p2al.selfDual.of_coord`).
- Not attempted: `labelIdem.orthogonal` (Labels.g17:680, 691) needs Green's theorem that the Ξ_c are
  irreducible and orthonormal; nothing toward it exists yet.

End of the second p2al session: the audit of `p2ab.labelCharLaws.exists` (and of `labelCharMap.spec`) lists
no sorry. P2 sorry sites on the New.grh path: 12 at the start, 11 at the end (the entry
`sorry.GRH.LocalGL.Green.p2ab.labelCharLaws.exists` is gone; nothing was added). Admitted theorems per
module now: Hall 0 (was 1), CuspidalSupport 0 (was 1), HallComm 0, HallTranspose 0, LabelCharExistence 0,
Green 3 (was 4; the moved entry), Cuspidal 2 (unused: greenCuspidal.mul_constOne, invertibleMatrices.card),
Labels 15 (unchanged).

# Pass p2am (2026-12-27)

Start (branch grant/grh-cloud-audit-p2am, merged with grant/grh-blueprint): AUDIT.md still lists
`sorry.GRH.LocalGL.Green.p2ab.labelCharLaws.exists`, but that entry was closed by p2al; the audit of
`p2ab.labelCharLaws.exists` (LocalGL/LabelCharExistence.g17) is complete with no sorry. P2 sorry sites on the
New.grh path: 11 (10 theorems) at the start, 11 (10 theorems) at the end; nothing added, nothing removed.

`labelIdem.orthogonal` (Labels.g17, two sites) cannot close in one pass: its proof
`p2acL.labelIdem.orthogonal_of_irreducible` (LabelIdempotents.g17) needs Green's theorem
`IsLabel.irreducible_character` (Wedderburn-level irreducibility criterion `virtualChars.irreducible_criterion`,
`labelChar.degree_bounds`, the Brauer-lift/Shintani lifts) and the orthonormality `rankInner.labelChar`.
Wiring it now would trade one admitted theorem for two (or three), so it was not done.

## Done (new module GRH.LocalGL.LabelOrthonormal, off the New.grh path)

- Induction on labels: `p2am.label.factor` (a label of positive degree has a monic irreducible factor) and
  `p2am.label.quotient` (c = P c₀ with c₀ a label of degree r − deg P, P ∤ c₀, P a label of positive degree).
- `rankInner.labelChar` (orthonormality of the Ξ_c), `skew.greenTau_labelChar`, `rankInner.labelChar_mul_constOne`,
  `skew.detChar_labelChar`, `labelChar.rankPart`: moved from Labels.g17 (statements unchanged) and proved.
  `labelChar.rankPart` audits complete (no sorry) via `p2am.hallMul.concentrated` (a product of functions
  concentrated in dimensions a, b is concentrated in a + b).
- `greenTau.orthonormal` and `greenTau.skew_constOne`: moved from Green.g17 (statements unchanged) and proved
  from the torus formula `rankInner.greenCuspidal_mulMu` (Green.g17, admitted) through
  `p2am.greenTau.inner_torus` (signs, rank parts, ⟨C_η, C_ζ⟩_d = ⟨C_η, β_ζ μ⟩_d, F = k(x)) and
  `p2am.rankInner.greenCuspidal_constOne`. `greenTau.skew_constOne` rests on the torus formula alone
  (`p2am.theta.mean_zero`, the vanishing of the mean of conj θ_x over k(x)ˣ for x ≠ 1, is proved: |k(x)| = q^d,
  `p2aj.unitChar.onto` over the over-extension K/k(x), and reindexing by z ↦ wz).
- `p2am.torus.brauer_sum` is proved (orthogonality of θ_x and θ_v on k(x)ˣ: `p2am.theta.pair_zero`,
  `p2am.theta.pair_one`; conjugates of y among the roots of P: `p2am.orbit.count`; the double sum swapped with
  `p2ad.sum_swap`) from `p2am.brauer.mulLeft` (admitted): β_η(y ↦ zy) on k(x) is Σ_{i<d} η(z^(q^i)). Its missing
  step: the characteristic polynomial of y ↦ zy on k(x) is minpoly(z)^(d/deg z) (`endCharpoly.nilpotent_power`
  applies once matPolyEval of the matrix of y ↦ zy at minpoly(z) is shown to vanish; no lemma links matPolyEval of
  linearToMatrix(g) with polynomial evaluation of g), then the roots z^(q^i) with multiplicity d/deg z.
- Remaining leaves under `rankInner.labelChar` and `greenTau.orthonormal`: the torus formula
  `rankInner.greenCuspidal_mulMu` (Green.g17) and `p2am.brauer.mulLeft`. Under `greenTau.skew_constOne` and
  `rankInner.labelChar_mul_constOne`: the torus formula alone.
- `skew.detChar_labelChar` additionally rests on `labelChar.linear`. Proved toward it: μ = −1 in dimension 1
  (`p2am.hallMoebius.dim_one`) and C_η = −β_η in dimension 1 (`p2am.greenCuspidal.dim_one`), through
  `p2am.hallMul.vanish_one` (F, H vanishing in dimension 0 ⇒ F ∗ H vanishes in dimension 1). Still missing: the
  determinant and the characteristic polynomial X − a of a 1 × 1 matrix (a), and rootSum at X − a.
- For `labelIdem.orthogonal` the open inputs are now `IsLabel.irreducible_character`, the torus formula and
  `p2am.brauer.mulLeft`; wiring it through `p2acL.labelIdem.orthogonal_of_irreducible` (LabelIdempotents.g17,
  after moving labelIdem.orthogonal and its users behind LabelOrthonormal) still trades one admitted theorem for three.

Labels.g17 now has 5 fewer admitted theorems (moved), Green.g17 2 fewer (moved); LabelOrthonormal has one
admitted theorem (`p2am.brauer.mulLeft`).
