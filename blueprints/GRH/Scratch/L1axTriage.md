# L1 triage (l1ax pass)

L1's remaining New.grh audit entries, both in
`GRH/Proof/Curve/ConjugateGenerator.g17`, both leaves (body `sorry`, so a
per-theorem audit lists only the entry itself):

- `JetConjugateBound.vacuum` (line ~532)
- `JetConjugateBound.generator` (line ~543)

Source: `grh-compact/src/New/Curve/ConjugateGenerator.lean`,
`exists_isJetConjugate_generator` (one proof for both parts).

## What the source proof uses

| Fact (source) | Blueprint counterpart | Status | Needed by |
|---|---|---|---|
| `CMLattice.complex_multiplication_theta` (Lib/CM/FormalGroup/FormalHeight.lean) | none (FormalGroup.g17 header: "Not stated") | missing | vacuum (the bound at σ), generator |
| its proof inputs: `exists_taylorVia_twistedTranslate_theta`, `classGroup_sq_bijective` | `twistedTranslate.conjugate` (CM/MainTheorem.g17:75), `QuadFractionalIdeal.principal_of_sq` (CM/FormalGroup.g17:143) | admitted, L4, off path | via the above |
| `exists_finitePart_of_isTightFrame` | `frameSection.exists` (Proof/Curve/FrameSections.g17:153) | admitted, L1, off path | both |
| `isTightFrame_zeta_pow` | `zetaPowers.tight_frame` (Proof/Curve/TightFrameExists.g17:537) | proved | both |
| `norm_gal_vacuumRoot` | `vacuumRoot.norm_gal` (Proof/Curve/PeriodDefs.g17:104) | admitted, off path | generator (abs t² = 1/Ω) |
| `CMLattice.chowla_selberg` | `ChowlaSelbergUnit.exists` (CM/FormalGroup.g17:166) | admitted, already on path | generator |
| `isAlgebraic_of_padic`, `norm_a₁_le_one` | `tkH4.isAlgebraic_of_padic` (Heights), `IsCMLattice.integral` (CM/LocalHeight.g17:56) | admitted/partial | vacuum (the constant M) |
| `IsAppellHumbert.isCompact_range_norm_thetaShift` | none | missing | vacuum (the constant M) |
| `θ_ϱ`, `rho_finVec_mem_finitePart`, `heisRep_right_rho`, `dataInner_rho_of_vacElem` | `spaceTheta.heis`, `spaceFinitePart.heis/.vacuum` (Weil/Construction2.g17) | admitted, L4, off path | both |
| `denseRange_finiteImage`, `isLocallyConstant_rho_finVec`, `exists_finiteImage_approx` | none | missing | generator (B σ from the cluster point) |
| ultrametric sum bound in ℂ_p (`IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg`) | see below | general fact | vacuum (integrality of c·vac) |

## Verdict

Neither entry can be closed outright this pass: both need the soft CM main
theorem for theta functions (`complex_multiplication_theta`), which is not
stated in the blueprint, plus at least three admitted off-path facts
(`frameSection.exists`, the Weil-representation facts, and for the generator
`vacuumRoot.norm_gal` and the density/local constancy of finite images).
Closing either one by citing them would put 4+ new admitted theorems on the
path in place of 1, against the net rule.

The vacuum part has fewer missing facts (no density/cluster-point argument,
no |t|² computation), so it is the one to attack first once
`complex_multiplication_theta` is stated (L4) and `frameSection.exists` is
proved (L1).

## Second l1ax session (Dec 26)

Quick audit again: both entries are still leaves (`sorry` bodies), so the
per-theorem audit of each lists only itself; `JetConjugateBound.exists`
rests on exactly the two. The verdict above stands: no entry can be closed
without `complex_multiplication_theta` (not stated; L4) and
`frameSection.exists` (admitted, a deep CM/Weil fact).

Proved this session (all sorry-free by per-theorem audit, none yet on the
path, each a step of the source proof stated from premises so that using
it adds no admitted lemma):

| Step of exists_isJetConjugate_generator | Blueprint theorem | For |
|---|---|---|
| ‖t‖² = Ω⁻¹ (`convert congr(norm_gal_vacuumRoot * π / chowla_selberg σ)`) | `tkL1ax.conjugateScale.normSq` (ConjugateGenerator), with `tkL1ax.conjugateScale.algebra`, `tkL1ax.rootDiscE.pos` | generator |
| N^{2fn}(e^M)^{kn} ≤ (e^{(C+4)N²})ⁿ (`le_exp_log`, `log_le_self`, `Nat.le_ceil`) | `tkL1ax.expPow.bound` (General/Analysis/ExpPowerBound) | vacuum |
| `norm_sum_le`, `sum_le_card_nsmul` under σ | `tkL1ax.complexAutomorphism.sum_abs_le` (General/Analysis/ConjugateSumBound) | vacuum |
| `norm_prod`, `prod_const` under σ | `tkL1ax.complexAutomorphism.prod_abs_le` (same) | vacuum |
| `norm_mul` at a place, `‖(m:ℂ_p)‖ ≤ 1`, integrality of m·z and of Σ m·z_j | `tkL1ax.padicPlaceNorm.mul`, `.natural_le_one`, `.natMul_le_one`, `.natMulSum_le_one` (General/PadicPlaceSum) | vacuum |
| `← numInfPlaces, card_infinitePlace_E, Nat.totient_le` (f ≤ N₁) | `tkL1ax.cmTypeE.card_le` (Proof/Curve/CmTypeCount) | vacuum |
| the chain above assembled: \|σ(Σ_J Π_V w)\| ≤ (e^{(C+4)L²})ⁿ | `tkL1ax.complexAutomorphism.sumProd_le` (General/Analysis/ConjugateExpBound) | vacuum |
| the last two goals of the vacuum part: c·vac(x) = Σ_J Π_I w gives VacuumScaleAt(P, C+4, s, V, c) | `tkL1ax.vacuumScale.of_sums` (Proof/Curve/VacuumScaleSteps) | vacuum |

`tkL1ax.conjugateScale.normSq` takes |σ(s₀)|² = rd_E/√d (the conclusion of
`vacuumRoot.norm_gal`) and area(C^σ) = |Ω_σ|²√d/2 (part of
`complex_multiplication_theta`) as premises.

With `tkL1ax.vacuumScale.of_sums` the vacuum entry reduces to producing,
for each standard V, c ≠ 0 and the representation c·vac(x) = Σ_{j∈J}
Π_{i∈I} w_x(j)(i) with integral products and conjugate bounds e^M, M
independent of s and V. What the vacuum part still needs for that: (1) `frameSection.exists`
(F, its integral translate values and its vacuum expansion); (2) the
bound M on |σ(U_y θ(0))| over y and σ (complex_multiplication_theta,
`isAlgebraic_of_padic`, `isCompact_range_norm_thetaShift`); (3) the
Weil-representation identities turning the vacuum expansion into
c·vac(x) = Σ_j (translate values of F) (`spaceTheta.heis`,
`dataInner_rho_of_vacElem`, `heisRep_right_rho`; L4). The generator part
needs (1), (3), the density/local constancy of finite images, and
`vacuumRoot.norm_gal`.

## l1ay pass (Dec 27)

Start: 2 L1 entries on the New.grh path (AUDIT.md: `JetConjugateBound.vacuum`,
`JetConjugateBound.generator`), both leaves. The verdict above still
stands: neither can be closed without `complex_multiplication_theta`
(unstated, L4), `frameSection.exists` (admitted) and the Weil-representation
identities (L4). End: 2 (unchanged; nothing was split).

Proved this pass (sorry-free by per-theorem audit of `tkL1ay.vacuumScale.of_expansion` and `tkL1ay.padicPlaceNorm.natMulMul_le_one`, off the path until the entries use them):

| Step of exists_isJetConjugate_generator | Blueprint theorem | For |
|---|---|---|
| `map_sum`, `map_smul` for a ℂ-valued linear form | `tkL1ay.linearForm.map_sum`, `.map_smul` (General/Algebra/LinearFormSum) | vacuum |
| application law of a set-builder graph | `tkL1ay.pairGraph.apply` (same) | — |
| hc: θ applied to the vacuum expansion, Σ_j m ℓ(ϱ(x_j)vac) θ(ϱ(−x_j)F) = \|J\| ℓ(F) θ(vac) | `tkL1ay.vacuumExpansion.apply_form` (Proof/Curve/VacuumExpansionValues) | vacuum |
| hc at θ = θ∘ϱ(αx): \|J\| ℓ(F) vac(x) = Σ_j (expansion values) | `tkL1ay.vacuumExpansion.scaled_vacValue` (same) | vacuum |
| integrality of the terms m·z·w of the evaluated expansion | `tkL1ay.padicPlaceNorm.mul_le_one`, `.natMulMul_le_one` (General/PadicPlaceProduct) | vacuum |
| the vacuum part from a vacuum expansion: c = \|J\| ℓ(F) is a vacuum scale for ⌈M⌉+4 given the factorisation, integrality and conjugate bounds of the expansion values | `tkL1ay.vacuumScale.of_expansion` (Proof/Curve/VacuumScaleExpansion) | vacuum |

With `of_expansion` the vacuum entry needs, at each standard V: a vacuum
expansion of the frame section F (`frameSection.exists`, its
`VacuumExpansionOf` clause), the linearity of θ∘ϱ(αx) and of ℓ on 𝒮(V)
and the module structure of 𝒮(V) (Weil, L4), a linear form ℓ with
ℓ(F) ≠ 0 (the source's dataInner(vacElem)∘ϱ(−x_{j₀}), hj), the factorisation
θ(ϱ(αx)ϱ(−x_j)F) = Π_i (translate values) (`frameSection.exists` plus the
Heisenberg composition law, L4), and the bound M on the conjugates of the
monomial-section values (`complex_multiplication_theta`).
