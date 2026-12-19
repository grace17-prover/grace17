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
