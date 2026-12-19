# P2 triage (pass p2ai, 2026-12-18)

Eleven AUDIT entries in the P2 area at the start of the pass. What each still needs:

| Entry | Still needs | Cost |
|---|---|---|
| LocalGL.Green `p2ab.labelCharLaws.exists` | Already proved as `p2ad.labelCharLaws.exists_of_green` (GRH.LocalGL.LabelCharExistence: UFD k[X], ufdMulMap.exists, hallRing.comm_ring, greenTau.hall). Needs only rewiring: move `labelCharMap.spec` behind LabelCharExistence and point Labels at it; check that exists_of_green's audit adds nothing. | cheapest, target |
| LocalGL.Labels `labelIdem.orthogonal` (two steps) | Green's theorem: Ξ_c irreducible for a label c, and ⟨Ξ_c, Ξ_d⟩ = δ_cd (orthonormality of the Deligne–Lusztig/Green characters); then e_c² = e_c, e_c e_d = 0 from the idempotent formula (GRH.General.Groups.IrreducibleIdempotents). | very large |
| Rows `p2z.classCount_groupOrder_le` | card_stdClasses_le_exp: Minkowski class number bound of E (card_classes_le, not in the blueprint), [K₀ : K(a)] ≤ N(a)^{n²} (`principalLevel.index_le`, admitted, L3), surjection U\G_f/K ← classes × K_f/K; card_GL_dvd_chosenGroupOrder; le_of_hasLogBound arithmetic. | large |
| Rows `p2x.iota_principalRep` | Data.groupLift (k ∈ K₀ reducing to diag(t,1)) and K_f-equivariance of each theta lift liftY_i and of toAlgForm (Weil representation commutes with the dual pair). | large |
| Rows `Data.volume_iota_eq_prod_liftVolume` | auxLift injective + hasSum_inner, triLift, common Hecke/Rallis, inner_weightedChain_eq, normDet_sq_eq_pow_mul_det, det_heckeOnGood_eq, CostsSquares of the constant. | very large |
| Rows `heightLe_liftVolume_ratio` | LiftVolumeHeight.lean chain (congruence heights of λ_j, fit families). | very large |
| Rows `Data.volumeRowRatios_heightLe` | crude_rows, exists_extend_basis_of_span_eq_top, one_determinant, covolume bounds, integralForms, classAut_eq_bot. | very large |
| Filling `Data.poincare_fills_rows` | abstract filling theorem (Filling.Fits), bad_share_le, ramifyingOp.finrank_comap_and_short. | very large |
| Filling `p2u.fillingBesselAt.exists` | Bessel system existence at each infinite place (Schur bounds, band limits, kernel_fix integral identity). | very large |
| Filling `p2v.fillingClassUnip0.discrete` | countability done; needs discreteness of ratToInf(𝖴⁰_c) in ∏_v G₁ and a countable measurable cover meeting each orbit at most once (Lindelöf, cutoff count). | large |
| Endgame `p2f.columnForms.span_short` | span_isShort_eq_top at the columns: classAut_columnLevel_eq_bot, cycloConductor_mem_different, sum_height_mul_kappa_le, le_of_hasLogBound. | large |

## Findings of this pass

- `p2ab.labelCharLaws.exists`: the rewiring through `p2ad.labelCharLaws.exists_of_green` was made and audited, then reverted.
  The audit of exists_of_green shows two admitted leaves that are not on the New.grh path today:
  `GRH.LocalGL.Hall.hallFunctions.transpose` (a matrix is similar to its transpose; the source uses Mathlib's
  structure theorem for torsion modules over a PID, `equiv_directSum_of_isTorsion`, which the blueprint does not have)
  and `GRH.LocalGL.Green.greenTau.cuspidal` (only its first conjunct, τ_P ∈ Hall k, is used; it needs `greenTau.eq`,
  i.e. that rankPart_d C_θ does not depend on the root, which for d ≥ 3 is the vanishing of the cuspidal character
  off the elliptic classes: Green's theory). Closing p2ab this way adds two entries for one.
- `labelIdem.orthogonal`: `p2acL.labelIdem.orthogonal_of_irreducible` (GRH.LocalGL.LabelIdempotents) proves it from
  `IsLabel.irreducible_character` and `rankInner.labelChar`; `IsIrrChar.idempotent` and `IsIrrChar.orthogonal`
  audit complete. Wiring it (tried, reverted) trades the two in-proof steps for those two Green's-theorem lemmas,
  an open split, so it was not kept. Neither lemma follows from the other with what is proved
  (e_c² = e_c needs Ξ_c = ±χ irreducible, which needs Ξ_c to be a virtual character; e_c e_d = 0 needs Ξ_c ≠ Ξ_d).
- `p2v.fillingClassUnip0.discrete`: the measurable family O must be partial transversals of the left action of
  Γ = ratToInf(𝖴⁰_c); without the discreteness of Γ no such family exists, so the step needs the lattice argument of
  `finite_classUnip_inter_compact` (E discrete in its adeles, `isCovolOneLattice_ratAdeles.finite_preimage`) and the
  general `hasCutoff_count`.
- `p2z.classCount_groupOrder_le`: `ratPointsFin.finite_classes` (on the path) gives finiteness only; the bound needs
  the quantitative class count `card_classes_le` (shortBasisConst, Minkowski's second theorem for hermitian lattices)
  and `principalLevel.index_le` (admitted, off the path).
- Off the path but wrong as stated: `normDetSq.eq_of_basis` (Proof/Rows/RowVolume.g17:60) has no premise that u is
  linear or that inner2 is an inner product; for U = ℂ, the orthonormal bases (1) and (i), inner2 the standard
  product and u with u(1) = 0, u(i) = 1, the Gram determinants are 0 and 1, so normDetSq = ⋃{0, 1} differs from one
  of them. The source has these through the types of u : U →ₗ[ℂ] V of inner-product spaces.

Conclusion: no P2 entry closes in one pass; each needs a deep theorem (Green's theory, the PID structure theorem,
lattice discreteness and cutoffs, hermitian class-number bounds, theta-lift equivariance, or the Rows/Filling chains).

## Results of the pass

- AUDIT entries in the P2 area: 12 sorry sites (11 theorems) at the start, 12 (11) at the end. None closed;
  none added. The two rewirings above were made, checked (GRH.LocalGL.Labels checked with the labelIdem
  rewiring) and reverted, since each adds as many open lemmas to the path as it removes or more.
- Proved off the path, in the P2 modules: `frobeniusPow.fixed_iff` and `polyAlgebraRootSet.frobenius_orbit`
  (GRH.LocalGL.Green, 12 → 10 admitted), through the new module GRH.General.Algebra.FrobeniusFixed (nothing
  admitted): for a root x of an irreducible P over a finite field k with q elements, x^(q^m) = x iff deg P ∣ m;
  the q^i-th powers of x are roots; the orbit {x^(q^i) : i < deg P} has deg P distinct elements and is the
  whole root set; every root is simple. These are the Frobenius-orbit facts `greenTau.eq` will use.
- Admitted theorems per module (check --json admitted field): Green 10, Labels 16, Hall 2, p2zNormSq 1,
  tkE2MonomialVector 1, RowVolume 4, LiftVolumeHeight 1, tkE2VolumeHeights 1, tkAShortTools 1,
  FillingTheorem 1, PoincareSeries 3.
