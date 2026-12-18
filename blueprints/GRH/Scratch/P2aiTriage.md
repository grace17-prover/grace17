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

Plan: close `p2ab.labelCharLaws.exists` by the rewiring above.
