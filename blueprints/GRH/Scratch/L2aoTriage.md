# L2ao triage of the eight assigned New.grh audit entries

Source proofs: grh-compact/src/New/Columns/LocalStatement.lean (lines 180–307),
New/Columns/ChainValuation.lean, New/Columns/JetExponentBound.lean,
New/Selmer/FitTwistsExist.lean, Mathlib MeasureTheory/Measure/Haar/Basic.lean.
"Exists" = proved (not admitted) in the blueprint or Cumulus.

Common base for the five chainBmu entries: chainBmu = csNWChainBmu =
restrictToY ∘ chainCombValue (GRH.Proof.Seesaw.LiftChains:174), the chain
of definite lifts csNWDefiniteLift (GRH.Proof.Exchange.DefiniteChain:176).
Exists: definiteChainValue.eq_of_sequence, p1j.definiteSequences.agree,
p1j.chainBmu.apply, weightGauge.moduleSum_le, weightGauge.scale_le,
weylNormSq.moduleSum_le_sum, weylNormSq.add_le_sq(_of_le),
tkL2ai.padicNorm_* (LocalStatement), tkL2ah.chainBmu.scale.
Admitted but OFF the path (using them adds entries): csNWDefiniteLift.mem,
csNWRestrictToY.mem (DefiniteChain:808, :823), IsMarked.hasType_markOperator
(MarkedPrimeType:21). Missing everywhere: existence of the definite lift
sequences (so linearity/homogeneity of chainBmu), every gauge or norm
estimate for a definite lift.

| # | entry (file:line) | statement | facts the proof needs | exist | missing |
|---|---|---|---|---|---|
| 1 | tkL2ai.chainBmu.levelForm (LocalStatement:895) | B_μφ ∈ levelForms(liftLevelSetting ϑ) for every column φ, every good Ψ | restrictToY lands in algForms on Y_m; level invariance of B_μφ under lastResLevel(ϑ) with lastLevelChar(ϑ) | csNWRestrictToY.mem (admitted, off path); iotaValue.mem_levelForms (admitted, on path) covers only the seesaw datum at ramified φ | the invariance for an arbitrary good Ψ: the source never proves it (Bμ is typed into AlgForm); DOUBTFUL, see below |
| 2 | tkL2ah.chainBmu.divisible_at_N (:1058) | at p = N, a submodule S of index N^l, l ≤ 4mfb·dim, with gauge B_μφ ≤ N^{3mfb} for ramified φ ∈ S | exists_indexDvd_fourierOp_pow (LiftCharacters.lean), gaugeLe_Bmu_at_N (TwistedHeckeType.lean), IndexDvd.comap | IndexDvd (def), tkL2ah.IndexDvd.refl | Fourier operator F and its index bound; gauge of B_μ at the level prime; IndexDvd.comap |
| 3 | tkL2ah.chainBmu.divisible_served (:1082) | served p: S = Y^m M + p^{j_p}M of index p^l, l ≤ 3 loss·dim, gauge B_μφ ≤ p^{2loss−gain} | exists_isMarked; HasType.prod + hasType_markOperator; gaugeLe_Bmu_of_isMarked (← gaugeLe_markOperator_pow ← exists_move_markOperator, gaugeLe_chain, GaugeLe.restrictToY); gauge_jetCeil (← gauge_collisionSum + homogeneity of B_μ); additivity of B_μ | HasType (def), hasType_markOperator (admitted, off path), weightGauge.moduleSum_le | all of the gauge chain; exists_isMarked; HasType.prod; B_μ linear. (S = p^{j_p}M alone fails: m ≈ e^{logX/2} ≫ logB², so j_p ≰ 3 loss.) |
| 4 | chainBmu.integral (:71) | p ∤ levelNorm ϑ, p ≠ N, d: B_μ keeps ι-integral columns integral | GaugeLe.restrictToY (|restrictScale|_ι = 1, integral branching matrix), IsGoodDatum.gaugeLe_chain (definite lift gauge), mem_raises_of_standardData, translateDatum_mem_standardData | weightGauge.moduleSum_le (sum over Ψ), padicPlaceNorm facts | gauge of a definite lift with a standard datum; restriction gauge; sequence existence |
| 5 | chainBmu.gauge_collisionSum (:87) | small non-split p: gauge B_μv ≤ p^{m·cs + loss − gain} | gaugeLe_markOperator_pow at Λ = ∅, le_jetExponent, le_loss | arithmetic only | gaugeLe_markOperator_pow (same chain as 4 with the lift loss), le_jetExponent, le_loss |
| 6 | chainBmu.normSq_le (:121) | ‖σB_μφ‖² ≤ exp(B + h₀ + 2Σ gain log p + budget) | weylNormSq_restrictToY_le, exists_chain_eq_sum (joint invariance), norm_jet_le_of_isAdmissibleComb, sqrt_weylNormSq_sum_le, H.size_le, card_stdClasses_le_exp, le_branchExp, the hasLogBound arithmetic | weylNormSq.moduleSum_le_sum (= sqrt_weylNormSq_sum_le), add_le_sq | the norm of a definite lift (exists_chain_eq_sum, norm_jet_le…), restriction norm bound, class count bound, the final arithmetic |
| 7 | RegularHaarMeasure.exists (Measure/Haar:560) | every locally compact Hausdorff group has a regular Haar measure | Haar's theorem: index (K:U), Weil/Cartan content via Tychonoff on ∏[0,(K:K₀)], content → outer measure → Borel measure, regularity, invariance, positivity on opens | OuterMeasure, Carathéodory (Measure/Lebesgue), measureOf.outer | the whole construction (index, Haar content, Tychonoff for the product, inner content of opens, regularity) |
| 8 | exists_isFitFamily (Selmer/FitTwistsExist:19) | there is a fit family of m-fold twists, one per (l, ι) | exists_row_for_all_twists, exists_hasRow_auxPair, exists_mFoldTwist_selmerLengthLe, denominatorLe_rowBudget, range_goodLift_le, the budget sums (classNumber_le, exists_length_shaOdd_le) | csNCIsFitFamily, IsFitFamily (defs) | all of the Selmer-length twist theorems (TwistTheorem, RowsExist, DenominatorBound) |

Fewest missing: 5 and 4 (one shared gap: gauge estimates of the definite
lift chain, ChainValuation.gaugeLe_chain, and the restriction GaugeLe.restrictToY),
then 3 (adds the mark machinery). 7 and 8 are large self-contained developments;
1 is doubtful as stated.

Doubtful: tkL2ai.chainBmu.levelForm (LocalStatement.g17:895) asserts
level invariance under lastResLevel(ϑ) for every good datum Ψ; the source
(CrudeModularData.lean, Data.Bμ; LocalStatement.lean,
exists_indexDvd_Bmu_divisible) types B_μ into AlgForm and multiplies by
p^(−β) pointwise. The fix toward the source is to state
tkL2ah.chainBmu.scale and chainBmu.exists_divisible with the pointwise
multiple in levelFunctions; chainBmu.exists_divisible is consumed by
GRH.Proof.Endgame.ShortAndEnough:4978 (tkA.translates_integral, P2's
file), so the restatement needs P2.

## Progress of the pass (GRH.Proof.Columns.TkL2aoRestrict, no admitted lemma)

No entry closed: every entry still needs a deep missing fact (above). The pass
proved, with no new admitted lemma, the restriction side shared by entries
3–6 (the source's LiftCharacters.lean lemmas):

- tkL2ao.restrictToY.gauge_le — Data.GaugeLe.restrictToY: away from N the
  restriction to Y_m keeps a gauge bound (unit scale tkL2ao.restrictScale.norm_one,
  border block algebra tkL2ao.blockMatrix.*, tkL2ao.borderMatrix.gf,
  tkL2ao.gaugeMatrix.border, tkL2ao.gaugeFamily.border, the branching identity
  at s = 1 tkL2ao.branching.intertwine, integer matrices keep the ℂ_p sup norm
  tkL2ao.supNormCp.mulVec_le).
- tkL2ao.restrictToY.normSq_le and tkL2ao.restrictScale.abs_sq —
  Data.weylNormSq_restrictToY_le before its size estimate:
  ‖σ(restrictToY ψ)(h)‖² ≤ N^(−Σ n_τ) (L^(3L))² ‖σψ(diag(h, 1))‖² for every
  natural L ≥ the branching size.
- tkL2ao.chainBmu.gauge_of_chain / normSq_of_chain — B_μ = restrictToY ∘
  chainComb: chainBmu.integral and chainBmu.gauge_collisionSum now reduce to a
  gauge bound for the chain combination of stage m (the source's
  IsGoodDatum.gaugeLe_chain), and chainBmu.normSq_le to the chain norm bound
  (exists_chain_eq_sum, norm_jet_le_of_isAdmissibleComb) plus the size
  arithmetic L^(6L) ≤ exp(x^70).
- tkL2ao.goodDatum.coeff_integral (IsGoodDatum.integral) and
  tkL2ao.indexedSum.gauge_le (the ultrametric step of gaugeLe_chain).

What still blocks entries 4 and 5: the gauge of one definite lift with a
standard datum (Parameters.mem_raises_of_standardData), and for 5 the lift
loss of the mark operators. Both are theta-lift integrality statements with
no blueprint counterpart yet.

Later in the pass: tkL2ao.chainComb.facts, tkL2ao.chainComb.gauge_le and
tkL2ao.chainBmu.integral_of_chains reduce chainBmu.integral (LocalStatement.g17:71)
to exactly one missing fact: every chain of definite lifts with a translated
vacuum, definiteChainValue(P, D, L, L.chains, ϑ, translateDatumFamily(P, D,
L.chains, x), D.m, φ) for x in the support of Ψ, is a form of stage m whose
gauge at ι is at most 1 at every g when φ is an ι-integral column and p is
prime to N, d and the twist (ChainValuation.lean, mem_raises_of_standardData
iterated). The admitted theorems these proofs rest on are all already on the
New.grh path (linearTrace, Discriminant, rel_different, l4ab.semi.top_standard).

## After l2ap (Scratch/L2apChain.md)

Entries 4 (chainBmu.integral) and 5 (chainBmu.gauge_collisionSum) are proved
from tkL2ap.chainComb.gauge_one and tkL2ap.chainComb.gauge_collisionSum
(admitted, GRH.Proof.Columns.TkL2apChain), the chain-level forms of the
source's Data.IsGoodDatum.gaugeLe_one and gaugeLe_collisionSum before the
restriction to Y_m. The reduction above to a single chain of definite lifts
is not the source's route, and its hypothesis is doubtful (see the l2ap
note).

## After l2aq (Scratch/L2aqIndex.md)

No entry closed. GRH.Proof.Columns.TkL2aqIndex proves the index algebra of
ModuleIndex.lean for the columns (IndexDvd.of_le, trans, comap, map;
O_ι-combination closure; HasType.comp, HasType.pow), with no admitted lemma
of its own and nothing new on the path. It removes the "IndexDvd.comap" and
"HasType.prod" gaps of entries 2 and 3 above; their gauge halves remain.
