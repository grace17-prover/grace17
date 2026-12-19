# L2au: the served branch connection and the chain gauges (no entry closed)

Admitted on the New.grh path in the L2 area (AUDIT.md): 8 at the start
(chainBmu.normSq_le, tkL2ah.chainBmu.divisible_at_N,
tkL2ah.chainBmu.divisible_served, tkL2ai.chainBmu.levelForm,
tkL2ap.chainComb.gauge_one, tkL2ap.chainComb.gauge_collisionSum,
RegularHaarMeasure.exists, exists_isFitFamily), 8 at the end. No .g17 file
changed in this pass.

## Why tkL2ah.chainBmu.divisible_served does not connect yet

tkL2at.divisible_served.of_linear (proved) needs, besides
tkL2ai.chainBmu.levelForm (already on the path) and
chainBmu.gauge_collisionSum (proved from gauge_collisionSum, on the path):
1. a marked Λ: Λ = ∅ is marked (IsMarked holds with IsSmallNonsplit), but
   then markGauge asks the bound p^(2 loss − gain) on every integral
   column, i.e. m·collisionSum(p, ∅) ≤ loss(p) — the source proves this
   only for p NOT served (Data.mul_collisionSum_le_loss, here
   collisionSum.mul_le_loss). For served p a full mark is needed
   (Data.exists_isMarked: needs l ≠ conjugate l for the induced primes and
   inducedPlace_neg_pow_mul_of_odd; no induced-place Galois facts are in
   the blueprint: grep finds only l4k/l4l completion facts);
2. markGauge = Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked (rests on
   gaugeLe_markOperator_pow, the Hecke transfer; not stated);
3. pointwise additivity and p^(j_p)-scalar linearity of B_μ (rest on
   csNWDefiniteLift.mem (P1) and classIntegral linearity (L3), admitted);
4. linearity of the mark operators (rests on tkVHeckeSplit.eq_heckeSplit,
   P1, admitted).
Stating 1–4 as admitted lemmas would put at least four new entries on the
path for one removed, against the net rule, so the connection is not made.

## The other targets

- tkL2ap.chainComb.gauge_one / gauge_collisionSum and chainBmu.normSq_le all
  go through ChainValuation.lean, exists_chain_eq_sum (the joint invariance
  read at the level, one multilinear β_i per class tuple) with the kernel
  raises (gauge targets) or the archimedean jet bounds
  norm_jet_le_of_isAdmissibleComb and card_stdClasses_le_exp (normSq_le).
  None of exists_chain_eq_sum, Kernel.raises or the jet bounds is stated in
  the blueprint (see L2apChain.md).
- tkL2ah.chainBmu.divisible_at_N needs Data.exists_indexDvd_fourierOp_pow
  (LiftCharacters.lean) and Data.gaugeLe_Bmu_at_N (TwistedHeckeType.lean):
  the Fourier operator of the non-induced representation, the chain at N
  (chain₂_pairTranslates_eq_smul_chain) and exists_mul_mem_integralAbove;
  none stated.
- No statement among the six was found false; no shortcut through the
  definitions (IndexDvd, ColumnOSubmodule, IsMarked, IsServed) applies.

## Memory

`g17 check` of TkL2apChain + LocalStatement without an artifact store ran
out of memory at --heap 12288 after 33 minutes; use the status script's
batches (or `--artifacts`) for these closures.
