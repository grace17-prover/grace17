# L2at: the served branch assembled (GRH.Proof.Columns.TkL2arMarkType, TkL2atJetGauge)

Source: grh-compact/src/New/Columns/LocalStatement.lean
(Data.exists_indexDvd_Bmu_divisible, Data.IsMarked.hasType_prod_markOperator_pow,
Data.IsGoodDatum.gaugeLe_pow_jetCeil_smul), New/Columns/JetExponentBound.lean
(Data.collisionSum_le, Data.exists_isMarked).

## Admitted on the New.grh path in the L2 area

Start of the pass: 8 (chainBmu.normSq_le, tkL2ah.chainBmu.divisible_at_N,
tkL2ah.chainBmu.divisible_served, tkL2ai.chainBmu.levelForm in
LocalStatement; tkL2ap.chainComb.gauge_one and gauge_collisionSum in
TkL2apChain; RegularHaarMeasure.exists; exists_isFitFamily).
End of the pass: the same 8. No path module changed; nothing new is on
the path (TkL2arMarkType and TkL2atJetGauge have no importers).

## Why none of the targets closed

- tkL2ap.chainComb.gauge_one / gauge_collisionSum: as in L2apChain.md, they
  need exists_chain_eq_sum (the joint invariance read at the level), the
  raises of the definite kernel (integrality of the theta kernel jets) and
  csNWDefiniteLift.mem (P1, admitted). None of it is in the blueprint.
- tkL2ah.chainBmu.divisible_served: the served branch needs, besides what
  this pass proved, (1) a full mark (Data.exists_isMarked: the place
  (−p^e)σ induces the conjugate prime, cyclotomic Galois action on primes
  of E), (2) Data.IsGoodDatum.gaugeLe_Bmu_of_isMarked (the Hecke transfer
  through the lifts: exists_hecke_transfer, exists_move_markOperator,
  gaugeLe_markOperator_pow; none stated), (3) the linearity of B_μ
  (map_add, map_smul), which rests on classIntegral.const_mul / add (L3,
  admitted) and csNWDefiniteLift.mem (P1, admitted), (4) the linearity of
  the mark operators (Hecke operators on algebraic forms; heckeSplit is
  only described through tkVHeckeSplit.eq_heckeSplit, admitted), and
  IsMarked.hasType_markOperator (MarkedPrimeType, admitted, off the path).
- tkL2ah.chainBmu.divisible_at_N: needs Data.exists_indexDvd_fourierOp_pow
  and Data.gaugeLe_Bmu_at_N (Fourier operator of the non-induced
  representation, chain at N); none stated.
- chainBmu.normSq_le: needs exists_chain_eq_sum with the archimedean jet
  bounds (norm_jet_le_of_isAdmissibleComb) and the class count bound.

## What this pass proved (all checked, no sorry; off the path)

TkL2arMarkType (restored from L2arPending.md; imports TkL2arServed,
TkL2aqIndex, TkL2arTops; TkL2arTops now imports MarkedPrimeType instead of
TwistedHeckeType, a superset):
- tkL2ar.IsMarked.hasType_prod_markOperator_pow (the l2ar draft; fixes:
  FunctionBetween.apply_closed for the enumeration, the realness of
  3 loss dim for HasType.mono);
- tkL2ar.YGaugeLe.add: the ultrametric step (gauge of a pointwise sum);
- tkL2ar.rpow_weaken_arith, tkL2ar.YGaugeLe.weaken_loss: p^(loss − gain) ≤
  p^(2 loss − gain);
- tkL2arTopPlaceSet, tkL2arTopPlaceMap, tkL2ar.IsMarked.enumeration: a
  marked set is finite and has an injective enumeration;
- tkL2ar.padicPlaceNorm.zero (copy of WeightNorms' padicPlaceNorm.zero),
  tkL2ar.integralColumnSet.zero: 0 is an integral column;
- tkL2ar.realPow_mul, realPow_one, pow_nonneg, padicNorm_facts,
  padicNorm_pow (copies of LocalStatement / JetExponentBound helpers),
  tkL2ar.jet_arith;
- tkL2ar.gauge_jetCeil.of_scalar: the jet gauge p^(loss − gain) of
  B_μ(p^(j_p) v) from the collision gauge, m·collisionSum ≤ j_p and the
  pointwise scalar linearity of B_μ;
- tkL2ar.divisible_served.of_mark: the conclusion of
  tkL2ah.chainBmu.divisible_served (with natRpow unfolded) for a marked Λ
  with an enumeration, from the mark gauge on Y^m M, the jet gauge on
  p^(j_p) M, the pointwise additivity and complex values of B_μ.

TkL2atJetGauge (new; imports TkL2arMarkType, JetExponentBound):
- tkL2at.jetCeil.ge, tkL2at.collisionSum.mul_le_jetCeil (Data.collisionSum_le
  at o = 1), tkL2at.gauge_jetCeil.of_scalar (the jet gauge from the
  collision gauge and scalar linearity only);
- tkL2at.levelForm.values (a level form takes complex values);
- tkL2at.divisible_served.of_linear: the conclusion of divisible_served
  for a marked Λ with an enumeration, from: B_μ maps columns into the
  level forms (tkL2ai.chainBmu.levelForm's conclusion), B_μ is additive
  and commutes with p^(j_p) pointwise, the mark gauge on Y^m M
  (gaugeLe_Bmu_of_isMarked) and the collision gauge on M
  (chainBmu.gauge_collisionSum's conclusion), the mark operators linear.

Typing premises added (the source has them through its types): the mark
operators are linear; gain(p) is real; the values of B_μ are complex.

## How divisible_served would close from here

In LocalStatement: take a full mark Λ (exists_isMarked, to be stated),
its enumeration (tkL2ar.IsMarked.enumeration), and apply
tkL2ar.divisible_served.of_mark with markGauge = gaugeLe_Bmu_of_isMarked
(to be stated), jetGauge = chainBmu.gauge_jetCeil (provable now through
tkL2at.gauge_jetCeil.of_scalar from chainBmu.gauge_collisionSum, once B_μ
is known to be ℂ-linear pointwise), values from tkL2ai.chainBmu.levelForm.
LocalStatement cannot import TkL2atJetGauge without a fourth import; route
it through TkL2apChain or TkL2ahIntegral, and check the memory: the
closure of TkL2arMarkType alone needs about 11 GB in `g17 serve`
(--heap 12288, --artifacts for the library), 35 minutes to load.
