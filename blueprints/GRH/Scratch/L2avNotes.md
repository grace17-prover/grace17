# L2av: the L2 entries of the New.grh audit (Proof/Columns, Measure, Selmer)

Admitted on the New.grh path in the L2 area (AUDIT.md), start of the pass: 8
(chainBmu.normSq_le, tkL2ah.chainBmu.divisible_at_N,
tkL2ah.chainBmu.divisible_served, tkL2ai.chainBmu.levelForm in
LocalStatement; tkL2ap.chainComb.gauge_one and gauge_collisionSum in
TkL2apChain; RegularHaarMeasure.exists; exists_isFitFamily).

## tkL2ai.chainBmu.levelForm (Proof/Columns/LocalStatement.g17:921)

Unprovable as stated; two missing premises.

1. Typing. chainBmu(φ) = csNWRestrictToY(chainCombValue(…, D.m, φ))
   (Proof/Seesaw/LiftChains.g17:174), and csNWRestrictToY is a graph on
   Module.carrier(formFunctions(stage m)) (Proof/Exchange/DefiniteChain.g17:233).
   Off that carrier the kernel leaves the application uninterpreted
   (function.apply, src/zfg.ts:115), so no proof of chainBmu(φ) ∈ levelForms
   exists without chainCombValue(…, φ) ∈ Module.carrier(formFunctions(stage m)).
   That membership is the first conjunct of the admitted
   tkL2ap.chainComb.gauge_one / gauge_collisionSum (only at integral columns
   and for p prime to the twist, p ≠ N, d), and in general it is
   csNWDefiniteLift.mem (Proof/Exchange/DefiniteChain.g17:808, admitted, P1,
   off the path) plus csNWRestrictToY.mem (:823, admitted, off the path).
2. Level and character. levelForms(liftLevelSetting(P, D, L, ϑ))
   (Adelic/CuspForms.g17:271) asks φ(gk) = χ(k mod w)φ(g) for k in the level
   lastResLevel(P, D, ϑ) with χ = lastLevelChar(P, D, L, ϑ)
   (Proof/Seesaw/GradingsOfY.g17:76, :98). Nothing in IsGoodDatum
   (Proof/Seesaw/LiftChains.g17:198) gives this: csNWJointlyInvariant only
   moves the tuples a with a_j = 1 for j ≥ m, so it says nothing about
   translations of the last stage, and the paired-chain clause fixes the
   combination, not its level. The source never states it either:
   Data.Bμ maps the columns into AlgForm on Y_m (ColumnDefs.lean,
   restrictToY), and the level form appears only through
   Data.iotaAtLevel, i.e. for the seesaw datum Ψ and ramified φ
   (ι_ϑ(𝒫(cφ)) = B^Ψφ, Proof/Endgame/tkAShortTools.g17:1093, with the
   on-path iotaValue.mem_levelForms, Proof/Seesaw/LiftChains.g17:323).

No counterexample: a model of LiftSystemOf is out of reach, and the value of
chainBmu off its domain is uninterpreted.

The doubt belongs to chainBmu.exists_divisible (LocalStatement.g17:1416) and
P2's tkA.translates_integral (Proof/Endgame/tkAShortTools.g17:1596), which
read p^(−β)B^Ψφ with Module.smul(levelFormModule(…)). That smul is
restrict(Module.smul(levelFunctions), ℂ × levelForms)
(Linear/Modules.g17:427), so a YGaugeLe bound on it already asks B^Ψφ to be
a level form for every good Ψ. P2 uses the bound only at the seesaw datum
(tkAShortTools.g17:1648–1653). Recommended correction toward the source (not
made: tkAShortTools is P2's): read the multiple in levelFunctions (the
pointwise ℂ-module of all functions, as AlgForm in the source) in
chainBmu.exists_divisible, tkL2ah.chainBmu.scale and tkA.translates_integral
/ tkA.gauge_transfer; then levelForm can be replaced by the typing of
chainCombValue, which gauge_one and gauge_collisionSum already give in the
served, unserved and other cases (the level case p = N would still need it
from divisible_at_N).

## The other entries

Same blockers as in L2apChain.md, L2atServed.md and L2auNotes.md; none of
them closes in a session:

- gauge_one, gauge_collisionSum: exists_chain_eq_sum (the joint invariance
  read at the level), Kernel.raises for the definite kernel, and the typing
  csNWDefiniteLift.mem.
- divisible_served: a full mark (Data.exists_isMarked: no top induces a
  self-conjugate prime, through the Frobenius of p in the cyclotomic field),
  gaugeLe_Bmu_of_isMarked, the linearity of B_μ (classIntegral.const_mul /
  add, L3, admitted) and of the mark operators. Checked here that the
  trivial routes fail: S = M needs m·collisionSum(p, ∅) ≤ loss(p), which
  for a served (long) prime would need 2m ≤ (log b)², while
  e^(X/2) ≤ m (DataRanks) and log b ≤ e^(X/100) (tkP.scale); chainBmu.integral
  gives gauge 1, not p^(2 loss − gain) < 1.
- divisible_at_N: the Fourier operator of the non-induced representation.
- normSq_le: the archimedean jet bounds with exists_chain_eq_sum.
- RegularHaarMeasure.exists: the Haar construction.
- exists_isFitFamily: the whole of New/Selmer (rows, Selmer lengths, budgets).

## Proved this pass (no sorry; off the path)

GRH.Proof.Columns.TkL2avRestrictLinear (new, imports TkL2aoRestrict, no
importers): the linearity of B_μ = restrictToY ∘ chainComb, reduced step by
step to the class-integral laws of L3 (classIntegral.const_mul /
classIntegral.add, ClassMean.g17:154/:362, taken as premises, not used) and
the typing of the lifts. Every theorem checks; the audit of each pulls in
only l4ae.quadCycloField.rel_different (through tkD.dataE_cmType, already an
AUDIT entry), no new sorry.

- tkL2av.restrictToY.apply: (restrictToY ψ)(h)_i = c · (br ψ(diag(h, 1)))_i;
- tkL2av.formAt.smul, formAt.add: (cψ)(g) = c ψ(g), (ψ + χ)(g) = ψ(g) + χ(g);
- tkL2av.restrictToY.smul_at, add_at: restrictToY is ℂ-linear pointwise;
- tkL2av.chainBmu.smul_at, add_at: B_μ is linear pointwise once the chain
  combination is (the premises `scalar`, `additive` of
  tkL2at.divisible_served.of_linear, TkL2atJetGauge.g17:169);
- tkL2avScale, tkL2av.scale.hom: u ↦ c u as an additive endomorphism;
- tkL2av.chainComb.smul, chainComb.add: the chain combination is linear
  once its chains are (Finset.smul_sum, sum_add_distrib);
- tkL2avSumSeq, tkL2avScaleSeq, tkL2avStaged,
  tkL2av.definiteChainValue.add, definiteChainValue.smul: compUpTo of
  additive (homogeneous) typed lifts is additive (homogeneous);
- tkL2av.chainBmu.smul_of_lifts, add_of_lifts: B_μ(c v) = c B_μ v and
  B_μ(a + b) = B_μ a + B_μ b pointwise, from the typing and linearity of the
  definite lifts, the existence of the chains, and the finiteness of supp Ψ;
- tkL2av.kernelJetMatrix.smul_at, add_at: the kernel jet matrix is linear
  in its vector (Matrix.mulVec_smul / mulVec_add) when its entries are
  complex;
- tkL2av.definiteIntegrand.smul_at, add_at: so is the integrand of the lift;
- tkL2av.definiteLiftForm.smul_at, add_at and tkL2av.definiteLift.smul,
  definiteLift.add: the definite lift is linear, from classIntegral_const_mul
  / classIntegral_add for its integrands (premises), the jet entries
  complex and the lifts typed.

What B_μ linearity still needs: the class-integral laws (L3, admitted:
classIntegral.const_mul has mild premises; classIntegral.add needs
smoothInvariants and HasFiniteType), the jet entries of the definite kernel
in ℂ, the typing csNWDefiniteLift.mem (P1, admitted) and the existence of
the chains (compUpTo, from the typing by recursion). With them,
tkL2at.divisible_served.of_linear's `additive` and `scalar` premises follow
from chainBmu.add_of_lifts / smul_of_lifts.

Premises added: none to existing statements (all new helpers). Definitions
changed: none. STANDINS unchanged (0 in the L2 area).
