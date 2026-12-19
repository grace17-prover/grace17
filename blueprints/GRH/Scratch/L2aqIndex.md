# L2aq: the index side of the served case (GRH.Proof.Columns.TkL2aqIndex)

Source: grh-compact/src/New/Core/ModuleIndex.lean (IndexDvd.of_le, trans,
comap, map, comp, HasType.prod), New/Columns/LocalStatement.lean
(Data.exists_indexDvd_Bmu_divisible), New/Columns/JetExponentBound.lean
(Data.IsMarked.hasType_prod_markOperator_pow).

## Admitted on the New.grh path in the L2 area

Start of the pass: 8 (chainBmu.normSq_le, tkL2ah.chainBmu.divisible_at_N,
tkL2ah.chainBmu.divisible_served, tkL2ai.chainBmu.levelForm in
LocalStatement; tkL2ap.chainComb.gauge_one and gauge_collisionSum in
TkL2apChain; RegularHaarMeasure.exists; exists_isFitFamily).
End of the pass: the same 8. No entry closed; none was split.

`g17 check --json` of LocalStatement (admitted field): chainBmu.gauge_jetCeil
(:130, off the path), chainBmu.normSq_le (:147), tkL2ai.chainBmu.levelForm
(:921), tkL2ah.chainBmu.divisible_at_N (:1084), tkL2ah.chainBmu.divisible_served
(:1108). chainBmu.exists_divisible rests on these three entries, the two
tkL2ap.chainComb lemmas, and admitted theorems of other areas already on
the path (Discriminant algebraTrace.integral and differentIdeal.tower,
ratPointsFin.finite_classes, conductor_mem_different, rel_different,
l4ab.semi.top_standard, classAut.eq_bot).

## Why no target entry closed

- divisible_served needs, besides the index bound, B_μ(Y^m u + p^{j_p} v)
  with gauge ≤ p^{2 loss − gain}: the additivity of B_μ (the existence of
  the definite lift sequences, csNWDefiniteLift.mem, off the path in P1's
  Exchange), the mark gauge chain (exists_move_markOperator,
  gaugeLe_markOperator_pow at a full mark, jetExponent.ge, admitted and off
  the path), exists_isMarked (IsServed.m_dvd_orderOf, admitted off the path,
  needs the 2-adic lifting of the exponent, and the induced places of E),
  and IsMarked.hasType_markOperator (MarkedPrimeType:21, admitted off the
  path). S = M (l = 0) with chainBmu.gauge_collisionSum would need
  m·collisionSum(p, ∅) ≤ loss(p), which the source proves only for unserved
  p (mul_collisionSum_le_loss); for served p it is the reason for the marks.
  S = p^{j_p} M alone fails the index bound (j_p ≈ 2mfa/p ≫ 3 loss).
- divisible_at_N needs the Fourier operator F and its index bound
  (exists_indexDvd_fourierOp_pow) and gaugeLe_Bmu_at_N; none is stated.
- normSq_le: the restriction side is proved (tkL2ao.chainBmu.normSq_of_chain);
  the chain norm bound (exists_chain_eq_sum, norm_jet_le_of_isAdmissibleComb)
  and the size estimate L^(6L) ≤ exp(x^70) for the branching size are missing.

## What the pass proved (no admitted lemma of its own)

The general index algebra of ModuleIndex.lean for the columns, which the
served case (hasType_prod_markOperator_pow, the add_mem at the end of
exists_indexDvd_Bmu_divisible) and the case p = N (IndexDvd.comap) consume:

- tkL2aq.IndexDvd.mono, of_le, trans (IndexDvd.of_le, IndexDvd.trans);
  tkL2aq.IndexDvd.comap and tkL2aq.IndexDvd.map along a linear map of the
  columns;
- tkL2aq.oSubmodule.partialSum_mem, combination_mem: O_ι-submodules
  containing 0 are closed under O_ι-combinations;
- tkL2aq.imagePlusPower.oSubmodule: y(M) + p^s M is one;
- tkL2aq.HasType.comp (two operators), HasType.prod (Y(0) ∘ ⋯ ∘ Y(n−1) =
  tkL2aqProd has type Σ_{j<n} t(j), the source's HasType.prod),
  HasType.identity, HasType.mono, HasType.pow (y^n = tkL2aqIterate has
  type n c);
- general: tkL2aq.moduleCombination.matMul (Σ_l A_il Σ_j B_lj Φ_j =
  Σ_j (AB)_ij Φ_j in any complex module), moduleCombination.add_vectors,
  rowCombination.matMul, matMul.valRing (O_ι-matrices are closed under
  product, det multiplicative), complexPow.add. Worth promoting to
  General/LinearAlgebra (L1's area).

Typing premises added (the source has them through its types): M, N ⊆ the
columns in trans and map; the O_ι-submodule (with 0) hypotheses in comap,
map, HasType.comp/pow; linearity of the operators (End O V).
Choice: the global selector in tkL2aqPickX/tkL2aqPickY (one decomposition
f(x) + y per member of a family, inside the proof of IndexDvd.map).

Every dependent theorem of the module rests only on admitted theorems
already on the New.grh path (via dataColumn.finite_nontrivial):
finite_classes, top_standard, algebraTrace.integral, differentIdeal.tower,
conductor_mem_different, classAut.eq_bot, rel_different.

## Next for divisible_served

With the index algebra in place, the index half of the served case is
HasType.pow applied to the product of the mark operators of a full mark,
from IsMarked.hasType_markOperator (MarkedPrimeType:21, admitted off the
path; it must be proved before use) through tkL2aq.HasType.prod over an
enumeration of Λ, then HasType.pow; what is left is the arithmetic
Σ_l t(l) ≤ 3 loss(p) dim (IsMarked.card_le, le_loss, jetCeil). The gauge half still
needs the mark gauge chain and the additivity of B_μ.
