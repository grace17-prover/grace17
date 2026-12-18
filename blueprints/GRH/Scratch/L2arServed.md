# L2ar: the index side of the served case (GRH.Proof.Columns.TkL2arServed, TkL2arMarkType)

Source: grh-compact/src/New/Columns/LocalStatement.lean
(Data.IsMarked.hasType_prod_markOperator_pow), New/Columns/JetExponentBound.lean
(Data.IsMarked.card_le, Data.le_loss), New/Curve/LiveSum.lean (jetCeil),
New/Data/Magnitudes.lean (Data.le_of_hasLogBound), New/Core/ModuleIndex.lean
(HasType.prod).

## Admitted on the New.grh path in the L2 area

Start of the pass: 8 (chainBmu.normSq_le, tkL2ah.chainBmu.divisible_at_N,
tkL2ah.chainBmu.divisible_served, tkL2ai.chainBmu.levelForm in
LocalStatement; tkL2ap.chainComb.gauge_one and gauge_collisionSum in
TkL2apChain; RegularHaarMeasure.exists; exists_isFitFamily).
End of the pass: the same 8. No entry closed; none was split. The two new
modules are off the path (nothing on the path imports them yet).

## Why the two chain gauge lemmas did not close

tkL2ap.chainComb.gauge_one and gauge_collisionSum are the source's
IsGoodDatum.gaugeLe_chain. A proof needs, none of it stated or proved in
the blueprint:

- exists_chain_eq_sum: the rewriting of Σ_x Ψ(x)·chain(translateDatum x)
  at g, through csNWJointlyInvariant (ChainMultilinear β), as a sum over
  tuples of classes of the levels columnLevel j with trivial class
  stabilisers, read at the level itself (the chain of one translated
  datum need not be integral: L2apChain.md);
- Kernel.raises for the definite kernel (mem_raises_of_standardData:
  Curve's jetSeries.jet_integral, omega_mem_standardData, equivariance;
  for gauge_collisionSum also Data.IsGoodDatum.mem_raises at Λ = ∅ and
  Data.le_jetExponent);
- csNWDefiniteLift.mem (Exchange/DefiniteChain.g17, P1's area, admitted),
  for the membership half, and classIntegral.const_mul/add (L3, admitted).

Both statements match the source (gaugeLe_one has p ≠ N and p ≠ d; the
level of Kernel.lift is columnLevel j in both). No false statement found.

## What this pass proved (index half of divisible_served)

TkL2arServed (imports SizeEstimates only). Proved (checked): real_arith,
jetCeil.le, scale_arith, exp_ge, loss.ge. Admitted (drafts in
L2arPending.md; the final check ran out of time at the conversion
realNat(14) = 14 in magnitudes): served.magnitudes, served.type_le.

- tkL2ar.served.real_arith: the final inequality of
  hasType_prod_markOperator_pow over plain reals;
- tkL2ar.jetCeil.le: j_p ∈ ℕ and j_p ≤ m(2fa/p) + 1;
- tkL2ar.scale_arith, tkL2ar.exp_ge, tkL2ar.served.magnitudes: for p < x₁,
  log b ≥ 128, 4m²f ≤ x¹⁴, mp ≤ a, 2mx⁴⁰p ≤ a (from f ≤ e^c x¹¹ (log b)^(1/5),
  m² ≤ 4x, a ≥ xb, log b ≥ 100 log x₁);
- tkL2ar.loss.ge (a copy of JetExponentBound's loss.ge, not imported here);
- tkL2ar.served.type_le: m (128 (log b/(mp)) S + n (j_p/x¹⁴ + x⁴⁰)) d ≤
  3 loss(p) d for S ≤ a f, n ≤ f.

TkL2arMarkType (imports TkL2arServed, TkL2aqIndex, MarkedPrimeType) was
written but never checked, so it is kept in L2arPending.md, not in
Proof/Columns:

- tkL2ar.tops.finite, tkL2ar.fiberUnion.succ/disjoint/count: Σ_{j<n} t(j)
  = (128 K a #U + n(I s + G)) d with U the tops inducing e(0..n−1), and
  n ≤ #U ≤ #tops ≤ f (Data.IsMarked.card_le and the fiberwise sum);
- tkL2ar.IsMarked.hasType_prod_markOperator_pow: for an injective
  enumeration e of a marked Λ, Y^m (Y = tkL2aqProd of the mark operators)
  is linear and has type 3 loss(p) dim on the integral columns, through
  tkL2aq.HasType.prod/pow/mono and IsMarked.hasType_markOperator
  (MarkedPrimeType:21, admitted, off the path).

Typing premises added (the source has them through its types): the mark
operators are linear (End ℂ Column); 0 ∈ integralColumnSet (a submodule).

## Elaborator notes

- linarith reads a product as one atom: 128·B·(W·F) and 128·(B·(W·F)) are
  different; bring products to one shape with `ring` equalities first.
- linarith fails on Set-sorted defs (paramC, dataX) as atoms: pass them to
  a helper with Real binders.
- A checked derivation that needs a comparison of two large numerals
  (128 ≤ 200, 1 ≤ 6400) fails; split it so that only small numerals are
  compared, or so that the constants match exactly (128 = 64·2).
- `(by tactic)` is not accepted as an argument of `with`; name the fact.
- A `serve` of a module importing SizeEstimates needs about 8 GB to load
  and grows to 12 GB after some 25 rechecks; heap 10 GB fails to load it.
