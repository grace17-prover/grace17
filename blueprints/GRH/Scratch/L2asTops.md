# L2as: the served case, counting side (GRH.Proof.Columns.TkL2arServed, TkL2arTops)

## Admitted on the New.grh path in the L2 area

Start of the pass: 8 (chainBmu.normSq_le, tkL2ah.chainBmu.divisible_at_N,
tkL2ah.chainBmu.divisible_served, tkL2ai.chainBmu.levelForm in
LocalStatement; tkL2ap.chainComb.gauge_one and gauge_collisionSum in
TkL2apChain; RegularHaarMeasure.exists; exists_isFitFamily).
End of the pass: the same 8. No path entry closed or split; no path
module changed. The two chain gauge lemmas need exists_chain_eq_sum,
Kernel.raises for the definite kernel and csNWDefiniteLift.mem
(L2apChain.md, L2arServed.md): none of it is in the blueprint, and a proof
that used the admitted csNWDefiniteLift.mem or classIntegral lemmas would
add path entries.

## What this pass proved (off the path)

- TkL2arServed: tkL2ar.served.magnitudes and tkL2ar.served.type_le (the
  l2ar drafts, fixed: realNat(14) = 14 through
  `rw [← realExp.nat_mul, ← realNumeral.nat]`, `(14:N)` in tkP.pow_positive,
  a loss/shortFactor realness fact, 1·p = p before linarith), and the new
  tkL2ar.logX_pos (linarith on paramC needs Real binders). The module is
  now fully proved.
- TkL2arTops (new, imports TwistedHeckeType only): tkL2ar.realPartialSum.real
  (copy of tkL2aq.realPartialSum.real), tkL2ar.tops.finite, the definitions
  tkL2arFiberUnion, tkL2arMarkSet, tkL2arMarkOps, tkL2arMarkTypes,
  tkL2ar.fiberUnion.succ, tkL2ar.fiberUnion.disjoint and
  tkL2ar.fiberUnion.count, proved. The module is fully proved.

## Why TkL2arMarkType is still in L2arPending.md

Its imports (TkL2arServed, TkL2aqIndex, MarkedPrimeType) do not load on a
15 GB container: a check with every proof stubbed was OOM-killed at about
10 GB RSS after 22 minutes, and the one-shot check OOMs at --heap 12288.
The status script would fail it. Split it: the counting part is now
TkL2arTops; the final assembly (tkL2ar.IsMarked.hasType_prod_markOperator_pow)
needs a lighter import set, e.g. the bound of type_le restated in a module
that imports TkL2arTops and TkL2aqIndex only, with
IsMarked.hasType_markOperator taken from MarkedPrimeType through a module
whose closure fits. `IsMarked.card_le`, cited in the draft's header, is not
a blueprint theorem.

## tkL2ar.fiberUnion.count

Proved. The base case's `ring` needs D.logB ∈ ℝ from the DataRecord,
destructured before `induction k`; with that in context the check failed
with "Induction fields for succ must be fresh from the context, parameters,
and motive" until the field of `succ(k)` was renamed (`succ(i)`): k is also
the theorem's parameter.
