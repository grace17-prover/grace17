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
  tkL2ar.fiberUnion.succ and tkL2ar.fiberUnion.disjoint, proved;
  tkL2ar.fiberUnion.count admitted (draft below).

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

## The draft of tkL2ar.fiberUnion.count

The base case's `ring` needs D.logB ∈ ℝ (from the DataRecord), but adding
any destructuring before `induction k`, or in the zero branch, made the
check fail with "Induction fields for succ must be fresh from the context,
parameters, and motive" (line of the theorem). The next try: prove the
zero case as a separate lemma with Real binders, or rename the field of
`succ(k)` (k is also the theorem's parameter).

```
  obtain ⟨topsFinite, _⟩ := tkL2ar.tops.finite with data
  have subU : ∀ j, tkL2arFiberUnion(P, D, p, ι, e, j) ⊆ tops(P, D) by
    intros j τ hτ
    unfold tkL2arFiberUnion at hτ
    exact hτ.left
  have dataCopy0 := data
  obtain ⟨params0, record0, _⟩ := dataCopy0
  have recordCopy0 := record0
  unfold DataRecord at recordCopy0
  obtain ⟨_, _, logBReal0, _, _, mNat0, _⟩ := recordCopy0
  have qR : R[D.logB / (realNat(D.m) * realNat(p))] ∈ ℝ by typecheck
  have xR : dataX(D) ∈ ℝ by
    unfold dataX
    typecheck
  have zeroShape : R[(128 * (D.logB / (realNat(D.m) * realNat(p))) * (realNat(dataA(P, D)) * 0) +
      0 * (1 / dataX(D) ^ 14 * realNat(s) + dataX(D) ^ 40)) * realNat(columnDim(P, D, L))] = 0 by ring
  induction k
  | zero =>
    intro _
    have empty : tkL2arFiberUnion(P, D, p, ι, e, (0:N)) = ∅ by
      ext τ
      constructor
      . intro h
        unfold tkL2arFiberUnion at h
        obtain ⟨_, j, hj, _⟩ := h
        exfalso
        have jNat := natural.member at (0:N) with hj
        have jT : Nat(j) by typecheck
        have lt := (Less.of_membership at j, (0:N)) with hj
        exact (Less.not_below_zero at j) with lt
      . intro h
        exfalso
        exact set.empty with h
    rw empty
    rw cardinality.empty
    rw realPartialSum
    rw realNat.zero
    have fin0 := Finite.subset with topsFinite, (subU at (0:N))
    rw empty at fin0
    refine ⟨fin0, ?_, ?_⟩
    . rw zeroShape
    . linarith
  | succ(k) using ih =>
    intro le
    have kNat : Nat(k) by typecheck
    have nNat : Nat(n) by typecheck
    have kLe : k ≤ n by arith
    have kLt : k < n by arith
    have kIn := (membership.of_Less at k, n with kNat, nNat) with kLt
    obtain ⟨finK, sumK, cardK⟩ := ih with kLe
    have eIn := FunctionBetween.apply_closed with enum, kIn
    have subT : topsInducing(P, D, p, ι, e(k)) ⊆ tops(P, D) by
      intros τ hτ
      unfold topsInducing at hτ
      exact hτ.left
    have finT := Finite.subset with topsFinite, subT
    have disj := tkL2ar.fiberUnion.disjoint at P, D, p, ι, Λ, e, n, k with inj, kIn
    have cardAdd := (cardinality.union_eq_add_iff_disjoint at tkL2arFiberUnion(P, D, p, ι, e, k),
      topsInducing(P, D, p, ι, e(k)) with finK, finT).backward with disj
    have stepEq := tkL2ar.fiberUnion.succ at P, D, p, ι, e, k
    have finS := Finite.union with finK, finT
    rw ← stepEq at finS
    rw ← stepEq at cardAdd
    have cU := cardinality.nat with finK
    have cT := cardinality.nat with finT
    have realAdd := realNat.add at cardinality(tkL2arFiberUnion(P, D, p, ι, e, k)),
      cardinality(topsInducing(P, D, p, ι, e(k)))
    rw ← cardAdd at realAdd
    -- the new top count is at least one
    obtain ⟨τ, τTop, τEq⟩ := induced with e(k), eIn
    have τIn : τ ∈ topsInducing(P, D, p, ι, e(k)) by
      unfold topsInducing
      exact ⟨τTop, τEq⟩
    have single : {τ} ⊆ topsInducing(P, D, p, ι, e(k)) by
      intros x hx
      have xEq : x = τ by simp at hx; exact hx
      rw xEq
      exact τIn
    have oneLe := cardinality.monotone with finT, single
    rw cardinality.singleton at oneLe
    have oneR := realNat.le_of_natural_le with oneLe
    rw realNat.one at oneR
    -- the type of Y(k)
    obtain ⟨pNat, sNat⟩ := natural
    have kNatIn : k ∈ ℕ by typecheck
    have tk := tkL2arMarkTypes.value at P, D, L, p, ι, e, s, k with data, ⟨pNat, sNat⟩, dim, kNatIn
    have dataCopy := data
    obtain ⟨params, record, _⟩ := dataCopy
    have recordCopy := record
    unfold DataRecord at recordCopy
    obtain ⟨_, _, logBReal, _, _, mNat, _⟩ := recordCopy
    have mN : Nat(D.m) by typecheck
    have pN : Nat(p) by typecheck
    have sN : Nat(s) by typecheck
    have dN : Nat(columnDim(P, D, L)) by typecheck
    have aN : Nat(dataA(P, D)) by typecheck
    have qR : R[D.logB / (realNat(D.m) * realNat(p))] ∈ ℝ by typecheck
    have xR : dataX(D) ∈ ℝ by
      unfold dataX
      typecheck
    have x14R : R[1 / dataX(D) ^ 14] ∈ ℝ by typecheck
    have x40R : R[dataX(D) ^ 40] ∈ ℝ by typecheck
    have me : realNat(markExponent(P, D, p, ι, e(k))) =
        R[realNat(dataA(P, D)) * realNat(cardinality(topsInducing(P, D, p, ι, e(k))))] by
      unfold markExponent
      exact realNat.mul at dataA(P, D), cardinality(topsInducing(P, D, p, ι, e(k)))
    rw me at tk
    have sk0 := realNat.succ at k
    have sk : realNat(succ(k)) = R[realNat(k) + 1] by linarith
    have h1 : R[(128 * (D.logB / (realNat(D.m) * realNat(p))) *
          (realNat(dataA(P, D)) * realNat(cardinality(tkL2arFiberUnion(P, D, p, ι, e, k)))) +
        realNat(k) * (1 / dataX(D) ^ 14 * realNat(s) + dataX(D) ^ 40)) * realNat(columnDim(P, D, L)) +
        (128 * (realNat(dataA(P, D)) * realNat(cardinality(topsInducing(P, D, p, ι, e(k))))) *
          (D.logB / (realNat(D.m) * realNat(p))) + 1 / dataX(D) ^ 14 * realNat(s) + dataX(D) ^ 40) *
          realNat(columnDim(P, D, L))] =
      R[(128 * (D.logB / (realNat(D.m) * realNat(p))) *
          (realNat(dataA(P, D)) * (realNat(cardinality(tkL2arFiberUnion(P, D, p, ι, e, k))) +
            realNat(cardinality(topsInducing(P, D, p, ι, e(k)))))) +
        (realNat(k) + 1) * (1 / dataX(D) ^ 14 * realNat(s) + dataX(D) ^ 40)) * realNat(columnDim(P, D, L))] by ring
    refine ⟨finS, ?_, ?_⟩
    . rw realPartialSum
      rw [sumK, tk, realAdd, sk]
      linarith
    . rw [realAdd, sk]
      linarith
```
