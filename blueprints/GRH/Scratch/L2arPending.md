# L2ar: proof drafts not yet checked

The final check of the l2ar pass ran out of time before these proofs were
checked (TkL2arServed.tkL2ar.served.magnitudes failed at the conversion
realNat(14) = 14: `simp [realNat.numeral]` leaves ringNat(…, 14) = realNumeral(14);
unfold realNumeral in the hypothesis, or use realNumeral.nat, instead).
The statements are in place, admitted; the drafts below are the next
pass's starting point.

## theorem tkL2ar.served.magnitudes

```
  obtain ⟨cReal, xReal, x1Real, bReal, llReal, lx1Real, c64, c100, logLog,
    x100, b100, _⟩ := tkP.scale with data
  have dataCopy := data
  obtain ⟨params, record, _⟩ := dataCopy
  have recordCopy := record
  unfold DataRecord at recordCopy
  obtain ⟨_, _, _, _, _, mNat, _⟩ := recordCopy
  have mN : Nat(D.m) by typecheck
  have fN : Nat(dataF(P, D)) by typecheck
  have aN : Nat(dataA(P, D)) by typecheck
  have mNonneg := realNat.nonnegative at D.m
  have pNonneg := realNat.nonnegative at p
  have fNonneg := realNat.nonnegative at dataF(P, D)
  have mBig := Data.le_m with data
  have mPos : (1:N) ≤ D.m by arith
  have mOne : R[1] ≤ realNat(D.m) by
    have le := realNat.le_of_natural_le with mPos
    rw realNat.one at le
    exact le
  have mSq := tkC2.m_sq_le with data
  have mLe : realNat(D.m) ≤ R[realNat(D.m) * realNat(D.m)] by
    have s := realLe.mul_left_of_nonnegative at R[1], realNat(D.m), realNat(D.m) with mOne, mNonneg
    have e : R[realNat(D.m) * 1] = realNat(D.m) by ring
    rw e at s
    exact s
  -- the scales as exponentials
  have xPos := realExp.positive at D.logX
  have x1Pos := realExp.positive at D.logX1
  have bPos := realExp.positive at D.logB
  have aGe := tkC2.bx_le with data
  -- f ≤ e^(11 log x + log log b/5 + c)
  obtain ⟨_, fUp⟩ := dataF.log_bounds with data
  unfold HasLogUpper at fUp
  rw (abs.of_nonnegative at realNat(dataF(P, D)) with fNonneg) at fUp
  -- x^14 and x^40
  have x14 := realExp.nat_mul at D.logX, 14
  have n14 : realNat((14:N)) = (14:R) by simp [realNat.numeral]
  rw n14 at x14
  have x40 := realExp.nat_mul at D.logX, 40
  have n40 : realNat((40:N)) = (40:R) by simp [realNat.numeral]
  rw n40 at x40
  obtain ⟨b128, k16a, k4a, k8a, shape14⟩ := tkL2ar.scale_arith at paramC(P, D.jetConst), realLog(D.logB),
    D.logX, D.logX1, D.logB with c64, c100, logLog, x100, b100
  refine ⟨b128, ?_, ?_, ?_⟩
  . -- 4 m² f ≤ 16 x f ≤ 16 e^(12 log x + log log b/5 + c) ≤ e^(14 log x)
    unfold dataX at mSq
    have xf := realLe.mul_right_of_nonnegative at R[realNat(D.m) * realNat(D.m)], R[4 * realExp(D.logX)],
      realNat(dataF(P, D)) with mSq, fNonneg
    have x4 : (0:R) ≤ R[4 * realExp(D.logX)] by linarith
    have xf2 := realLe.mul_left_of_nonnegative at realNat(dataF(P, D)),
      realExp(R[11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst)]), R[4 * realExp(D.logX)] with fUp, x4
    have sum1 := realExp.add at D.logX, R[11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst)]
    have sum2 := realExp.add at R[D.logX + (11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst))],
      R[2 * D.logX - realLog(D.logB) / 5 - paramC(P, D.jetConst)]
    rw shape14 at sum2
    have e1Pos := realExp.positive at R[D.logX + (11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst))]
    have k16b := tkL2ar.exp_ge at R[16], R[2 * D.logX - realLog(D.logB) / 5 - paramC(P, D.jetConst)] with k16a
    have scaled := realLe.mul_left_of_nonnegative at R[16],
      realExp(R[2 * D.logX - realLog(D.logB) / 5 - paramC(P, D.jetConst)]),
      realExp(R[D.logX + (11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst))]) with k16b, (realLess.implies_le with e1Pos)
    rw ← sum2 at scaled
    rw sum1 at scaled
    rw x14 at scaled
    have e : R[4 * realNat(D.m) * realNat(D.m) * realNat(dataF(P, D))] =
      R[4 * (realNat(D.m) * realNat(D.m) * realNat(dataF(P, D)))] by ring
    have e4 : R[4 * realExp(D.logX) * realNat(dataF(P, D))] =
      R[4 * (realExp(D.logX) * realNat(dataF(P, D)))] by ring
    have e2 : R[4 * realExp(D.logX) * realExp(R[11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst)])] =
      R[4 * (realExp(D.logX) * realExp(R[11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst)]))] by ring
    have e3 : R[realExp(D.logX) * realExp(R[11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst)]) * 16] =
      R[16 * (realExp(D.logX) * realExp(R[11 * D.logX + realLog(D.logB) / 5 + paramC(P, D.jetConst)]))] by ring
    rw e4 at xf
    rw e4 at xf2
    rw e2 at xf2
    rw e3 at scaled
    unfold dataX
    rw e
    linarith
  . -- m p ≤ 4 x x₁ ≤ x b ≤ a
    unfold dataX1 at below
    have p1 := realLe.mul_left_of_nonnegative at realNat(p), realExp(D.logX1), realNat(D.m) with (realLess.implies_le with below), mNonneg
    have m4 : realNat(D.m) ≤ R[4 * realExp(D.logX)] by
      unfold dataX at mSq
      linarith
    have p2 := realLe.mul_right_of_nonnegative at realNat(D.m), R[4 * realExp(D.logX)], realExp(D.logX1) with m4, (realLess.implies_le with x1Pos)
    have split := realExp.add at D.logX1, R[D.logB - D.logX1]
    have shape : R[D.logX1 + (D.logB - D.logX1)] = D.logB by linarith
    rw shape at split
    have k4b := tkL2ar.exp_ge at R[4], R[D.logB - D.logX1] with k4a
    have p3 := realLe.mul_left_of_nonnegative at R[4], realExp(R[D.logB - D.logX1]), realExp(D.logX1) with k4b, (realLess.implies_le with x1Pos)
    rw ← split at p3
    have p4 := realLe.mul_left_of_nonnegative at R[realExp(D.logX1) * 4], realExp(D.logB), realExp(D.logX) with p3, (realLess.implies_le with xPos)
    unfold dataB at aGe
    unfold dataX at aGe
    have e1 : R[4 * realExp(D.logX) * realExp(D.logX1)] = R[realExp(D.logX) * (realExp(D.logX1) * 4)] by ring
    have e2 : R[realExp(D.logX) * realExp(D.logB)] = R[realExp(D.logB) * realExp(D.logX)] by ring
    linarith
  . -- 2 m x⁴⁰ p ≤ 8 x · x⁴⁰ x₁ ≤ x b ≤ a
    unfold dataX1 at below
    have m4 : realNat(D.m) ≤ R[4 * realExp(D.logX)] by
      unfold dataX at mSq
      linarith
    have x40Pos : (0:R) ≤ R[realExp(D.logX) ^ 40] by
      rw ← x40
      have pos := realExp.positive at R[40 * D.logX]
      linarith
    have m2 : (0:R) ≤ R[2 * realNat(D.m)] by linarith
    have q1 := realLe.mul_left_of_nonnegative at realNat(p), realExp(D.logX1),
      R[2 * realNat(D.m) * realExp(D.logX) ^ 40] with (realLess.implies_le with below),
      (tkL2ar.mul_nonneg at R[2 * realNat(D.m)], R[realExp(D.logX) ^ 40] with m2, x40Pos)
    have x40x1 : (0:R) ≤ R[realExp(D.logX) ^ 40 * realExp(D.logX1)] := tkL2ar.mul_nonneg at
      R[realExp(D.logX) ^ 40], realExp(D.logX1) with x40Pos, (realLess.implies_le with x1Pos)
    have x40x1b : (0:R) ≤ R[2 * (realExp(D.logX) ^ 40 * realExp(D.logX1))] by linarith
    have q2 := realLe.mul_right_of_nonnegative at realNat(D.m), R[4 * realExp(D.logX)],
      R[2 * (realExp(D.logX) ^ 40 * realExp(D.logX1))] with m4, x40x1b
    have split1 := realExp.add at R[40 * D.logX], D.logX1
    rw x40 at split1
    have split2 := realExp.add at R[40 * D.logX + D.logX1], R[D.logB - (40 * D.logX + D.logX1)]
    have shape : R[40 * D.logX + D.logX1 + (D.logB - (40 * D.logX + D.logX1))] = D.logB by linarith
    rw shape at split2
    rw split1 at split2
    have k8b := tkL2ar.exp_ge at R[8], R[D.logB - (40 * D.logX + D.logX1)] with k8a
    have q3 := realLe.mul_left_of_nonnegative at R[8], realExp(R[D.logB - (40 * D.logX + D.logX1)]),
      R[realExp(D.logX) ^ 40 * realExp(D.logX1)] with k8b, x40x1
    rw ← split2 at q3
    have q4 := realLe.mul_left_of_nonnegative at R[realExp(D.logX) ^ 40 * realExp(D.logX1) * 8],
      realExp(D.logB), realExp(D.logX) with q3, (realLess.implies_le with xPos)
    unfold dataB at aGe
    unfold dataX at aGe
    unfold dataX
    have e1 : R[2 * realNat(D.m) * realExp(D.logX) ^ 40 * realExp(D.logX1)] =
      R[realNat(D.m) * (2 * (realExp(D.logX) ^ 40 * realExp(D.logX1)))] by ring
    have e2 : R[4 * realExp(D.logX) * (2 * (realExp(D.logX) ^ 40 * realExp(D.logX1)))] =
      R[realExp(D.logX) * (realExp(D.logX) ^ 40 * realExp(D.logX1) * 8)] by ring
    have e3 : R[realExp(D.logX) * realExp(D.logB)] = R[realExp(D.logB) * realExp(D.logX)] by ring
    linarith
```

## theorem tkL2ar.served.type_le

```
  obtain ⟨b128, mmf0, mp, mgp⟩ := tkL2ar.served.magnitudes at P, D, p with data, below
  obtain ⟨cReal, xReal, x1Real, bReal, _⟩ := tkP.scale with data
  have dataCopy := data
  obtain ⟨params, record, _⟩ := dataCopy
  have recordCopy := record
  unfold DataRecord at recordCopy
  obtain ⟨_, _, _, _, _, mNat, _⟩ := recordCopy
  have mN : Nat(D.m) by typecheck
  have fN : Nat(dataF(P, D)) by typecheck
  have aN : Nat(dataA(P, D)) by typecheck
  have mNonneg := realNat.nonnegative at D.m
  have fNonneg := realNat.nonnegative at dataF(P, D)
  have aNonneg := realNat.nonnegative at dataA(P, D)
  have mBig := Data.le_m with data
  have mOneN : (1:N) ≤ D.m by arith
  have mOne : R[1] ≤ realNat(D.m) by
    have le := realNat.le_of_natural_le with mOneN
    rw realNat.one at le
    exact le
  have pTwo := Prime.two_le with prime
  have pOneN : (1:N) ≤ p by arith
  have pOne : R[1] ≤ realNat(p) by
    have le := realNat.le_of_natural_le with pOneN
    rw realNat.one at le
    exact le
  have pPos : (0:R) < realNat(p) by linarith
  have pNe : realNat(p) ≠ (0:R) by
    intro z
    linarith
  have invP := realInvValue.positive at realNat(p) with pPos
  have pInv := realInvValue.mul_right at realNat(p) with pNe
  -- K = log b/(m p)
  have mpPos : (0:R) < R[realNat(D.m) * realNat(p)] by
    have s := realLe.mul_right_of_nonnegative at R[1], realNat(D.m), realNat(p) with mOne, (realLess.implies_le with pPos)
    linarith
  have mpNe : R[realNat(D.m) * realNat(p)] ≠ (0:R) by
    intro z
    linarith
  have bNonneg : (0:R) ≤ (D.logB:R) by linarith
  have kEq := realDiv.mul_left at D.logB, R[realNat(D.m) * realNat(p)] with mpNe
  have mk : R[realNat(D.m) * (D.logB / (realNat(D.m) * realNat(p))) * realNat(p)] = D.logB by
    rw ← kEq
    ring
  have kPos : (0:R) ≤ R[D.logB / (realNat(D.m) * realNat(p))] by
    have dv := realLe.divide_positive at (0:R), D.logB, R[realNat(D.m) * realNat(p)] with bNonneg, mpPos
    rw realDiv.zero_left at dv
    exact dv
  -- W = a/p
  have wEq := realDiv.mul_right at realNat(dataA(P, D)), realNat(p) with pNe
  have wPos : (0:R) ≤ R[realNat(dataA(P, D)) / realNat(p)] by
    have dv := realLe.divide_positive at (0:R), realNat(dataA(P, D)), realNat(p) with aNonneg, pPos
    rw realDiv.zero_left at dv
    exact dv
  have sLe2 : S ≤ R[realNat(dataA(P, D)) / realNat(p) * realNat(p) * realNat(dataF(P, D))] by
    rw wEq
    exact sLe
  -- I = 1/x^14
  have xPos := realExp.positive at D.logX
  have xPosD : (0:R) < dataX(D) by
    unfold dataX
    exact xPos
  have xR : dataX(D) ∈ ℝ by
    unfold dataX
    typecheck
  have x14Pos := tkP.pow_positive at dataX(D), 14 with xPosD
  have x40Pos := tkP.pow_positive at dataX(D), 40 with xPosD
  have x14Ne : R[dataX(D) ^ 14] ≠ (0:R) by
    intro z
    linarith
  have one0 : (0:R) ≤ R[1] by linarith
  have iEq := realDiv.mul_right at R[1], R[dataX(D) ^ 14] with x14Ne
  have iPos : (0:R) ≤ R[1 / dataX(D) ^ 14] by
    have dv := realLe.divide_positive at (0:R), R[1], R[dataX(D) ^ 14] with one0, x14Pos
    rw realDiv.zero_left at dv
    exact dv
  have mmf1 := realLe.mul_right_of_nonnegative at R[4 * realNat(D.m) * realNat(D.m) * realNat(dataF(P, D))],
    R[dataX(D) ^ 14], R[1 / dataX(D) ^ 14] with mmf0, iPos
  have mmf : R[4 * realNat(D.m) * realNat(D.m) * realNat(dataF(P, D)) * (1 / dataX(D) ^ 14)] ≤ R[1] by
    have e : R[dataX(D) ^ 14 * (1 / dataX(D) ^ 14)] = R[1 / dataX(D) ^ 14 * dataX(D) ^ 14] by ring
    rw iEq at e
    linarith
  -- 1 ≤ x^14, so I ≤ 1
  obtain ⟨fLow, _⟩ := dataF.log_bounds with data
  unfold HasLogLower at fLow
  have f1 := realExp.one_add_le at R[11 * D.logX]
  have fOne : R[1] ≤ realNat(dataF(P, D)) by linarith
  have mm := realLe.mul_right_of_nonnegative at R[1], realNat(D.m), realNat(D.m) with mOne, mNonneg
  have mmA := realLe.mul_right_of_nonnegative at R[1], realNat(D.m), realNat(D.m) with mOne, mNonneg
  have mmE : R[1 * realNat(D.m)] = realNat(D.m) by ring
  rw mmE at mmA
  have mmOne0 : R[1] ≤ R[realNat(D.m) * realNat(D.m)] by linarith
  have mmf2 := realLe.mul_right_of_nonnegative at R[1], R[realNat(D.m) * realNat(D.m)], realNat(dataF(P, D)) with mmOne0, fNonneg
  have mmE2 : R[1 * realNat(dataF(P, D))] = realNat(dataF(P, D)) by ring
  rw mmE2 at mmf2
  have mmE3 : R[4 * realNat(D.m) * realNat(D.m) * realNat(dataF(P, D))] =
    R[4 * (realNat(D.m) * realNat(D.m) * realNat(dataF(P, D)))] by ring
  rw mmE3 at mmf0
  have x14One : R[1] ≤ R[dataX(D) ^ 14] by linarith
  have iLe : R[1 / dataX(D) ^ 14] ≤ R[1] by
    have s := realLe.mul_left_of_nonnegative at R[1], R[dataX(D) ^ 14], R[1 / dataX(D) ^ 14] with x14One, iPos
    have e : R[1 / dataX(D) ^ 14 * 1] = R[1 / dataX(D) ^ 14] by ring
    rw e at s
    rw iEq at s
    exact s
  -- m ≤ a/p and 2 m x⁴⁰ ≤ a/p
  have aDiv := realDiv.eq_mul_inv at realNat(dataA(P, D)), realNat(p)
  have m1 := realLe.mul_right_of_nonnegative at R[realNat(D.m) * realNat(p)], realNat(dataA(P, D)),
    realInvValue(realNat(p)) with mp, (realLess.implies_le with invP)
  have mEq : R[realNat(D.m) * realNat(p) * realInvValue(realNat(p))] = realNat(D.m) by
    have e : R[realNat(D.m) * realNat(p) * realInvValue(realNat(p))] =
      R[realNat(D.m) * (realNat(p) * realInvValue(realNat(p)))] by ring
    rw e
    rw pInv
    ring
  have mW : realNat(D.m) ≤ R[realNat(dataA(P, D)) / realNat(p)] by
    rw aDiv
    linarith
  have g1 := realLe.mul_right_of_nonnegative at R[2 * realNat(D.m) * dataX(D) ^ 40 * realNat(p)],
    realNat(dataA(P, D)), realInvValue(realNat(p)) with mgp, (realLess.implies_le with invP)
  have gEq : R[2 * realNat(D.m) * dataX(D) ^ 40 * realNat(p) * realInvValue(realNat(p))] =
      R[2 * realNat(D.m) * dataX(D) ^ 40] by
    have e : R[2 * realNat(D.m) * dataX(D) ^ 40 * realNat(p) * realInvValue(realNat(p))] =
      R[2 * realNat(D.m) * dataX(D) ^ 40 * (realNat(p) * realInvValue(realNat(p)))] by ring
    rw e
    rw pInv
    ring
  have mg : R[2 * realNat(D.m) * dataX(D) ^ 40] ≤ R[realNat(dataA(P, D)) / realNat(p)] by
    rw aDiv
    linarith
  have mi0 := realLe.mul_left_of_nonnegative at R[1 / dataX(D) ^ 14], R[1], realNat(D.m) with iLe, mNonneg
  have miE : R[realNat(D.m) * 1] = realNat(D.m) by ring
  rw miE at mi0
  have mi : R[realNat(D.m) * (1 / dataX(D) ^ 14)] ≤ R[realNat(dataA(P, D)) / realNat(p)] by linarith
  -- j_p ≤ 2 m f W + 1
  have jNonneg : (0:R) ≤ R[realNat(D.m) * (2 * realNat(dataF(P, D)) * realNat(dataA(P, D)) / realNat(p))] by
    have num : (0:R) ≤ R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D))] by
      have s := tkL2ar.mul_nonneg at realNat(dataF(P, D)), realNat(dataA(P, D)) with fNonneg, aNonneg
      have e : R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D))] = R[2 * (realNat(dataF(P, D)) * realNat(dataA(P, D)))] by ring
      rw e
      linarith
    have dv := realLe.divide_positive at (0:R), R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D))], realNat(p) with num, pPos
    rw realDiv.zero_left at dv
    exact tkL2ar.mul_nonneg at realNat(D.m), R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D)) / realNat(p)] with mNonneg, dv
  obtain ⟨jNat, jLe0⟩ := tkL2ar.jetCeil.le at P, D, p with data, jNonneg
  have jN : Nat(jetCeil(P, D, p)) by exact jNat
  have jPos := realNat.nonnegative at jetCeil(P, D, p)
  have e2 := realDiv.eq_mul_inv at R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D))], realNat(p)
  have twoFa : R[realNat(D.m) * (2 * realNat(dataF(P, D)) * realNat(dataA(P, D)) / realNat(p)) + 1] =
      R[2 * realNat(D.m) * realNat(dataF(P, D)) * (realNat(dataA(P, D)) / realNat(p)) + 1] by
    rw [e2, aDiv]
    ring
  rw twoFa at jLe0
  -- loss
  have pIn : p ∈ ℕ by typecheck
  have lossGe := tkL2ar.loss.ge at P, D, p with data, pIn
  have core := tkL2ar.served.real_arith at realNat(D.m), realNat(p),
    R[D.logB / (realNat(D.m) * realNat(p))], S, n, realNat(jetCeil(P, D, p)),
    R[1 / dataX(D) ^ 14], R[dataX(D) ^ 40], R[realNat(dataA(P, D)) / realNat(p)],
    realNat(dataF(P, D)), D.logB
    with mNonneg, pPos, kPos, mk, sPos, sLe2, nPos, nLe, jPos, jLe0, iPos, (realLess.implies_le with x40Pos), wPos,
      fNonneg, b128, mmf, mi, mg
  have core2 : R[realNat(D.m) * (128 * (D.logB / (realNat(D.m) * realNat(p))) * S +
      n * (1 / dataX(D) ^ 14 * realNat(jetCeil(P, D, p)) + dataX(D) ^ 40))] ≤ R[3 * loss(P, D, p)] by
    have e : R[3 * realNat(dataF(P, D)) * D.logB ^ 2 * (realNat(dataA(P, D)) / realNat(p))] =
      R[3 * (realNat(dataF(P, D)) * D.logB ^ 2 * (realNat(dataA(P, D)) / realNat(p)))] by ring
    rw e at core
    linarith
  have scaled := realLe.mul_right_of_nonnegative at R[realNat(D.m) * (128 * (D.logB / (realNat(D.m) * realNat(p))) * S +
      n * (1 / dataX(D) ^ 14 * realNat(jetCeil(P, D, p)) + dataX(D) ^ 40))], R[3 * loss(P, D, p)], d with core2, dPos
  have shape : R[realNat(D.m) * ((128 * (D.logB / (realNat(D.m) * realNat(p))) * S +
      n * (1 / dataX(D) ^ 14 * realNat(jetCeil(P, D, p)) + dataX(D) ^ 40)) * d)] =
    R[realNat(D.m) * (128 * (D.logB / (realNat(D.m) * realNat(p))) * S +
      n * (1 / dataX(D) ^ 14 * realNat(jetCeil(P, D, p)) + dataX(D) ^ 40)) * d] by ring
  rw shape
  exact scaled
```

## The module GRH.Proof.Columns.TkL2arMarkType (never checked)

The assembly: the fibers of the tops over an enumeration of Λ and
tkL2ar.IsMarked.hasType_prod_markOperator_pow through tkL2aq.HasType.prod/pow/mono.
It was written but not checked before the final status, so it is kept here
instead of in Proof/Columns. Restore it as blueprints/GRH/Proof/Columns/TkL2arMarkType.g17.

```
-- The index side of the served case: Y^m, Y the product of the mark
-- operators of a marked set, has type at most 3 loss(p) dim on the
-- integral columns. Helpers of GRH.Proof.Columns.LocalStatement (prefix
-- tkL2ar), for tkL2ah.chainBmu.divisible_served.
-- Source: grh-compact/src/New/Columns/LocalStatement.lean
-- (Data.IsMarked.hasType_prod_markOperator_pow), New/Columns/JetExponentBound.lean
-- (Data.IsMarked.card_le), New/Core/ModuleIndex.lean (HasType.prod).
-- Part of the GRH blueprint (layer 5, the argument).
-- Copyright (c) 2026 Grant Passmore.
-- Released under the Apache License 2.0. See LICENSE in the repository root.
-- Authors: Grant Passmore

module GRH.Proof.Columns.TkL2arMarkType
import GRH.Proof.Columns.TkL2arServed
import GRH.Proof.Columns.TkL2aqIndex
import GRH.Proof.Columns.MarkedPrimeType

section TkL2arMarkType
notation ring R := (ℝ, realAdd, realZero, realNeg, realMul, realOne)

-- The places of the data are finite, so are the tops, and #tops ≤ f.
theorem tkL2ar.tops.finite (P D : Set)
  requires data : Data(P, D)
  shows Finite(tops(P, D)) ∧ cardinality(tops(P, D)) ≤ dataF(P, D)
proof
  obtain ⟨params, record, _⟩ := data
  have recordCopy := record
  unfold DataRecord at recordCopy
  obtain ⟨_, _, _, _, sNat, _⟩ := recordCopy
  have sT : Nat(D.s) by typecheck
  have nNat := tkP.levelN1_natural at P, D.s with params
  have finite := tkP.unitResidues_finite at levelN1(P, D.s)
  have placesFinite : Finite(dataPlaces(P, D)) by
    unfold dataPlaces
    unfold places
    exact finite
  have sub : tops(P, D) ⊆ dataPlaces(P, D) by
    intros τ hτ
    unfold tops at hτ
    exact hτ.left
  have topsFinite := Finite.subset with placesFinite, sub
  have le := cardinality.monotone with placesFinite, sub
  refine ⟨topsFinite, ?_⟩
  unfold dataF
  exact le

-- Section: The tops above the first k marked primes
-- The tops inducing one of e(0), …, e(k − 1).
def tkL2arFiberUnion (P D p ι e k : Set) : Set :=
  { τ ∈ tops(P, D) | ∃ j ∈ k, topPlace(P, D, p, ι, τ) = e(j) }

-- The mark operators p^{A_l} T_{l,𝔯}, l ∈ Λ.
def tkL2arMarkSet (P D L p ι Λ : Set) : Set := { markOperator(P, D, L, p, ι, l) | l ∈ Λ }

-- The operators Y(j) = markOperator(e(j)), j < n, of an enumeration e of Λ.
defgraph tkL2arMarkOps (P D L p ι Λ e n : Set) (j ∈ n) : tkL2arMarkSet(P, D, L, p, ι, Λ) :=
    markOperator(P, D, L, p, ι, e(j))
requires enum : (e : n → Λ)
proof
  have inΛ := enum with j, member
  exact tkL2arMarkSet.membership.backward with ⟨e(j), inΛ, rfl⟩

-- The type of Y(j) in IsMarked.hasType_markOperator, at s.
defgraph tkL2arMarkTypes (P D L p ι e s : Set) (j ∈ ℕ) : ℝ :=
    R[(128 * realNat(markExponent(P, D, p, ι, e(j))) *
        (D.logB / (realNat(D.m) * realNat(p))) +
      1 / dataX(D) ^ 14 * realNat(s) + dataX(D) ^ 40) * realNat(columnDim(P, D, L))]
requires data : Data(P, D)
requires natural : p ∈ ℕ ∧ s ∈ ℕ
requires dim : columnDim(P, D, L) ∈ ℕ
proof
  obtain ⟨pNat, sNat⟩ := natural
  have dataCopy := data
  obtain ⟨params, record, _⟩ := dataCopy
  have recordCopy := record
  unfold DataRecord at recordCopy
  obtain ⟨_, _, _, _, _, mNat, _⟩ := recordCopy
  have mN : Nat(D.m) by typecheck
  have pN : Nat(p) by typecheck
  have sN : Nat(s) by typecheck
  have dN : Nat(columnDim(P, D, L)) by typecheck
  have aN : Nat(dataA(P, D)) by typecheck
  obtain ⟨topsFinite, _⟩ := tkL2ar.tops.finite with data
  have sub : topsInducing(P, D, p, ι, e(j)) ⊆ tops(P, D) by
    intros τ hτ
    unfold topsInducing at hτ
    exact hτ.left
  have cf := Finite.subset with topsFinite, sub
  have cN := cardinality.nat with cf
  have eN : Nat(markExponent(P, D, p, ι, e(j))) by
    unfold markExponent
    typecheck
  have xR : dataX(D) ∈ ℝ by
    unfold dataX
    typecheck
  typecheck

-- Section: Counting the tops
-- U(k + 1) = U(k) ∪ {tops inducing e(k)}.
theorem tkL2ar.fiberUnion.succ (P D p ι e : Set) (k : Nat)
  shows tkL2arFiberUnion(P, D, p, ι, e, succ(k)) =
    tkL2arFiberUnion(P, D, p, ι, e, k) ∪ topsInducing(P, D, p, ι, e(k))
proof
  ext τ
  constructor
  . intro h
    unfold tkL2arFiberUnion at h
    obtain ⟨τTop, j, hj, eq⟩ := h
    have cases := membership.successor_forward at j with hj
    rcases cases with jk | jEq
    . left
      unfold tkL2arFiberUnion
      exact ⟨τTop, j, jk, eq⟩
    . right
      unfold topsInducing
      rw jEq at eq
      exact ⟨τTop, eq⟩
  . intro h
    unfold tkL2arFiberUnion
    rcases h with hU | hT
    . unfold tkL2arFiberUnion at hU
      obtain ⟨τTop, j, hj, eq⟩ := hU
      have jS := membership.into_successor at j, k with hj
      exact ⟨τTop, j, jS, eq⟩
    . unfold topsInducing at hT
      obtain ⟨τTop, eq⟩ := hT
      have kS := membership.self_successor at k
      exact ⟨τTop, k, kS, eq⟩

-- For an injective e, U(k) and the tops inducing e(k) are disjoint (k < n).
theorem tkL2ar.fiberUnion.disjoint (P D p ι Λ e : Set) (n k : Nat)
  requires inj : ∀ i ∈ n, ∀ j ∈ n, e(i) = e(j) → i = j
  requires hk : k ∈ n
  shows Disjoint(tkL2arFiberUnion(P, D, p, ι, e, k), topsInducing(P, D, p, ι, e(k)))
proof
  unfold Disjoint
  ext τ
  constructor
  . intro h
    obtain ⟨hU, hT⟩ := h
    unfold tkL2arFiberUnion at hU
    obtain ⟨_, j, hj, eqJ⟩ := hU
    unfold topsInducing at hT
    obtain ⟨_, eqK⟩ := hT
    have nNat : Nat(n) by typecheck
    have kNat : Nat(k) by typecheck
    have nOrdinal := Ordinal.natural at n with nNat
    have transitive := Ordinal.transitive with nOrdinal
    have kSubset := transitive with hk
    have jn := kSubset with j, hj
    have same : e(j) = e(k) by
      rw ← eqJ
      exact eqK
    have jEq := inj with j, jn, k, hk, same
    rw jEq at hj
    exfalso
    exact membership.irreflexive at k with hj
  . intro h
    exfalso
    exact set.empty with h

-- The partial sums of the types: with U(k) the tops inducing e(0), …,
-- e(k − 1), Σ_{j<k} t(j) = (128 K a #U(k) + k (I s + G)) d, and k ≤ #U(k)
-- (each marked prime is induced by a top).
theorem tkL2ar.fiberUnion.count (P D L p ι Λ e s : Set) (n k : Nat)
  requires data : Data(P, D)
  requires natural : p ∈ ℕ ∧ s ∈ ℕ
  requires dim : columnDim(P, D, L) ∈ ℕ
  requires enum : (e : n → Λ)
  requires inj : ∀ i ∈ n, ∀ j ∈ n, e(i) = e(j) → i = j
  requires induced : ∀ l ∈ Λ, ∃ τ ∈ tops(P, D), topPlace(P, D, p, ι, τ) = l
  shows k ≤ n → Finite(tkL2arFiberUnion(P, D, p, ι, e, k)) ∧
    realPartialSum(tkL2arMarkTypes(P, D, L, p, ι, e, s), k) =
      R[(128 * (D.logB / (realNat(D.m) * realNat(p))) *
          (realNat(dataA(P, D)) * realNat(cardinality(tkL2arFiberUnion(P, D, p, ι, e, k)))) +
        realNat(k) * (1 / dataX(D) ^ 14 * realNat(s) + dataX(D) ^ 40)) * realNat(columnDim(P, D, L))] ∧
    R[realNat(k)] ≤ R[realNat(cardinality(tkL2arFiberUnion(P, D, p, ι, e, k)))]
proof
  obtain ⟨topsFinite, _⟩ := tkL2ar.tops.finite with data
  have subU : ∀ j, tkL2arFiberUnion(P, D, p, ι, e, j) ⊆ tops(P, D) by
    intros j τ hτ
    unfold tkL2arFiberUnion at hτ
    exact hτ.left
  induction k
  | zero =>
    intro _
    have empty : tkL2arFiberUnion(P, D, p, ι, e, 0) = ∅ by
      ext τ
      constructor
      . intro h
        unfold tkL2arFiberUnion at h
        obtain ⟨_, j, hj, _⟩ := h
        exfalso
        exact set.empty with hj
      . intro h
        exfalso
        exact set.empty with h
    rw empty
    rw cardinality.empty
    rw realPartialSum
    rw realNat.zero
    have fin0 := Finite.subset with topsFinite, (subU with 0)
    rw empty at fin0
    refine ⟨fin0, ?_, ?_⟩
    . ring
    . linarith
  | succ(k) using ih =>
    intro le
    have kNat : Nat(k) by typecheck
    have nNat : Nat(n) by typecheck
    have kLe : k ≤ n by arith
    have kLt : k < n by arith
    have kIn := (membership.of_Less at k, n with kNat, nNat) with kLt
    obtain ⟨finK, sumK, cardK⟩ := ih with kLe
    have eIn := enum with k, kIn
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
    have aN : Nat(dataA(P, D)) by typecheck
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

-- Section: The type of Y^m
-- LocalStatement.lean, Data.IsMarked.hasType_prod_markOperator_pow: for Λ
-- marked at p, e an enumeration of Λ, Y = Y(0) ∘ ⋯ ∘ Y(n − 1) the product
-- of the mark operators and M the integral columns, Y^m is linear, keeps M,
-- and [M : Y^m M + p^{j_p} M] divides p^c for a natural c ≤ 3 loss(p) dim.
-- Typing premises from the source's types: the mark operators are linear
-- (End ℂ Column) and the integral columns contain 0 (a submodule).
theorem tkL2ar.IsMarked.hasType_prod_markOperator_pow (P D L ι Λ e : Set) (p n : Nat)
  requires system : LiftSystemOf(P, D, L)
  requires prime : Prime(p)
  requires place : ι ∈ padicPlaces(p)
  requires marked : IsMarked(P, D, p, ι, Λ)
  requires enum : (e : n → Λ)
  requires inj : ∀ i ∈ n, ∀ j ∈ n, e(i) = e(j) → i = j
  requires lin : ∀ l ∈ Λ, LinearMap(markOperator(P, D, L, p, ι, l), dataColumn(P, D, L),
    complexRing, dataColumn(P, D, L))
  requires zeroM : Module.zero(dataColumn(P, D, L)) ∈ integralColumnSet(P, D, L, p, ι)
  shows LinearMap(tkL2aqIterate(Module.carrier(dataColumn(P, D, L)),
      tkL2aqProd(Module.carrier(dataColumn(P, D, L)), tkL2arMarkOps(P, D, L, p, ι, Λ, e, n), n), D.m),
      dataColumn(P, D, L), complexRing, dataColumn(P, D, L)) ∧
    HasType(P, D, L, p, ι, integralColumnSet(P, D, L, p, ι), jetCeil(P, D, p),
      tkL2aqIterate(Module.carrier(dataColumn(P, D, L)),
        tkL2aqProd(Module.carrier(dataColumn(P, D, L)), tkL2arMarkOps(P, D, L, p, ι, Λ, e, n), n), D.m),
      R[3 * loss(P, D, p) * realNat(columnDim(P, D, L))])
proof
  have systemCopy := system
  obtain ⟨data, _⟩ := systemCopy
  have markedCopy := marked
  obtain ⟨_, _, _, induced, small⟩ := markedCopy
  obtain ⟨below, _⟩ := small
  have dataCopy := data
  obtain ⟨params, record, _⟩ := dataCopy
  have recordCopy := record
  unfold DataRecord at recordCopy
  obtain ⟨_, _, _, _, _, mNat, _⟩ := recordCopy
  have mN : Nat(D.m) by typecheck
  have fN : Nat(dataF(P, D)) by typecheck
  have aN : Nat(dataA(P, D)) by typecheck
  have pIn : p ∈ ℕ by typecheck
  have mNonneg := realNat.nonnegative at D.m
  have fNonneg := realNat.nonnegative at dataF(P, D)
  have aNonneg := realNat.nonnegative at dataA(P, D)
  have pTwo := Prime.two_le with prime
  have pOneN : (1:N) ≤ p by arith
  have pOne : R[1] ≤ realNat(p) by
    have le := realNat.le_of_natural_le with pOneN
    rw realNat.one at le
    exact le
  have pPos : (0:R) < realNat(p) by linarith
  -- j_p is natural
  have jNonneg : (0:R) ≤ R[realNat(D.m) * (2 * realNat(dataF(P, D)) * realNat(dataA(P, D)) / realNat(p))] by
    have num : (0:R) ≤ R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D))] by
      have s := tkL2ar.mul_nonneg at realNat(dataF(P, D)), realNat(dataA(P, D)) with fNonneg, aNonneg
      have e : R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D))] = R[2 * (realNat(dataF(P, D)) * realNat(dataA(P, D)))] by ring
      rw e
      linarith
    have dv := realLe.divide_positive at (0:R), R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D))], realNat(p) with num, pPos
    rw realDiv.zero_left at dv
    exact tkL2ar.mul_nonneg at realNat(D.m), R[2 * realNat(dataF(P, D)) * realNat(dataA(P, D)) / realNat(p)] with mNonneg, dv
  obtain ⟨jNat, _⟩ := tkL2ar.jetCeil.le at P, D, p with data, jNonneg
  have jN : Nat(jetCeil(P, D, p)) by exact jNat
  -- the module of integral columns
  have subM := tkL2ah.integralColumnSet.submodule at P, D, L, p, ι with system, prime, place
  have dimNonneg := tkL2ah.columnDim.realNat_nonneg with system
  have field := complexRing.field
  obtain ⟨colModule, colFinite, _⟩ := dataColumn.finite_nontrivial with system
  have colNat := FiniteDimensional.finrank_member with field, colModule, colFinite
  have dim : columnDim(P, D, L) ∈ ℕ by
    unfold columnDim
    exact colNat
  -- each Y(j) has type t(j)
  have each : ∀ j ∈ n, tkL2arMarkTypes(P, D, L, p, ι, e, jetCeil(P, D, p))(j) ∈ ℝ ∧
      LinearMap(tkL2arMarkOps(P, D, L, p, ι, Λ, e, n)(j), dataColumn(P, D, L), complexRing, dataColumn(P, D, L)) ∧
      HasType(P, D, L, p, ι, integralColumnSet(P, D, L, p, ι), jetCeil(P, D, p),
        tkL2arMarkOps(P, D, L, p, ι, Λ, e, n)(j), tkL2arMarkTypes(P, D, L, p, ι, e, jetCeil(P, D, p))(j)) by
    intros j hj
    have jNatural : j ∈ ℕ by
      have members := natural.member at n
      have jT := members with j, hj
      typecheck
    have opEq := tkL2arMarkOps.value at P, D, L, p, ι, Λ, e, n, j with enum, hj
    have tEq := tkL2arMarkTypes.value at P, D, L, p, ι, e, jetCeil(P, D, p), j with data, ⟨pIn, jNat⟩, dim, jNatural
    have tReal := tkL2arMarkTypes.closed at P, D, L, p, ι, e, jetCeil(P, D, p), j with data, ⟨pIn, jNat⟩, dim, jNatural
    have eIn := enum with j, hj
    have ty := IsMarked.hasType_markOperator at P, D, L, p, ι, Λ, e(j), jetCeil(P, D, p)
      with system, prime, place, marked, eIn
    have linJ := lin with e(j), eIn
    rw [opEq, tEq]
    rw tEq at tReal
    exact ⟨tReal, linJ, ty⟩
  obtain ⟨linProd, typeProd⟩ := tkL2aq.HasType.prod at P, D, L, p, ι, integralColumnSet(P, D, L, p, ι),
    jetCeil(P, D, p), tkL2arMarkOps(P, D, L, p, ι, Λ, e, n), tkL2arMarkTypes(P, D, L, p, ι, e, jetCeil(P, D, p)), n
    with system, place, subM, zeroM, jNat, each
  have termsReal : ∀ j ∈ n, tkL2arMarkTypes(P, D, L, p, ι, e, jetCeil(P, D, p))(j) ∈ ℝ by
    intros j hj
    have ej := each with j, hj
    exact ej.left
  have sumReal := tkL2aq.realPartialSum.real at tkL2arMarkTypes(P, D, L, p, ι, e, jetCeil(P, D, p)), n
    with termsReal
  obtain ⟨linPow, typePow⟩ := tkL2aq.HasType.pow at P, D, L, p, ι, integralColumnSet(P, D, L, p, ι),
    jetCeil(P, D, p), tkL2aqProd(Module.carrier(dataColumn(P, D, L)), tkL2arMarkOps(P, D, L, p, ι, Λ, e, n), n),
    realPartialSum(tkL2arMarkTypes(P, D, L, p, ι, e, jetCeil(P, D, p)), n), D.m
    with system, place, linProd, subM, zeroM, jNat, typeProd
  -- the bound
  have nLeN : n ≤ n by arith
  obtain ⟨finU, sumEq, nLe⟩ := tkL2ar.fiberUnion.count at P, D, L, p, ι, Λ, e, jetCeil(P, D, p), n, n
    with data, ⟨pIn, jNat⟩, dim, enum, inj, induced, nLeN
  obtain ⟨topsFinite, topsLe⟩ := tkL2ar.tops.finite with data
  have subU : tkL2arFiberUnion(P, D, p, ι, e, n) ⊆ tops(P, D) by
    intros τ hτ
    unfold tkL2arFiberUnion at hτ
    exact hτ.left
  have cardU := cardinality.monotone with topsFinite, subU
  have cU := cardinality.nat with finU
  have cTops := cardinality.nat with topsFinite
  have uLeF : cardinality(tkL2arFiberUnion(P, D, p, ι, e, n)) ≤ dataF(P, D) by arith
  have uLeFR := realNat.le_of_natural_le with uLeF
  have cUNonneg := realNat.nonnegative at cardinality(tkL2arFiberUnion(P, D, p, ι, e, n))
  have sLe0 := realLe.mul_left_of_nonnegative at realNat(cardinality(tkL2arFiberUnion(P, D, p, ι, e, n))),
    realNat(dataF(P, D)), realNat(dataA(P, D)) with uLeFR, aNonneg
  have sPos := tkL2ar.mul_nonneg at realNat(dataA(P, D)), realNat(cardinality(tkL2arFiberUnion(P, D, p, ι, e, n)))
    with aNonneg, cUNonneg
  have nNonneg := realNat.nonnegative at n
  have nLeF : R[realNat(n)] ≤ realNat(dataF(P, D)) by linarith
  have bound := tkL2ar.served.type_le at P, D,
    R[realNat(dataA(P, D)) * realNat(cardinality(tkL2arFiberUnion(P, D, p, ι, e, n)))],
    realNat(n), realNat(columnDim(P, D, L)), p
    with data, prime, below, sPos, sLe0, nNonneg, nLeF, dimNonneg
  rw ← sumEq at bound
  have final := tkL2aq.HasType.mono at P, D, L, p, ι, integralColumnSet(P, D, L, p, ι), jetCeil(P, D, p),
    tkL2aqIterate(Module.carrier(dataColumn(P, D, L)),
      tkL2aqProd(Module.carrier(dataColumn(P, D, L)), tkL2arMarkOps(P, D, L, p, ι, Λ, e, n), n), D.m),
    R[realNat(D.m) * realPartialSum(tkL2arMarkTypes(P, D, L, p, ι, e, jetCeil(P, D, p)), n)],
    R[3 * loss(P, D, p) * realNat(columnDim(P, D, L))] with typePow, bound
  exact ⟨linPow, final⟩

end TkL2arMarkType

```
