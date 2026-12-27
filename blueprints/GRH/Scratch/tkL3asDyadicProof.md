# dyadicDiag.inv_mem: unfinished proof (pass l3as)

The proof below checks in a probe module up to the obtain from
tkL3as.realInv.le_one; it fails there because `R[2 ^ k]` reads as
monoidPow while realPow.one_le concludes about realPow(R[2], k). Restate
tEq and the bound through realPow(R[2], k). The helpers it uses are
proved in GRH.Adelic.Reduction.MinkowskiSecond (tkL3as.infConstant.facts,
tkL3as.dyadicEntry.inverse, tkL3as.dyadicEntries.facts,
tkL3as.realInv.le_one).

```
  have cm := cmType
  obtain ⟨numberField, _⟩ := cm
  have nf := numberField
  obtain ⟨field, _⟩ := nf
  have comm := l3h.cmAdeleRing.comm_ring at E, Φ with cmType
  obtain ⟨dF, eF, vals⟩ := tkL3as.dyadicEntries.facts at E, Φ, n, x with cmType, hx
  have xS := hx
  unfold intVectorsOf at xS
  have xFn := functionSpace.mem_iff.forward with xS
  obtain ⟨_, oneZero, _⟩ := l3h.cmAdele.one_zero_laws at E, Φ with cmType
  obtain ⟨_, zeroEq⟩ := l3h.cmAdeleRing.one_zero at E, Φ
  obtain ⟨subring0, _⟩ := integralFiniteAdeles.open_compact at E with field, numberField
  obtain ⟨_, zeroInt, oneInt, _⟩ := subring0
  -- D_x⁻¹ = diag(2^{−x_i})
  have products : ∀ j ∈ n, call2(Ring.mul(cmAdeleRing(E, Φ)), tkL3asInvEntries(E, Φ, n, x)(j),
      dyadicEntries(E, Φ, n, x)(j)) = Ring.one(cmAdeleRing(E, Φ))
    intros j hj
    obtain ⟨dj, ej⟩ := vals with j, hj
    have xj := FunctionBetween.apply_closed with xFn, hj
    obtain ⟨_, _, law⟩ := tkL3as.dyadicEntry.inverse at E, Φ, x(j) with cmType, xj
    rw [dj, ej]
    exact law
  have oneIn : Ring.one(cmAdeleRing(E, Φ)) ∈ Ring.carrier(cmAdeleRing(E, Φ)) by typecheck
  have values : ∀ j ∈ n, call2(Ring.mul(cmAdeleRing(E, Φ)), tkL3asInvEntries(E, Φ, n, x)(j),
      dyadicEntries(E, Φ, n, x)(j)) ∈ Ring.carrier(cmAdeleRing(E, Φ))
    intros j hj
    rw (products with j, hj)
    exact oneIn
  have vfn := vecDotTerms.graph_function at cmAdeleRing(E, Φ), n, tkL3asInvEntries(E, Φ, n, x),
    dyadicEntries(E, Φ, n, x) with values
  have cfn := constantFunction.function at n, Ring.carrier(cmAdeleRing(E, Φ)), Ring.one(cmAdeleRing(E, Φ))
    with oneIn
  have terms : vecDotTerms(cmAdeleRing(E, Φ), n, tkL3asInvEntries(E, Φ, n, x), dyadicEntries(E, Φ, n, x)) =
      constantFunction(n, Ring.carrier(cmAdeleRing(E, Φ)), Ring.one(cmAdeleRing(E, Φ)))
    apply FunctionBetween.ext with vfn, cfn
    intros j hj
    have rel := vecDotTerms.graph_relates at cmAdeleRing(E, Φ), n, tkL3asInvEntries(E, Φ, n, x),
      dyadicEntries(E, Φ, n, x), j with hj, (values with j, hj)
    rw [(FunctionBetween.apply_value with vfn, hj, rel), (products with j, hj),
      (constantFunction.apply at n, Ring.carrier(cmAdeleRing(E, Φ)), j, Ring.one(cmAdeleRing(E, Φ)) with hj, oneIn)]
  have prod := matDiagonal.mul_diagonal at cmAdeleRing(E, Φ), n, tkL3asInvEntries(E, Φ, n, x),
    dyadicEntries(E, Φ, n, x) with comm, finite, eF, dF
  rw terms at prod
  have left : matMul(cmAdeleRing(E, Φ), n, n, n, matDiagonal(cmAdeleRing(E, Φ), n, tkL3asInvEntries(E, Φ, n, x)),
      dyadicDiag(E, Φ, n, x)) = matOne(cmAdeleRing(E, Φ), n)
    unfold dyadicDiag
    unfold matOne
    exact prod
  have dM := matDiagonal.mem_of at cmAdeleRing(E, Φ), n, dyadicEntries(E, Φ, n, x) with comm, dF
  have dM2 : dyadicDiag(E, Φ, n, x) ∈ matrixSpace(cmAdeleRing(E, Φ), n, n)
    unfold dyadicDiag
    exact dM
  have eM := matDiagonal.mem_of at cmAdeleRing(E, Φ), n, tkL3asInvEntries(E, Φ, n, x) with comm, eF
  obtain ⟨_, invEq⟩ := matInverse.eq_left_inverse at cmAdeleRing(E, Φ), n, dyadicDiag(E, Φ, n, x),
    matDiagonal(cmAdeleRing(E, Φ), n, tkL3asInvEntries(E, Φ, n, x)) with comm, finite, dM2, eM, left
  -- the entries lie in the ball
  have zeroBall : Ring.zero(cmAdeleRing(E, Φ)) ∈ adeleBallInt(E, Φ, realOne)
    apply adeleBallInt.membership.backward
    refine ⟨oneZero, ?_, ?_⟩
    . intros τ hτ
      obtain ⟨_, z0⟩ := l3h.piRing.one_zero_apply at Φ, τ with hτ
      rw [zeroEq, fst.pair, z0, complexAbs.zero]
      linarith
    . rw [zeroEq, snd.pair]
      unfold finInt
      exact zeroInt
  have invBall : ∀ i ∈ n, dyadicInvEntry(E, Φ, x(i)) ∈ adeleBallInt(E, Φ, realOne)
    intros i hi
    obtain ⟨k, hk, xk⟩ := nonneg with i, hi
    have xi := FunctionBetween.apply_closed with xFn, hi
    obtain ⟨_, eIn, _⟩ := tkL3as.dyadicEntry.inverse at E, Φ, x(i) with cmType, xi
    have two : (0:R) < R[2] by linarith
    have oneTwo : (1:R) ≤ R[2] by linarith
    have tEq : twoPow(x(i)) = R[2 ^ k]
      unfold twoPow
      rw [xk, (intCastMap.of_nat at realRing, k with realRing.comm_ring), (tkF.natCast.real at k)]
      exact realRpow.nat at R[2], k with two
    have pow1 := realPow.one_le at R[2], k with oneTwo
    obtain ⟨iPos, iLe⟩ := tkL3as.realInv.le_one at R[2 ^ k] with pow1
    have cC : complexOfReal(realInv(twoPow(x(i)))) ∈ complexCarrier by typecheck
    obtain ⟨_, cVal⟩ := tkL3as.infConstant.facts at Φ, complexOfReal(realInv(twoPow(x(i)))) with cC
    apply adeleBallInt.membership.backward
    refine ⟨eIn, ?_, ?_⟩
    . intros τ hτ
      unfold dyadicInvEntry
      rw [fst.pair, (cVal with τ, hτ), complexAbs.of_real, tEq,
        (abs.of_nonnegative at realInv(R[2 ^ k]) with (realLess.implies_le with iPos))]
      exact iLe
    . unfold dyadicInvEntry
      rw snd.pair
      unfold finOne
      unfold finInt
      exact oneInt
  intros q hq
  obtain ⟨_, i, hi, j, hj, qEq⟩ := product.membership.forward with hq
  rw [qEq, ← invEq]
  obtain ⟨same, other⟩ := matDiagonal.entry at cmAdeleRing(E, Φ), n, tkL3asInvEntries(E, Φ, n, x), i, j
    with comm, eF, hi, hj
  by_cases eqij : i = j
  . have e1 := same with eqij
    obtain ⟨_, ei⟩ := vals with i, hi
    rw [e1, ei]
    exact invBall with i, hi
  . have e0 := other with eqij
    rw e0
    exact zeroBall

```
