# L2au: admitted lemmas closed in the closure of the L2 entries

Admitted on the New.grh path in the L2 area (AUDIT.md): 8 at the start
(chainBmu.normSq_le, tkL2ah.chainBmu.divisible_at_N,
tkL2ah.chainBmu.divisible_served, tkL2ai.chainBmu.levelForm,
tkL2ap.chainComb.gauge_one, tkL2ap.chainComb.gauge_collisionSum,
RegularHaarMeasure.exists, exists_isFitFamily), 8 at the end. No AUDIT entry
closed; the New.grh closure gains only GRH.General.NumberTheory.TkL2auTwoOrder
and GRH.Proof.Columns.TkL2auServed, both without sorry. None of the theorems
proved below is on the New.grh path (none is an AUDIT entry), so the path is
unchanged.

## Why the five targets did not close

Same blockers as the l2at/l2ap notes (L2atServed.md, L2apChain.md): the
gauges of the chain combination need exists_chain_eq_sum (the joint
invariance read at the level) with the kernel raises; divisible_served needs
a full mark, gaugeLe_Bmu_of_isMarked and the linearity of B_μ and of the
mark operators; divisible_at_N needs the Fourier operator of the non-induced
representation; normSq_le needs the archimedean jet bounds. None of these is
stated, and stating them would add entries (net rule).

## Proved outright (no sorry in the audit)

- IsServed.m_dvd_orderOf (Proof/Columns/JetExponentBound; moved after
  p2r.placeOfNegNat_cong, statement unchanged). Audit: complete, ZF axioms
  only, no Choice. Helpers: GRH.General.NumberTheory.TkL2auTwoOrder
  (tkL2au.halve, oddSquare, descent, oddPart, odd_pow_one,
  two_pow_dvd_order: the 2-part of an order by an elementary descent),
  GRH.Proof.Columns.TkL2auServed (tkL2au.prime_dvd_levelN1, neg_d_one,
  served_coprime: a prime with (p/d) = −1 is prime to N₁, by reciprocity),
  tkL2au.leastNatural_empty (JetExponentBound).
- riemannZeta.neg_nat_eq_bernoulli (LSeries/Values, from layer 1's
  zeta.neg_nat and the reflection, helper tkL2au.bernoulliPolynomial_at_one),
  riemannZeta.one_sub_two_mul_nat (from it), riemannZeta.real (from
  hurwitzZeta.real).

## Reduced to an existing admitted lemma (dependent, admitted count down)

- Normed/Spaces: FiniteDimensional.closed_ball_compact (compact_iff; moved
  after it), locally_compact (closed_ball_compact),
  linear_continuous (norms_equivalent on the graph norm; tkL2auGraphNorm and
  tkL2au.graphNorm.normed, proved; moved after
  RealOrComplexScalars.nontrivially_normed). Admitted 7 → 4.
- LSeries/Values: riemannZeta.two, two_eq_sum, four (two_mul_nat; helpers
  tkL2au.bernoulli_three, bernoulli_four proved). Admitted 14 → 8.
- Padic/Cp: cpIntegers.pow_surjective, cpNorm.value_surjective
  (cpField.algebraically_closed through AlgebraicallyClosed.exists_pow_eq;
  helper tkL2au.realPow.mul_eq_one), cpNorm.value (padicAlgClNorm.value
  through the density of the algebraic closure). Admitted 16 → 13.
- Measure/Product: lintegral.lintegral_swap, complexMeasureIntegral.integral_swap
  (prod, prod_symm). Admitted 37 → 35.
- LSeries/Completed: DirichletCharacter.exists_primitive (the
  primitiveCharacter lemmas). Admitted 22 → 21.
- Proof/Columns/JetExponentBound: admitted 2 → 1.

## Not done, with the reason

- riemannZeta.def_of_ne_zero: at s = −2n it needs completedRiemannZeta(s) ∈ ℂ
  (the limit's existence across the Γ poles), which nothing states.
- riemannZeta.real_bounds: needs an integral (or convexity) comparison of
  Σ n^(−σ) with ∫ t^(−σ); not available.
- padicAlgClNorm.value: needs a₀(minpoly x) ≠ 0 for x ≠ 0 (no polynomial
  lemma for X ∣ f when the constant coefficient vanishes).

No premise added, no definition changed, no false statement found; STANDINS
unchanged.
