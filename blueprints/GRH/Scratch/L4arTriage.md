# L4 triage, pass l4ar (2026-12-27)

Admitted on the New.grh path in L4 at the start of the pass: 8 (AUDIT.md:
ChowlaSelbergUnit.exists, branchingMatrix.exists, l4ab.semi.top_standard,
l4ae.theta.hasSum, l4ae.theta.series_functional, l4ae.theta.series_nonzero,
l4ae.quadCycloField.rel_different, vacuumFn.vacuum). At the end: 7
(l4ae.theta.series_nonzero closed; nothing added).

## Closed: l4ae.theta.series_nonzero (GRH.Weil.Construction2)

Quick audit of the proof: the only sorry in its closure is
vacuumFn.vacuum (excluded, and already on the path through every theta
statement). Choice: global choice through SummableFamily.cauchy_iff
(GRH.Normed.Groups) and the adele ring.

The route is not the source's averaging over 𝔸ⁿ modulo the rational
vectors (isDualFamily_beta_sq.tsum_coeff_eq_quotMean), and not the l4ap
positivity route (whose premise is doubtful, L4aqTriage.md). It averages
over translates along the infinite places instead:

1. For w = ϱ(a)e: ⟨w, ϱ(γ)w⟩ = β(γ, a)² e(γ) (l4ar.vacuum.inner_translate,
   from modelInner.heisOp_vacuum, heisOp.apply and β(a, −γ) = β(γ, a)).
2. If every such series summed to 0, then so would the twisted families
   Σ_γ β(γ, a)² e(tλ_d(γ)) e(γ) for the point vectors v_t = t·u at a place
   (i, σ) (u ∈ {1, i}): β(γ, v_t)² = e(tλ_d(γ)) with
   λ_d(γ) = −4 re(σ(ȷ)/2 · s_i · ū · γ_iσ) (l4ar.beta.point,
   l4ar.beta.direction; the finite part of v_t is 0 so ψ_f contributes 1).
3. Averaging over t (GRH.General.Analysis.CircleAverage,
   l4ar.average.finite / hasSum / directions; finite form by
   frequency removal e(t + 1/(2λ)) = −e(t), then an ε-argument with the
   Cauchy tail of the absolutely summable family) keeps only the γ with
   every λ_d(γ) = 0, i.e. γ_∞ = 0 (l4ar.lam.separates, needs
   im σ(ȷ) > 0 and s_i ≠ 0).
4. A rational vector x⁻¹ toAdele(b) with zero infinite part is 0
   (l4ar.vecAtPoint.inf_zero: the σ-component 𝔸 → ℂ is a ring
   homomorphism, l4ar.infAt.hom; matMap.mulVec; σ injective; Φ ≠ ∅;
   l4ar.vecAtPoint.zero). The remaining sum is e(0) = 1 ≠ 0.

Abstract form: l4ar.theta.series_nonzero_of_directions (any vacuum, any
Γ ⊆ W with 0 ∈ Γ, finitely many directions with β(γ, v)² = e(tλ_d(γ))
separating Γ); adelic form: l4ar.theta.series_nonzero_adelic (any
Γ ⊆ 𝔸ⁿ containing 0 on which γ_∞ = 0 forces γ = 0).

## Modules of this pass

- GRH.General.Analysis.CircleAverage (new, general): l4ar.average.finite,
  l4ar.average.hasSum, l4ar.average.directions and helpers (all proved).
- GRH.Weil.ThetaAverage (new, imported by GRH.Weil.Construction2; imports
  only GRH.Weil.Unramified and CircleAverage, so the closure of
  Construction2 grows by these two modules): steps 1–4 above (all proved).
- GRH.Weil.Construction2: import GRH.Weil.ThetaAverage;
  l4ae.theta.series_nonzero proved; also (off the New.grh path)
  ThetaFunctional.eq_smul (helpers l4ar.scaledInnerTerms.apply,
  l4ar.theta.kernel: |ℓ(u)|² = c_ℓ |θ(u)|² from l4ae.theta.hasSum, so
  ker θ ⊆ ker ℓ, then ℓ = (ℓ(v₀)/θ(v₀)) θ) and ThetaFunctional.injective
  (helper l4ar.thetaFunctionOf.apply: for h = f − g every translate
  ϱ(a)h has θ(ϱ(a)h) = 0, so by l4ae.theta.hasSum its theta series
  sums to 0, and the averaging of step 3 gives ⟨h, h⟩ = 0,
  l4ar.theta.self_zero_adelic). Both rest only on l4ae.theta.hasSum and
  vacuumFn.vacuum. Admitted field 8 → 5.
- GRH.Weil.ThetaAverage also holds l4ar.model.inner_translate
  (⟨ϱ(a)h, ϱ(γ)ϱ(a)h⟩ = β(γ, a)² ⟨h, ϱ(γ)h⟩ for any h),
  l4ar.heisRep.zero_apply, l4ar.modelInner.smul_second (a copy of
  l4ap.modelInner.smul_second), l4ar.theta.self_zero_of_directions and
  l4ar.theta.self_zero_adelic; it imports GRH.Weil.ModelNormed (for
  l4ao.modelModule.pointwise), so the closure of Construction2 also
  gains ModelNormed, ModelSubmodule and ModelNorm (no name clash: checked
  against blueprints and lib).

## Remaining theta entries

series_functional still needs the period bound (L4aqTriage.md, steps
(5d)–(5e)); the wiring obstacle recorded there stands (a proof from
GRH.Weil.ThetaPeriod cannot reach Construction2). hasSum: Fourier
inversion of β² on 𝔸ⁿ/Eⁿ, unchanged.
