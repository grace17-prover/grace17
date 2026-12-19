# L4 triage, pass l4ap (2026-12-19)

Admitted on the New.grh path in L4 at the start of the pass: 8 (AUDIT.md:
ChowlaSelbergUnit.exists, branchingMatrix.exists, l4ab.semi.top_standard,
l4ae.theta.hasSum, l4ae.theta.series_functional, l4ae.theta.series_nonzero,
l4ae.quadCycloField.rel_different, vacuumFn.vacuum). vacuumFn.vacuum is
excluded.

## Target: l4ae.theta.series_functional (Construction2.g17:1293)

Quick audit at the start: the theorem is a bare `sorry` (its audit is
itself plus vacuumFn.vacuum, which every theta statement cites through
IsVacuum). Its proof in the source (ThetaFunctional.lean,
exists_isThetaFunctional and summable_modelInner) rests on:

| Fact | State at start | State at end |
|---|---|---|
| (1) ⟨w, ·⟩ is ℂ-linear on the reproducing space | missing | proved: l4ap.innerIntegrand.integrable, l4ap.modelInner.add_second, l4ap.modelInner.smul_second (GRH.Weil.ThetaSeries) |
| (2) u ↦ Σ_γ ⟨w, ϱ(γ)u⟩ is a bounded linear, Λ-invariant functional summing the series, given a summable bound and β = 1 on Λ | missing (source: continuousLinearMapOfTendsto) | proved: l4ap.series.hasSum, .linear, .invariant, .functional; l4ap.shift.bijective; l4ap.theta.series_functional_of_bound (the exact conclusion of series_functional) |
| (3) the summable bound Σ_γ \|⟨w, ϱ(γ)u⟩\| ≤ C‖u‖ (summable_modelInner, IsVacuum.wiener_bound) | missing | proved from a bound S on the periodized vacuum, Σ_{γ∈F} \|e(y − γ)\| ≤ S: l4ap.modelSet.period_le (Σ_F \|v(x − γ)\| ≤ S‖v‖, from the reproducing property), l4ap.series.finite_le, l4ap.series.bound_of_period (sorry-free and choice-free); l4ap.theta.series_functional_of_period (GRH.Weil.ThetaBound) |
| (4) β = 1 on rational vectors (ratVectors.beta, Construction2.g17:138, admitted, off path) | admitted | unchanged: needs vecAtPoint.laws (Adelic/Unitary/SpaceBasic.g17:125, L3, admitted) for the hermitian form at rational points and adeleChar.of_field (Adelic/Adeles.g17:159, L3, admitted), plus the bridge halfHerm(x, y) = toAdele(ȷ/2)·hermForm(stdForm)(y, x) |
| (5) PeriodBound for the adelic vacuum over the rational vectors: sup_y Σ_{γ∈F} \|e(y − γ)\| < ∞ | (the source uses the finiteness of Eⁿ ∩ compact, isCovolOneLattice_ratVectors.finite_preimage) | not stated as a lemma (stating it admitted would add an entry). Content: a Gaussian sum over a translate of a lattice of E ⊗ ℝ (the γ₀ ∈ Eⁿ with y_f − x_f⁻¹γ₀ ∈ αÔⁿ), bounded uniformly in the translate; needs the lattice geometry of Eⁿ in (E ⊗ ℝ)ⁿ (L1/L3) |

So series_functional = l4ap.theta.series_functional_of_period + (4) + (5).
Its own audit is unchanged (still a bare sorry): wiring it to the
reduction would replace one entry by two ((4) and (5)), against the net
rule. (4) and (5) both rest on L3 lemmas that are admitted.

## Next theta entry: l4ae.theta.series_nonzero (Construction2.g17:1305)

New route, different from the source's averaging identity
(isDualFamily_beta_sq.tsum_coeff_eq_quotMean): take w = e. Then
⟨e, ϱ(γ)e⟩ = e(γ) (l4ap.vacuum.inner_heis), and a family with nonnegative
real terms and the term 1 at γ = 0 does not sum to 0
(l4ap.complexHasSum.not_zero_of_nonneg; no summability needed). Proved:
l4ap.theta.series_nonzero_of_positive (GRH.Weil.ThetaNonzero): series_nonzero
follows from

- (6) the vacuum is real and nonnegative on the rational vectors. For
  y = x⁻¹γ₀ (γ₀ ∈ Eⁿ), the phase of e(y) is ψ_f(½c₀ȷ Σ ȳ_i y_i) with
  Σ ȳ_i y_i = γ₀ᴴJγ₀ totally real at the finite places (vecAtPoint.laws,
  L3), and ψ_f(a) = ψ_∞(a)⁻¹ = 1 for a ∈ E with σ(a) imaginary
  (adeleChar.of_field, L3; σ(ȷ) imaginary, traceOne totally real).

Its audit is unchanged (bare sorry) for the same reason as above.

## theta.hasSum

Still needs the Fourier inversion of the dual family β² on 𝔸ⁿ/Eⁿ
(isDualFamily_beta_sq.fourier_inversion, General/Analysis/FundamentalDomain,
admitted) and quotMean_eq; the summable bound (3) is now available from
(5).

## The other entries

Unchanged from the l4ao note (rel_different: 𝓞_K[ζ] = 𝓞_E; branchingMatrix:
equivariant integer matrices and cyclic vectors; semi.top_standard: the
DEP span theorem; ChowlaSelbergUnit: Kronecker limit formula, genus
theory). None was worked on this pass.

## Modules of this pass (all checked, no sorry)

- GRH.General.Measure.RealFiniteSumIntegral (new): l4ap.realIntegral.finite_sum
  (∫ Σ_F f_i = Σ_F ∫ f_i), l4ap.realFiniteSum.mul_left.
- GRH.Weil.ThetaSeries (new): items (1), (2).
- GRH.Weil.ThetaBound (new): item (3).
- GRH.Weil.ThetaNonzero (new): series_nonzero from (6).

Admitted on the New.grh path in L4 at the end of the pass: 8 (unchanged).
