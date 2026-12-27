# L4 triage, pass l4aq (2026-12-26)

Admitted on the New.grh path in L4 at the start of the pass: 8 (AUDIT.md:
ChowlaSelbergUnit.exists, branchingMatrix.exists, l4ab.semi.top_standard,
l4ae.theta.hasSum, l4ae.theta.series_functional, l4ae.theta.series_nonzero,
l4ae.quadCycloField.rel_different, vacuumFn.vacuum). vacuumFn.vacuum is
excluded. At the end: 8 (unchanged; no entry closed, none added).

## Target: l4ae.theta.series_functional (Construction2.g17)

Quick audit: the theorem is a bare `sorry` (its audit is itself; every
theta statement also cites vacuumFn.vacuum through IsVacuum). The proof
route of the source (ThetaFunctional.lean, exists_isThetaFunctional and
summable_modelInner) rests on these sorries:

| Fact | State at start | State at end |
|---|---|---|
| (1)–(3) the series functional from a summable bound, and the summable bound from a period bound S | proved (l4ap) | proved |
| (4) ratVectors.beta: β = 1 on pairs of rational vectors (Construction2, admitted, off path) | admitted | **proved**, moved unchanged to GRH.Weil.RatBeta; audit: no sorry (uses choice through the adele ring) |
| (5) PeriodBound for the adelic vacuum over the rational vectors, sup_y Σ_{γ∈F} \|e(y − γ)\| ≤ S | not stated | steps (5a)–(5c) and half of (5d) proved (GRH.Weil.ThetaPeriod, all sorry-free): l4aq.vacuum.abs, l4aq.vacuumSupport.sub, l4aq.vecAtPoint.sub, l4aq.vecAtPoint.injective, l4aq.supportLattice.denominators, l4aq.gauss.lower; (5d) second half, (5e) and the glue not stated |

New: l4aq.theta.series_functional_of_period (GRH.Weil.ThetaPeriod) is the
exact conclusion of series_functional from PeriodBound alone (β discharged
by ratVectors.beta). So series_functional = PeriodBound for (e, ratVectors).

How ratVectors.beta was proved (GRH.Weil.RatBeta, all sorry-free):
- l4aq.form.congruence: σ(Pu)ᵀM(Pv) = σ(u)ᵀ(PᴴMP)v; l4aq.form.map: a ring
  homomorphism f with f∘σ = τ∘f carries σ(u)ᵀMv to τ(fu)ᵀf(M)(fv);
  l4aq.form.diagonal_image: the image of σ(y)ᵀdiag(d)x as a group sum;
  l4aq.ringSum.eq_group; l4aq.mulVec.diagonal.
- l4aq.vecAtPoint.form (the hermitian law of the admitted
  vecAtPoint.laws of L3, proved here for what is needed): the form diag(s)
  on x⁻¹b, x⁻¹a is toAdele(bᴴJa), from xᴴJx = diag(s) (gramMatrix.inverse).
- l4aq.finAt.equivariant: the finite part 𝔸 → 𝔸_f is a ring homomorphism
  carrying the conjugation to finStar; l4aq.stdForm.inf_component /
  fin_component: the components of the form diag(s) are the infHermTerms
  and finHermTerms sums of halfHerm.
- l4aq.adeleChar.of_field: ψ(toAdele(a)) = 1 (the statement of the admitted
  adeleChar.of_field of GRH.Adelic.Adeles, L3, proved from
  tkL3ak.finChar.eq and tkL3ak.traceReal.eq_phi_sum); l4aq.halfJ.embedding.

The route for (5): (5a) \|e(x)\| = exp(−πΣ im σ(ȷ)\|x_iσ\|²) on the support,
0 off it (l4aq.vacuum.abs, proved); (5b) the support αÔⁿ is a subgroup
and x⁻¹a − x⁻¹b = x⁻¹(a − b), x⁻¹ injective on Eⁿ (l4aq.vacuumSupport.sub,
l4aq.vecAtPoint.sub, l4aq.vecAtPoint.injective, proved), so the γ = x⁻¹a
with e(y − γ) ≠ 0 differ by Λ = {c ∈ Eⁿ : x⁻¹c ∈ αÔⁿ}; (5c) NΛ ⊆ 𝓞_Eⁿ for
some N ≥ 1 (l4aq.supportLattice.denominators, proved, from
finAdele.exists_nat_mul_mem_int and finOf.mem_int_iff); (5d) the Gaussian
weight dominates m Σ\|z_iσ\|², m > 0 (l4aq.gauss.lower, proved), and
Σ\|(x_∞⁻¹w)_iσ\|² ≥ c Σ\|w_iσ\|² (not stated: Cauchy–Schwarz for the
matrices x_σ); (5e) Σ_{μ∈𝓞_Eⁿ} exp(−c‖v − μ/N‖²) is bounded uniformly in
v (not stated: an integral basis of 𝓞_E, nonvanishing discriminant, a
Gaussian sum over ℤ^D), and the glue (reindex F by μ = N(a − a₀)). The source uses
isCovolOneLattice_ratVectors.finite_preimage (cmRatAdeles.finite_compact
of GRH.Adelic.Adeles.RationalPoints, L3, admitted, off path).

Wiring obstacle (to record for the coordinator): series_functional is
stated in GRH.Weil.Construction2 and used there by
l4ae.theta.nonzero_invariant → ThetaFunctional.exists, which P1 (Trace),
L1 (Curve), L2 (Selmer) and L4 (DualPair) modules use. A proof from the
l4ap/l4aq modules (which import Construction2) needs that chain moved to a
module after GRH.Weil.ThetaPeriod, and the users to import it.

## l4ae.theta.series_nonzero

The l4ap route (GRH.Weil.ThetaNonzero, l4ap.theta.series_nonzero_of_positive)
needs the vacuum to be real and nonnegative on the rational vectors.
Realness holds (l4al.vacuumFn.conj; IsVacuum asks it). Nonnegativity is
doubtful in general: for γ = x⁻¹a in the support, the phase of e(γ) is
ψ_f((ȷ − 1)r/4) with r = aᴴJa = e(−Tr_E(r)/4) (Tr(ȷr) = 0 as r is
totally real), a quadratic character of a on the support lattice whose
cross term is e(−Tr_E(aᴴJb)/2). With c₀ = (1 − ȷ⁻¹)/2 integral, ȷ⁻¹ is a
unit at the places over 2, and for the standard space (J = 1, x = 1) the
values aᴴb, a, b ∈ αÔⁿ ∩ Eⁿ, fill (ȷ𝔡)⁻¹, so the cross term is not
identically 1 and e(γ) < 0 for some rational γ. The premise of
series_nonzero_of_positive is then false; series_nonzero needs the
source's averaging identity (isDualFamily_beta_sq.tsum_coeff_eq_quotMean)
instead. Not a false blueprint statement (it is a premise), reported as a
dead end.

## theta.hasSum and the other entries

Unchanged from the l4ap note (hasSum: Fourier inversion of β² on 𝔸ⁿ/Eⁿ;
rel_different: 𝓞_K[ζ] = 𝓞_E; branchingMatrix: equivariant integer
matrices and cyclic vectors; semi.top_standard: the DEP span theorem;
ChowlaSelbergUnit: Kronecker limit formula, genus theory).

## Admitted field of the modules the entries rest on

GRH.Weil.Construction2: 11 → 8 admitted (ratVectors.beta,
spaceFinitePart.vacuum and spaceFinitePart.heis moved out unchanged and
proved; no module used them). GRH.Weil.StdGram: failing at the start
(the l4ap checkpoint) → checked, IsStdSpace.gram proved.

## Modules of this pass

- GRH.Weil.RatBeta (new): ratVectors.beta and its helpers (above).
- GRH.Weil.ThetaPeriod (new): l4aq.theta.series_functional_of_period and
  steps (5a)–(5d) above, with helpers l4aq.scaledFamily.apply,
  l4aq.vecOps.facts, l4aq.finite.pos_lower, l4aq.absSqTerms.apply,
  l4aq.scaledReal.apply, l4aq.imParts.apply.
- GRH.Weil.FinitePartVacuum (new): spaceFinitePart.vacuum,
  spaceFinitePart.heis; helpers l4aq.heisRep.zero, l4aq.weil.fin_facts,
  l4aq.semichar.zero, l4aq.semichar.unit, l4aq.zeroInfinite.eq_zero,
  l4aq.finVec.zero, l4aq.finVec.facts, l4aq.finVec.add,
  l4aq.finHeisOp.heis, l4aq.translates.heis.
- GRH.Weil.StdGram: IsStdSpace.gram proved.
- GRH.Weil.Construction2: the three moved theorems removed.
