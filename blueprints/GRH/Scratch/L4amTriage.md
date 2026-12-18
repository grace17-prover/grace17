# L4 triage, pass l4am (2026-12-18)

Admitted on the New.grh path in L4 at the start of the pass: 8 (AUDIT.md).

| Entry | What it still needs | Estimate |
|---|---|---|
| Weil.Unramified vacuumFn.vacuum | IsVacuum clauses: done (VacuumBasic): function, e(0)=1, even, real. Open: HaarSetting of vacuumMeasure (existence of a Haar measure on 𝔸ⁿ and uniqueness up to scalar, so the ⋃ names one), HeisenbergDatum (adelicBeta.heisenberg, admitted, off path), continuity of e, integrability, the twisted convolution identity. Source route: OrthogonalSum of realHeis and finHeis (RealData.g17:102, admitted) + realVac.vacuum (Fock.g17:126, admitted) + finVac.vacuum (Projections.g17:276, admitted) + a product-vacuum theorem (not stated). | several passes |
| Weil.Construction2 l4ae.theta.hasSum | Fourier inversion for the dual family β² on 𝔸ⁿ/Kⁿ (isDualFamily_beta_sq.fourier_inversion), quotMean_eq, summability of Σ_γ⟨u,ϱ(γ)u⟩; all rest on the IsDualFamily / FundamentalDomain lemmas (General/Analysis/FundamentalDomain.g17, admitted). | several passes |
| l4ae.theta.series_functional | summable_modelInner (absolute summability of γ ↦ ⟨u,ϱ(γ)w⟩ over Kⁿ: Gaussian decay at ∞ and the lattice support at the finite places), boundedness of the limit functional, invariance (β = 1 on rational vectors). | 2+ passes |
| l4ae.theta.series_nonzero | Needs the averaging identity (mean over a of Σ_γ⟨ϱ(−a)e,ϱ(γ)ϱ(−a)e⟩ = 1, IsDualFamily.tsum_coeff_eq_quotMean, admitted, off path) and summability; w = e alone reduces to the theta-null Σ_γ e(γ) ≠ 0, which has no elementary proof (the phase ψ_f(½c₀ȷΣγ̄γ) is ±1, not 1). Circular with nonzero_invariant / hasSum otherwise. | 2 passes |
| Weil.QuadCycloWeil l4ae.quadCycloField.rel_different | 𝓞_E = 𝓞_K[ζ] and 𝔇_{E/K} = (Φ_N′(ζ)): via differentIdeal.eq_span_of_dvd (General/Analysis/ZpowSum.g17:55, admitted, off path) needs (Φ_N′(ζ)) ∣ 𝔇_{E/K}, i.e. a local computation at the primes over N (disjoint ramification of ℚ(ζ_N) and ℚ(√−d)). | 2+ passes |
| GLn.Branching branchingMatrix.exists | Through l4aj.branchingMatrix.of_parts: (a) equivariant integer matrix (comultiplication matrices of BranchingVector.lean), (b) hookNumber.le bound, (c) cyclic vector for lower triangular S_κ(diag(g,1)), (d) G₀ev₁BZv ≠ 0. | 3+ passes |
| GLn.SchurModule l4ab.semi.top_standard | The De Concini–Eisenbud–Procesi top-monomial theorem: unipotent column operations force the top monomial of a Borel semi-invariant into the standard (interlacing) shape; induction on rows (Bordering.lean, Interlacing.lean). Pure algebra but long. | 2+ passes |
| CM.FormalGroup ChowlaSelbergUnit.exists | Chowla–Selberg: Kronecker limit formula (admitted), class-group induction, genus theory (QuadFractionalIdeal.principal_of_sq, admitted), lattice modules. | many passes |

No entry is a leaf that closes without new theory; every one needs at
least one large admitted input that is not yet on the path, so closing
one by citing those inputs would break the net rule (adds ≥ 1 entry).
