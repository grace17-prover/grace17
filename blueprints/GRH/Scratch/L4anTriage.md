# L4 triage, pass l4an (2026-12-19)

Admitted on the New.grh path in L4 at the start of the pass: 8 (AUDIT.md);
at the end: 8 (no path entry closed, none added; every theorem added this
pass is proved, and the new modules are not imported by the path).

| Entry | State after l4an |
|---|---|
| Weil.Unramified vacuumFn.vacuum | Proved this pass (all off path, 0 sorries each, audited): HeisenbergDatum (adelicBeta.heisenberg, moved to GRH.Weil.Unramified.AdelicBeta and proved), continuity of e (l4an.vacuumFn.continuous), AbelianGroup ∧ LocallyCompactGroup ∧ SecondCountable of 𝔸ⁿ (l4an.adelicVectorSpace.second_countable, with 𝔸_f second countable: l4an.finiteAdeleSpace.second_countable). Already proved: function, e(0)=1, even, real. Open: HaarMeasure(vacuumMeasure) (needs RegularHaarMeasure.unique, admitted off path, plus 0 < ∫|e|² < ∞), integrability, the twisted convolution identity. |
| (route) RealData adelicSumMap.orthogonal | Proved this pass and moved unchanged to GRH.Weil.Unramified.VacuumSplit (audited, 0 sorries): GroupHom (l4an.adelicSumMap.hom), Homeomorphism (l4an.adelicSumMap.homeomorphism, inverse l4anSplitInv), the β clause (l4an.adelicBeta.split from l4an.betaFinite.split and l4an.betaInfinite.split), the vacuum clause (l4an.vacuumFn.split); also ℂ^ι AbelianGroup ∧ LCG ∧ SecondCountable (l4an.cVectorSpace.setting). With OrthogonalSum.vacuum (Construction.g17, admitted), realVac.vacuum and finVac.vacuum, vacuumFn.vacuum follows as in the source. |
| (route) Projections finVac.vacuum | Proved this pass: continuity of finVac (l4an.finVac.continuous), AbelianGroup ∧ LocallyCompactGroup ∧ SecondCountable of 𝔸_fⁿ (l4an.finVectorSpace.second_countable), semichar continuous. Open: HaarMeasure(latticeMeasure) (latticeMeasure.haar, admitted), integrability (compactSupport.complexIntegrable, admitted), twisted convolution (stdLattice.integral_psi, admitted). |
| Weil.Construction2 l4ae.theta.hasSum, series_functional, series_nonzero | Unchanged (see L4amTriage.md): Fourier inversion on 𝔸ⁿ/Kⁿ, summability of Σ_γ⟨u,ϱ(γ)w⟩. |
| Weil.QuadCycloWeil l4ae.quadCycloField.rel_different | Unchanged: needs 𝓞_E = 𝓞_K[ζ] (disjoint ramification of ℚ(ζ_N) and ℚ(√−d)). |
| GLn.Branching branchingMatrix.exists | Unchanged. |
| GLn.SchurModule l4ab.semi.top_standard | Unchanged (De Concini–Eisenbud–Procesi top monomial theorem). |
| CM.FormalGroup ChowlaSelbergUnit.exists | Unchanged. |

## New modules (pass l4an)

- GRH.Weil.Unramified.AdelicBeta: adelicBeta.heisenberg (moved from
  GRH.Weil.Unramified, unchanged statement, now proved); the character
  ψ is multiplicative, ½ȷh_s(y,x) is an adele additive in each variable
  and anti-fixed on the diagonal; continuity of β and of e; 𝔸ⁿ locally
  compact; the clopen support of e.
- GRH.Weil.Unramified.VacuumSetting: 𝔸_f, 𝔸 and 𝔸ⁿ second countable (the
  countable base u(b + Ô)); 𝔸_fⁿ second countable; continuity of the
  semicharacter and of finVac.
- GRH.Weil.Unramified.VacuumSplit: e(adelicSum(y, z)) = realVac(y)·finVac(z);
  adelicSumMap.orthogonal (moved from GRH.Weil.RealData, proved).
- GRH.Weil.Fock.RealVacBasic: the real Gaussian vacuum is real-valued
  even, e(0) = 1 and a function ℂ^ι → ℂ (l4an.realVac.real, .even, .zero, .function), clauses of
  realVac.vacuum; −x in ℂ^ι is coordinatewise.
- GRH.Weil.Fock.RealVacContinuous: the real Gaussian vacuum is
  continuous on ℂ^ι (l4an.realVac.continuous); the five pointwise
  clauses of IsVacuum in one lemma (l4an.realVac.vacuum_clauses). With
  l4an.cVectorSpace.setting and realHeis.heisenberg, the open clauses
  of realVac.vacuum are HaarSetting of realMeasure, integrability and
  the twisted convolution (Gaussian integrals).
- GRH.General.Algebra.ProductSums: Fubini for finite sums over a product.
- GRH.General.Topology.ClopenPiecewise: projections of a product space;
  a map continuous on a clopen set and constant off it is continuous.
- GRH.General.Topology.ProductSecondCountable: X × Y second countable.

## Next steps toward vacuumFn.vacuum

1. (done) adelicSumMap.orthogonal.
2. finVac.vacuum: twisted convolution from stdLattice.integral_psi.
3. The Haar measure of vacuumMeasure: identify it with the push-forward
   of the product measure (OrthogonalSum.measure_eq).
