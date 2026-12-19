# L4 triage, pass l4ao (2026-12-19)

Admitted on the New.grh path in L4 at the start of the pass: 8 (AUDIT.md:
ChowlaSelbergUnit.exists, branchingMatrix.exists, l4ab.semi.top_standard,
l4ae.theta.hasSum, l4ae.theta.series_functional, l4ae.theta.series_nonzero,
l4ae.quadCycloField.rel_different, vacuumFn.vacuum). vacuumFn.vacuum is
excluded this pass.

## The seven candidates: facts each proof needs

"on path" = already an admitted entry of the New.grh audit (citing it does
not add an entry); "admitted" = stated in the blueprint, admitted, off
path (citing it adds an entry); "missing" = not stated.

| Entry | Facts needed | State |
|---|---|---|
| QuadCycloWeil l4ae.quadCycloField.rel_different | (1) 𝓞_{ℚ(ζ_N)} = ℤ[ζ_N]; (2) 𝔇_{ℚ(ζ)/ℚ} = (Φ_N′(ζ)) (differentIdeal.monogenic, Discriminant.g17:3432); (3) 𝔇_{E/K} ∣ 𝔇_{ℚ(ζ)/ℚ}𝓞_E for E = Kℚ(ζ) (map_differentIdeal_dvd); (4) differentIdeal.eq_span_of_dvd (ZpowSum.g17:55) or 𝓞_E = 𝓞_K[ζ] from coprime discriminants | (1) missing (deep: cyclotomic discriminant, Eisenstein at p^k, compositum); (2) admitted (L1); (3) missing; (4) admitted (L1). Proved and usable: differentIdeal.tower, quadField.different_and_integers, conductor_mem_different (N·d ∈ 𝔇_E). Index 1 of 𝓞_K[ζ] is the whole difficulty. |
| GLn.Branching branchingMatrix.exists | via l4aj.branchingMatrix.of_parts (proved): (a) equivariant integer matrix (exists_int_branching_of_weylKernel, comultiplication matrices of BranchingVector.lean, ~200 Lean lines on top of Mathlib MvPolynomial); (b) hookNumber.le (admitted); (c) cyclic vector for lower triangular S_κ(diag(g,1)) (exists_cyclic_lower_triangular: analytic submersion argument); (d) G₀ev₁BZv ≠ 0 | (a) missing, (b) admitted, (c) missing, (d) missing |
| GLn.SchurModule l4ab.semi.top_standard | Equivalent to the span half of the De Concini–Eisenbud–Procesi basis theorem (with the proved unique tops of nablaBasis, top_standard ⇔ span): interlacing of the row-leading exponent (Interlacing.lean, degree_rowExpansion_mem_interlacing), semi-invariance of the leading coefficient (HasLeadingTerm.leadingCoeff_mem_nabla), bordering (Bordering.lean, exists_bordering), induction on rows | all missing |
| CM.FormalGroup ChowlaSelbergUnit.exists | Kronecker limit formula (admitted), class-group induction, genus theory (QuadFractionalIdeal.principal_of_sq, admitted), lattice modules, the Galois conjugate lattices | many missing |
| Construction2 l4ae.theta.hasSum | Fourier inversion for the dual family β² on 𝔸ⁿ/Eⁿ (IsDualFamily, General/Analysis/FundamentalDomain, admitted), quotMean_eq (Weil unfolding on the quotient), summable_modelInner | admitted + missing |
| Construction2 l4ae.theta.series_functional | FALSE as stated (see below). Corrected statement needs: summable_modelInner (IsVacuum.wiener_bound of OrthogonalSum.lean, missing: every model vector is ∫ v(z)ϱ(z)e dz, Tonelli, Haar translation), finiteness of Eⁿ ∩ compact (isCovolOneLattice_ratVectors.finite_preimage, missing), boundedness of the limit functional, invariance from β = 1 on rational vectors (ratVectors.beta, admitted, from adeleChar.of_field, admitted, L3) | false; after correction 3 missing + 2 admitted; IsVacuum (vacuumFn.vacuum) is on path |
| Construction2 l4ae.theta.series_nonzero | With hasSum and series_functional (both on path) it reduces to: the pairing (u, w) ↦ Σ_γ ⟨u, ϱ(γ)w⟩ is not identically zero; that needs the averaging identity (IsDualFamily.tsum_coeff_eq_quotMean, admitted) or a character-orthogonality argument on the compact quotient 𝔸ⁿ/Eⁿ (commutator phase nontrivial: self-duality of E in 𝔸, missing) | missing |

Fewest missing facts: series_functional after correction (and series_nonzero
through it), but every candidate still needs at least one large missing
theorem (Wiener bound / lattice finiteness; ℤ[ζ] = 𝓞; DEP; Chowla–Selberg).
No candidate closes in one pass without citing an off-path admitted lemma,
which the net rule forbids.

## False statement: l4ae.theta.series_functional (Construction2.g17:1290)

As stated, ℓ(u) = Σ_γ ⟨u, ϱ(γ)w⟩ with u in the first slot of
modelInner, which is conjugate-linear (innerIntegrand = conj(v)·w,
Construction.g17:2412), while RatInvariant requires ℓ ℂ-linear. Then
ℓ(iu) = iℓ(u) and ℓ(iu) = −iℓ(u), so ℓ = 0 and Σ_γ ⟨w, ϱ(γ)w⟩ = 0: the
statement contradicts l4ae.theta.series_nonzero (both on the New.grh
path), so the admitted entries of the path were jointly inconsistent.
The source (ThetaFunctional.lean:259, `modelInner u ∘L heisOp γ`) sums
f ↦ Σ_γ ⟨u, ϱ(γ)f⟩, the fixed vector in the first slot. Corrected
toward the source: the conclusion now reads
ComplexHasSum(l4aeInnerTerms(W, n, s, x, w, u), …, ℓ(u)). Its only user,
l4ae.theta.nonzero_invariant, uses it at u = w and is unchanged.

## Work done in pass l4ao (all off the New.grh path unless stated)

- Construction2 (on path): l4ae.theta.series_functional corrected toward
  the source (above). Count unchanged (still admitted).
- GRH.Weil.ThetaSlot (new): l4ao.theta.first_slot_vanishes (proved, audited,
  no sorry): under IsVacuum, a bounded ℂ-linear ℓ with ℓ(u) = Σ_γ⟨u, ϱ(γ)w⟩
  for all u vanishes — the old statement of series_functional forced
  Σ_γ⟨w, ϱ(γ)w⟩ = 0 against series_nonzero. Helpers: l4ao.innerTerms.apply,
  l4ao.scaledTerms.apply, l4ao.modelInner.smul_first (⟨c·u, v⟩ =
  conj(c)⟨u, v⟩), l4ao.complexHasSum.mul_left / .unique.
  l4ao.theta.series_nonzero_of_pairing (proved from the on-path entries
  series_functional and hasSum): Σ_γ⟨w, ϱ(γ)u⟩ ↛ 0 ⇒ Σ_γ⟨u, ϱ(γ)u⟩ ↛ 0;
  series_nonzero is thus equivalent to the theta pairing not vanishing
  identically (for w = e, ⟨e, ϱ(γ)u⟩ = u(−γ): the theta sum Σ_γ u(γ)).
- GRH.Weil.Construction: modelInner.heisOp proved (was admitted; audited:
  no sorry, choice-free), with l4ao.innerIntegrandAt.apply.
- GRH.Weil.Construction: modelInner.eq_zero_of_self proved (was admitted;
  audited, no sorry, choice-free) through new helpers: l4ao.twistedConv.apply,
  l4ao.twistedConv.abs_diag, l4ao.vacuum.sq_le (|e(x)|² ≤ ∫|e(z)||e(−z)|,
  from the twisted convolution identity), l4aoVacBound / l4ao.vacuum.abs_le,
  l4ao.reproducing.apply, l4ao.modelSet.abs_le (|v(x)| ≤ B∫|v|: the
  reproducing space embeds in L^∞), l4aoAbsSq. Construction: 39 → 36
  admitted (modelInner.heisOp, modelInner.eq_zero_of_self proved;
  modelSet.submodule and modelEval.continuous moved out and proved).
- GRH.Weil.ModelSubmodule (new): l4ao.kernel.continuous (y ↦ β(y, x)e(x − y)
  is continuous), l4ao.reproducing.integrable, and modelSet.submodule
  (moved here unchanged from Construction, where nothing used it; proved,
  audited: no sorry, choice-free).
- GRH.Weil.ModelNorm (new): l4ao.modelNorm.apply, l4ao.absIntegral.smul,
  l4ao.absIntegral.add_le, l4ao.modelNorm.eq_zero.
- GRH.Weil.ModelNormed (new): l4ao.modelModule.pointwise (the module
  operations of modelModule are pointwise), l4ao.modelModule.normed
  (NormedSpace(modelModule, ℂ, |·|, modelNorm)), and modelEval.continuous
  (moved here unchanged from Construction, unused there; proved).

- GRH.Weil.ModelNormed (cont.): l4ao.heisOp.norm (ϱ(x) is an L¹ isometry),
  l4ao.heisRep.at, l4ao.heisOp.continuous_linear (each ϱ(x) is a bounded
  linear operator), l4ao.heisRep.rep_of_continuous (heisRep.rep follows
  from the joint continuity of (x, v) ↦ ϱ(x)v alone).
- GRH.Weil.Fock.RealVacBeta (new): realVac.beta_mul (moved here unchanged
  from GRH.Weil.Fock, unused there; proved, audited: no sorry, choice-free),
  with l4ao.sum2.*, l4ao.complexSum.member, l4ao.holCoordValue.cases.

- GRH.Weil.Construction2: spaceTheta.heis proved (θ(ϱ(z)ϱ(y)f) =
  β(z, y)θ(ϱ(z + y)f), from l4af.heisOp.cocycle and the linearity of θ; it
  cites vacuumFn.vacuum, already on the path).

Admitted theorems closed in L4 this pass (all off the New.grh path):
modelInner.heisOp, modelInner.eq_zero_of_self, modelSet.submodule,
modelEval.continuous, realVac.beta_mul, spaceTheta.heis (Construction
39 → 35 admitted, Construction2 15 → 14, Fock 24 → 23). Moves (statements unchanged, no users): modelSet.submodule
and modelEval.continuous (Construction → ModelSubmodule / ModelNormed),
realVac.beta_mul (Fock → Fock.RealVacBeta).

Admitted on the New.grh path in L4 at the end of the pass: 8 (unchanged;
no entry closed). See the table above for why each remaining entry needs
more than one pass. Next steps toward the theta entries: summable_modelInner
(the Wiener-type bound now needs only the lattice sum of |e| and Tonelli:
model vectors are bounded by B‖v‖₁, ϱ(γ) are isometries), ratVectors.beta
(from vecAtPoint.laws and adeleChar.of_field, both L3), then
series_functional; series_nonzero reduces to a nonzero theta pairing.
