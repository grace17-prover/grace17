# L3 audit entries: triage (passes l3ap–l3ar)

What each of the four L3 entries on the New.grh path still needs, from the
source proofs (grh-compact) and what the blueprint already states.

## GaloisRep.Hilbert90 exists_fixed_orthonormal_frame

The only path user is `tkL3ag.unimodular.exists_orthonormal`
(Adelic/Witt/tkL3agOrthonormal.g17), with τ the identity and p = 1, over
O = Ô of a CM field with c − c̄ ∈ Ôˣ. The source derives the frame from
`exists_twisted_root` (UnitaryHilbert90.lean): Cayley–Hamilton for
Y − 1, the ring O[X]/(charpoly), its τ-fixed subring F (profinite by
`IsProfiniteRing.of_retract`/`fixed_subring`), the involution r on F, and
`exists_norm` on F for r (p = 2, tame by `IsTameAtLevel.of_skew`).
`exists_norm` needs `hilbert90_unit` (proved here from `hilbert90_gl`),
the counting argument over finite rings, and the reduction of a
profinite ring to its finite quotients (`exists_algHom_of_finite_quotients`,
ultrafilter limits). `hilbert90_gl` needs the Artinian maximal-element
argument on top of `exists_smul_mem_span_fixed` (proved in this pass).
Remaining admitted in the module: hilbert90_gl,
exists_fixed_orthonormal_frame.

Pass l3aq (GaloisRep/Hilbert90Limits.g17): a nonprincipal ultrafilter
on ℕ exists (Zorn); ultrafilter limits respect +, ·, constants and ring
endomorphisms; R/K R is finite for profinite R (K ≠ 0); σ induces a tame
endomorphism θ of R/K R with θπ = πσ; twisted norms are congruence- and
map-compatible; exists_norm (moved here) is proved for profinite R from
solutions modulo every N! (limits of lifted solutions, separatedness).
What remains for exists_norm is tkL3aq.exists_norm.finite (the counting
argument |N(H)| = |H^σ| over a finite ring, from hilbert90_unit, i.e.
hilbert90_gl for finite = Artinian rings). The same limit tools give the
profinite case of hilbert90_gl from its Artinian case (entrywise limits).
For the frame: O[Y] ⊆ M_n(O) (spanned by 1, Y, …, Y^{n−1} by
Cayley–Hamilton) is profinite by coefficientwise limits, conjugate
transpose restricts to an involution r on it (Yᴴ = Y), τ restricts with
τ(Y) = Y; F = fixed subring (IsProfiniteRing.fixed_subring), r tame at
Y − 1 with p = 2 (IsTameAtLevel.of_skew, c − c⋆ a unit), then exists_norm
on (F, r) for x = Y⁻¹ gives g ≡ 1 mod (Y − 1) with g Y g⋆ = 1.

Pass l3ar: CLOSED. exists_fixed_orthonormal_frame (moved with
unitary_hilbert90_at_level to GaloisRep/Hilbert90Frame.g17) is proved
without sorry (audit: no sorry; choice: Zorn ultrafilter, global
selector). Route: (1) GaloisRep/Hilbert90Finite.g17 proves Hilbert 90 for
units over a finite ring (trace start g₀ = Σ τ^i(e) ≡ 1 mod m, then remove
the maximal ideals containing g one at a time: descent at M gives a fixed
v ∉ M, an idempotent power g^N gives s₀ = 1 − g^N lying in exactly the
maximal ideals avoiding g, and g + m N(s₀) v), and the norm onto the fixed
units ≡ 1 mod m by counting fibres (|N(H)||ker N| = |H| = |D(H)||ker D|);
this closes tkL3aq.exists_norm.finite, so exists_norm is sorry-free.
(2) Over a finite O the frame comes from exists_norm on the commutative
ring F of τ-fixed matrices in the bicommutant of Y (conjugate transpose
restricts to an involution of F, tame at Y − 1 by of_skew with c · 1),
applied to Y⁻¹. (3) Over a profinite O: frames over O/N! O, lifted
entrywise, and their entrywise ultrafilter limits satisfy the frame
conditions modulo every M, hence exactly (separatedness). τ need not be
tame for the finite step. hilbert90_gl remains admitted (off the path;
its Artinian case needs ArtinianRing.finite_maximal, admitted in
Algebra/Finiteness); unitary_hilbert90_at_level depends on it.

## ClassField.SplittingChar principalIdele.mul_norm_one.prod_pos

For real a ∈ Eˣ with a z z̄ = 1 (a a local norm at every finite place),
N_{E⁺/ℚ}(a) > 0. This is Hilbert reciprocity for the quadratic character
of E/E⁺; the source uses `char_artinMap_principalIdele_eq_one_iff` and
`char_artinMap_eq_one_iff` (global class field theory). The blueprint
states these in ClassField/Global.g17 (artin_reciprocity.sign_law,
artinCharKernel.mem_iff, exists_char_of_cyclic), admitted and not on the
path, and Global imports SplittingChar, so a reduction would also have to
move the theorem. No elementary route: E⁺ = ℚ, E = ℚ(i), a = −1 is the
quadratic reciprocity case.

## Adelic.QuotientMeasure ratPointsFin.finite_classes

Source: from cocompactness of Γ_f (Mahler's criterion,
`Space.exists_isCompact_of_definite`). A route through the path entry
quotMeasure.weil_convergence (finite volume) also needs a neat level
K′ ⊆ K₀ with Γ_f ∩ gK′g⁻¹ = 1 for all g (torsion-freeness of a principal
congruence subgroup) and the cutoff computation of the volume of a class.

## Adelic.Reduction.Defs quotMeasure.weil_convergence

Reduction theory (Weil's criterion, Borel 1963 §4–5); the largest of the
four.

## Pass l3as (branch grant/grh-cloud-audit-l3ar, second session)

- GaloisRep exists_fixed_orthonormal_frame: re-audited on this branch
  (GRH.GaloisRep.Hilbert90Frame.exists_fixed_orthonormal_frame): complete,
  no sorry (choice: Zorn ultrafilter, global selector). AUDIT.md still lists
  the old GaloisRep.Hilbert90 location because the branch's Hilbert90Frame
  commits are not yet in grant/grh-blueprint.
- The other three entries cannot be closed in one pass:
  prod_pos is Hilbert reciprocity (global class field theory);
  finite_classes needs Mahler's criterion (Reduction/MinkowskiSecond,
  MahlerForms, 21 admitted, plus Transference/MassBasic), or the finite
  volume route, which also needs the existence of a Haar measure and a
  cutoff for the definite group (QuotientSetting is a premise of
  weil_convergence, not available from AdelicSpace), a neat level
  (torsion-freeness of 1 + p M_n(O_p), p ≥ 3) and the volume of a class;
  weil_convergence is reduction theory.
- Toward the Mahler route: dilationGroup.subgroup (MinkowskiSecond) is
  proved (audit: no sorry, choice-free). dyadicDiag.inv_mem was not
  provable as stated: x : n → ℕ was fed to twoPow, which reads its argument
  through intCastMap(realRing) on ℤ (equivalence classes, so ℕ ⊄ ℤ); it is
  corrected toward the source (dyadicDiag (x ·)): x ∈ intVectorsOf(n) with
  natural values x(i) = integerOfNat(k). Its proof is unfinished (left
  admitted; the draft and the failing step are in
  Scratch/tkL3asDyadicProof.md); its four helpers are proved.

## Note

`quotMean.const` (QuotientMeasure) can only be derived from
`haarMeasureNormalized.haar`, which asks for a Hausdorff quotient; the
setting `CompactQuotient` does not ask B₀ to be closed.

## Pass l3at (branch grant/grh-cloud-audit-l3at)

- Admitted L3 entries on the New.grh path: 4 listed in AUDIT.md at the
  start, of which GaloisRep.Hilbert90.exists_fixed_orthonormal_frame is
  stale (closed in l3ar, now GRH.GaloisRep.Hilbert90Frame; audit
  complete, no sorry), so 3 real: prod_pos, finite_classes,
  weil_convergence. End: the same 3 (none added, none closed).
- dyadicDiag.inv_mem (MinkowskiSecond) is proved (the l3as draft, through
  realPow; Scratch/tkL3asDyadicProof.md removed).
- Proved leaves on the Mahler route to finite_classes (all audited without
  sorry): adeleBallInt.compact (box of discs times Ô, via
  tkL3aj.restrictedBox.compact_off; the source's
  isCompact_closedBall_prod_integral used by mahler_criterion),
  normSqSum.isometry, eq_zero_of_norm_Φ (from phiAbsProduct.one_le).
- Other L3 leaves proved (all audited without sorry): matDet.star
  (AdelicModulus), principalMinor.eq_det and principalMinor.from_blocks
  (DiscreteSeries/Basic), hermForm.symm (Witt/FrameAction),
  ratAdeleVectors.mem_iff, ratMatrices.mem_iff, finAdeles.nontrivial,
  maximalRealSubfield.mem_iff_conj (Adeles/RationalPoints),
  cmConjugation.comm, cmAdeleStar.of_field (Adeles/CoprimeValuation).
- What still blocks finite_classes on the Mahler route: firstMinimum.spec
  (positivity of λ needs discreteness of the lattice),
  hermForm.eq_zero_of_short and vecAtPoint.basic (bounded denominators of
  finite adeles: N·a ∈ Ô), latticeBall.exists_short_basis (transference),
  exists_compact_of_bounded_frame, MahlerForms (5).
- cmIdeleAbs.det_laws needs the product formula (ideleAbs.of_field,
  admitted in AdelicModulus, from finIdeleAbs.principal).
- algHeckeChars.mul needs z^{a+b} = z^a z^b for integer exponents (no
  lemma yet) and openness of a subgroup containing an open subgroup in the
  units topology of the finite ideles.
