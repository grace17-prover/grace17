# L2ap: the gauge of the definite lift chain (entries 4 and 5)

Source: grh-compact/src/New/Columns/ChainValuation.lean (IsGoodDatum.gaugeLe_chain,
exists_chain_eq_sum, translateDatum_mem_standardData), New/Curve/ConjugatesOfJets.lean
(Kernel.raises, mem_raises_of_jet_bound, mem_raises_of_standardData),
New/Columns/LocalStatement.lean (mem_raises, gaugeLe_markOperator_pow,
gaugeLe_one, gaugeLe_collisionSum).

## What the chain gauge estimate needs

IsGoodDatum.gaugeLe_chain is not a statement about one chain of lifts. It
goes through exists_chain_eq_sum: the joint invariance of Σ Ψ(x) ⊗ translateDatum x
rewrites Σ_x Ψ(x)·chain(translateDatum x) at g as Σ_i Σ_x Ψ(x) β_i(⊗_j translateDatum x j),
one linear β_i per tuple of classes of the levels columnLevel j, read at the
level itself. Each β_i(⊗Φ) is a composite of kernel jet matrices
jet(ω(g_j, h_j)Φ_j), so Kernel.raises gives its gauge, and the ultrametric
sum bounds the whole.

In the blueprint the single lift is definiteLiftForm = classIntegral over
Γ\G_f at the level K = columnLevel j, and classIntegral(G, Γ, K, f) =
classSum(G, Γ, K ∩ rightStab f, f) / [K : K ∩ rightStab f]. For one
translated datum Φ = translateDatum x j the integrand g ↦ jet(ω(g, h)Φ)(φ(g))
is fixed only by the stabiliser of Φ in K, whose index can be divisible by p
(local indices at the places above the twist level and N). So the chain of a
single translated datum need not be integral at p. The l2ao reduction
tkL2ao.chainBmu.integral_of_chains (TkL2aoRestrict.g17:3384) is correct as
an implication, but its hypothesis (every chain of one translated datum has
gauge ≤ 1) is DOUBTFUL in general. Only the jointly invariant combination
is read at K itself, which is the source's route.

Also: for an arbitrary function φ the class integral can be the junk value
∅ ∉ ℂ, because groupFiniteSum is a defunique that needs finitely many
classes. So even the existence of the definite sequences in the stage
functions needs φ algebraic and the lift to keep algebraic forms. That is
csNWDefiniteLift.mem (Exchange/DefiniteChain.g17:808), which is admitted and
off the path.

The missing pieces, all large:
- exists_chain_eq_sum for csNWJointlyInvariant (ChainMultilinear β), with
  the classes of K_j and the trivial class stabilisers
  (classAut_eq_bot_of_le_chosenLevel);
- Kernel.raises for the definite kernel: for entry 4,
  mem_raises_of_standardData (norm_jet_jetSeries_le_one is Curve's admitted
  jetSeries.jet_integral, omega_mem_standardData, exists_mul_mem_integralAbove,
  equivariance of the kernel); for entry 5, Data.IsGoodDatum.mem_raises at
  Λ = ∅ (norm_jetSeries_le, norm_schurJet_le, thetaProducts_normal_form) and
  Data.le_jetExponent (JetExponentBound.g17:1695, admitted and off the path);
- csNWDefiniteLift.mem, for the membership.

## This pass (GRH.Proof.Columns.TkL2apChain)

- chainBmu.integral and chainBmu.gauge_collisionSum (LocalStatement.g17) are
  proved from tkL2ap.chainComb.gauge_one and tkL2ap.chainComb.gauge_collisionSum
  (admitted: the chain combination of stage m is a form of stage m with the
  gauge bound, before the restriction to Y_m) and tkL2ao.chainBmu.gauge_of_chain
  (the restriction side, proved by l2ao).
- tkL2ap.levelPrime.quadChar_one and tkL2ap.smallNonsplit.ne_level, proved:
  N ≡ 1 mod d, so (N/d) = 1, and a small non-split p is not N. Entry 5 needs
  this for the restriction, which the source gets from x₁ ≤ N.
- Net admitted count on the path: −2 (entries 4, 5) +2 (the two chainComb
  lemmas).
- tkL2ap.classSum.placeNorm_le, proved (no admitted lemma): with trivial
  class stabilisers, a class sum is bounded at ι by the bound of its values.
  This is the ultrametric step of exists_chain_eq_sum at the chosen level.
  Its corollary for classIntegral at a level fixing f would go through
  classIntegral.eq_classSum, which still has a sorry
  (Adelic/Hecke/ClassMean.g17:235, L3's area), so it is not stated.
