-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import AbelianAffine.Proofs.Weyl
public import AbelianAffine.Proofs.DyadicEntropy
public import AbelianAffine.Proofs.MovingPoly
public import AbelianAffine.Proofs.Recurrence
public import AbelianAffine.Proofs.ConverseTorus
public import AbelianAffine.Proofs.FullAbelian

/-!
# Paper Statements: Pointwise Multiple Ergodic Averages for Commuting Affine Cocycles

Provides the exact public theorem statements corresponding to every numbered result in
version 1 of the paper:
* Theorem 1 (`thm:movingpoly`): `thm_1_movingpoly_jump_bound`, `thm_1_movingpoly_ae_converges`
* Lemma 2 (`lem:grouping`): `lem_2_grouping`
* Theorem 3 (`thm:fullabelian`): `thm_3_fullabelian_of_Q`, `thm_3_fullabelian`
* Corollary 4 (`cor:equivalence`): `cor_4_forward`, `cor_4_converse`, `cor_4_equivalence`
* Lemma 5 (`lem:scalarperiod`): `lem_5_scalarperiod_bound`, `lem_5_scalarperiod_mean`
* Lemma 6 (`lem:recurrence`): `lem_6_recurrence`
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace AbelianAffine

/-- Theorem 3 (`thm:fullabelian`): a.e. convergence of multiple ergodic averages
for any `k ≥ 1` commuting affine skew products over a common invertible standard probability
base with compact metrizable abelian Haar fiber (given classical character separation
`CharacterSeparation G`) and an extra moving polynomial phase of degree `m ≥ 0`, with `Q(d)`
discharged by Theorem 1. -/
theorem thm_3_fullabelian
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (S : Fin k → AffineSkewProduct R G)
    (hcomm : ∀ i j, CommuteAE ν mG (S i) (S j))
    (f : Fin k → Z × G → ℂ)
    (hf_m : ∀ i, Measurable (f i))
    (hf_b : ∀ i, ∃ M : ℝ, ∀ p, ‖f i p‖ ≤ M)
    (θ : Fin m → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) :
    ∀ᵐ p ∂(ν.prod mG), ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => multipleErgodicAvg R (fun i => (S i).toFun) f θ N p)
      Filter.atTop (𝓝 L) :=
  thm_3_fullabelian_of_Q ν R hR mG hSep k hk m
    (scalarConvergenceProp_of_thm_1 (max 1 (max (k - 1) m))) S hcomm f hf_m hf_b θ hθ

/-- Corollary 4 (`cor:equivalence`), forward reduction: `Q(d)` directly implies unweighted
`(d + 1)`-map convergence (proved from `thm_3_fullabelian_of_Q` without invoking Theorem 1). -/
theorem cor_4_forward (d : ℕ) (hd : 1 ≤ d) :
    ScalarConvergenceProp d → UnweightedAbelianProp (d + 1) := by
  intro hQ Z _ _ ν _ R hR G _ _ _ _ _ _ _ _ mG _ _ hSep S hcomm f hf_m hf_b
  have hmax : max 1 (max (d + 1 - 1) 0) = d := by omega
  have hQ' : ScalarConvergenceProp (max 1 (max (d + 1 - 1) 0)) := hmax.symm ▸ hQ
  exact thm_3_fullabelian_of_Q ν R hR mG hSep (d + 1) (by omega) 0 hQ' S hcomm f hf_m hf_b
    Fin.elim0 (fun j => j.elim0)

/-- Corollary 4 (`cor:equivalence`): for `d ≥ 1`, unweighted `(d + 1)`-map convergence over all
standard probability bases and compact metrizable abelian groups is equivalent to `Q(d)`,
assembled from the two direct reductions `cor_4_converse` and `cor_4_forward`. -/
theorem cor_4_equivalence (d : ℕ) (hd : 1 ≤ d) :
    UnweightedAbelianProp (d + 1) ↔ ScalarConvergenceProp d :=
  ⟨cor_4_converse d hd, cor_4_forward d hd⟩

end AbelianAffine
