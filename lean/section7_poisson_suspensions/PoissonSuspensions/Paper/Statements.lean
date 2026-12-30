-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Main

/-!
# The numbered results of the paper

Lemma 3, Lemma 4, Theorem 1, Theorem 2 and Theorem 5. Theorem 5 is stated twice, under the assumptions
of Theorem 1 and under those of Theorem 2.

In all statements `ν` is a probability measure on `Z`, `R` preserves `ν`, `lam` is a σ-finite measure
on `Y`, and `S_i (z, y) = (R z, s_{i,z} y)`, `i < k`, are maps of `Z × Y` that commute and are
invertible modulo null sets, with jointly measurable fiber maps that preserve `lam` for almost every
`z`. In all except Lemma 3 `P` is the law of the Poisson process of intensity `lam`. The spaces need not
be standard.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PoissonSuspensions

variable {Z Y Ξ H : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : Measure Z} [IsProbabilityMeasure ν]
  {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)} {ρ : Measure Ξ}
  [IsProbabilityMeasure ρ] {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ} {R : Z → Z} {k r : ℕ} {s : Fin k → Z → Y → Y}
  {τ : Fin k → Z → Ξ → Ξ} {U : Fin k → Z → H ≃ₗᵢ[ℝ] H} {θ : Z → UnitAddCircle}

/-- **Lemma 3.** Let `I` be a nonempty set of indices such that no set of positive finite measure is
invariant modulo null sets under all `S_i S_j⁻¹`, `i, j ∈ I`. Then there is a finite partition of
`Z × Y` into regions invariant modulo null sets under every `S_l`, such that on each region one
ratio with indices in `I` has no nonzero invariant `L²` vector. -/
theorem lemma_three (hR : MeasurePreserving R ν ν) (hs : IsCocycleFamily ν lam R s)
    {I : Finset (Fin k)} (hne : I.Nonempty)
    (hI : NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I) :
    ∃ (m : ℕ) (L : Fin m → Set (Z × Y)) (i j : Fin m → Fin k),
      (∀ l, MeasurableSet (L l)) ∧ Pairwise (Function.onFun Disjoint L) ∧
      (⋃ l, L l) = Set.univ ∧ (∀ l a, skewMap R (s a) ⁻¹' L l =ᵐ[ν.prod lam] L l) ∧
      ∀ l, i l ∈ I ∧ j l ∈ I ∧
        NoInvariantVector (ν.prod lam) (skewMap R (s (i l))) (skewMap R (s (j l))) (L l) :=
  exists_invariant_partition (fun i => hs.fiberSystem.measurePreserving hR i) hs.invertible hs.commute
    hne hI

/-- **Lemma 4.** Assume for each set `I` of `r + 1` indices that no set of positive finite measure is
invariant modulo null sets under all `S_i S_j⁻¹`, `i, j ∈ I`, and let `A_i` be measurable sets
of finite intensity. Then for almost every `(z, ω)` the times `n` at which there is a particle `y ∈ ω` with
`y_{i,n} ∈ A_i` for at least `r + 1` different indices `i` have density zero. -/
theorem lemma_four (hP : IsPoissonLaw lam P) (hR : MeasurePreserving R ν ν)
    (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    {A : Fin k → Set Y} (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, lam (A i) ≠ ∞) :
    ∀ᵐ q ∂(ν.prod P), Tendsto (realAverage fun n =>
      open scoped Classical in if q.2 (coincidenceSet R s A (r + 1) n q.1) = 0 then 0 else 1)
      atTop (𝓝 0) :=
  ae_tendsto_coincidences pairTheorem.pointwiseTheorem_two hR hP hs hI hA hAf

/-- **Theorem 5, under the assumptions of Theorem 2.** Assume `P(r)` for some `2 ≤ r ≤ k`, and for
each set `I` of `r + 1` indices that no set of positive finite measure is invariant modulo null sets
under all `S_i S_j⁻¹`, `i, j ∈ I`. Let `R_i (z, ξ) = (R z, τ_{i,z} ξ)` be commuting Gaussian cocycles
over the same base, with fiber maps that preserve `ρ` for almost every `z`. Then for all bounded measurable functions `f_i` on the product of the base, the
configuration space and the Gaussian space, and every measurable `θ`, the averages of
`e(n θ(R^n z)) ∏_i f_i(…)` along the joint maps converge almost everywhere. -/
theorem theorem_five_of_pointwiseTheorem (h2 : 2 ≤ r) (hrk : r ≤ k) (hr : PointwiseTheorem r)
    (hP : IsPoissonLaw lam P) (hR : MeasurePreserving R ν ν) (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    (hW : IsIsonormalField ρ W) (hτ : IsGaussianCocycleFamily ν ρ R W τ U) (hθ : Measurable θ)
    {f : Fin k → Z × (Measure Y × Ξ) → ℂ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ x ∂(ν.prod (P.prod ρ)), CesaroConverges fun n =>
      e (n • θ (R^[n] x.1)) * ∏ i, f i ((jointMap R (s i) (τ i))^[n] x) :=
  ae_cesaroConverges_joint_general h2 hrk hr hP hR hs hI hW hτ.toIsCocycleFamily.fiberSystem
    hτ.intertwines hθ hf hb

/-- **Theorem 2.** Assume `P(r)` for some `2 ≤ r ≤ k`, and for each set `I` of `r + 1` indices that
no set of positive finite measure is invariant modulo null sets under all `S_i S_j⁻¹`, `i, j ∈ I`.
Then for all bounded measurable `f_i` and every measurable `θ` the averages
`(1/N) ∑_{n=1}^N e(n θ(R^n z)) ∏_i f_i(T_i^n (z, ω))` converge for almost every `(z, ω)`. -/
theorem theorem_two (h2 : 2 ≤ r) (hrk : r ≤ k) (hr : PointwiseTheorem r)
    (hP : IsPoissonLaw lam P) (hR : MeasurePreserving R ν ν) (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    (hθ : Measurable θ) {f : Fin k → Z × Measure Y → ℂ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ q ∂(ν.prod P), CesaroConverges fun n =>
      e (n • θ (R^[n] q.1)) * ∏ i, f i ((suspension R (s i))^[n] q) :=
  ae_cesaroConverges_suspension h2 hrk hr hP hR hs hI hθ hf hb

/-- **Theorem 1.** Let `k ≥ 2`. Assume for each set `I` of three indices that no set of positive
finite measure is invariant modulo null sets under all `S_i S_j⁻¹`, `i, j ∈ I`. Then for all bounded
measurable `f_i` and every measurable `θ` the averages
`(1/N) ∑_{n=1}^N e(n θ(R^n z)) ∏_i f_i(T_i^n (z, ω))` converge for almost every `(z, ω)`. -/
theorem theorem_one (hk : 2 ≤ k) (hP : IsPoissonLaw lam P) (hR : MeasurePreserving R ν ν)
    (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = 3 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    (hθ : Measurable θ) {f : Fin k → Z × Measure Y → ℂ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ q ∂(ν.prod P), CesaroConverges fun n =>
      e (n • θ (R^[n] q.1)) * ∏ i, f i ((suspension R (s i))^[n] q) :=
  theorem_two le_rfl hk pairTheorem.pointwiseTheorem_two hP hR hs hI hθ hf hb

/-- **Theorem 5, under the assumptions of Theorem 1.** Let `k ≥ 2`. Assume for each set `I` of three
indices that no set of positive finite measure is invariant modulo null sets under all `S_i S_j⁻¹`,
`i, j ∈ I`. Let `R_i (z, ξ) = (R z, τ_{i,z} ξ)` be commuting Gaussian cocycles over the same base,
with fiber maps that preserve `ρ` for almost every `z`. Then for all bounded measurable functions `f_i` on the product of the base, the configuration space
and the Gaussian space, and every measurable `θ`, the averages of `e(n θ(R^n z)) ∏_i f_i(…)` along the
joint maps converge almost everywhere. -/
theorem theorem_five (hk : 2 ≤ k) (hP : IsPoissonLaw lam P) (hR : MeasurePreserving R ν ν)
    (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = 3 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    (hW : IsIsonormalField ρ W) (hτ : IsGaussianCocycleFamily ν ρ R W τ U) (hθ : Measurable θ)
    {f : Fin k → Z × (Measure Y × Ξ) → ℂ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ x ∂(ν.prod (P.prod ρ)), CesaroConverges fun n =>
      e (n • θ (R^[n] x.1)) * ∏ i, f i ((jointMap R (s i) (τ i))^[n] x) :=
  theorem_five_of_pointwiseTheorem le_rfl hk pairTheorem.pointwiseTheorem_two hP hR hs hI hW hτ hθ
    hf hb

end PoissonSuspensions
