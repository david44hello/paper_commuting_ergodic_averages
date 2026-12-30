-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Core
public import PoissonSuspensions.Coincidence

/-!
# The bad times have small density

The density of the times with more than `M` particles in a support is so small that it can be
multiplied by `C^(r k M)`, because the counts have finite exponential moments of all orders.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PoissonSuspensions

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {ν : Measure Z}
  [IsProbabilityMeasure ν] {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)} {R : Z → Z}

/-- For the index `i`: almost surely, for each `ε > 0` there is a level `M` such that, for all `i`, all
averages of the indicators of the times with more than `M` particles in `A_i` are at most `ε`, even
after multiplication by `1 + C^(r k M)`. -/
theorem ae_exists_level (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P) {k r : ℕ}
    {s : Fin k → Z → Y → Y} (hs : FiberSystem ν lam R s) {A : Fin k → Set Y}
    (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, lam (A i) ≠ ∞) {C : ℝ} (hC : 1 ≤ C) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᵐ q ∂(ν.prod P), ∃ M : ℕ, ∀ i N, (1 + (C ^ (k * M)) ^ r) * realAverage (fun n =>
      open scoped Classical in
        if M < pointCount q.2 (fiberIter R (s i) n q.1 ⁻¹' A i) then (1 : ℝ) else 0) N ≤ ε := by
  classical
  have := hP.isProbabilityMeasure
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hc := hs.suspension hR hP
  let K : ℕ → ℝ := fun M => 1 + (C ^ (k * M)) ^ r
  have hK : ∀ M, 0 < K M := fun M => by positivity
  have hS : ∀ (M : ℕ) i, MeasurableSet {q : Z × Measure Y | M < pointCount (cut lam q.2) (A i)} :=
    fun M i => measurableSet_lt measurable_const
      (measurable_pointCount_cut (V := fun _ => A i) (measurable_snd (hA i)))
  let g : ℕ → Fin k → Z × Measure Y → ℝ := fun M i =>
    Set.indicator {q | M < pointCount (cut lam q.2) (A i)} fun _ => 1
  have hgi : ∀ M i, Integrable (g M i) (ν.prod P) := fun M i =>
    (integrable_const (1 : ℝ)).indicator (hS M i)
  have hg0 : ∀ M i q, 0 ≤ g M i q := fun M i q => Set.indicator_nonneg (fun _ _ => zero_le_one) q
  have hgint : ∀ M i, ENNReal.ofReal (∫ q, g M i q ∂(ν.prod P)) ≤ P {ω | (M : ℝ≥0∞) < ω (A i)} := by
    intro M i
    simp only [g]
    rw [integral_indicator_const _ (hS M i), smul_eq_mul, mul_one, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hSω : MeasurableSet {ω : Measure Y | (M : ℝ≥0∞) < ω (A i)} :=
      measurableSet_lt measurable_const (Measure.measurable_coe (hA i))
    rw [← (measurePreserving_snd (μ := ν) (ν := P)).measure_preimage hSω.nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq,
      measurePreserving_snd.quasiMeasurePreserving.ae (hP.ae_eq_pointCount (hA i) (hAf i))]
      with q h1 h2 h3
    have h4 : M < pointCount (cut lam q.2) (A i) := h3
    rw [h1] at h4
    change (M : ℝ≥0∞) < q.2 (A i)
    rw [h2]
    exact_mod_cast h4
  let Bad : ℕ → Fin k → Set (Z × Measure Y) := fun M i => {q | ∃ N : ℕ, ε / K M < realAverage
    (fun n => g M i ((skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q)) N}
  have hBad : ∀ M i, (ν.prod P) (Bad M i) ≤
      ENNReal.ofReal (2 / ε) * (((C ^ (k * r)).toNNReal : ℝ≥0∞) ^ M *
        P {ω | (M : ℝ≥0∞) < ω (A i)}) := by
    intro M i
    refine (measure_exists_lt_realAverage_le (hc.measurePreserving hR i) (hgi M i) (hg0 M i)
      (div_pos hε (hK M))).trans ?_
    have h1 : (∫ q, g M i q ∂(ν.prod P)) / (ε / K M) ≤
        2 / ε * ((C ^ (k * r)) ^ M * ∫ q, g M i q ∂(ν.prod P)) := by
      have h2 : K M ≤ 2 * (C ^ (k * r)) ^ M := by
        have h3 : (C ^ (k * M)) ^ r = (C ^ (k * r)) ^ M := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        have h4 : 1 ≤ (C ^ (k * r)) ^ M := one_le_pow₀ (one_le_pow₀ hC)
        simp only [K]; rw [h3]; linarith
      have h3 : 0 ≤ ∫ q, g M i q ∂(ν.prod P) := integral_nonneg (hg0 M i)
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
      nlinarith
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity)]
    gcongr
    · exact le_rfl
    · exact hgint M i
  have hnull : (ν.prod P) (⋂ M, ⋃ i, Bad M i) = 0 := by
    have h1 : Tendsto (fun M : ℕ => ∑ i, ENNReal.ofReal (2 / ε) *
        (((C ^ (k * r)).toNNReal : ℝ≥0∞) ^ M * P {ω | (M : ℝ≥0∞) < ω (A i)})) atTop (𝓝 0) := by
      have h2 : ∀ i, Tendsto (fun M : ℕ => ENNReal.ofReal (2 / ε) *
          (((C ^ (k * r)).toNNReal : ℝ≥0∞) ^ M * P {ω | (M : ℝ≥0∞) < ω (A i)})) atTop (𝓝 0) := by
        intro i
        simpa using ENNReal.Tendsto.const_mul
          (hP.tendsto_pow_mul_tail (hA i) (hAf i) (C ^ (k * r)).toNNReal)
          (Or.inr (ENNReal.ofReal_ne_top (r := 2 / ε)))
      simpa using tendsto_finsetSum Finset.univ fun i _ => h2 i
    refine le_antisymm (ge_of_tendsto' h1 fun M => ?_) bot_le
    exact (measure_mono (Set.iInter_subset _ M)).trans
      ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hBad M i))
  have hnull' : ∀ᵐ q ∂(ν.prod P), q ∉ ⋂ M, ⋃ i, Bad M i := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [hnull', ae_all_iff.2 fun i => ae_forall_iterate_suspension hR hP hs i] with q h1 h2
  simp only [Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at h1
  obtain ⟨M, hM⟩ := h1
  refine ⟨M, fun i N => ?_⟩
  have h3 : ¬ ∃ N : ℕ, ε / K M < realAverage
    (fun n => g M i ((skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q)) N := hM i
  push Not at h3
  have h4 : ∀ n, g M i ((skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q) =
      if M < pointCount q.2 (fiberIter R (s i) n q.1 ⁻¹' A i) then (1 : ℝ) else 0 := by
    intro n
    rw [(h2 i n).1]
    simp only [g, Set.indicator_apply, Set.mem_ofPred_eq]
    refine if_congr ?_ rfl rfl
    rw [(h2 i n).2, pointCount, pointCount, Measure.map_apply
      (measurable_fiberIter hR.measurable (hs.measurable i) n).of_uncurry_left (hA i)]
  have h5 := h3 N
  simp only [h4] at h5
  rw [le_div_iff₀ (hK M)] at h5
  rw [mul_comm]
  exact h5

/-- Almost surely, for each `ε > 0` there is a level `M` such that the averages of the badness,
multiplied by `1 + C^(r k M)`, are eventually at most `ε`. -/
theorem ae_small_badness [Nonempty Y] {k r : ℕ} (h2 : 2 ≤ r) (hr : PointwiseTheorem r)
    (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P) {s : Fin k → Z → Y → Y}
    (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    {A : Fin k → Set Y} (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, lam (A i) ≠ ∞) {C : ℝ}
    (hC : 1 ≤ C) :
    ∀ᵐ q ∂(ν.prod P), ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ᶠ N in atTop, (1 + (C ^ (k * M)) ^ r) *
      realAverage (fun n => badness r (fun i => fiberIter R (s i) n q.1) A M q.2) N ≤ ε := by
  classical
  have h3 : ∀ᵐ q ∂(ν.prod P), ∀ l : ℕ, ∃ M : ℕ, ∀ i N, (1 + (C ^ (k * M)) ^ r) *
      realAverage (fun n => if M < pointCount q.2 (fiberIter R (s i) n q.1 ⁻¹' A i)
        then (1 : ℝ) else 0) N ≤ 1 / ((l : ℝ) + 1) :=
    ae_all_iff.2 fun l => ae_exists_level hR hP hs.fiberSystem hA hAf hC (by positivity)
  filter_upwards [h3, ae_tendsto_coincidences (hr.two h2) hR hP hs hI hA hAf] with q h4 h5 ε hε
  obtain ⟨l, hl⟩ := exists_nat_one_div_lt (show 0 < ε / (2 * (k + 1)) by positivity)
  obtain ⟨M, hM⟩ := h4 l
  refine ⟨M, ?_⟩
  have h6 : Tendsto (fun N => (1 + (C ^ (k * M)) ^ r) * realAverage (fun n =>
      if q.2 (coincidenceSet R s A (r + 1) n q.1) = 0 then (0 : ℝ) else 1) N) atTop (𝓝 0) := by
    simpa using h5.const_mul (1 + (C ^ (k * M)) ^ r)
  filter_upwards [h6.eventually (Iic_mem_nhds (half_pos hε))] with N hN
  have hN' : (1 + (C ^ (k * M)) ^ r) * realAverage (fun n =>
      if q.2 (coincidenceSet R s A (r + 1) n q.1) = 0 then (0 : ℝ) else 1) N ≤ ε / 2 := hN
  have h7 : ∀ n, crowdedSet (fun i => fiberIter R (s i) n q.1) A (r + 1) =
      coincidenceSet R s A (r + 1) n q.1 := by
    intro n
    have h8 : ∀ i y, ((skewMap R (s i))^[n] (q.1, y)).2 = fiberIter R (s i) n q.1 y := fun i y => by
      rw [skewMap_iterate]
    ext y
    change r + 1 ≤ Set.ncard {i | fiberIter R (s i) n q.1 y ∈ A i} ↔
      r + 1 ≤ Set.ncard {i | ((skewMap R (s i))^[n] (q.1, y)).2 ∈ A i}
    simp only [h8]
  have h8 : realAverage (fun n => badness r (fun i => fiberIter R (s i) n q.1) A M q.2) N =
      realAverage (fun n => if q.2 (coincidenceSet R s A (r + 1) n q.1) = 0 then (0 : ℝ) else 1) N +
        ∑ i, realAverage (fun n => if M < pointCount q.2 (fiberIter R (s i) n q.1 ⁻¹' A i)
          then (1 : ℝ) else 0) N := by
    simp only [realAverage, badness, h7, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_comm
  rw [h8, mul_add, Finset.mul_sum]
  have h9 : ∑ i, (1 + (C ^ (k * M)) ^ r) * realAverage (fun n =>
      if M < pointCount q.2 (fiberIter R (s i) n q.1 ⁻¹' A i) then (1 : ℝ) else 0) N ≤ ε / 2 := by
    refine (Finset.sum_le_sum fun i _ => (hM i N).trans hl.le).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

end PoissonSuspensions
