-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PairVisits
public import PoissonSuspensions.VisitAverages

/-!
# When one particle is used several times

Lemma 4 of the paper: the times at which one particle is needed in `r + 1` slots have density zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {ν : Measure Z}
  [IsProbabilityMeasure ν] {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)} {R : Z → Z}

/-- The set of the points `y` such that the `n`-th iterates of `(z, y)` under the two maps lie in
`E 0` and in `E 1`. -/
def visitSet (R : Z → Z) (s : Fin 2 → Z → Y → Y) (E : Fin 2 → Set (Z × Y)) (n : ℕ) (z : Z) :
    Set Y :=
  {y | (skewMap R (s 0))^[n] (z, y) ∈ E 0 ∧ (skewMap R (s 1))^[n] (z, y) ∈ E 1}

theorem visitSet_eq (s : Fin 2 → Z → Y → Y) (E : Fin 2 → Set (Z × Y)) (n : ℕ) (z : Z) :
    visitSet R s E n z = timeSet R (s 0) (E 0) n z ∩ timeSet R (s 1) (E 1) n z := by
  ext y
  simp only [visitSet, Set.mem_inter_iff, mem_timeSet, Set.mem_ofPred_eq]

/-- The averages of a sequence which is the sum of three others. -/
theorem realAverage_le_of_le {w D g₀ g₁ : ℕ → ℝ} {K : ℝ} (h : ∀ n, w n ≤ K * D n + (g₀ n + g₁ n))
    (N : ℕ) : realAverage w N ≤ K * realAverage D N + (realAverage g₀ N + realAverage g₁ N) := by
  have h1 : K * realAverage D N + (realAverage g₀ N + realAverage g₁ N) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (K * D n + (g₀ n + g₁ n)) := by
    simp only [realAverage, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [h1, realAverage]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h n) (by positivity)

section Difference

variable {s : Fin 2 → Z → Y → Y} {E : Fin 2 → Set (Z × Y)}

/-- The difference of the two averages: `(1/2)^|V_0 ∪ V_1| - (1/2)^(|V_0| + |V_1|)`. -/
noncomputable def halfDifference (R : Z → Z) (s : Fin 2 → Z → Y → Y) (E : Fin 2 → Set (Z × Y))
    (q : Z × Measure Y) (n : ℕ) : ℝ :=
  (2⁻¹ : ℝ) ^ pointCount q.2 (timeSet R (s 0) (E 0) n q.1 ∪ timeSet R (s 1) (E 1) n q.1) -
    (2⁻¹ : ℝ) ^ (pointCount q.2 (timeSet R (s 0) (E 0) n q.1) +
      pointCount q.2 (timeSet R (s 1) (E 1) n q.1))

/-- Almost surely all counts are natural numbers, and the counts of the union and the intersection
add up to the sum of the counts. -/
theorem ae_counts (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P)
    (hs : FiberSystem ν lam R s) (hE : ∀ i, MeasurableSet (E i))
    (hfin : ∀ᵐ z ∂ν, ∀ i n, lam (timeSet R (s i) (E i) n z) ≠ ∞) :
    ∀ᵐ q ∂(ν.prod P), ∀ n,
      q.2 (visitSet R s E n q.1) = (pointCount q.2 (visitSet R s E n q.1) : ℝ≥0∞) ∧
      (∀ i, q.2 (timeSet R (s i) (E i) n q.1) =
        (pointCount q.2 (timeSet R (s i) (E i) n q.1) : ℝ≥0∞)) ∧
      pointCount q.2 (timeSet R (s 0) (E 0) n q.1 ∪ timeSet R (s 1) (E 1) n q.1) +
        pointCount q.2 (visitSet R s E n q.1) =
      pointCount q.2 (timeSet R (s 0) (E 0) n q.1) + pointCount q.2 (timeSet R (s 1) (E 1) n q.1) := by
  have hTm : ∀ i n, MeasurableSet {p : Z × Y | p.2 ∈ timeSet R (s i) (E i) n p.1} := fun i n =>
    measurableSet_timeSet_prod hR.measurable (hs.measurable i) (hE i) n
  refine ae_all_iff.2 fun n => ?_
  have h1 := hP.ae_eq_pointCount_section (ν := ν) (V := timeSet R (s 0) (E 0) n) (hTm 0 n)
    (hfin.mono fun z hz => hz 0 n)
  have h2 := hP.ae_eq_pointCount_section (ν := ν) (V := timeSet R (s 1) (E 1) n) (hTm 1 n)
    (hfin.mono fun z hz => hz 1 n)
  have h3 := hP.ae_eq_pointCount_section (ν := ν)
    (V := fun z => timeSet R (s 0) (E 0) n z ∪ timeSet R (s 1) (E 1) n z) ((hTm 0 n).union (hTm 1 n))
    (hfin.mono fun z hz => ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hz 0 n, hz 1 n⟩)
      (measure_union_le _ _))
  have h4 := hP.ae_eq_pointCount_section (ν := ν)
    (V := fun z => timeSet R (s 0) (E 0) n z ∩ timeSet R (s 1) (E 1) n z) ((hTm 0 n).inter (hTm 1 n))
    (hfin.mono fun z hz => ne_top_of_le_ne_top (hz 0 n) (measure_mono Set.inter_subset_left))
  filter_upwards [h1, h2, h3, h4] with q h1 h2 h3 h4
  rw [visitSet_eq]
  refine ⟨h4, fun i => by fin_cases i; exacts [h1, h2], ?_⟩
  have h5 := measure_union_add_inter (μ := q.2) (timeSet R (s 0) (E 0) n q.1)
    (t := timeSet R (s 1) (E 1) n q.1) (measurable_prodMk_left (hTm 1 n))
  rw [h1, h2, h3, h4] at h5
  exact_mod_cast h5

/-- The averages of the difference tend to zero almost surely. -/
theorem ae_tendsto_halfDifference [Nonempty Y] (h2 : PointwiseTheorem 2)
    (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P) (hs : FiberSystem ν lam R s)
    (hE : ∀ i, MeasurableSet (E i))
    (hfin : ∀ᵐ z ∂ν, ∀ i n, lam (timeSet R (s i) (E i) n z) ≠ ∞)
    (hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((ν.prod lam) ((skewMap R (s 0))^[n] ⁻¹' E 0 ∩ (skewMap R (s 1))^[n] ⁻¹' E 1)).toReal)
      atTop (𝓝 0))
    (hvis : ∀ n, (ν.prod lam) ((skewMap R (s 0))^[n] ⁻¹' E 0 ∩ (skewMap R (s 1))^[n] ⁻¹' E 1) ≠ ∞) :
    ∀ᵐ q ∂(ν.prod P), Tendsto (realAverage (halfDifference R s E q)) atTop (𝓝 0) := by
  have := hP.isProbabilityMeasure
  have hTm : ∀ i n, MeasurableSet {p : Z × Y | p.2 ∈ timeSet R (s i) (E i) n p.1} := fun i n =>
    measurableSet_timeSet_prod hR.measurable (hs.measurable i) (hE i) n
  have hcut : ∀ᵐ q ∂(ν.prod P), cut lam q.2 = q.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq
  -- measurability of the counts
  have hcount : ∀ V : Z → Set Y, MeasurableSet {p : Z × Y | p.2 ∈ V p.1} →
      AEMeasurable (fun q : Z × Measure Y => pointCount q.2 (V q.1)) (ν.prod P) := fun V hV =>
    ⟨_, measurable_pointCount_cut (lam := lam) hV, hcut.mono fun q hq => by simp only [hq]⟩
  have hDm : ∀ n, AEMeasurable (fun q => halfDifference R s E q n) (ν.prod P) := by
    intro n
    have hp : Measurable fun m : ℕ => (2⁻¹ : ℝ) ^ m := measurable_of_countable _
    exact (hp.comp_aemeasurable (hcount (fun z => timeSet R (s 0) (E 0) n z ∪
        timeSet R (s 1) (E 1) n z) ((hTm 0 n).union (hTm 1 n)))).sub
      (hp.comp_aemeasurable ((hcount _ (hTm 0 n)).add (hcount _ (hTm 1 n))))
  have hAm : ∀ N, AEMeasurable (fun q => ENNReal.ofReal (realAverage (halfDifference R s E q) N))
      (ν.prod P) := by
    intro N
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    simp only [realAverage]
    exact (Finset.aemeasurable_fun_sum _ fun n _ => hDm n).const_mul _
  -- the averages converge
  have hconv : ∀ᵐ q ∂(ν.prod P), ∃ L : ℝ,
      Tendsto (realAverage (halfDifference R s E q)) atTop (𝓝 L) := by
    filter_upwards [ae_cesaroConverges_union h2 hR hP hs hE hfin,
      ae_cesaroConverges_sum h2 hR hP hs hE] with q h3 h4
    obtain ⟨a, ha⟩ := h3
    obtain ⟨b, hb⟩ := h4
    refine ⟨(a - b).re, ?_⟩
    have h5 := (Complex.continuous_re.tendsto _).comp (ha.sub hb)
    refine h5.congr fun N => ?_
    have h6 : average (fun n => (2⁻¹ : ℂ) ^ pointCount q.2 (timeSet R (s 0) (E 0) n q.1 ∪
          timeSet R (s 1) (E 1) n q.1)) N -
        average (fun n => (2⁻¹ : ℂ) ^ (pointCount q.2 (timeSet R (s 0) (E 0) n q.1) +
          pointCount q.2 (timeSet R (s 1) (E 1) n q.1))) N =
        ((realAverage (halfDifference R s E q) N : ℝ) : ℂ) := by
      simp only [average, realAverage, halfDifference]
      push_cast
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp only [Function.comp_apply]
    rw [h6, Complex.ofReal_re]
  have hcounts := ae_counts hR hP hs hE hfin
  have hnonneg : ∀ᵐ q ∂(ν.prod P), ∀ n, 0 ≤ halfDifference R s E q n := by
    filter_upwards [hcounts] with q hq n
    exact (half_pow_sub (M := 0) (hq n).2.2).1
  -- the integrals of the averages tend to zero
  have hint : ∀ N, ∫⁻ q, ENNReal.ofReal (realAverage (halfDifference R s E q) N) ∂(ν.prod P) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ((ν.prod lam) ((skewMap R (s 0))^[n] ⁻¹' E 0 ∩ (skewMap R (s 1))^[n] ⁻¹' E 1)).toReal) := by
    intro N
    have hvm : ∀ n, AEMeasurable (fun q : Z × Measure Y => q.2 (visitSet R s E n q.1))
        (ν.prod P) := by
      intro n
      simp only [visitSet_eq]
      exact ⟨_, measurable_cut_section (lam := lam) ((hTm 0 n).inter (hTm 1 n)),
        hcut.mono fun q hq => by simp only [hq]; rfl⟩
    have h3 : ∀ᵐ q ∂(ν.prod P), ENNReal.ofReal (realAverage (halfDifference R s E q) N) ≤
        ENNReal.ofReal (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, q.2 (visitSet R s E n q.1) := by
      filter_upwards [hcounts, hnonneg] with q hq hq0
      rw [realAverage, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun n _ => hq0 n]
      gcongr with n _
      rw [(hq n).1, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (half_pow_sub (M := 0) (hq n).2.2).2.1
    refine (lintegral_mono_ae h3).trans ?_
    rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun n _ => hvm n),
      lintegral_finsetSum' _ fun n _ => hvm n, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun n _ => ENNReal.toReal_nonneg]
    gcongr with n _
    rw [ENNReal.ofReal_toReal (hvis n)]
    simp only [visitSet_eq]
    rw [hP.lintegral_section (V := fun z => timeSet R (s 0) (E 0) n z ∩ timeSet R (s 1) (E 1) n z)
      ((hTm 0 n).inter (hTm 1 n))]
    refine le_of_eq (congrArg _ ?_)
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, mem_timeSet]
  -- Fatou
  have hzero : ∀ᵐ q ∂(ν.prod P), liminf (fun N => ENNReal.ofReal
      (realAverage (halfDifference R s E q) N)) atTop = 0 := by
    have h3 : ∫⁻ q, liminf (fun N => ENNReal.ofReal
        (realAverage (halfDifference R s E q) N)) atTop ∂(ν.prod P) ≤ 0 := by
      refine (lintegral_liminf_le' hAm).trans ?_
      have h4 : Tendsto (fun N => ∫⁻ q, ENNReal.ofReal (realAverage (halfDifference R s E q) N)
          ∂(ν.prod P)) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun _ => bot_le) hint
        simpa using ENNReal.tendsto_ofReal hlim
      exact h4.liminf_eq.le
    exact (lintegral_eq_zero_iff' (AEMeasurable.liminf hAm)).1 (le_antisymm h3 bot_le)
  filter_upwards [hconv, hzero, hnonneg] with q ⟨L, hL⟩ h3 h4
  have h5 := (ENNReal.tendsto_ofReal hL).liminf_eq
  rw [h3] at h5
  have h6 : L ≤ 0 := ENNReal.ofReal_eq_zero.1 h5.symm
  have h7 : 0 ≤ L := ge_of_tendsto' hL fun N =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => h4 n)
  rwa [le_antisymm h6 h7] at hL

end Difference

/-- If the sets `C n` are covered by finitely many families `V a n` and by null sets, and the times
at which `V a n` is occupied have density zero for each `a`, then so do those of `C n`. -/
theorem tendsto_occupied_of_subset {ι : Type*} [Fintype ι] {ω : Measure Y} {C N : ℕ → Set Y}
    {V : ι → ℕ → Set Y} (hN : ∀ n, ω (N n) = 0) (hsub : ∀ n, C n ⊆ N n ∪ ⋃ a, V a n)
    (hV : ∀ a, Tendsto (realAverage fun n =>
      open scoped Classical in if ω (V a n) = 0 then 0 else 1) atTop (𝓝 0)) :
    Tendsto (realAverage fun n =>
      open scoped Classical in if ω (C n) = 0 then 0 else 1) atTop (𝓝 0) := by
  classical
  have h1 : Tendsto (fun M => ∑ a, realAverage (fun n => if ω (V a n) = 0 then (0 : ℝ) else 1) M)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun a _ => hV a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun M => ?_) fun M => ?_
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => by split_ifs <;> norm_num)
  · simp only [realAverage, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
    by_cases h2 : ω (C n) = 0
    · rw [ite_eq_left h2]
      exact Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num
    · rw [ite_eq_right h2]
      have h3 : ∃ a, ω (V a n) ≠ 0 := by
        by_contra h3
        push Not at h3
        exact h2 (measure_mono_null (hsub n) (measure_union_null (hN n) (measure_iUnion_null h3)))
      obtain ⟨a, ha⟩ := h3
      exact le_trans (le_of_eq (ite_eq_right ha).symm)
        (Finset.single_le_sum (f := fun a => if ω (V a n) = 0 then (0 : ℝ) else 1)
          (fun b _ => by split_ifs <;> norm_num) (Finset.mem_univ a))

/-- Two maps: if the averages of the measures of the simultaneous visits to `E 0` and `E 1` tend to
zero, then for almost every configuration the times of simultaneous visits of one particle have
density zero. -/
theorem ae_tendsto_pair_visits [Nonempty Y] (h2 : PointwiseTheorem 2) (hR : MeasurePreserving R ν ν)
    (hP : IsPoissonLaw lam P) {s : Fin 2 → Z → Y → Y} (hs : FiberSystem ν lam R s)
    {E : Fin 2 → Set (Z × Y)} (hE : ∀ i, MeasurableSet (E i)) {A : Set Y} (hA : MeasurableSet A)
    (hAf : lam A ≠ ∞) (hEA : ∀ i, ∀ p ∈ E i, p.2 ∈ A)
    (hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      ((ν.prod lam) ((skewMap R (s 0))^[n] ⁻¹' E 0 ∩ (skewMap R (s 1))^[n] ⁻¹' E 1)).toReal)
      atTop (𝓝 0)) :
    ∀ᵐ q ∂(ν.prod P), Tendsto (realAverage fun n =>
      open scoped Classical in if q.2 (visitSet R s E n q.1) = 0 then 0 else 1) atTop (𝓝 0) := by
  classical
  have := hP.isProbabilityMeasure
  have hfin : ∀ᵐ z ∂ν, ∀ i n, lam (timeSet R (s i) (E i) n z) ≠ ∞ := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    filter_upwards [hs.fiberIter_measurePreserving hR i n] with z hz
    have hsec : MeasurableSet {y : Y | (R^[n] z, y) ∈ E i} := measurable_prodMk_left (hE i)
    have h3 : lam (timeSet R (s i) (E i) n z) = lam {y : Y | (R^[n] z, y) ∈ E i} :=
      hz.measure_preimage hsec.nullMeasurableSet
    rw [h3]
    exact ne_top_of_le_ne_top hAf (measure_mono fun y hy => hEA i _ hy)
  have hvis : ∀ n, (ν.prod lam)
      ((skewMap R (s 0))^[n] ⁻¹' E 0 ∩ (skewMap R (s 1))^[n] ⁻¹' E 1) ≠ ∞ := by
    intro n
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_left)
    rw [((hs.measurePreserving hR 0).iterate n).measure_preimage (hE 0).nullMeasurableSet]
    refine ne_top_of_le_ne_top hAf (le_trans (measure_mono (t := Set.univ ×ˢ A) fun p hp =>
      ⟨Set.mem_univ _, hEA 0 p hp⟩) ?_)
    rw [Measure.prod_prod, measure_univ, one_mul]
  have hhalf := ae_tendsto_halfDifference h2 hR hP hs hE hfin hlim hvis
  have hcounts := ae_counts hR hP hs hE hfin
  have hc := hs.suspension hR hP
  refine ae_tendsto_realAverage_zero (fun q n => by split_ifs <;> norm_num) fun ε hε => ?_
  -- choose the level `M`
  have htail : Tendsto (fun M : ℕ => P {ω | (M : ℝ≥0∞) < ω A}) atTop (𝓝 0) := by
    simpa using hP.tendsto_pow_mul_tail hA hAf 1
  obtain ⟨M, hM⟩ := (htail.eventually (Iic_mem_nhds
    (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < ε ^ 2 / 8)))).exists
  let g : Fin 2 → Z × Measure Y → ℝ := fun i q =>
    if (M : ℝ≥0∞) < cut lam q.2 {y | (q.1, y) ∈ E i} then 1 else 0
  have hgs : ∀ i, MeasurableSet {q : Z × Measure Y | (M : ℝ≥0∞) < cut lam q.2 {y | (q.1, y) ∈ E i}} :=
    fun i => measurableSet_lt measurable_const (measurable_cut_section (hE i))
  have hgm : ∀ i, Measurable (g i) := fun i => Measurable.ite (hgs i) measurable_const measurable_const
  have hg0 : ∀ i q, 0 ≤ g i q := fun i q => by simp only [g]; split_ifs <;> norm_num
  have hgi : ∀ i, Integrable (g i) (ν.prod P) := fun i =>
    Integrable.of_bound (hgm i).aestronglyMeasurable 1
      (ae_of_all _ fun q => by simp only [g]; split_ifs <;> simp)
  have hgint : ∀ i, ∫ q, g i q ∂(ν.prod P) ≤ ε ^ 2 / 8 := by
    intro i
    have h3 : g i = Set.indicator {q : Z × Measure Y |
        (M : ℝ≥0∞) < cut lam q.2 {y | (q.1, y) ∈ E i}} fun _ => (1 : ℝ) := by
      funext q; simp only [g, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [h3, integral_indicator_const _ (hgs i), smul_eq_mul, mul_one, measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hM)
    have hS : MeasurableSet {ω : Measure Y | (M : ℝ≥0∞) < ω A} :=
      measurableSet_lt measurable_const (Measure.measurable_coe hA)
    rw [← (measurePreserving_snd (μ := ν) (ν := P)).measure_preimage hS.nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq] with q hq hq'
    have hq'' : (M : ℝ≥0∞) < cut lam q.2 {y | (q.1, y) ∈ E i} := hq'
    rw [hq] at hq''
    exact lt_of_lt_of_le hq'' (measure_mono fun y hy => hEA i _ hy)
  -- the exceptional sets
  let Bad : Fin 2 → Set (Z × Measure Y) := fun i => {q | ∃ N : ℕ, ε / 4 < realAverage
    (fun n => g i ((skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q)) N}
  have hBad : ∀ i, (ν.prod P) (Bad i) ≤ ENNReal.ofReal (ε / 2) := by
    intro i
    refine (measure_exists_lt_realAverage_le (hc.measurePreserving hR i) (hgi i) (hg0 i)
      (by positivity : 0 < ε / 4)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hgint i]
  have hle : (ν.prod P) {q | ¬ ∀ᶠ N in atTop, realAverage (fun n =>
      if q.2 (visitSet R s E n q.1) = 0 then (0 : ℝ) else 1) N ≤ ε} ≤
      (ν.prod P) (Bad 0 ∪ Bad 1) := by
    refine measure_mono_ae ?_
    filter_upwards [hhalf, hcounts, ae_all_iff.2 fun i => ae_forall_iterate_suspension hR hP hs i]
      with q h3 h4 h5 h6
    by_contra h7
    apply h6
    have h8 : ∀ i N, realAverage
        (fun n => g i ((skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q)) N ≤ ε / 4 := by
      intro i N
      by_contra h9
      refine h7 ?_
      fin_cases i
      · exact Or.inl ⟨N, not_le.1 h9⟩
      · exact Or.inr ⟨N, not_le.1 h9⟩
    have hgn : ∀ i n, g i ((skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q) =
        if M < pointCount q.2 (timeSet R (s i) (E i) n q.1) then 1 else 0 := by
      intro i n
      have hsec : MeasurableSet {y : Y | (R^[n] q.1, y) ∈ E i} := measurable_prodMk_left (hE i)
      simp only [g]
      rw [(h5 i n).1]
      simp only
      rw [(h5 i n).2, Measure.map_apply
        (measurable_fiberIter hR.measurable (hs.measurable i) n).of_uncurry_left hsec]
      have h9 := (h4 n).2.1 i
      simp only [timeSet] at h9 ⊢
      refine if_congr ?_ rfl rfl
      rw [Set.preimage_setOf_eq, h9, Nat.cast_lt]
    have hpt : ∀ n, (if q.2 (visitSet R s E n q.1) = 0 then (0 : ℝ) else 1) ≤
        2 ^ (2 * M + 1) * halfDifference R s E q n +
          (g 0 ((skewMap R fun z ω => (cut lam ω).map (s 0 z))^[n] q) +
            g 1 ((skewMap R fun z ω => (cut lam ω).map (s 1 z))^[n] q)) := by
      intro n
      have h9 := half_pow_sub (M := M) (h4 n).2.2
      have h10 : 0 ≤ 2 ^ (2 * M + 1) * halfDifference R s E q n := mul_nonneg (by positivity) h9.1
      by_cases h11 : q.2 (visitSet R s E n q.1) = 0
      · rw [ite_eq_left h11]
        exact add_nonneg h10 (add_nonneg (hg0 _ _) (hg0 _ _))
      rw [ite_eq_right h11]
      by_cases h12 : M < pointCount q.2 (timeSet R (s 0) (E 0) n q.1)
      · have h13 := hgn 0 n
        rw [ite_eq_left h12] at h13
        rw [h13]
        linarith [hg0 1 ((skewMap R fun z ω => (cut lam ω).map (s 1 z))^[n] q)]
      by_cases h14 : M < pointCount q.2 (timeSet R (s 1) (E 1) n q.1)
      · have h13 := hgn 1 n
        rw [ite_eq_left h14] at h13
        rw [h13]
        linarith [hg0 0 ((skewMap R fun z ω => (cut lam ω).map (s 0 z))^[n] q)]
      have h15 : pointCount q.2 (visitSet R s E n q.1) ≠ 0 := by
        intro h15
        rw [(h4 n).1, h15] at h11
        exact h11 Nat.cast_zero
      have h16 := h9.2.2 h15 (not_lt.1 h12) (not_lt.1 h14)
      have h17 : (1 : ℝ) ≤ 2 ^ (2 * M + 1) * halfDifference R s E q n := by
        calc (1 : ℝ) = 2 ^ (2 * M + 1) * (2⁻¹ : ℝ) ^ (2 * M + 1) := by
              rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_left h16 (by positivity)
      linarith [hg0 0 ((skewMap R fun z ω => (cut lam ω).map (s 0 z))^[n] q),
        hg0 1 ((skewMap R fun z ω => (cut lam ω).map (s 1 z))^[n] q)]
    have h18 : Tendsto (fun N => 2 ^ (2 * M + 1) * realAverage (halfDifference R s E q) N) atTop
        (𝓝 0) := by simpa using h3.const_mul (2 ^ (2 * M + 1))
    filter_upwards [h18.eventually (Iic_mem_nhds (by positivity : 0 < ε / 2))] with N hN
    refine (realAverage_le_of_le hpt N).trans ?_
    have hN' : 2 ^ (2 * M + 1) * realAverage (halfDifference R s E q) N ≤ ε / 2 := hN
    linarith [h8 0 N, h8 1 N]
  refine hle.trans ((measure_union_le _ _).trans ((add_le_add (hBad 0) (hBad 1)).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- For a set `I` of indices whose ratios have no common invariant set of positive finite measure,
the times at which one particle is in `A_i` for every `i ∈ I` have density zero. -/
theorem ae_tendsto_common_visits [Nonempty Y] {k : ℕ} (h2 : PointwiseTheorem 2)
    (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P) {s : Fin k → Z → Y → Y}
    (hs : IsCocycleFamily ν lam R s) {I : Finset (Fin k)} (hne : I.Nonempty)
    (hI : NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    {A : Fin k → Set Y} (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, lam (A i) ≠ ∞) :
    ∀ᵐ q ∂(ν.prod P), Tendsto (realAverage fun n =>
      open scoped Classical in
        if q.2 {y | ∀ i ∈ I, ((skewMap R (s i))^[n] (q.1, y)).2 ∈ A i} = 0 then 0 else 1)
      atTop (𝓝 0) := by
  classical
  have hfs := hs.fiberSystem
  have hS : ∀ i, MeasurePreserving (skewMap R (s i)) (ν.prod lam) (ν.prod lam) := fun i =>
    hfs.measurePreserving hR i
  obtain ⟨m, L, a, b, hLm, -, hLu, hLi, hLn⟩ :=
    exists_invariant_partition hS hs.invertible hs.commute hne hI
  let σ : Fin m → Fin 2 → Fin k := fun l x => if x = 0 then a l else b l
  let E : Fin m → Fin 2 → Set (Z × Y) := fun l x => L l ∩ {p | p.2 ∈ A (σ l x)}
  have hEm : ∀ l x, MeasurableSet (E l x) := fun l x => (hLm l).inter (measurable_snd (hA _))
  have hEf : ∀ l x, (ν.prod lam) (E l x) ≠ ∞ := by
    intro l x
    refine ne_top_of_le_ne_top (hAf (σ l x)) (le_trans (measure_mono
      (t := Set.univ ×ˢ A (σ l x)) fun p hp => ⟨Set.mem_univ _, hp.2⟩) ?_)
    rw [Measure.prod_prod, measure_univ, one_mul]
  have h3 : ∀ᵐ q ∂(ν.prod P), ∀ l, Tendsto (realAverage fun n =>
      if q.2 (visitSet R (fun x => s (σ l x)) (E l) n q.1) = 0 then 0 else 1) atTop (𝓝 0) := by
    refine ae_all_iff.2 fun l => ?_
    refine ae_tendsto_pair_visits h2 hR hP (hfs.reindex (σ l)) (hEm l)
      ((hA (a l)).union (hA (b l))) (ne_top_of_le_ne_top
        (ENNReal.add_ne_top.2 ⟨hAf (a l), hAf (b l)⟩) (measure_union_le _ _)) ?_ ?_
    · intro x p hp
      have hp2 : p.2 ∈ A (σ l x) := hp.2
      by_cases hx : x = 0
      · simp only [σ, ite_eq_left hx] at hp2; exact Or.inl hp2
      · simp only [σ, ite_eq_right hx] at hp2; exact Or.inr hp2
    · exact tendsto_average_measure_inter (hS _) (hS _) (hs.invertible _) (hs.commute _ _) (hLm l)
        (hLi l _) (hLi l _) (hLn l).2.2 (hEm l 0) (hEm l 1) Set.inter_subset_left
        (hEf l 0) (hEf l 1)
  -- the null set on which the invariance of the regions fails
  let N : ℕ → Set (Z × Y) := fun n => {p | ¬ ∀ l i, (skewMap R (s i))^[n] p ∈ L l ↔ p ∈ L l}
  have hN : ∀ n, (ν.prod lam) (N n) = 0 := by
    intro n
    change ∀ᵐ p ∂(ν.prod lam), ∀ l i, (skewMap R (s i))^[n] p ∈ L l ↔ p ∈ L l
    refine ae_all_iff.2 fun l => ae_all_iff.2 fun i => ?_
    induction n with
    | zero => exact ae_of_all _ fun p => Iff.rfl
    | succ n ih =>
      filter_upwards [(hS i).quasiMeasurePreserving.ae ih, (hLi l i).mem_iff] with p h4 h5
      rw [Function.iterate_succ_apply]
      exact h4.trans h5
  filter_upwards [h3, ae_all_iff.2 fun n => hP.ae_section_eq_zero (hN n)] with q h4 h5
  refine tendsto_occupied_of_subset h5 (fun n y hy => ?_) h4
  by_cases h6 : (q.1, y) ∈ N n
  · exact Or.inl h6
  have h7 : ∀ l i, (skewMap R (s i))^[n] (q.1, y) ∈ L l ↔ (q.1, y) ∈ L l := not_not.1 h6
  have h8 : (q.1, y) ∈ ⋃ l, L l := by rw [hLu]; exact Set.mem_univ _
  obtain ⟨l, hl⟩ := Set.mem_iUnion.1 h8
  refine Or.inr (Set.mem_iUnion.2 ⟨l, ⟨(h7 l _).2 hl, ?_⟩, ⟨(h7 l _).2 hl, ?_⟩⟩)
  · exact hy _ (hLn l).1
  · exact hy _ (hLn l).2.1

/-- **Lemma 4**, from the pointwise theorem `P(2)` for two maps. Assume that no set of positive finite
measure is invariant under all the ratios `S_i S_j⁻¹`, `i, j ∈ I`, for each set `I` of `r + 1` indices. Let `A_i` be sets
of finite intensity. Then for almost every `(z, ω)` the times `n` at which there is a particle
`y ∈ ω` with `y_{i,n} ∈ A_i` for at least `r + 1` different indices `i` have density zero. -/
theorem ae_tendsto_coincidences {k r : ℕ} (h2 : PointwiseTheorem 2)
    (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P) {s : Fin k → Z → Y → Y}
    (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    {A : Fin k → Set Y} (hA : ∀ i, MeasurableSet (A i)) (hAf : ∀ i, lam (A i) ≠ ∞) :
    ∀ᵐ q ∂(ν.prod P), Tendsto (realAverage fun n =>
      open scoped Classical in if q.2 (coincidenceSet R s A (r + 1) n q.1) = 0 then 0 else 1)
      atTop (𝓝 0) := by
  classical
  rcases isEmpty_or_nonempty Y with hY | hY
  · refine ae_of_all _ fun q => ?_
    have h3 : ∀ n, q.2 (coincidenceSet R s A (r + 1) n q.1) = 0 := fun n => by
      rw [Set.eq_empty_of_isEmpty (coincidenceSet R s A (r + 1) n q.1), measure_empty]
    have h4 : realAverage (fun _ => (0 : ℝ)) = fun _ => 0 := by
      funext N; simp [realAverage]
    simp only [h3, ite_true]
    rw [h4]
    exact tendsto_const_nhds
  have h3 : ∀ᵐ q ∂(ν.prod P), ∀ I : {I : Finset (Fin k) // I.card = r + 1},
      Tendsto (realAverage fun n =>
        if q.2 {y | ∀ i ∈ I.1, ((skewMap R (s i))^[n] (q.1, y)).2 ∈ A i} = 0 then 0 else 1)
        atTop (𝓝 0) :=
    ae_all_iff.2 fun I => ae_tendsto_common_visits h2 hR hP hs
      (Finset.card_pos.1 (by omega)) (hI I.1 I.2) hA hAf
  filter_upwards [h3] with q h4
  refine tendsto_occupied_of_subset (N := fun _ => ∅) (fun _ => measure_empty) (fun n y hy => ?_) h4
  have h5 : r + 1 ≤ (Set.toFinset {i : Fin k | ((skewMap R (s i))^[n] (q.1, y)).2 ∈ A i}).card := by
    rw [← Set.ncard_eq_toFinset_card']; exact hy
  obtain ⟨I, hI1, hI2⟩ := Finset.exists_subset_card_eq h5
  refine Or.inr (Set.mem_iUnion.2 ⟨⟨I, hI2⟩, fun i hi => ?_⟩)
  simpa using hI1 hi

end PoissonSuspensions
