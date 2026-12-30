-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PoissonLaw
public import Mathlib.Tactic.Ring

/-!
# Properties of the Poisson law

Images under measure-preserving maps, expected counts, tail bounds, and the realization by random
points with independent marks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

universe u

namespace PoissonSuspensions

variable {Y : Type*} [MeasurableSpace Y]

/-- A measure-preserving map of the intensity spaces induces a measure-preserving map of the
Poisson laws. -/
theorem IsPoissonLaw.measurePreserving_map {Y' : Type*} [MeasurableSpace Y'] {lam : Measure Y}
    {lam' : Measure Y'} [SigmaFinite lam] [SigmaFinite lam'] {P : Measure (Measure Y)}
    {P' : Measure (Measure Y')} (hP : IsPoissonLaw lam P) (hP' : IsPoissonLaw lam' P')
    {f : Y → Y'} (hf : MeasurePreserving f lam lam') :
    MeasurePreserving (fun ω : Measure Y => ω.map f) P P' := by
  obtain ⟨Ω, mΩ, Q, η, hη⟩ := exists_isPoissonProcess lam
  have hm : Measurable (fun ω : Measure Y => ω.map f) :=
    Measure.measurable_map f hf.measurable
  have hmap := hη.map hf.measurable
  rw [hf.map_eq] at hmap
  refine ⟨hm, ?_⟩
  rw [hP.eq (isPoissonLaw_map hη), Measure.map_map hm hη.measurable]
  exact (isPoissonLaw_map hmap).eq hP'

/-- The expected count of a set is its intensity. -/
theorem IsPoissonLaw.lintegral_count {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)}
    (hP : IsPoissonLaw lam P) {A : Set Y} (hA : MeasurableSet A) :
    ∫⁻ ω, ω A ∂P = lam A := by
  obtain ⟨Ω, mΩ, Q, η, hη⟩ := exists_isPoissonProcess lam
  rw [hP.eq (isPoissonLaw_map hη)]
  rw [lintegral_map (Measure.measurable_coe hA) hη.measurable]
  exact hη.lintegral_apply hA

private lemma ae_natCast_iff_sum_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {N : Ω → ℝ≥0∞} (hN : Measurable N) :
    (∀ᵐ ω ∂Q, ∃ n : ℕ, N ω = n) ↔
      (∑' n : ℕ, Q {ω | N ω = n}) = 1 := by
  let s : ℕ → Set Ω := fun n => {ω | N ω = n}
  have hs : ∀ n, MeasurableSet (s n) := by
    intro n
    exact hN (measurableSet_singleton (n : ℝ≥0∞))
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    change N ω = (i : ℝ≥0∞) at hi
    change N ω = (j : ℝ≥0∞) at hj
    have he : (i : ℝ≥0∞) = j := hi.symm.trans hj
    exact hij (by exact_mod_cast he)
  have hsum : Q (⋃ n, s n) = ∑' n, Q (s n) :=
    measure_iUnion hd hs
  have he : {ω | ∃ n : ℕ, N ω = n} = ⋃ n, s n := by
    ext ω
    simp [s]
  have hle : Q (⋃ n, s n) ≤ 1 := by
    simpa only [measure_univ] using
      (measure_mono (μ := Q) (Set.subset_univ (⋃ n, s n)))
  rw [ae_iff]
  change Q {ω | ∃ n : ℕ, N ω = n}ᶜ = 0 ↔ (∑' n, Q (s n)) = 1
  rw [he, measure_compl (MeasurableSet.iUnion hs) (measure_ne_top Q _),
    measure_univ, tsub_eq_zero_iff_le, ← hsum]
  exact ⟨fun h => le_antisymm hle h, fun h => h.ge⟩

private noncomputable def countMass (r : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-r) * r ^ n / (n.factorial : ℝ))

private lemma countMass_sum (r : ℝ) (hr : 0 ≤ r) :
    (∑' n : ℕ, countMass r n) = 1 := by
  let ν : Measure Unit := ENNReal.ofReal r • Measure.dirac ()
  have hu : ν Set.univ = ENNReal.ofReal r := by
    simp [ν]
  have hfin : ν Set.univ ≠ ∞ := by
    rw [hu]
    exact ENNReal.ofReal_ne_top
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hfin⟩
  obtain ⟨Ω, mΩ, Q, η, hη⟩ := exists_isPoissonProcess ν
  let : IsProbabilityMeasure Q := hη.isProbabilityMeasure
  have hn : ∀ᵐ ω ∂Q, ∃ n : ℕ, η ω Set.univ = n := by
    filter_upwards [hη.ae_apply_lt_top MeasurableSet.univ hfin] with ω hω
    exact (hη.isPointProcess.apply_eq_top_or_natCast MeasurableSet.univ ω).resolve_left hω.ne
  have hs := (ae_natCast_iff_sum_eq_one Q
    (hη.isPointProcess.measurable_apply MeasurableSet.univ)).mp hn
  refine Eq.trans ?_ hs
  refine tsum_congr fun n => ?_
  unfold countMass
  rw [hη.measure_apply_eq_natCast MeasurableSet.univ hfin n, hu,
    ENNReal.toReal_ofReal hr]

private lemma scaled_countMass (r d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    ENNReal.ofReal (d ^ n) * countMass r n =
      ENNReal.ofReal (Real.exp (d * r - r)) * countMass (d * r) n := by
  have he : Real.exp (d * r - r) * Real.exp (-(d * r)) = Real.exp (-r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold countMass
  rw [← ENNReal.ofReal_mul (pow_nonneg hd n),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [← mul_div_assoc, ← mul_div_assoc,
    ← mul_assoc (Real.exp (d * r - r)) (Real.exp (-(d * r))), he, mul_pow]
  ring

private lemma countMass_weighted_ne_top (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    (∑' n : ℕ, ENNReal.ofReal (d ^ n) * countMass r n) ≠ ∞ := by
  simp_rw [scaled_countMass r d hd]
  rw [ENNReal.tsum_mul_left, countMass_sum (d * r) (mul_nonneg hd hr), mul_one]
  exact ENNReal.ofReal_ne_top

private lemma measure_count_tail_le {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) {N : Ω → ℝ≥0∞} (hnat : ∀ᵐ ω ∂Q, ∃ n : ℕ, N ω = n)
    (M : ℕ) :
    Q {ω | (M : ℝ≥0∞) < N ω} ≤
      ∑' n : {n : ℕ // n ∉ Finset.range M}, Q {ω | N ω = (n.val : ℝ≥0∞)} := by
  let T (n : {n : ℕ // n ∉ Finset.range M}) : Set Ω :=
    {ω | N ω = (n.val : ℝ≥0∞)}
  refine le_trans (measure_mono_ae ?_) (measure_iUnion_le T)
  filter_upwards [hnat] with ω hω
  intro hlt
  obtain ⟨n, hn⟩ := hω
  change (M : ℝ≥0∞) < N ω at hlt
  rw [hn] at hlt
  have hm : M < n := by exact_mod_cast hlt
  have hmem : n ∉ Finset.range M :=
    fun h => (not_lt_of_ge hm.le) (Finset.mem_range.mp h)
  exact Set.mem_iUnion.mpr ⟨⟨n, hmem⟩, hn⟩

/-- The tails of the counts of a set of finite intensity decay faster than any exponential. -/
theorem IsPoissonLaw.tendsto_pow_mul_tail {lam : Measure Y} {P : Measure (Measure Y)}
    (hP : IsPoissonLaw lam P) {A : Set Y} (hA : MeasurableSet A) (hfin : lam A ≠ ∞) (c : ℝ≥0) :
    Tendsto (fun M : ℕ => (c : ℝ≥0∞) ^ M * P {ω | (M : ℝ≥0∞) < ω A}) atTop (𝓝 0) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let r : ℝ := (lam A).toReal
  let d : ℝ := max (c : ℝ) 1
  have hr : 0 ≤ r := ENNReal.toReal_nonneg
  have hd : 1 ≤ d := le_max_right _ _
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hcount (n : ℕ) : P {ω | ω A = n} = countMass r n :=
    hP.count A hA hfin n
  have hnat : ∀ᵐ (ω : Measure Y) ∂P, ∃ n : ℕ, ω A = (n : ℝ≥0∞) := by
    apply (ae_natCast_iff_sum_eq_one P (Measure.measurable_coe hA)).mpr
    exact (tsum_congr hcount).trans (countMass_sum r hr)
  let q : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (d ^ n) * countMass r n
  have hq : (∑' n, q n) ≠ ∞ :=
    countMass_weighted_ne_top r d hr hd0
  have ht : Tendsto
      (fun M : ℕ => ∑' n : {n : ℕ // n ∉ Finset.range M}, q n.val)
      atTop (𝓝 0) := by
    exact (ENNReal.tendsto_tsum_compl_atTop_zero hq).comp tendsto_finset_range
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) ?_
  intro M
  have htail := measure_count_tail_le P (N := fun ω : Measure Y => ω A) hnat M
  refine (mul_le_mul_of_nonneg_left htail
    (show 0 ≤ (c : ℝ≥0∞) ^ M from bot_le)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hmn : M ≤ n.val :=
    le_of_not_gt (fun h => n.property (Finset.mem_range.mpr h))
  have hp₀ : (c : ℝ) ^ M ≤ d ^ n.val :=
    (pow_le_pow_left₀ c.2 (le_max_left (c : ℝ) 1) M).trans
      (pow_le_pow_right₀ hd hmn)
  have hp : (c : ℝ≥0∞) ^ M ≤ ENNReal.ofReal (d ^ n.val) := by
    calc
      (c : ℝ≥0∞) ^ M = (ENNReal.ofReal (c : ℝ)) ^ M := by
        rw [ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal ((c : ℝ) ^ M) := by
        symm
        apply ENNReal.ofReal_pow
        exact c.2
      _ ≤ ENNReal.ofReal (d ^ n.val) := ENNReal.ofReal_le_ofReal hp₀
  rw [hcount n.val]
  exact mul_le_mul_of_nonneg_right hp (show 0 ≤ countMass r n.val from bot_le)

private lemma poisson_process_fst {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {Q : Measure Ω} {η : Ω → Measure Y} {lam : Measure Y}
    (hη : IsPoissonProcess η lam Q) (R : Measure D) [IsProbabilityMeasure R] :
    IsPoissonProcess (fun p : Ω × D => η p.1) lam (Q.prod R) := by
  have hf : (Q.prod R).map Prod.fst = Q := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    have he : (Prod.fst : Ω × D → Ω) ⁻¹' s = s ×ˢ (Set.univ : Set D) := by
      ext p
      simp
    rw [he, Measure.prod_prod, measure_univ, mul_one]
  refine hη.of_map_eq (hη.isPointProcess.comp measurable_fst) ?_
  change (Q.prod R).map (η ∘ Prod.fst) = Q.map η
  rw [← Measure.map_map hη.measurable measurable_fst, hf]

/-- Realization by random points. There are a probability space, a random number `κ ≤ ∞` and random
points `x 0, x 1, …` such that `∑_{n<κ} δ_{x n}` has the law `P`, and attaching independent marks
of law `γ` to the points gives a random measure on `Y × C` with the Poisson law of intensity
`lam × γ`. -/
theorem IsPoissonLaw.exists_points {Y : Type u} [MeasurableSpace Y] [Nonempty Y]
    {C : Type*} [MeasurableSpace C] {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)}
    (hP : IsPoissonLaw lam P) (γ : Measure C) [IsProbabilityMeasure γ]
    {P' : Measure (Measure (Y × C))} (hP' : IsPoissonLaw (lam.prod γ) P') :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P₀ : Measure Ω) (κ : Ω → ℕ∞) (x : ℕ → Ω → Y),
      IsProbabilityMeasure P₀ ∧ Measurable κ ∧ (∀ n, Measurable (x n)) ∧
      MeasurePreserving (fun w => sumDirac (κ w) fun n => x n w) P₀ P ∧
      MeasurePreserving (fun p : Ω × (ℕ → C) => sumDirac (κ p.1) fun n => (x n p.1, p.2 n))
        (P₀.prod (Measure.infinitePi fun _ : ℕ => γ)) P' := by
  obtain ⟨Ω, mΩ, P₀, κ, x, hκ, hx, hη⟩ := exists_isPoissonProcess_sumDirac lam
  let : IsProbabilityMeasure P₀ := hη.isProbabilityMeasure
  refine ⟨Ω, mΩ, P₀, κ, x, hη.isProbabilityMeasure, hκ, hx, ?_, ?_⟩
  · exact ⟨hη.measurable, (isPoissonLaw_map hη).eq hP⟩
  · let R : Measure (ℕ → C) := Measure.infinitePi fun _ : ℕ => γ
    let : IsProbabilityMeasure R := by
      unfold R
      infer_instance
    have hK :
        (markKernel (Kernel.const Y γ) ℕ).comap
          (fun ω n => x n ω) (measurable_pi_iff.mpr hx) =
          Kernel.const Ω R := by
      rfl
    have hM := isMarking_compProd (K := Kernel.const Y γ) (P := P₀) hκ hx
    rw [hK, Measure.compProd_const] at hM
    have hbase := poisson_process_fst hη R
    have hmarked := hM.isPoissonProcess hbase
    rw [Measure.compProd_const] at hmarked
    exact ⟨hmarked.measurable, (isPoissonLaw_map hmarked).eq hP'⟩

end PoissonSuspensions
