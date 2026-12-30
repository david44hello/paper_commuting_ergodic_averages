-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PoissonLaw
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Products over the points of a configuration
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

variable {E : Type*} [MeasurableSpace E]

/-- The number of points of the configuration `ω` in `B` (zero if there are infinitely many). -/
noncomputable def pointCount (ω : Measure E) (B : Set E) : ℕ := ⌊(ω B).toReal⌋₊

/-- The product of the values `F y` over the points `y` of the configuration `ω`, counted with
multiplicity, for a function `F` with finitely many values. -/
noncomputable def pointProduct (F : E → ℂ) (ω : Measure E) : ℂ :=
  ∏ᶠ v : ℂ, v ^ pointCount ω (F ⁻¹' {v})

private lemma measurable_natFloor : Measurable (Nat.floor : ℝ → ℕ) := by
  intro s _
  have hs : (Nat.floor : ℝ → ℕ) ⁻¹' s =
      ⋃ n : {n : ℕ // n ∈ s}, (Nat.floor : ℝ → ℕ) ⁻¹' {n.1} := by
    ext x
    simp
  rw [hs]
  refine MeasurableSet.iUnion fun ⟨n, _⟩ => ?_
  rcases n with _ | n
  · have h0 : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio (1 : ℝ) := by
      ext x
      simp [Nat.floor_eq_zero]
    rw [h0]
    exact measurableSet_Iio
  · have h1 : (Nat.floor : ℝ → ℕ) ⁻¹' {n + 1} =
        Set.Ico ((n + 1 : ℕ) : ℝ) (((n + 1 : ℕ) : ℝ) + 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      constructor
      · intro hx
        have hx0 : 0 ≤ x := by
          by_contra hlt
          have h0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_trans (not_le.mp hlt) zero_lt_one)
          exact Nat.succ_ne_zero n (hx.symm.trans h0)
        exact (Nat.floor_eq_iff hx0).mp hx
      · intro ⟨hlo, hhi⟩
        have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg _) hlo
        exact (Nat.floor_eq_iff hx0).mpr ⟨hlo, hhi⟩
    rw [h1]
    exact measurableSet_Ico

private lemma pointProduct_eq_prod_range {F : E → ℂ} (hr : (Set.range F).Finite)
    (ω : Measure E) :
    pointProduct F ω = ∏ v ∈ hr.toFinset, v ^ pointCount ω (F ⁻¹' {v}) := by
  unfold pointProduct
  refine finprod_eq_prod_of_mulSupport_subset (fun v : ℂ => v ^ pointCount ω (F ⁻¹' {v})) ?_
  intro v hv
  simp only [Function.mem_mulSupport, ne_eq] at hv
  simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
  by_contra hvr
  have hpre : F ⁻¹' {v} = ∅ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hFy
    exact hvr ⟨y, hFy⟩
  exact hv (by simp [pointCount, hpre])

private lemma pointProduct_eq_prod_erase_one [DecidableEq ℂ] {F : E → ℂ}
    (hr : (Set.range F).Finite) (ω : Measure E) :
    pointProduct F ω = ∏ v ∈ hr.toFinset.erase 1, v ^ pointCount ω (F ⁻¹' {v}) := by
  unfold pointProduct
  refine finprod_eq_prod_of_mulSupport_subset (fun v : ℂ => v ^ pointCount ω (F ⁻¹' {v})) ?_
  intro v hv
  simp only [Function.mem_mulSupport, ne_eq] at hv
  simp only [Finset.mem_coe, Finset.mem_erase, Set.Finite.mem_toFinset]
  refine ⟨?_, ?_⟩
  · intro hv1
    exact hv (by rw [hv1, one_pow])
  · by_contra hvr
    have hpre : F ⁻¹' {v} = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hFy
      exact hvr ⟨y, hFy⟩
    exact hv (by simp [pointCount, hpre])

private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  suffices h : 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    obtain ⟨hs0, hsle⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨mul_nonneg hfa hs0, mul_le_mul hga hsle hs0 (le_trans hfa hga)⟩

private lemma integral_fin_prod_eq_prod {C : Type*} [MeasurableSpace C] (γ : Measure C)
    [IsProbabilityMeasure γ] :
    ∀ (n : ℕ) (f : Fin n → C → ℂ),
      ∫ x : Fin n → C, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin n => γ) =
        ∏ i, ∫ c, f i c ∂γ
  | 0, _ => by simp [integral_const]
  | n + 1, f => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => C) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => γ)
        (γ.prod (Measure.pi fun _ : Fin n => γ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => γ) 0
    let g : (Fin n → C) → ℂ := fun y => ∏ j : Fin n, f ((0 : Fin (n + 1)).succAbove j) (y j)
    let F : C × (Fin n → C) → ℂ := fun p => f 0 p.1 * g p.2
    have hFe : ∀ x : Fin (n + 1) → C, ∏ i, f i (x i) = F (e x) := fun x =>
      Fin.prod_univ_succAbove (fun i => f i (x i)) 0
    calc ∫ x : Fin (n + 1) → C, ∏ i, f i (x i) ∂(Measure.pi fun _ : Fin (n + 1) => γ)
        = ∫ x : Fin (n + 1) → C, F (e x) ∂(Measure.pi fun _ : Fin (n + 1) => γ) := by
            simp_rw [hFe]
      _ = ∫ p : C × (Fin n → C), F p ∂(γ.prod (Measure.pi fun _ : Fin n => γ)) := by
            rw [hmp.integral_comp']
      _ = (∫ c, f 0 c ∂γ) * ∫ y : Fin n → C, g y ∂(Measure.pi fun _ : Fin n => γ) := by
            dsimp only [F]
            rw [integral_prod_mul]
      _ = (∫ c, f 0 c ∂γ) * ∏ j : Fin n, ∫ c, f ((0 : Fin (n + 1)).succAbove j) c ∂γ := by
            dsimp only [g]
            rw [integral_fin_prod_eq_prod γ n (fun j => f ((0 : Fin (n + 1)).succAbove j))]
      _ = ∏ i : Fin (n + 1), ∫ c, f i c ∂γ :=
            (Fin.prod_univ_succAbove (fun i => ∫ c, f i c ∂γ) 0).symm

theorem measurable_pointCount {B : Set E} (hB : MeasurableSet B) :
    Measurable fun ω : Measure E => pointCount ω B :=
  measurable_natFloor.comp (ENNReal.measurable_toReal.comp (Measure.measurable_coe hB))

theorem measurable_pointProduct {F : E → ℂ} (hF : Measurable F) (hr : (Set.range F).Finite) :
    Measurable (pointProduct F) := by
  have hfun : pointProduct F = fun ω => ∏ v ∈ hr.toFinset, v ^ pointCount ω (F ⁻¹' {v}) := by
    ext ω
    exact pointProduct_eq_prod_range hr ω
  rw [hfun]
  refine Finset.measurable_prod hr.toFinset fun v _ => ?_
  have hpre : MeasurableSet (F ⁻¹' {v}) := hF (measurableSet_singleton v)
  have hpow : Measurable fun n : ℕ => v ^ n := fun _ _ => (Set.to_countable _).measurableSet
  exact hpow.comp (measurable_pointCount hpre)

/-- The number of points of `∑_{n<κ} δ_{x n}` in `B`. -/
theorem pointCount_sumDirac {κ : ℕ∞} {x : ℕ → E} {B : Set E} (hB : MeasurableSet B)
    {I : Finset ℕ} (hI : ∀ n, n ∈ I ↔ (n : ℕ∞) < κ ∧ x n ∈ B) :
    sumDirac κ x B = (I.card : ℝ≥0∞) ∧ pointCount (sumDirac κ x) B = I.card := by
  have h1 : sumDirac κ x B = (I.card : ℝ≥0∞) := by
    rw [sumDirac_apply κ x hB, tsum_eq_sum (s := I)]
    · have hsum :
          ∑ n ∈ I, (if (n : ℕ∞) < κ then B.indicator (1 : E → ℝ≥0∞) (x n) else 0) =
            ∑ _n ∈ I, (1 : ℝ≥0∞) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        obtain ⟨hκ, hxB⟩ := (hI n).mp hn
        simp [hκ, hxB]
      rw [hsum]
      simp
    · intro n hn
      by_cases hκ : (n : ℕ∞) < κ
      · have hxB : x n ∉ B := fun h => hn ((hI n).mpr ⟨hκ, h⟩)
        simp [hκ, hxB]
      · simp [hκ]
  exact ⟨h1, by simp [pointCount, h1]⟩

/-- The product over the points of `∑_{n<κ} δ_{x n}`, when `I` is a finite set of indices below `κ`
which contains all indices `n < κ` with `F (x n) ≠ 1`. -/
theorem pointProduct_sumDirac {F : E → ℂ} (hF : Measurable F) (hr : (Set.range F).Finite)
    {κ : ℕ∞} {x : ℕ → E} {I : Finset ℕ} (hI : ∀ n ∈ I, (n : ℕ∞) < κ)
    (hI' : ∀ n : ℕ, (n : ℕ∞) < κ → F (x n) ≠ 1 → n ∈ I) :
    pointProduct F (sumDirac κ x) = ∏ n ∈ I, F (x n) := by
  classical
  rw [pointProduct_eq_prod_range hr (sumDirac κ x)]
  rw [← Finset.prod_fiberwise_of_maps_to (s := I) (t := hr.toFinset) (g := fun n => F (x n))
    (fun n _ => hr.mem_toFinset.mpr ⟨x n, rfl⟩) (fun n => F (x n))]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : v = 1
  · subst hv
    rw [one_pow]
    symm
    exact Finset.prod_eq_one fun n hn => (Finset.mem_filter.mp hn).2
  · have hIv :
        ∀ n, n ∈ I.filter (fun n => F (x n) = v) ↔ (n : ℕ∞) < κ ∧ x n ∈ F ⁻¹' {v} := by
      intro n
      simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hnI, hFx⟩
        exact ⟨hI n hnI, hFx⟩
      · rintro ⟨hκ, hFx⟩
        exact ⟨hI' n hκ (by rw [hFx]; exact hv), hFx⟩
    rw [(pointCount_sumDirac (hF (measurableSet_singleton v)) hIv).2]
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun n hn => ((Finset.mem_filter.mp hn).2).symm

/-- A bound for the product in terms of the number of points at which `F ≠ 1`. -/
theorem norm_pointProduct_le {F : E → ℂ} (hF : Measurable F) (hr : (Set.range F).Finite)
    {c : ℝ} (hc : 1 ≤ c) (hFc : ∀ y, ‖F y‖ ≤ c) {ω : Measure E} {B : Set E}
    (hB : MeasurableSet B) (hFB : ∀ y, y ∉ B → F y = 1) (hω : ω B ≠ ∞) :
    ‖pointProduct F ω‖ ≤ c ^ pointCount ω B := by
  classical
  let S : Finset ℂ := hr.toFinset.erase 1
  have hsub : ∀ v ∈ S, F ⁻¹' {v} ⊆ B := by
    intro v hv y hy
    have hv1 : v ≠ 1 := (Finset.mem_erase.mp hv).1
    by_contra hyB
    exact hv1 ((Set.mem_singleton_iff.mp hy).symm.trans (hFB y hyB))
  have hfin : ∀ v ∈ S, ω (F ⁻¹' {v}) ≠ ∞ :=
    fun v hv => ne_top_of_le_ne_top hω (measure_mono (hsub v hv))
  have hdisj : (S : Set ℂ).PairwiseDisjoint (fun v => F ⁻¹' {v}) := by
    intro u _ v _ huv
    rw [Function.onFun, Set.disjoint_left]
    intro y hyu hyv
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hyu hyv
    exact huv (hyu.symm.trans hyv)
  have hmeas_sum : ∑ v ∈ S, ω (F ⁻¹' {v}) ≤ ω B := by
    rw [← measure_biUnion_finset hdisj (fun v _ => hF (measurableSet_singleton v))]
    exact measure_mono (Set.iUnion₂_subset hsub)
  have hsum_le : ∑ v ∈ S, pointCount ω (F ⁻¹' {v}) ≤ pointCount ω B := by
    apply Nat.le_floor
    rw [Nat.cast_sum]
    calc ∑ v ∈ S, (pointCount ω (F ⁻¹' {v}) : ℝ)
        ≤ ∑ v ∈ S, (ω (F ⁻¹' {v})).toReal :=
          Finset.sum_le_sum fun v _ => Nat.floor_le ENNReal.toReal_nonneg
      _ = (∑ v ∈ S, ω (F ⁻¹' {v})).toReal := (ENNReal.toReal_sum hfin).symm
      _ ≤ (ω B).toReal := ENNReal.toReal_mono hω hmeas_sum
  calc ‖pointProduct F ω‖
      = ∏ v ∈ S, ‖v‖ ^ pointCount ω (F ⁻¹' {v}) := by
          dsimp only [S]
          rw [pointProduct_eq_prod_erase_one hr ω, norm_prod]
          exact Finset.prod_congr rfl fun v _ => norm_pow v _
    _ ≤ ∏ v ∈ S, c ^ pointCount ω (F ⁻¹' {v}) := by
          refine finset_prod_le_prod_real (fun v _ => pow_nonneg (norm_nonneg v) _) fun v hv => ?_
          have hvr : v ∈ Set.range F := hr.mem_toFinset.mp (Finset.mem_erase.mp hv).2
          obtain ⟨y, rfl⟩ := hvr
          exact pow_le_pow_left₀ (norm_nonneg _) (hFc y) _
    _ = c ^ ∑ v ∈ S, pointCount ω (F ⁻¹' {v}) := by
          rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ c ^ pointCount ω B := pow_le_pow_right₀ hc hsum_le

/-- Independent marks: the mean of a finite product of functions of different marks is the product
of the means. -/
theorem integral_prod_marks {C : Type*} [MeasurableSpace C] (γ : Measure C)
    [IsProbabilityMeasure γ] (I : Finset ℕ) {Φ : ℕ → C → ℂ} (hΦ : ∀ n, Measurable (Φ n)) :
    ∫ c, ∏ n ∈ I, Φ n (c n) ∂(Measure.infinitePi fun _ : ℕ => γ) =
      ∏ n ∈ I, ∫ c, Φ n c ∂γ := by
  have hres :
      (Measure.infinitePi fun _ : ℕ => γ).map I.restrict = Measure.pi fun _ : ↥I => γ := by
    rw [Measure.infinitePi_map_restrict]
  have hm_res : Measurable (I.restrict : (ℕ → C) → (↥I → C)) :=
    measurable_pi_iff.mpr fun i : ↥I => measurable_pi_apply i.1
  have hm_prod : Measurable fun d : ↥I → C => ∏ n : ↥I, Φ n.1 (d n) :=
    Finset.measurable_prod Finset.univ fun n _ => (hΦ n.1).comp (measurable_pi_apply n)
  have h1 : ∫ c, ∏ n ∈ I, Φ n (c n) ∂(Measure.infinitePi fun _ : ℕ => γ) =
      ∫ d : ↥I → C, ∏ n : ↥I, Φ n.1 (d n) ∂(Measure.pi fun _ : ↥I => γ) := by
    rw [← hres, integral_map hm_res.aemeasurable hm_prod.aestronglyMeasurable]
    have hfun : (fun c : ℕ → C => ∏ n ∈ I, Φ n (c n)) =
        fun c => ∏ n : ↥I, Φ n.1 (I.restrict c n) :=
      funext fun c => (Finset.prod_coe_sort I fun n => Φ n (c n)).symm
    rw [hfun]
  let e : ↥I ≃ Fin (Fintype.card ↥I) := Fintype.equivFin ↥I
  let me : (↥I → C) ≃ᵐ (Fin (Fintype.card ↥I) → C) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ↥I) => C) e
  have hmp : MeasurePreserving me (Measure.pi fun _ : ↥I => γ)
      (Measure.pi fun _ : Fin (Fintype.card ↥I) => γ) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ↥I) => γ) e
  have hme : ∀ (x : ↥I → C) (n : ↥I), me x (e n) = x n := by
    intro x n
    change Equiv.piCongrLeft (fun _ : Fin (Fintype.card ↥I) => C) e x (e n) = x n
    simp
  let G : (Fin (Fintype.card ↥I) → C) → ℂ :=
    fun y => ∏ j : Fin (Fintype.card ↥I), Φ (e.symm j).1 (y j)
  have hG : ∀ x : ↥I → C, ∏ n : ↥I, Φ n.1 (x n) = G (me x) := by
    intro x
    dsimp only [G]
    exact Fintype.prod_equiv e (fun n : ↥I => Φ n.1 (x n))
      (fun j : Fin (Fintype.card ↥I) => Φ (e.symm j).1 (me x j))
      fun n => by rw [e.symm_apply_apply, hme]
  calc ∫ c, ∏ n ∈ I, Φ n (c n) ∂(Measure.infinitePi fun _ : ℕ => γ)
      = ∫ d : ↥I → C, ∏ n : ↥I, Φ n.1 (d n) ∂(Measure.pi fun _ : ↥I => γ) := h1
    _ = ∫ d : ↥I → C, G (me d) ∂(Measure.pi fun _ : ↥I => γ) := by
          simp_rw [hG]
    _ = ∫ y : Fin (Fintype.card ↥I) → C, G y ∂(Measure.pi fun _ : Fin (Fintype.card ↥I) => γ) := by
          rw [hmp.integral_comp']
    _ = ∏ j : Fin (Fintype.card ↥I), ∫ c, Φ (e.symm j).1 c ∂γ := by
          dsimp only [G]
          exact integral_fin_prod_eq_prod γ (Fintype.card ↥I) (fun j => Φ (e.symm j).1)
    _ = ∏ n : ↥I, ∫ c, Φ n.1 c ∂γ :=
          (Fintype.prod_equiv e (fun n : ↥I => ∫ c, Φ n.1 c ∂γ)
            (fun j : Fin (Fintype.card ↥I) => ∫ c, Φ (e.symm j).1 c ∂γ)
            fun n => by simp).symm
    _ = ∏ n ∈ I, ∫ c, Φ n c ∂γ :=
          Finset.prod_coe_sort I fun n => ∫ c, Φ n c ∂γ

end PoissonSuspensions
