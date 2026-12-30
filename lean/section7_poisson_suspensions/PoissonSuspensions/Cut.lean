-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PoissonLaw

/-!
# Configurations that are finite on an exhaustion of the intensity space
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PoissonSuspensions

variable {Y : Type*} [MeasurableSpace Y] {lam : Measure Y} [SigmaFinite lam]
  {P : Measure (Measure Y)}

/-- The configuration `ω` if it is finite on the sets of a fixed exhaustion of the intensity
space, and `0` otherwise. -/
noncomputable def cut (lam : Measure Y) [SigmaFinite lam] (ω : Measure Y) : Measure Y :=
  open scoped Classical in if ∀ n, ω (spanningSets lam n) < ∞ then ω else 0

private lemma measurableSet_cut_good (lam : Measure Y) [SigmaFinite lam] :
    MeasurableSet {ω : Measure Y | ∀ n, ω (spanningSets lam n) < ∞} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun n =>
    measurableSet_lt (Measure.measurable_coe (measurableSet_spanningSets lam n))
      measurable_const

private lemma measurable_cut_map (lam : Measure Y) [SigmaFinite lam] :
    Measurable (cut lam) := by
  classical
  unfold cut
  exact Measurable.ite (measurableSet_cut_good lam) measurable_id measurable_const

theorem IsPoissonLaw.ae_cut_eq (hP : IsPoissonLaw lam P) : ∀ᵐ ω ∂P, cut lam ω = ω := by
  obtain ⟨Ω, mΩ, P₀, η, hη⟩ :=
    StatLean.TimeSeries.PointProcess.exists_isPoissonProcess lam
  rw [hP.eq (isPoissonLaw_map hη)]
  have hgood : ∀ᵐ ω ∂(P₀.map η), ∀ n, ω (spanningSets lam n) < ∞ := by
    rw [ae_map_iff hη.measurable.aemeasurable (measurableSet_cut_good lam)]
    exact ae_all_iff.mpr fun n =>
      hη.ae_apply_lt_top (measurableSet_spanningSets lam n)
        (measure_spanningSets_lt_top lam n).ne
  filter_upwards [hgood] with ω hω
  simp only [cut, ite_eq_left hω]

private lemma measurable_nat_sup {X : Type*} [MeasurableSpace X]
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => ⨆ n, f n x := by
  first
  | exact Measurable.iSup hf
  | exact measurable_iSup hf

private lemma measurable_nat_tsum {X : Type*} [MeasurableSpace X]
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    Measurable fun x => ∑' n, f n x := by
  simp only [ENNReal.tsum_eq_iSup_nat]
  refine measurable_nat_sup fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hf n)

private lemma measurable_finite_section {X Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] (κ : X → Measure Y)
    (hκ : ∀ A : Set Y, MeasurableSet A → Measurable fun x => κ x A)
    (hfin : ∀ x, κ x Set.univ < ∞)
    {B : Set (Z × Y)} (hB : MeasurableSet B) :
    Measurable fun q : Z × X => κ q.2 (Prod.mk q.1 ⁻¹' B) := by
  classical
  have hmk (z : Z) : Measurable (Prod.mk z : Y → Z × Y) :=
    measurable_const.prodMk measurable_id
  have hrect (a : Set Z) (b : Set Y) (ha : MeasurableSet a) (hb : MeasurableSet b) :
      Measurable fun q : Z × X => κ q.2 (Prod.mk q.1 ⁻¹' (a ×ˢ b)) := by
    have hpre (z : Z) : Prod.mk z ⁻¹' (a ×ˢ b) = if z ∈ a then b else ∅ := by
      ext y
      change (z ∈ a ∧ y ∈ b) ↔ _
      by_cases hz : z ∈ a <;> simp [hz]
    have heq : (fun q : Z × X => κ q.2 (Prod.mk q.1 ⁻¹' (a ×ˢ b))) =
        (Prod.fst ⁻¹' a : Set (Z × X)).indicator (fun q => κ q.2 b) := by
      funext q
      rw [hpre]
      by_cases hz : q.1 ∈ a <;> simp [Set.indicator, hz]
    rw [heq]
    have hm : Measurable fun q : Z × X => κ q.2 b :=
      (hκ b hb).comp measurable_snd
    exact hm.indicator (ha.preimage measurable_fst)
  induction B, hB using MeasurableSpace.induction_on_inter
      generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    apply hrect <;> assumption
  | compl s hs ih =>
    have heq (q : Z × X) :
        κ q.2 (Prod.mk q.1 ⁻¹' sᶜ) =
          κ q.2 Set.univ - κ q.2 (Prod.mk q.1 ⁻¹' s) := by
      rw [Set.preimage_compl]
      have hle : κ q.2 (Prod.mk q.1 ⁻¹' s) ≤ κ q.2 Set.univ :=
        measure_mono (Set.subset_univ _)
      exact measure_compl (hs.preimage (hmk q.1)) (hle.trans_lt (hfin q.2)).ne
    simp_rw [heq]
    have hm : Measurable fun q : Z × X => κ q.2 Set.univ :=
      (hκ Set.univ MeasurableSet.univ).comp measurable_snd
    exact hm.sub ih
  | iUnion f hd hm ih =>
    have hdisj : Pairwise (Function.onFun Disjoint f) := by assumption
    have hmeas : ∀ i, MeasurableSet (f i) := by assumption
    have heq (q : Z × X) :
        κ q.2 (Prod.mk q.1 ⁻¹' (⋃ i, f i)) =
          ∑' i, κ q.2 (Prod.mk q.1 ⁻¹' f i) := by
      rw [Set.preimage_iUnion]
      apply measure_iUnion
      · intro i j hij
        exact Set.disjoint_left.mpr fun y hy hy' =>
          Set.disjoint_left.mp (hdisj hij) hy hy'
      · exact fun i => (hmeas i).preimage (hmk q.1)
    simp_rw [heq]
    exact measurable_nat_tsum ih

private lemma measurable_cut_section_inter {Z : Type*} [MeasurableSpace Z]
    {B : Set (Z × Y)} (hB : MeasurableSet B) (n : ℕ) :
    Measurable fun q : Z × Measure Y =>
      cut lam q.2 ((Prod.mk q.1 ⁻¹' B) ∩ spanningSets lam n) := by
  let κ : Measure Y → Measure Y :=
    fun ω => (cut lam ω).restrict (spanningSets lam n)
  have hD := measurableSet_spanningSets lam n
  have hκ (A : Set Y) (hA : MeasurableSet A) :
      Measurable fun ω => κ ω A := by
    simp only [κ, Measure.restrict_apply hA]
    exact (Measure.measurable_coe (hA.inter hD)).comp (measurable_cut_map lam)
  have hfin (ω : Measure Y) : κ ω Set.univ < ∞ := by
    simp only [κ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    unfold cut
    split
    · rename_i h
      exact h n
    · simp
  have h := measurable_finite_section κ hκ hfin hB
  simpa only [κ, Measure.restrict_apply' hD] using h

theorem measurable_cut_section {Z : Type*} [MeasurableSpace Z] {B : Set (Z × Y)}
    (hB : MeasurableSet B) :
    Measurable fun q : Z × Measure Y => cut lam q.2 {y | (q.1, y) ∈ B} := by
  change Measurable fun q : Z × Measure Y => cut lam q.2 (Prod.mk q.1 ⁻¹' B)
  have heq :
      (fun q : Z × Measure Y => cut lam q.2 (Prod.mk q.1 ⁻¹' B)) =
        (fun q : Z × Measure Y =>
          ⨆ n, cut lam q.2 ((Prod.mk q.1 ⁻¹' B) ∩ spanningSets lam n)) := by
    funext q
    have hmono : Monotone fun n => (Prod.mk q.1 ⁻¹' B) ∩ spanningSets lam n := by
      intro i j hij y hy
      exact ⟨hy.1, monotone_spanningSets lam hij hy.2⟩
    rw [← hmono.measure_iUnion, ← Set.inter_iUnion, iUnion_spanningSets,
      Set.inter_univ]
  rw [heq]
  exact measurable_nat_sup fun n => measurable_cut_section_inter (lam := lam) hB n

end PoissonSuspensions
