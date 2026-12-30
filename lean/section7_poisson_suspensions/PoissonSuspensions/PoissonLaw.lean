-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Defs
public import StatLean.TimeSeries.PointProcess.Poisson.Marking
public import StatLean.TimeSeries.PointProcess.Poisson.Existence

/-!
# The law of a Poisson process

Existence and uniqueness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

variable {Y : Type*} [MeasurableSpace Y]

private lemma probability_of_measurable_map {Ω Z : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → Z} (hf : Measurable f) : IsProbabilityMeasure (P.map f) := by
  constructor
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma indep_iff_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {f : Fin m → Ω → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) :
    iIndepFun f P ↔
      P.map (fun ω i => f i ω) = Measure.pi (fun i => P.map (f i)) := by
  apply iIndepFun_iff_map_fun_eq_pi_map
  intro i
  exact (hf i).aemeasurable

/-- The distribution of a Poisson process is a Poisson law. -/
theorem isPoissonLaw_map {Ω : Type*} [MeasurableSpace Ω] {P₀ : Measure Ω} {η : Ω → Measure Y}
    {lam : Measure Y} (hη : IsPoissonProcess η lam P₀) : IsPoissonLaw lam (P₀.map η) := by
  have : IsProbabilityMeasure P₀ := hη.isProbabilityMeasure
  have : IsProbabilityMeasure (P₀.map η) :=
    probability_of_measurable_map hη.measurable
  refine ⟨inferInstance, ?_, ?_⟩
  · intro A hA hfin n
    have hm : MeasurableSet {ω : Measure Y | ω A = n} :=
      (Measure.measurable_coe hA) (measurableSet_singleton (n : ℝ≥0∞))
    rw [Measure.map_apply hη.measurable hm]
    exact hη.measure_apply_eq_natCast hA hfin n
  · intro m A hA _ hd
    have hm (i : Fin m) : Measurable (fun ω : Measure Y => ω (A i)) :=
      Measure.measurable_coe (hA i)
    have hm' (i : Fin m) : Measurable (fun ω => η ω (A i)) :=
      (hm i).comp hη.measurable
    have hv : Measurable (fun (ω : Measure Y) (i : Fin m) => ω (A i)) :=
      measurable_pi_iff.mpr hm
    have he :
        (fun i => (P₀.map η).map (fun ω : Measure Y => ω (A i))) =
          (fun i => P₀.map (fun ω => η ω (A i))) := by
      funext i
      exact Measure.map_map (hm i) hη.measurable
    apply (indep_iff_pi (P := P₀.map η) hm).mpr
    rw [Measure.map_map hv hη.measurable, he]
    exact (indep_iff_pi (P := P₀) hm').mp (hη.isCompletelyIndependent m A hA hd)

/-- There is a Poisson law for each σ-finite intensity. -/
theorem exists_isPoissonLaw (lam : Measure Y) [SigmaFinite lam] :
    ∃ P : Measure (Measure Y), IsPoissonLaw lam P := by
  obtain ⟨Ω, mΩ, P₀, η, hη⟩ := exists_isPoissonProcess lam
  exact ⟨P₀.map η, isPoissonLaw_map hη⟩

private lemma eq_of_nat_masses {μ ν : Measure ℝ≥0∞}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hν : ν (Set.range (fun n : ℕ => (n : ℝ≥0∞))) = 1)
    (h : ∀ n : ℕ, μ {(n : ℝ≥0∞)} = ν {(n : ℝ≥0∞)}) :
    μ = ν := by
  let S : Set ℝ≥0∞ := Set.range (fun n : ℕ => (n : ℝ≥0∞))
  have hS : S.Countable := Set.countable_range _
  change ν S = 1 at hν
  have he (t : Set ℝ≥0∞) (ht : t ⊆ S) : μ t = ν t := by
    have : Countable t := (hS.mono ht).to_subtype
    let B (i : t) : Set ℝ≥0∞ := {i.val}
    have hm (i : t) : MeasurableSet (B i) := measurableSet_singleton _
    have hd : Pairwise (Function.onFun Disjoint B) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro x hxi hxj
      have hi : x = i.val := hxi
      have hj : x = j.val := hxj
      exact hij (Subtype.ext (hi.symm.trans hj))
    have hc : (⋃ i : t, B i) = t := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hi' : x = i.val := hi
        rw [hi']
        exact i.property
      · intro hx
        exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
    have hb (i : t) : μ (B i) = ν (B i) := by
      obtain ⟨n, hn⟩ := ht i.property
      change (n : ℝ≥0∞) = i.val at hn
      change μ {i.val} = ν {i.val}
      rw [← hn]
      exact h n
    have hu : μ (⋃ i : t, B i) = ν (⋃ i : t, B i) := by
      rw [measure_iUnion hd hm, measure_iUnion hd hm]
      exact tsum_congr hb
    rw [hc] at hu
    exact hu
  have hμ : μ S = 1 := (he S Set.Subset.rfl).trans hν
  have hinter (ρ : Measure ℝ≥0∞) [IsProbabilityMeasure ρ]
      (hρ : ρ S = 1) (t : Set ℝ≥0∞) : ρ t = ρ (t ∩ S) := by
    have hae : ∀ᵐ x ∂ρ, x ∈ S := by
      apply ae_iff.mpr
      change ρ Sᶜ = 0
      rw [measure_compl hS.measurableSet (measure_ne_top ρ S),
        measure_univ, hρ, tsub_self]
    apply measure_congr
    filter_upwards [hae] with x hx
    exact ⟨fun ht => ⟨ht, hx⟩, fun ht => ht.1⟩
  apply Measure.ext
  intro t _
  calc
    μ t = μ (t ∩ S) := hinter μ hμ t
    _ = ν (t ∩ S) := he _ Set.inter_subset_right
    _ = ν t := (hinter ν hν t).symm

private lemma count_map_eq {lam : Measure Y} [SigmaFinite lam]
    {P Q : Measure (Measure Y)} (hP : IsPoissonLaw lam P) (hQ : IsPoissonLaw lam Q)
    {A : Set Y} (hA : MeasurableSet A) (hfin : lam A ≠ ∞) :
    P.map (fun ω => ω A) = Q.map (fun ω => ω A) := by
  obtain ⟨Ω, mΩ, P₀, η, hη⟩ := exists_isPoissonProcess lam
  have : IsProbabilityMeasure P₀ := hη.isProbabilityMeasure
  let g : Ω → ℝ≥0∞ := fun ω => η ω A
  have hg : Measurable g := hη.isPointProcess.measurable_apply hA
  have : IsProbabilityMeasure (P₀.map g) := probability_of_measurable_map hg
  let S : Set ℝ≥0∞ := Set.range (fun n : ℕ => (n : ℝ≥0∞))
  have hS : MeasurableSet S :=
    (Set.countable_range (fun n : ℕ => (n : ℝ≥0∞))).measurableSet
  have hfull : (P₀.map g) S = 1 := by
    rw [Measure.map_apply hg hS]
    have hae : g ⁻¹' S =ᵐ[P₀] (Set.univ : Set Ω) := by
      filter_upwards [hη.ae_apply_lt_top hA hfin] with ω hω
      rcases hη.isPointProcess.apply_eq_top_or_natCast hA ω with ht | ⟨n, hn⟩
      · exact (hω.ne ht).elim
      · constructor
        · exact fun _ => Set.mem_univ _
        · exact fun _ => ⟨n, hn.symm⟩
    rw [measure_congr hae, measure_univ]
  have hf : Measurable (fun ω : Measure Y => ω A) := Measure.measurable_coe hA
  have aux (ρ : Measure (Measure Y)) (hρ : IsPoissonLaw lam ρ) :
      ρ.map (fun ω => ω A) = P₀.map g := by
    have : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure
    have : IsProbabilityMeasure (ρ.map (fun ω => ω A)) :=
      probability_of_measurable_map hf
    apply eq_of_nat_masses hfull
    intro n
    rw [Measure.map_apply hf (measurableSet_singleton _),
      Measure.map_apply hg (measurableSet_singleton _)]
    exact (hρ.count A hA hfin n).trans (hη.measure_apply_eq_natCast hA hfin n).symm
  exact (aux P hP).trans (aux Q hQ).symm

private lemma restriction_map_eq {lam : Measure Y} [SigmaFinite lam]
    {P Q : Measure (Measure Y)} (hP : IsPoissonLaw lam P) (hQ : IsPoissonLaw lam Q)
    {D : Set Y} (hD : MeasurableSet D) (hfin : lam D ≠ ∞) :
    P.map (fun ω => ω.restrict D) = Q.map (fun ω => ω.restrict D) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hr : Measurable (fun ω : Measure Y => ω.restrict D) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter hD)
  apply (map_eq_map_iff_forall_disjoint hr hr).mpr
  intro m A hA hd
  let B : Fin m → Set Y := fun i => A i ∩ D
  have hB (i : Fin m) : MeasurableSet (B i) := (hA i).inter hD
  have hf (i : Fin m) : lam (B i) ≠ ∞ := by
    have hle : lam (B i) ≤ lam D := measure_mono Set.inter_subset_right
    exact (lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hfin)).ne
  have hdB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    exact (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  have hv :
      (fun (ω : Measure Y) (i : Fin m) => ω.restrict D (A i)) =
        (fun ω i => ω (B i)) := by
    funext ω i
    exact Measure.restrict_apply (hA i)
  have hm (i : Fin m) : Measurable (fun ω : Measure Y => ω (B i)) :=
    Measure.measurable_coe (hB i)
  have he :
      (fun i => P.map (fun ω => ω (B i))) =
        (fun i => Q.map (fun ω => ω (B i))) := by
    funext i
    exact count_map_eq hP hQ (hB i) (hf i)
  rw [hv, (indep_iff_pi (P := P) hm).mp (hP.indep m B hB hf hdB),
    (indep_iff_pi (P := Q) hm).mp (hQ.indep m B hB hf hdB), he]

private lemma laplace_indicator_eq {lam : Measure Y} [SigmaFinite lam]
    {P Q : Measure (Measure Y)} (hP : IsPoissonLaw lam P) (hQ : IsPoissonLaw lam Q)
    {D : Set Y} (hD : MeasurableSet D) (hfin : lam D ≠ ∞)
    {u : Y → ℝ≥0∞} (hu : Measurable u) :
    laplaceFunctional id P (D.indicator u) = laplaceFunctional id Q (D.indicator u) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hr : Measurable (fun ω : Measure Y => ω.restrict D) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.restrict_apply hA]
    exact Measure.measurable_coe (hA.inter hD)
  have he := (map_eq_map_iff_laplaceFunctional hr hr).mp
    (restriction_map_eq hP hQ hD hfin) u hu
  simpa only [laplaceFunctional, id_eq, lintegral_indicator hD] using he

/-- The Poisson law of a σ-finite intensity is unique. -/
theorem IsPoissonLaw.eq {lam : Measure Y} [SigmaFinite lam] {P Q : Measure (Measure Y)}
    (hP : IsPoissonLaw lam P) (hQ : IsPoissonLaw lam Q) : P = Q := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  apply Measure.ext_of_lintegral_expNeg_lintegral
  intro u hu
  let v : ℕ → Y → ℝ≥0∞ := fun n => (spanningSets lam n).indicator u
  have hm (n : ℕ) : Measurable (v n) :=
    hu.indicator (measurableSet_spanningSets lam n)
  have hmono : Monotone v := by
    intro a b hab x
    by_cases hx : x ∈ spanningSets lam a
    · have hy : x ∈ spanningSets lam b := monotone_spanningSets lam hab hx
      simp [v, hx, hy]
    · simp [v, hx]
  have hv : (fun x => ⨆ n, v n x) = u := by
    funext x
    apply le_antisymm
    · apply iSup_le
      intro n
      by_cases hx : x ∈ spanningSets lam n <;> simp [v, hx]
    · have hx : x ∈ ⋃ n, spanningSets lam n := by
        rw [iUnion_spanningSets]
        exact Set.mem_univ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact le_iSup_of_le n (by simp [v, hn])
  have he :
      (fun n => laplaceFunctional id P (v n)) =
        (fun n => laplaceFunctional id Q (v n)) := by
    funext n
    exact laplace_indicator_eq hP hQ (measurableSet_spanningSets lam n)
      (measure_spanningSets_lt_top lam n).ne hu
  have hp := tendsto_laplaceFunctional_of_monotone (P := P) (η := id)
    measurable_id.aemeasurable hm hmono
  have hq := tendsto_laplaceFunctional_of_monotone (P := Q) (η := id)
    measurable_id.aemeasurable hm hmono
  rw [he, hv] at hp
  rw [hv] at hq
  exact tendsto_nhds_unique hp hq

end PoissonSuspensions
