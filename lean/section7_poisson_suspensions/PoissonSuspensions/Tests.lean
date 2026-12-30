-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.SmallTimes
public import PoissonSuspensions.MarkedConvergence

/-!
# Convergence for the test functions

Every particle gets a uniform random permutation of the `k` indices, which assigns it to the slots.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

variable {Z Y Ξ H : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The averages of the products of test functions along the joint maps converge. -/
theorem ae_cesaroConverges_testFunctions [Nonempty Y] {ν : Measure Z} [IsProbabilityMeasure ν]
    {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)} (hP : IsPoissonLaw lam P)
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ} (hW : IsIsonormalField ρ W)
    {R : Z → Z} (hR : MeasurePreserving R ν ν) {k r : ℕ} (h2 : 2 ≤ r) (hrk : r ≤ k)
    (hr : PointwiseTheorem r) {s : Fin k → Z → Y → Y} (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    {τ : Fin k → Z → Ξ → Ξ} {U : Fin k → Z → H ≃ₗᵢ[ℝ] H}
    (hτs : FiberSystem ν ρ R τ)
    (hU : ∀ i, ∀ᵐ z ∂ν, ∀ v : H, (fun ξ => W v (τ i z ξ)) =ᵐ[ρ] W (U i z v)) {θ : Z → UnitAddCircle} (hθ : Measurable θ)
    {f : Fin k → Z × (Measure Y × Ξ) → ℂ} (hf : ∀ i, f i ∈ testFunctions Z lam W) :
    ∀ᵐ x ∂(ν.prod (P.prod ρ)), CesaroConverges fun n =>
      e (n • θ (R^[n] x.1)) * ∏ i, f i ((jointMap R (s i) (τ i))^[n] x) := by
  classical
  have := hP.isProbabilityMeasure
  choose D q B t v hD hB hfeq using hf
  have hfs := hs.fiberSystem
  let A : Fin k → Set Y := fun i => ⋃ j, B i j
  have hA : ∀ i, MeasurableSet (A i) := fun i => MeasurableSet.iUnion fun j => (hB i j).1
  have hAf : ∀ i, lam (A i) ≠ ∞ := fun i => ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.2 fun j _ => (hB i j).2) (measure_iUnion_fintype_le _ _)
  let h : Fin k → Y → ℂ := fun i => testValue (B i) (t i)
  have hh : ∀ i, Measurable (h i) := fun i => measurable_testValue (fun j => (hB i j).1) (t i)
  have hhr : ∀ i, (Set.range (h i)).Finite := fun i => finite_range_testValue (B i) (t i)
  have hh1 : ∀ i y, ‖h i y‖ ≤ 1 := fun i y => (norm_testValue (B i) (t i) y).le
  have hhA : ∀ i y, y ∉ A i → h i y = 1 := fun i y hy => testValue_eq_one (t i) hy
  obtain ⟨a, ha⟩ := exists_slot_coefficients hrk
  obtain ⟨C, hC1, hC⟩ : ∃ C : ℝ, 1 ≤ C ∧ ∀ j, 1 + 2 * ‖a j‖ ≤ C := by
    refine ⟨1 + 2 * ∑ j, ‖a j‖, ?_, fun j => ?_⟩
    · linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (a j)]
    · linarith [Finset.single_le_sum (f := fun j => ‖a j‖) (fun j _ => norm_nonneg (a j))
        (Finset.mem_univ j)]
  obtain ⟨P', hP'⟩ := exists_isPoissonLaw (lam.prod (uniformMark (SlotMark k)))
  have hGm : ∀ i n, Measurable (Function.uncurry (fiberIter R (s i) n)) := fun i n =>
    measurable_fiberIter hR.measurable (hfs.measurable i) n
  have hGz : ∀ i n z, Measurable (fiberIter R (s i) n z) := fun i n z => (hGm i n).of_uncurry_left
  -- the averages as measurable functions
  let w : Z → ℕ → ℂ := fun z n => (∏ i, (D i).indicator 1 (R^[n] z)) * e (n • θ (R^[n] z))
  have hw : ∀ z n, ‖w z n‖ ≤ 1 := fun z n => by
    simp only [w]; rw [norm_mul, norm_e, mul_one]; exact norm_prod_indicator_le D _
  let F : Z × (Measure Y × Ξ) → ℕ → ℂ := fun x n =>
    (w x.1 n * ∏ i, Complex.exp (Complex.I * ((∑ j, t i j *
      (cut lam x.2.1 (fiberIter R (s i) n x.1 ⁻¹' B i j)).toReal : ℝ) : ℂ))) *
      ∏ i, Complex.exp (Complex.I * ((W (v i) (fiberIter R (τ i) n x.1 x.2.2) : ℝ) : ℂ))
  have hFm : ∀ n, Measurable fun x => F x n := by
    intro n
    have hRn : Measurable fun x : Z × (Measure Y × Ξ) => R^[n] x.1 :=
      (hR.measurable.iterate n).comp measurable_fst
    have h3 : Measurable fun x : Z × (Measure Y × Ξ) => w x.1 n := by
      refine (Finset.measurable_fun_prod _ fun i _ => (measurable_one.indicator (hD i)).comp hRn).mul ?_
      exact measurable_e.comp ((continuous_nsmul n).measurable.comp (hθ.comp hRn))
    have h4 : ∀ i, Measurable fun x : Z × (Measure Y × Ξ) => Complex.exp (Complex.I *
        ((∑ j, t i j * (cut lam x.2.1 (fiberIter R (s i) n x.1 ⁻¹' B i j)).toReal : ℝ) : ℂ)) := by
      intro i
      refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
        (Finset.measurable_fun_sum _ fun j _ => ?_)).const_mul _)
      have h5 := (measurable_cut_section (lam := lam) (hGm i n (hB i j).1)).ennreal_toReal
      exact (h5.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).const_mul _
    have h5 : ∀ i, Measurable fun x : Z × (Measure Y × Ξ) => Complex.exp (Complex.I *
        ((W (v i) (fiberIter R (τ i) n x.1 x.2.2) : ℝ) : ℂ)) := by
      intro i
      refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).const_mul _)
      exact (Lp.stronglyMeasurable (W (v i))).measurable.comp
        ((measurable_fiberIter hR.measurable (hτs.measurable i) n).comp
          (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
    exact (h3.mul (Finset.measurable_fun_prod _ fun i _ => h4 i)).mul
      (Finset.measurable_fun_prod _ fun i _ => h5 i)
  have hS : MeasurableSet {x | CesaroConverges (F x)} := measurableSet_cesaroConverges hFm
  have hkey : ∀ᵐ x ∂(ν.prod (P.prod ρ)), CesaroConverges (F x) := by
    rw [Measure.ae_prod_iff_ae_ae hS]
    have hmk := ae_all_iff.2 fun M : ℕ => ae_cesaroConverges_marked_products hR h2 hrk hr hfs hτs
      hU hθ hD v (a := a) hh hhr hh1 hA hhA hC1 hC hP' M
    have hsm := Measure.ae_ae_of_ae_prod (ae_small_badness h2 hr hR hP hs hI hA hAf hC1)
    have hfield := ae_all_iff.2 fun i => ae_field_fiberIter hR (W := W) (hτs.preserves i)
      (hU i)
    have hpres := ae_all_iff.2 fun i => ae_all_iff.2 fun n =>
      hfs.fiberIter_measurePreserving hR i n
    filter_upwards [hmk, hsm, hfield, hpres] with z h3 h4 h5 h6
    have hSz : MeasurableSet {y : Measure Y × Ξ | CesaroConverges (F (z, y))} :=
      measurable_prodMk_left hS
    rw [Measure.ae_prod_iff_ae_ae hSz]
    have hG : ∀ᵐ ω ∂P, cut lam ω = ω ∧ (∀ n i, ω (fiberIter R (s i) n z ⁻¹' A i) ≠ ∞) ∧
        ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ᶠ N in atTop, (1 + (C ^ (k * M)) ^ r) *
          realAverage (fun n => badness r (fun i => fiberIter R (s i) n z) A M ω) N ≤ ε := by
      filter_upwards [hP.ae_cut_eq, h4, ae_all_iff.2 fun n => ae_all_iff.2 fun i =>
        hP.ae_eq_pointCount (hGz i n z (hA i)) (by
          rw [(h6 i n).measure_preimage (hA i).nullMeasurableSet]; exact hAf i)] with ω h7 h8 h9
      exact ⟨h7, fun n i => by rw [h9 n i]; exact ENNReal.natCast_ne_top _, h8⟩
    have hBm : MeasurableSet {ω : Measure Y | ∀ᵐ ξ ∂ρ, CesaroConverges (F (z, (ω, ξ)))} := by
      have h7 : Measurable fun ω : Measure Y =>
          ρ (Prod.mk ω ⁻¹' {y : Measure Y × Ξ | CesaroConverges (F (z, y))}ᶜ) :=
        measurable_measure_prodMk_left hSz.compl
      exact h7 (measurableSet_singleton 0)
    refine hP.ae_of_ae_marks hP' (ae_all_iff.2 h3) hG hBm fun κ x hgood hmarks => ?_
    obtain ⟨hcut, hfin, hsmall⟩ := hgood
    have hconv : ∀ M : ℕ, ∀ᵐ c ∂(Measure.infinitePi fun _ : ℕ => uniformMark (SlotMark k)),
        ∀ᵐ ξ ∂(Measure.pi fun _ : Fin k × Fin k => ρ), CesaroConverges fun n =>
          (w z n * ∏ j, slotTest hrk a h A M j (sumDirac κ fun m =>
            (fiberIter R (s ((c m).index hrk j)) n z (x m), c m))) *
            Complex.exp (Complex.I * ((pairExponent W
              (fun i n => pullbackVector R (U i) (v i) n z) n ξ : ℝ) : ℂ)) := by
      intro M
      filter_upwards [hmarks] with c hc
      filter_upwards [hc M] with ξ hξ
      refine (congrArg CesaroConverges (funext fun n => ?_)).mp hξ
      congr 2
      refine Finset.prod_congr rfl fun j _ => ?_
      have h7 : Measurable fun p : Y × SlotMark k =>
          (fiberIter R (s (p.2.index hrk j)) n z p.1, p.2) := by
        refine Measurable.prodMk ?_ measurable_snd
        exact measurable_from_prod_countable_left fun π => hGz (π.index hrk j) n z
      rw [sumDirac_map κ _ h7]
    have hfix := ae_cesaroConverges_fixed_points hrk ha hh hhr hh1 hA hhA hC1 hC
      (G := fun n i => fiberIter R (s i) n z) (fun n i => hGz i n z) hfin hsmall hW.gaussian (hw z)
      (β := fun i => ‖v i‖) (fun i n => norm_pullbackVector R (U i) (v i) n z) hconv
    have hlin : ∀ᵐ ξ ∂ρ, ∀ n, W (∑ i, pullbackVector R (U i) (v i) n z) ξ =
        ∑ i, W (v i) (fiberIter R (τ i) n z ξ) := by
      refine ae_all_iff.2 fun n => ?_
      have h7 : ∀ᵐ ξ ∂ρ, W (∑ i, pullbackVector R (U i) (v i) n z) ξ =
          ∑ i, W (pullbackVector R (U i) (v i) n z) ξ := by
        rw [map_sum]
        filter_upwards [Lp.coeFn_finsetSum Finset.univ
          fun i => W (pullbackVector R (U i) (v i) n z)] with ξ hξ
        rw [hξ, Finset.sum_apply]
      filter_upwards [h7, ae_all_iff.2 fun i => h5 i n (v i)] with ξ h8 h9
      rw [h8]
      exact Finset.sum_congr rfl fun i _ => (h9 i).symm
    filter_upwards [hfix, hlin] with ξ h7 h8
    refine (congrArg CesaroConverges (funext fun n => ?_)).mp h7
    simp only [F]
    rw [h8 n, hcut]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [sumDirac_map κ x (hGz i n z)]
      have h9 : ∀ j, sumDirac κ (fun m => fiberIter R (s i) n z (x m)) (B i j) =
          sumDirac κ x (fiberIter R (s i) n z ⁻¹' B i j) := fun j => by
        rw [← sumDirac_map κ x (hGz i n z), Measure.map_apply (hGz i n z) (hB i j).1]
      refine (pointProduct_testValue (fun j => (hB i j).1) (t i) fun j => ?_).trans ?_
      · rw [h9 j]
        exact ne_top_of_le_ne_top (hfin n i)
          (measure_mono (Set.preimage_mono (Set.subset_iUnion (B i) j)))
      · simp only [h9]
    · rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have hcut : ∀ᵐ x ∂(ν.prod (P.prod ρ)), cut lam x.2.1 = x.2.1 :=
    (measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving.ae hP.ae_cut_eq
  filter_upwards [hkey, hcut] with x h3 h4
  refine (congrArg CesaroConverges (funext fun n => ?_)).mp h3
  have h5 : ∀ i, f i ((jointMap R (s i) (τ i))^[n] x) = (D i).indicator 1 (R^[n] x.1) *
      (Complex.exp (Complex.I * ((∑ j, t i j *
        (x.2.1 (fiberIter R (s i) n x.1 ⁻¹' B i j)).toReal : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((W (v i) (fiberIter R (τ i) n x.1 x.2.2) : ℝ) : ℂ))) := by
    intro i
    rw [hfeq i, jointMap_iterate hR.measurable (hfs.measurable i)]
    simp only [testFunction]
    have h6 : ∀ j, (x.2.1.map (fiberIter R (s i) n x.1)) (B i j) =
        x.2.1 (fiberIter R (s i) n x.1 ⁻¹' B i j) := fun j =>
      Measure.map_apply (hGz i n x.1) (hB i j).1
    simp only [h6]
  simp only [F, w, h5, h4, Finset.prod_mul_distrib]
  ring

end PoissonSuspensions
