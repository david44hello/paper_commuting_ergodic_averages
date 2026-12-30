-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PairVisits
public import PoissonSuspensions.Density

/-!
# The values of the test functions along the orbits
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

section Points

variable {Y : Type*} {q : ℕ}

/-- The factor `exp (i ∑_j t_j 1_{B_j}(y))` that a particle at `y` contributes to a test function. -/
noncomputable def testValue (B : Fin q → Set Y) (t : Fin q → ℝ) (y : Y) : ℂ :=
  Complex.exp (Complex.I * ((∑ j, t j * (B j).indicator 1 y : ℝ) : ℂ))

theorem norm_testValue (B : Fin q → Set Y) (t : Fin q → ℝ) (y : Y) : ‖testValue B t y‖ = 1 := by
  rw [testValue, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

theorem testValue_eq_one {B : Fin q → Set Y} (t : Fin q → ℝ) {y : Y} (hy : y ∉ ⋃ j, B j) :
    testValue B t y = 1 := by
  have h1 : ∀ j, (B j).indicator (1 : Y → ℝ) y = 0 := fun j =>
    Set.indicator_of_notMem (fun h => hy (Set.mem_iUnion.2 ⟨j, h⟩)) _
  simp [testValue, h1]

theorem finite_range_testValue (B : Fin q → Set Y) (t : Fin q → ℝ) :
    (Set.range (testValue B t)).Finite := by
  classical
  let g : Set (Fin q) → ℂ := fun S =>
    Complex.exp (Complex.I * ((∑ j, t j * S.indicator 1 j : ℝ) : ℂ))
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨{j | y ∈ B j}, ?_⟩
  simp only [g, testValue, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]

variable [MeasurableSpace Y]

theorem measurable_testValue {B : Fin q → Set Y} (hB : ∀ j, MeasurableSet (B j)) (t : Fin q → ℝ) :
    Measurable (testValue B t) := by
  refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).const_mul _)
  exact Finset.measurable_fun_sum _ fun j _ => (measurable_one.indicator (hB j)).const_mul _

/-- The product of the factors over the particles is the exponential of the linear combination of
the counts. -/
theorem pointProduct_testValue {B : Fin q → Set Y} (hB : ∀ j, MeasurableSet (B j)) (t : Fin q → ℝ)
    {κ : ℕ∞} {x : ℕ → Y} (hfin : ∀ j, sumDirac κ x (B j) ≠ ∞) :
    pointProduct (testValue B t) (sumDirac κ x) =
      Complex.exp (Complex.I * ((∑ j, t j * (sumDirac κ x (B j)).toReal : ℝ) : ℂ)) := by
  classical
  have hU : sumDirac κ x (⋃ j, B j) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun j _ => hfin j) (measure_iUnion_fintype_le _ _)
  obtain ⟨I, hI⟩ := exists_index_finset (MeasurableSet.iUnion hB) hU
  rw [pointProduct_sumDirac (measurable_testValue hB t) (finite_range_testValue B t)
    (fun m hm => ((hI m).1 hm).1) fun m hm hm' => (hI m).2 ⟨hm, by
      by_contra h1; exact hm' (testValue_eq_one t h1)⟩]
  simp only [testValue]
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_comm]
  congr 3
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  have h1 := (pointCount_sumDirac (κ := κ) (x := x) (hB j) (I := I.filter fun m => x m ∈ B j)
    fun m => by
      rw [Finset.mem_filter, hI]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Set.mem_iUnion.2 ⟨j, h.2⟩⟩, h.2⟩⟩).1
  rw [h1]
  simp [Set.indicator_apply]

end Points

section Gaussian

variable {Z Ξ H : Type*} [MeasurableSpace Z] [MeasurableSpace Ξ] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The vector obtained from `v` by the `n`-step pullback from `R^n z` to `z`. -/
def pullbackVector (R : Z → Z) (U : Z → H ≃ₗᵢ[ℝ] H) (v : H) : ℕ → Z → H
  | 0, _ => v
  | n + 1, z => U z (pullbackVector R U v n (R z))

omit [MeasurableSpace Z] in
theorem norm_pullbackVector (R : Z → Z) (U : Z → H ≃ₗᵢ[ℝ] H) (v : H) (n : ℕ) (z : Z) :
    ‖pullbackVector R U v n z‖ = ‖v‖ := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [pullbackVector, LinearIsometryEquiv.norm_map, ih]

theorem ae_field_fiberIter {ν : Measure Z} [IsProbabilityMeasure ν] {R : Z → Z}
    (hR : MeasurePreserving R ν ν) {ρ : Measure Ξ} {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ} {τ : Z → Ξ → Ξ}
    {U : Z → H ≃ₗᵢ[ℝ] H} (hτ : ∀ᵐ z ∂ν, MeasurePreserving (τ z) ρ ρ)
    (hU : ∀ᵐ z ∂ν, ∀ v : H, (fun ξ => W v (τ z ξ)) =ᵐ[ρ] W (U z v)) :
    ∀ᵐ z ∂ν, ∀ (n : ℕ) (v : H), ∀ᵐ ξ ∂ρ,
      W v (fiberIter R τ n z ξ) = W (pullbackVector R U v n z) ξ := by
  refine ae_all_iff.2 fun n => ?_
  induction n with
  | zero => exact ae_of_all _ fun z v => ae_of_all _ fun ξ => rfl
  | succ n ih =>
    filter_upwards [hR.quasiMeasurePreserving.ae ih, hτ, hU] with z h1 h2 h3 v
    filter_upwards [h2.quasiMeasurePreserving.ae (h1 v), h3 (pullbackVector R U v n (R z))]
      with ξ h4 h5
    exact h4.trans h5

end Gaussian

section Joint

variable {Z Y Ξ : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ξ]

/-- The iterates of the joint maps. -/
theorem jointMap_iterate {R : Z → Z} (hR : Measurable R) {s : Z → Y → Y}
    (hs : Measurable (Function.uncurry s)) (τ : Z → Ξ → Ξ) (n : ℕ) (x : Z × (Measure Y × Ξ)) :
    (jointMap R s τ)^[n] x =
      (R^[n] x.1, (x.2.1.map (fiberIter R s n x.1), fiberIter R τ n x.1 x.2.2)) := by
  induction n generalizing x with
  | zero => exact Prod.ext rfl (Prod.ext (Measure.map_id (μ := x.2.1)).symm rfl)
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    exact Measure.map_map (measurable_fiberIter hR hs n).of_uncurry_left hs.of_uncurry_left

end Joint

end PoissonSuspensions
