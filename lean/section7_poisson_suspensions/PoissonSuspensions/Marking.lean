-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Fiber
public import PoissonSuspensions.PointProduct
public import PoissonSuspensions.Transfer
public import PoissonSuspensions.Maximal

/-!
# Averaging over independent marks

If a property of marked configurations holds almost surely, then for almost every configuration of
random points it holds for almost all choices of independent marks. Averages of bounded functions
which converge almost surely can therefore be integrated over the marks.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

/-- Dominated convergence for averages: if the averages of `u y` converge for almost every `y` and
the terms are bounded, then the averages of the integrals converge. -/
theorem cesaroConverges_integral {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω}
    [IsProbabilityMeasure γ] {u : Ω → ℕ → ℂ} (hu : ∀ n, AEStronglyMeasurable (fun y => u y n) γ)
    {C : ℝ} (hC : ∀ n, ∀ᵐ y ∂γ, ‖u y n‖ ≤ C) (h : ∀ᵐ y ∂γ, CesaroConverges (u y)) :
    CesaroConverges fun n => ∫ y, u y n ∂γ := by
  classical
  have hC0 : ∀ᵐ y ∂γ, ∀ n, ‖u y n‖ ≤ C := ae_all_iff.2 hC
  let L : Ω → ℂ := fun y => if hy : CesaroConverges (u y) then hy.choose else 0
  have hL : ∀ᵐ y ∂γ, Tendsto (average (u y)) atTop (𝓝 (L y)) := by
    filter_upwards [h] with y hy
    simp only [L, dif_pos hy]
    exact hy.choose_spec
  refine ⟨∫ y, L y ∂γ, ?_⟩
  have hint : ∀ n, Integrable (fun y => u y n) γ := fun n =>
    Integrable.of_bound (hu n) C (hC n)
  have hav : ∀ N, average (fun n => ∫ y, u y n ∂γ) N = ∫ y, average (u y) N ∂γ := by
    intro N
    simp only [average]
    rw [integral_const_mul, integral_finsetSum _ fun n _ => hint n]
  have hmeas : ∀ N, AEStronglyMeasurable (fun y => average (u y) N) γ := by
    intro N
    simp only [average]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun n _ => hu n).const_mul _
  have hbd : ∀ N, ∀ᵐ y ∂γ, ‖average (u y) N‖ ≤ |C| := by
    intro N
    filter_upwards [hC0] with y hy
    simp only [average]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ n ∈ Finset.Icc 1 N, u y n‖ ≤ N * |C| := by
      refine (norm_sum_le_of_le _ fun n _ => (hy n).trans (le_abs_self C)).trans ?_
      simp
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, u y n‖ ≤ (N : ℝ)⁻¹ * (N * |C|) := by gcongr
      _ = |C| := by field_simp
  have := tendsto_integral_of_dominated_convergence (fun _ => |C|) hmeas
    (integrable_const _) hbd hL
  refine this.congr fun N => (hav N).symm

section Uniform

variable (C : Type*) [Fintype C] [Nonempty C] [MeasurableSpace C] [MeasurableSingletonClass C]

/-- The uniform probability measure on a finite set of marks. -/
noncomputable def uniformMark : Measure C := (Fintype.card C : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (uniformMark C) := by
  refine ⟨?_⟩
  have h1 : (Measure.count : Measure C) Set.univ = (Fintype.card C : ℝ≥0∞) := by
    rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ]
  rw [uniformMark, Measure.smul_apply, h1, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

variable {C}

omit [Nonempty C] in
theorem integral_uniformMark (φ : C → ℂ) :
    ∫ c, φ c ∂(uniformMark C) = (Fintype.card C : ℂ)⁻¹ * ∑ c, φ c := by
  rw [uniformMark, integral_smul_measure, integral_count]
  simp [Complex.real_smul]

end Uniform

section Points

variable {Y C : Type*} [MeasurableSpace Y] [MeasurableSpace C] {lam : Measure Y} [SigmaFinite lam]
  {P : Measure (Measure Y)}

/-- Transfer between marked configurations and random points with independent marks. Let `A` be a
property of marked configurations which holds almost surely. Suppose that for a configuration of
points the validity of `A` for almost all marks implies the property `B` of the configuration
without marks. Then `B` holds almost surely. -/
theorem IsPoissonLaw.ae_of_ae_marks [Nonempty Y] (hP : IsPoissonLaw lam P) {γ : Measure C}
    [IsProbabilityMeasure γ] {P' : Measure (Measure (Y × C))}
    (hP' : IsPoissonLaw (lam.prod γ) P') {A : Measure (Y × C) → Prop} (hA : ∀ᵐ ω ∂P', A ω)
    {G : Measure Y → Prop} (hG : ∀ᵐ ω ∂P, G ω) {B : Measure Y → Prop}
    (hB : MeasurableSet {ω | B ω})
    (h : ∀ (κ : ℕ∞) (x : ℕ → Y), G (sumDirac κ x) →
      (∀ᵐ c ∂(Measure.infinitePi fun _ : ℕ => γ), A (sumDirac κ fun n => (x n, c n))) →
        B (sumDirac κ x)) :
    ∀ᵐ ω ∂P, B ω := by
  obtain ⟨Ω, mΩ, P₀, κ, x, hP₀, hκ, hx, h1, h2⟩ := hP.exists_points γ hP'
  have h3 := Measure.ae_ae_of_ae_prod (h2.quasiMeasurePreserving.ae hA)
  have h4 := h1.quasiMeasurePreserving.ae hG
  rw [← h1.map_eq, ae_map_iff h1.measurable.aemeasurable hB]
  filter_upwards [h3, h4] with w hw hw'
  exact h (κ w) (fun n => x n w) hw' hw

/-- The count of a set of finite intensity is almost surely a natural number. -/
theorem IsPoissonLaw.ae_eq_pointCount (hP : IsPoissonLaw lam P) {B : Set Y}
    (hB : MeasurableSet B) (hfin : lam B ≠ ∞) : ∀ᵐ ω ∂P, ω B = (pointCount ω B : ℝ≥0∞) := by
  obtain ⟨Ω, mΩ, P₀, η, hη⟩ := exists_isPoissonProcess lam
  have h1 : P₀.map η = P := (isPoissonLaw_map hη).eq hP
  have hms : MeasurableSet {ω : Measure Y | ω B = (pointCount ω B : ℝ≥0∞)} :=
    measurableSet_eq_fun (Measure.measurable_coe hB)
      ((measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (measurable_pointCount hB))
  rw [← h1, ae_map_iff hη.measurable.aemeasurable hms]
  filter_upwards [hη.ae_apply_lt_top hB hfin] with w hw
  rcases hη.isPointProcess.apply_eq_top_or_natCast hB w with h2 | ⟨n, hn⟩
  · exact absurd h2 hw.ne
  · simp only [pointCount, hn, ENNReal.toReal_natCast, Nat.floor_natCast]

end Points

end PoissonSuspensions
