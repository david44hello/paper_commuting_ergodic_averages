-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Partition

/-!
# Decay of the averages of the measures of the simultaneous visits
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PoissonSuspensions

variable {W : Type*} [MeasurableSpace W]

/-- If the ratio `S S'⁻¹` has no nonzero invariant vector on the invariant region `L`, then the
averages of the measures of the points that visit `E` under `S^n` and `E'` under `S'^n` tend to
zero, for all `E` and all `E' ⊆ L` of finite measure. -/
theorem tendsto_average_measure_inter {μ : Measure W} [SigmaFinite μ] {S S' : W → W}
    (hS : MeasurePreserving S μ μ) (hS' : MeasurePreserving S' μ μ)
    (hinv : ∃ Q : W → W, Measurable Q ∧ (∀ᵐ p ∂μ, Q (S' p) = p) ∧ (∀ᵐ p ∂μ, S' (Q p) = p))
    (hcomm : ∀ᵐ p ∂μ, S (S' p) = S' (S p)) {L : Set W} (hL : MeasurableSet L)
    (hLS : S ⁻¹' L =ᵐ[μ] L) (hLS' : S' ⁻¹' L =ᵐ[μ] L) (hno : NoInvariantVector μ S S' L)
    {E E' : Set W} (hE : MeasurableSet E) (hE' : MeasurableSet E') (hEL' : E' ⊆ L)
    (hEf : μ E ≠ ∞) (hEf' : μ E' ≠ ∞) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      (μ (S^[n] ⁻¹' E ∩ S'^[n] ⁻¹' E')).toReal) atTop (𝓝 0) := by
  obtain ⟨Q, hQm, hQ1, hQ2⟩ := hinv
  have hQ : MeasurePreserving Q μ μ := measurePreserving_of_ae_inverse hS' hQm hQ1
  have hD : MeasurePreserving (S ∘ Q) μ μ := hS.comp hQ
  set U := koopman hD with hU
  set V := koopman hS with hV
  set V' := koopman hS' with hV'
  set f : Lp ℝ 2 μ := indicatorConstLp 2 hE hEf 1 with hf
  set f' : Lp ℝ 2 μ := indicatorConstLp 2 hE' hEf' 1 with hf'
  -- `V' U = V = U V'`
  have hVU : ∀ g, V' (U g) = V g := by
    intro g
    refine Lp.ext ?_
    filter_upwards [coeFn_koopman hS' (U g), ae_comp_of_measurePreserving hS' (coeFn_koopman hD g),
      coeFn_koopman hS g, hQ1] with p h1 h2 h3 h4
    rw [h1, h2, h3, Function.comp_apply, h4]
  have hUV : ∀ g, U (V' g) = V g := by
    intro g
    refine Lp.ext ?_
    filter_upwards [coeFn_koopman hD (V' g), ae_comp_of_measurePreserving hD (coeFn_koopman hS' g),
      coeFn_koopman hS g, ae_comp_of_measurePreserving hQ hcomm, hQ2] with p h1 h2 h3 h4 h5
    rw [h1, h2, h3, Function.comp_apply, ← h4, h5]
  have hiter : ∀ (n : ℕ) (g : Lp ℝ 2 μ), V'^[n] (U^[n] g) = V^[n] g := by
    intro n g
    have hcom : Function.Commute (V' : Lp ℝ 2 μ → Lp ℝ 2 μ) U := fun g => by rw [hVU, hUV]
    have hcomp : (V' : Lp ℝ 2 μ → Lp ℝ 2 μ) ∘ U = V := funext hVU
    rw [← hcomp, hcom.comp_iterate]
    rfl
  -- the measures of the visits are the coefficients of `U^n`
  have hterm : ∀ n : ℕ, (μ (S^[n] ⁻¹' E ∩ S'^[n] ⁻¹' E')).toReal = ⟪f', U^[n] f⟫ := by
    intro n
    have h1 : (V : Lp ℝ 2 μ → Lp ℝ 2 μ)^[n] f = Lp.compMeasurePreserving S^[n] (hS.iterate n) f :=
      congrFun (Lp.compMeasurePreserving_iterate hS n) f
    have h2 : (V' : Lp ℝ 2 μ → Lp ℝ 2 μ)^[n] = Lp.compMeasurePreserving S'^[n] (hS'.iterate n) :=
      Lp.compMeasurePreserving_iterate hS' n
    have h3 : ⟪f', U^[n] f⟫ = ⟪V'^[n] f', V'^[n] (U^[n] f)⟫ := by
      rw [h2]
      exact ((Lp.compMeasurePreservingₗᵢ ℝ S'^[n] (hS'.iterate n)).inner_map_map f' _).symm
    have hfin : μ (S^[n] ⁻¹' E) ≠ ∞ := by
      rwa [(hS.iterate n).measure_preimage hE.nullMeasurableSet]
    have hfin' : μ (S'^[n] ⁻¹' E') ≠ ∞ := by
      rwa [(hS'.iterate n).measure_preimage hE'.nullMeasurableSet]
    rw [h3, hiter, h1, h2, hf, hf', Lp.indicatorConstLp_compMeasurePreserving,
      Lp.indicatorConstLp_compMeasurePreserving,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ hfin' hfin, Set.inter_comm]
    rfl
  -- the limit is an invariant vector, so it vanishes on `L`
  have hlim : Tendsto (fun N => birkhoffAverage ℝ U _root_.id N (U f)) atTop
      (𝓝 (fixedProj hD (U f))) := tendsto_fixedProj hD (U f)
  set g : Lp ℝ 2 μ := fixedProj hD (U f) with hg
  have hgS : ∀ᵐ p ∂μ, g (S p) = g (S' p) :=
    (comp_ratio_ae_eq_iff (S := S) hS' hQ hQ1 hQ2 g).1
      ((koopman_eq_self_iff hD g).1 (koopman_fixedProj hD _))
  have hgL : ∀ᵐ p ∂μ, p ∈ L → g p = 0 := by
    have hmem : MemLp (fun p => ((L.indicator g p : ℝ) : ℂ)) 2 μ :=
      ((Lp.memLp g).indicator hL.nullMeasurableSet).ofReal
    have hzero := hno _ hmem
      (Eventually.of_forall fun p hp => by simp [Set.indicator_of_notMem hp]) (by
        filter_upwards [hgS, hLS.mem_iff, hLS'.mem_iff] with p h1 h2 h3
        change S p ∈ L ↔ p ∈ L at h2
        change S' p ∈ L ↔ p ∈ L at h3
        simp only [Function.comp_apply]
        by_cases hp : p ∈ L
        · rw [Set.indicator_of_mem (h2.2 hp), Set.indicator_of_mem (h3.2 hp), h1]
        · rw [Set.indicator_of_notMem fun h => hp (h2.1 h),
            Set.indicator_of_notMem fun h => hp (h3.1 h)])
    filter_upwards [hzero] with p hp hpL
    simpa [Set.indicator_of_mem hpL] using hp
  have hinner : ⟪f', g⟫ = 0 := by
    rw [hf', L2.inner_indicatorConstLp_one]
    refine integral_eq_zero_of_ae ?_
    refine (ae_restrict_iff' hE').2 ?_
    filter_upwards [hgL] with p hp hpE
    exact hp (hEL' hpE)
  have hconv := (tendsto_const_nhds (x := f')).inner hlim (𝕜 := ℝ)
  rw [hinner] at hconv
  refine hconv.congr fun N => ?_
  rw [birkhoffAverage, birkhoffSum, inner_smul_right, inner_sum]
  congr 1
  have hshift : ∑ n ∈ Finset.Icc 1 N, (μ (S^[n] ⁻¹' E ∩ S'^[n] ⁻¹' E')).toReal =
      ∑ n ∈ Finset.range N, (μ (S^[n + 1] ⁻¹' E ∩ S'^[n + 1] ⁻¹' E')).toReal := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun n =>
      (μ (S^[n] ⁻¹' E ∩ S'^[n] ⁻¹' E')).toReal) 0 N 1]
    rfl
  rw [hshift]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hterm, Function.iterate_succ_apply]
  rfl

end PoissonSuspensions
