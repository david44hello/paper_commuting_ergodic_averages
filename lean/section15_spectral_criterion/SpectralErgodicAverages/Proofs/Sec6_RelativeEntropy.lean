-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs
public import SpectralErgodicAverages.Proofs.Sec2_Selection

@[expose] public section

/-!
# Section 6: A projection by relative entropy (Theorem 7 / `thm:entropy`)

Proves Theorem 7 without any periodicity assumption:
With `p_i = E_μ[f_i | Π_i]` and `d_i = f_i - p_i`:
1. `A_N(f) - A_N(p) - A_N(d) → 0` a.e.
2. Each mixed term (having at least one `p_j` and at least one `d_i`) tends to `0` a.e. separately.
3. In particular, if `Π_i = W_i` (a.e.) and `f_j` is `Π_j`-measurable (a.e.) for some `j ≠ i`,
   then `A_N(f)` converges a.e. for arbitrary other bounded measurable inputs.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace SpectralErgodicAverages

section Elementary

private lemma log_one_add_lower_safe {z : ℝ} (hz : |z| ≤ 1 / 2) :
    z - 2 * z ^ 2 ≤ Real.log (1 + z) := by
  have hz₁ := (abs_le.mp hz).1
  have hp : 0 < 1 + z := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have haux : (1 + z)⁻¹ ≤ 1 - (z - 2 * z ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 + 2 * z by linarith)]
  linarith

private lemma log_prod_lower {ι : Type} (s : Finset ι) (z : ι → ℝ)
    (D : ℝ) (hz : ∀ i ∈ s, |z i| ≤ 1 / 2)
    (hD : ∀ i ∈ s, 2 * z i ^ 2 ≤ D) :
    0 < ∏ i ∈ s, (1 + z i) ∧
      (∑ i ∈ s, (z i - D)) ≤ Real.log (∏ i ∈ s, (1 + z i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hza := hz a (Finset.mem_insert_self _ _)
    have hDa := hD a (Finset.mem_insert_self _ _)
    have hpa : 0 < 1 + z a := by
      linarith [(abs_le.mp hza).1]
    obtain ⟨hps, hls⟩ := ih
      (fun i hi => hz i (Finset.mem_insert_of_mem hi))
      (fun i hi => hD i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨mul_pos hpa hps, ?_⟩
    rw [Real.log_mul hpa.ne' hps.ne']
    exact add_le_add
      ((sub_le_sub_left hDa _).trans (log_one_add_lower_safe hza)) hls

private lemma gibbs_atom {q L D : ℝ} (hq : 0 < q) (hL : 0 < L)
    (hD : D ≤ Real.log L) :
    D + Real.log q ≤ q * L - 1 := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hq hL)
  rw [Real.log_mul hq.ne' hL.ne'] at h
  linarith

private lemma gibbs_indicator {q L D p : ℝ} (hq : 0 < q) (hL : 0 < L)
    (hD : D ≤ Real.log L) (hp : p = 0 ∨ p = 1) :
    p * (D + Real.log q) ≤ q * L - p := by
  rcases hp with rfl | rfl
  · simpa using (mul_pos hq hL).le
  · simpa using gibbs_atom hq hL hD

private lemma negMulLog_regularized {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) :
    -(q * Real.log (q + δ)) ≤ Real.negMulLog q := by
  rcases hq.eq_or_lt with hq | hq
  · subst q
    simp [Real.negMulLog]
  · have hlog := Real.log_le_log hq (show q ≤ q + δ by linarith)
    have hmul := mul_le_mul_of_nonneg_left hlog hq.le
    unfold Real.negMulLog
    nlinarith

private lemma entropy_rate_forces_zero {c B : ℝ} (hB : 0 < B)
    (hc : |c| ≤ B) (E : ℕ → ℝ)
    (hE : Tendsto (fun H : ℕ => (H : ℝ)⁻¹ * E H) atTop (𝓝 0))
    (hbound : ∀ t : ℝ, |t| * B ≤ 1 / 2 →
      ∀ H : ℕ, (H : ℝ) * (t * c - 2 * (t * B) ^ 2) ≤ E H) :
    c = 0 := by
  let t := c / (4 * B ^ 2)
  have ht : |t| * B ≤ 1 / 2 := by
    dsimp [t]
    rw [abs_div, abs_of_pos (show 0 < 4 * B ^ 2 by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * B ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_right hc hB.le, sq_nonneg B]
  have hle : t * c - 2 * (t * B) ^ 2 ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hE
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with H hH
    have hHr : 0 < (H : ℝ) := by exact_mod_cast hH
    rw [← div_eq_inv_mul, le_div_iff₀ hHr, mul_comm]
    exact hbound t ht H
  have heq : t * c - 2 * (t * B) ^ 2 = c ^ 2 / (8 * B ^ 2) := by
    dsimp [t]
    field_simp
    ring
  rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * B ^ 2)] at hle
  nlinarith [sq_nonneg c]

end Elementary

section BoundedFunctions

private def RealBounded {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

private lemma realBounded_const {Ω : Type} [MeasurableSpace Ω] (c : ℝ) :
    RealBounded (fun _ : Ω => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

private lemma realBounded_mul {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : RealBounded f) (hg : RealBounded g) :
    RealBounded (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

private lemma realBounded_add {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : RealBounded f) (hg : RealBounded g) :
    RealBounded (fun x => f x + g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.add hg.1, C + D, fun x =>
    (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

private lemma realBounded_sub {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : RealBounded f) (hg : RealBounded g) :
    RealBounded (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C + D, fun x =>
    (abs_sub _ _).trans (add_le_add (hC x) (hD x))⟩

private lemma realBounded_comp {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {f : X → ℝ} {T : Ω → X} (hf : RealBounded f) (hT : Measurable T) :
    RealBounded (fun x => f (T x)) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.comp hT, C, fun x => hC (T x)⟩

private lemma realBounded_prod {Ω ι : Type} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, RealBounded (f i)) :
    RealBounded (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (realBounded_const (Ω := Ω) 1)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact realBounded_mul (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma realBounded_sum {Ω ι : Type} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, RealBounded (f i)) :
    RealBounded (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (realBounded_const (Ω := Ω) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact realBounded_add (hf a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma realBounded_memLp_two {Ω : Type} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : RealBounded f) :
    MemLp f 2 ν := by
  obtain ⟨C, hC⟩ := hf.2
  exact MemLp.of_bound hf.1.aestronglyMeasurable C
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

private lemma realBounded_integrable {Ω : Type} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → ℝ} (hf : RealBounded f) :
    Integrable f ν :=
  (realBounded_memLp_two hf).integrable one_le_two

private lemma realBounded_complex {Ω : Type} [MeasurableSpace Ω]
    {f : Ω → ℝ} (hf : RealBounded f) :
    IsBoundedMeasurable (fun x => (f x : ℂ)) := by
  obtain ⟨C, hC⟩ := hf.2
  refine ⟨Complex.continuous_ofReal.measurable.comp hf.1, C, fun x => ?_⟩
  simpa using hC x

private lemma complexBounded_sub {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℂ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C + D, fun x =>
    (norm_sub_le _ _).trans (add_le_add (hC x) (hD x))⟩

private lemma integral_comp_preserving {Ω X : Type}
    [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure Ω} {μ : Measure X} {T : Ω → X}
    (hT : MeasurePreserving T ν μ) {f : X → ℝ} (hf : Measurable f) :
    (∫ x, f (T x) ∂ν) = ∫ x, f x ∂μ := by
  rw [← integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable,
    hT.map_eq]

private lemma realBounded_integral_abs {Ω : Type} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {C : ℝ} (hf : RealBounded f) (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂ν| ≤ C := by
  calc
    |∫ x, f x ∂ν| = ‖∫ x, f x ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, C ∂ν := integral_mono
      (realBounded_integrable hf).norm (integrable_const C)
      (fun x => by simpa [Real.norm_eq_abs] using hC x)
    _ = C := by simp

end BoundedFunctions

section ConditionalExpectation

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma centered_condExp {f : X → ℂ} (hf : Integrable f μ)
    (m : SubSigmaAlgebra X) :
    μ[(fun x => f x - μ[f | m.ms] x) | m.ms] =ᵐ[μ] 0 := by
  have hp : Integrable (μ[f | m.ms]) μ := integrable_condExp
  have hm : StronglyMeasurable[m.ms] (μ[f | m.ms]) :=
    stronglyMeasurable_condExp
  have hfix : μ[μ[f | m.ms] | m.ms] = μ[f | m.ms] :=
    condExp_of_stronglyMeasurable m.le hm hp
  have hsub : μ[(fun x => f x - μ[f | m.ms] x) | m.ms] =ᵐ[μ]
      μ[f | m.ms] - μ[μ[f | m.ms] | m.ms] :=
    condExp_sub (m := m.ms) hf hp
  filter_upwards [hsub] with x hx
  simpa [Pi.sub_apply, hfix] using hx

private lemma centered_smaller {f : X → ℂ}
    {m M : SubSigmaAlgebra X} (hle : m.ms ≤ M.ms)
    (hf : μ[f | M.ms] =ᵐ[μ] 0) :
    μ[f | m.ms] =ᵐ[μ] 0 := by
  have ht := condExp_condExp_of_le (μ := μ) (f := f) hle M.le
  have hz : μ[μ[f | M.ms] | m.ms] =ᵐ[μ] μ[(0 : X → ℂ) | m.ms] :=
    condExp_congr_ae hf
  exact ht.symm.trans (hz.trans (by simp))

private lemma bounded_condExp_version {f : X → ℂ} (hf : IsBoundedMeasurable f)
    (m : SubSigmaAlgebra X) :
    ∃ g : X → ℂ, IsBoundedMeasurable g ∧ Measurable[m.ms] g ∧
      g =ᵐ[μ] μ[f | m.ms] := by
  obtain ⟨C, hC⟩ := hf.2
  let p := μ[f | m.ms]
  have hp : Measurable[m.ms] p := stronglyMeasurable_condExp.measurable
  have hbound : ∀ᵐ x ∂μ, ‖p x‖ ≤ |C| := by
    have hnorm : ∀ᵐ x ∂μ, ‖μ[f | m.ms] x‖ ≤
        μ[(fun y => ‖f y‖) | m.ms] x := norm_condExp_le f
    have hmono : μ[(fun y => ‖f y‖) | m.ms] ≤ᵐ[μ]
        μ[(fun _ : X => |C|) | m.ms] :=
      condExp_mono hf.integrable.norm (integrable_const _)
        (Eventually.of_forall fun x => (hC x).trans (le_abs_self _))
    have hconst : μ[(fun _ : X => |C|) | m.ms] = (fun _ : X => |C|) :=
      condExp_of_stronglyMeasurable m.le stronglyMeasurable_const (integrable_const _)
    filter_upwards [hnorm, hmono] with x hx hy
    rw [hconst] at hy
    exact hx.trans hy
  let s : Set X := {x | ‖p x‖ ≤ |C|}
  have hs : MeasurableSet[m.ms] s :=
    (continuous_norm.measurable.comp hp) measurableSet_Iic
  let g : X → ℂ := s.indicator p
  have hg : Measurable[m.ms] g := hp.indicator hs
  refine ⟨g, ⟨hg.mono m.le le_rfl, |C|, fun x => ?_⟩, hg, ?_⟩
  · by_cases hx : x ∈ s
    · rw [show g x = p x from Set.indicator_of_mem hx p]
      exact hx
    · rw [show g x = 0 from Set.indicator_of_notMem hx p, norm_zero]
      exact abs_nonneg _
  · filter_upwards [hbound] with x hx
    exact Set.indicator_of_mem (show x ∈ s from hx) p

private lemma finset_sum_indicator_sm {Y : Type} {m : MeasurableSpace Y}
    (s : Finset ℂ) (t : ℂ → Set Y) (ht : ∀ c ∈ s, MeasurableSet[m] (t c)) :
    StronglyMeasurable[m] (fun x => ∑ c ∈ s, (t c).indicator (fun _ => c) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (stronglyMeasurable_const (b := (0 : ℂ)))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (stronglyMeasurable_const.indicator (ht a (Finset.mem_insert_self _ _))).add
      (ih (fun c hc => ht c (Finset.mem_insert_of_mem hc)))

open Classical in
private lemma stronglyMeasurable_limUnder_complex {Y : Type} {m : MeasurableSpace Y}
    (f : ℕ → Y → ℂ) (hf : ∀ n, StronglyMeasurable[m] (f n)) :
    StronglyMeasurable[m] (fun x => if CauchySeq (fun n => f n x)
      then limUnder atTop (fun n => f n x) else 0) := by
  let S : Set Y := {x | CauchySeq (fun n => f n x)}
  have hS : MeasurableSet[m] S := by
    have heq : S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m₁ : ℕ, ⋂ (_ : N ≤ m₁), ⋂ m₂ : ℕ, ⋂ (_ : N ≤ m₂),
        {x : Y | dist (f m₁ x) (f m₂ x) < 1 / ((k : ℝ) + 1)} := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Metric.cauchySeq_iff]
      constructor
      · intro hx k
        obtain ⟨N, hN⟩ := hx (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨N, fun m₁ hm₁ m₂ hm₂ => hN m₁ hm₁ m₂ hm₂⟩
      · intro hx ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := hx k
        exact ⟨N, fun m₁ hm₁ m₂ hm₂ => (hN m₁ hm₁ m₂ hm₂).trans hk⟩
    rw [heq]
    refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
      MeasurableSet.iInter fun m₁ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iInter fun m₂ => MeasurableSet.iInter fun _ => ?_
    have hdist : Measurable[m] (fun x => dist (f m₁ x) (f m₂ x)) :=
      continuous_dist.measurable.comp ((hf m₁).measurable.prodMk (hf m₂).measurable)
    exact hdist measurableSet_Iio
  let f' : ℕ → Y → ℂ := fun n => S.indicator (f n)
  have hf' : ∀ n, StronglyMeasurable[m] (f' n) := fun n => (hf n).indicator hS
  refine stronglyMeasurable_of_tendsto atTop hf' (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases hx : x ∈ S
  · have hconv : ∃ L, Tendsto (fun n => f n x) atTop (𝓝 L) :=
      cauchySeq_tendsto_of_complete hx
    obtain ⟨L, hL⟩ := hconv
    have hlim : limUnder atTop (fun n => f n x) = L := hL.limUnder_eq
    simpa [f', Set.indicator_of_mem hx, show CauchySeq (fun n => f n x) from hx, hlim] using hL
  · simp [f', Set.indicator_of_notMem hx, show ¬CauchySeq (fun n => f n x) from hx]

private lemma simpleFunc_ae_of_AELe {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
    {m M : SubSigmaAlgebra Y} (hle : m.AELe ν M) (sf : @SimpleFunc Y m.ms ℂ) :
    ∃ hfun : Y → ℂ, StronglyMeasurable[M.ms] hfun ∧ (sf : Y → ℂ) =ᵐ[ν] hfun := by
  classical
  let s : Finset ℂ := @SimpleFunc.range Y ℂ m.ms sf
  have hmeas_pre : ∀ c ∈ s, MeasurableSet[m.ms] (sf ⁻¹' {c}) :=
    fun c _ => @SimpleFunc.measurableSet_fiber Y ℂ m.ms sf c
  have hex : ∀ c : ℂ, ∃ t : Set Y, MeasurableSet[M.ms] t ∧ (sf ⁻¹' {c}) =ᵐ[ν] t := by
    intro c
    by_cases hc : c ∈ s
    · exact hle (sf ⁻¹' {c}) (hmeas_pre c hc)
    · refine ⟨∅, @MeasurableSet.empty Y M.ms, ?_⟩
      have hempty : sf ⁻¹' {c} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        exact fun h => hc (h ▸ @SimpleFunc.mem_range_self Y ℂ m.ms sf x)
      rw [hempty]
  choose t ht hst using hex
  let hfun : Y → ℂ := fun x => ∑ c ∈ s, (t c).indicator (fun _ => c) x
  have hhfun_sm : StronglyMeasurable[M.ms] hfun :=
    finset_sum_indicator_sm s t (fun c _ => ht c)
  have hae : (sf : Y → ℂ) =ᵐ[ν] hfun := by
    have hall : ∀ᵐ x ∂ν, ∀ c ∈ (s : Set ℂ), (x ∈ sf ⁻¹' {c} ↔ x ∈ t c) := by
      rw [ae_ball_iff s.countable_toSet]
      intro c _
      filter_upwards [hst c] with x hx
      exact hx
    filter_upwards [hall] with x hx
    have hmem : sf x ∈ s := @SimpleFunc.mem_range_self Y ℂ m.ms sf x
    dsimp [hfun]
    rw [Finset.sum_eq_single (sf x)]
    · have hxt : x ∈ t (sf x) := (hx (sf x) hmem).mp rfl
      simp [hxt]
    · intro c hc hne
      have hxt : x ∉ t c := fun h => hne ((hx c hc).mpr h).symm
      simp [hxt]
    · intro hnot
      exact (hnot hmem).elim
  exact ⟨hfun, hhfun_sm, hae⟩

omit [IsProbabilityMeasure μ] in
private lemma aestronglyMeasurable_of_AELe {m M : SubSigmaAlgebra X}
    (hle : m.AELe μ M) {g : X → ℂ} (hgm : Measurable[m.ms] g) :
    AEStronglyMeasurable[M.ms] g μ := by
  classical
  have hsm : StronglyMeasurable[m.ms] g := hgm.stronglyMeasurable
  choose hfun hhfun hae using fun n => simpleFunc_ae_of_AELe hle (hsm.approx n)
  refine ⟨fun x => if CauchySeq (fun n => hfun n x)
      then limUnder atTop (fun n => hfun n x) else 0,
    stronglyMeasurable_limUnder_complex hfun hhfun, ?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, (hsm.approx n : X → ℂ) x = hfun n x :=
    ae_all_iff.mpr hae
  filter_upwards [hall] with x hx
  have htend : Tendsto (fun n => hfun n x) atTop (𝓝 (g x)) :=
    (StronglyMeasurable.tendsto_approx hsm x).congr hx
  have hcauchy : CauchySeq (fun n => hfun n x) := htend.cauchySeq
  simp [hcauchy, htend.limUnder_eq]

private lemma clm_comp_condExp
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m : SubSigmaAlgebra X) (L : E →L[ℝ] F) {f : X → E} (hf : Integrable f μ) :
    (fun x => L (μ[f | m.ms] x)) =ᵐ[μ] μ[(fun x => L (f x)) | m.ms] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq m.le (L.integrable_comp hf)
    (fun _ _ _ => (L.integrable_comp integrable_condExp).integrableOn) ?_
    (L.continuous.comp_stronglyMeasurable stronglyMeasurable_condExp).aestronglyMeasurable
  intro s hs _
  rw [L.integral_comp_comm integrable_condExp.integrableOn,
    L.integral_comp_comm hf.integrableOn,
    setIntegral_condExp m.le hf hs]

private lemma condExp_fixed_of_AELe {m M : SubSigmaAlgebra X}
    (hle : m.AELe μ M) {g : X → ℂ}
    (hg : IsBoundedMeasurable g) (hgm : Measurable[m.ms] g) :
    g =ᵐ[μ] μ[g | M.ms] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq M.le hg.integrable
    (fun _ _ _ => hg.integrable.integrableOn)
    (fun _ _ _ => rfl)
    (aestronglyMeasurable_of_AELe hle hgm)

private lemma test_zero_of_setIntegral_zero
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (m : SubSigmaAlgebra Ω) {f g : Ω → ℝ}
    (hf : RealBounded f) (hg : RealBounded g) (hgm : Measurable[m.ms] g)
    (hz : ∀ s : Set Ω, MeasurableSet[m.ms] s → (∫ x in s, f x ∂ν) = 0) :
    (∫ x, g x * f x ∂ν) = 0 := by
  have hf' : Integrable f ν := realBounded_integrable hf
  have hce : (0 : Ω → ℝ) =ᵐ[ν] ν[f | m.ms] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq m.le hf'
    · intro _ _ _
      exact (integrable_zero _ _ _).integrableOn
    · intro s hs _
      simp [hz s hs]
    · exact stronglyMeasurable_const.aestronglyMeasurable
  have hgf : Integrable (fun x => g x * f x) ν :=
    realBounded_integrable (realBounded_mul hg hf)
  have hp : ν[(fun x => g x * f x) | m.ms] =ᵐ[ν] fun x => g x * ν[f | m.ms] x :=
    condExp_mul_of_stronglyMeasurable_left hgm.stronglyMeasurable hgf hf'
  calc
    (∫ x, g x * f x ∂ν) = ∫ x, ν[(fun y => g y * f y) | m.ms] x ∂ν :=
      (integral_condExp m.le).symm
    _ = ∫ _ : Ω, (0 : ℝ) ∂ν := integral_congr_ae (by
      filter_upwards [hp, hce] with x hx hy
      rw [hx, ← hy]
      simp)
    _ = 0 := by simp

end ConditionalExpectation

section EntropyEstimate

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {ν : Measure Ω} {μ : Measure X} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

private lemma negMulLog_abs_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.negMulLog t| ≤ 1 := by
  have hnn : 0 ≤ Real.negMulLog t := Real.negMulLog_nonneg ht0 ht1
  rw [abs_of_nonneg hnn]
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [Real.negMulLog]
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
    rw [Real.log_inv] at hlog
    have hmul : t * (-Real.log t) ≤ t * (t⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hlog ht_pos.le
    rw [mul_sub, mul_inv_cancel₀ ht_pos.ne', mul_one] at hmul
    unfold Real.negMulLog
    linarith

private lemma entropy_atom_estimate
    {π : Ω → X} (hπ : MeasurePreserving π ν μ)
    (m : SubSigmaAlgebra X) (A : Set X) (hA : MeasurableSet A)
    (D L : Ω → ℝ) (hD : RealBounded D) (hL : RealBounded L)
    (hpos : ∀ y, 0 < L y) (hlog : ∀ y, D y ≤ Real.log (L y))
    (hmean : ∀ w : X → ℝ, RealBounded w → Measurable[m.ms] w →
      (∫ y, w (π y) * L y ∂ν) = ∫ x, w x ∂μ) :
    let p := A.indicator (fun _ : X => (1 : ℝ))
    let q := μ[p | m.ms]
    Integrable (fun x => Real.negMulLog (q x)) μ ∧
      (∫ y, p (π y) * D y ∂ν) ≤ ∫ x, Real.negMulLog (q x) ∂μ := by
  intro p q
  have hp_bd : RealBounded p := by
    refine ⟨measurable_const.indicator hA, 1, fun x => ?_⟩
    by_cases hx : x ∈ A <;> simp [p, hx]
  have hp_int : Integrable p μ := realBounded_integrable hp_bd
  have hq_meas : Measurable[m.ms] q := stronglyMeasurable_condExp.measurable
  have hq0 : ∀ᵐ x ∂μ, 0 ≤ q x :=
    condExp_nonneg (Eventually.of_forall fun x =>
      show (0 : ℝ) ≤ p x by by_cases hx : x ∈ A <;> simp [p, hx])
  have hq1 : ∀ᵐ x ∂μ, q x ≤ 1 := by
    have hmono : q ≤ᵐ[μ] μ[(fun _ : X => (1 : ℝ)) | m.ms] :=
      condExp_mono hp_int (integrable_const 1)
        (Eventually.of_forall fun x => by
          by_cases hx : x ∈ A <;> simp [p, hx])
    have hconst : μ[(fun _ : X => (1 : ℝ)) | m.ms] = (fun _ : X => (1 : ℝ)) :=
      condExp_of_stronglyMeasurable m.le stronglyMeasurable_const (integrable_const 1)
    filter_upwards [hmono] with x hx
    rwa [hconst] at hx
  let q' : X → ℝ := fun x => max 0 (min 1 (q x))
  have hq'_meas : Measurable[m.ms] q' :=
    measurable_const.max (measurable_const.min hq_meas)
  have hq'_0 : ∀ x, 0 ≤ q' x := fun x => le_max_left _ _
  have hq'_1 : ∀ x, q' x ≤ 1 := fun x => max_le (by norm_num) (min_le_left _ _)
  have hq'_ae : q' =ᵐ[μ] q := by
    filter_upwards [hq0, hq1] with x hx0 hx1
    simp [q', min_eq_right hx1, max_eq_right hx0]
  have hq'_bd : RealBounded q' :=
    ⟨hq'_meas.mono m.le le_rfl, 1, fun x => by
      rw [abs_of_nonneg (hq'_0 x)]
      exact hq'_1 x⟩
  have hneg_int : Integrable (fun x => Real.negMulLog (q x)) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_negMulLog.measurable.comp (hq_meas.mono m.le le_rfl)).aestronglyMeasurable ?_
    filter_upwards [hq0, hq1] with x hx0 hx1
    simpa [Real.norm_eq_abs] using negMulLog_abs_le_one hx0 hx1
  refine ⟨hneg_int, ?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  let w : X → ℝ := fun x => q' x + δ
  have hw_meas : Measurable[m.ms] w := hq'_meas.add measurable_const
  have hw_bd : RealBounded w := realBounded_add hq'_bd (realBounded_const δ)
  have hw_pos : ∀ x, 0 < w x := fun x => by dsimp [w]; linarith [hq'_0 x]
  let lw : X → ℝ := fun x => Real.log (w x)
  have hlw_meas : Measurable[m.ms] lw := Real.measurable_log.comp hw_meas
  have hlw_bd : RealBounded lw := by
    refine ⟨hlw_meas.mono m.le le_rfl, max |Real.log δ| |Real.log (1 + δ)|, fun x => ?_⟩
    have h1 : Real.log δ ≤ Real.log (w x) :=
      Real.log_le_log hδ (by dsimp [w]; linarith [hq'_0 x])
    have h2 : Real.log (w x) ≤ Real.log (1 + δ) :=
      Real.log_le_log (hw_pos x) (by dsimp [w]; linarith [hq'_1 x])
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (1 + δ)|]
    · linarith [le_abs_self (Real.log (1 + δ)), le_max_right |Real.log δ| |Real.log (1 + δ)|]
  have hpt : ∀ y : Ω,
      p (π y) * D y + p (π y) * lw (π y) ≤ w (π y) * L y - p (π y) := by
    intro y
    have hp01 : p (π y) = 0 ∨ p (π y) = 1 := by
      by_cases hy : π y ∈ A
      · right; simp [p, hy]
      · left; simp [p, hy]
    have hg := gibbs_indicator (hw_pos (π y)) (hpos y) (hlog y) hp01
    linarith
  have h_int_pD : Integrable (fun y => p (π y) * D y) ν :=
    realBounded_integrable (realBounded_mul (realBounded_comp hp_bd hπ.measurable) hD)
  have h_int_plw : Integrable (fun y => p (π y) * lw (π y)) ν :=
    realBounded_integrable (realBounded_mul (realBounded_comp hp_bd hπ.measurable)
      (realBounded_comp hlw_bd hπ.measurable))
  have h_int_wL : Integrable (fun y => w (π y) * L y) ν :=
    realBounded_integrable (realBounded_mul (realBounded_comp hw_bd hπ.measurable) hL)
  have h_int_pπ : Integrable (fun y => p (π y)) ν :=
    realBounded_integrable (realBounded_comp hp_bd hπ.measurable)
  have hineq :
      (∫ y, p (π y) * D y ∂ν) + (∫ y, p (π y) * lw (π y) ∂ν) ≤
        (∫ y, w (π y) * L y ∂ν) - (∫ y, p (π y) ∂ν) := by
    rw [← integral_add h_int_pD h_int_plw, ← integral_sub h_int_wL h_int_pπ]
    exact integral_mono (h_int_pD.add h_int_plw) (h_int_wL.sub h_int_pπ) hpt
  have hplw_eq : (∫ y, p (π y) * lw (π y) ∂ν) = ∫ x, q' x * lw x ∂μ := by
    rw [integral_comp_preserving hπ (f := fun x => p x * lw x) (hp_bd.1.mul hlw_bd.1)]
    have hmul_int : Integrable (fun x => lw x * p x) μ :=
      realBounded_integrable (realBounded_mul hlw_bd hp_bd)
    have hce_mul : μ[(fun x => lw x * p x) | m.ms] =ᵐ[μ] fun x => lw x * q x :=
      condExp_mul_of_stronglyMeasurable_left hlw_meas.stronglyMeasurable hmul_int hp_int
    calc
      (∫ x, p x * lw x ∂μ) = ∫ x, lw x * p x ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
      _ = ∫ x, μ[(fun y => lw y * p y) | m.ms] x ∂μ := (integral_condExp m.le).symm
      _ = ∫ x, q' x * lw x ∂μ := integral_congr_ae (by
        filter_upwards [hce_mul, hq'_ae] with x hx hy
        rw [hx, hy, mul_comm])
  have hrhs_eq : (∫ y, w (π y) * L y ∂ν) - (∫ y, p (π y) ∂ν) = δ := by
    rw [hmean w hw_bd hw_meas, integral_comp_preserving hπ hp_bd.1]
    have hw_int : (∫ x, w x ∂μ) = (∫ x, q' x ∂μ) + δ := by
      dsimp [w]
      rw [integral_add (realBounded_integrable hq'_bd) (integrable_const δ)]
      simp
    have hq'_int : (∫ x, q' x ∂μ) = ∫ x, p x ∂μ := by
      rw [integral_congr_ae hq'_ae]
      exact integral_condExp m.le
    linarith
  have hreg : (∫ x, -(q' x * lw x) ∂μ) ≤ ∫ x, Real.negMulLog (q x) ∂μ := by
    have hq'neg_int : Integrable (fun x => Real.negMulLog (q' x)) μ :=
      hneg_int.congr (by filter_upwards [hq'_ae] with x hx; rw [hx])
    calc
      (∫ x, -(q' x * lw x) ∂μ) ≤ ∫ x, Real.negMulLog (q' x) ∂μ :=
        integral_mono (realBounded_integrable (realBounded_mul hq'_bd hlw_bd)).neg hq'neg_int
          (fun x => negMulLog_regularized (hq'_0 x) hδ)
      _ = ∫ x, Real.negMulLog (q x) ∂μ :=
        integral_congr_ae (by filter_upwards [hq'_ae] with x hx; rw [hx])
  have hneg_pull : (∫ x, -(q' x * lw x) ∂μ) = -(∫ x, q' x * lw x ∂μ) := integral_neg _
  rw [hplw_eq, hrhs_eq] at hineq
  linarith

omit [IsProbabilityMeasure μ] in
private lemma likelihood_mean
    {π : Ω → X} (hπ : MeasurePreserving π ν μ)
    (m : SubSigmaAlgebra X) {ι : Type} (s : Finset ι)
    (Z : ι → Ω → ℝ) (hZ : ∀ n, RealBounded (Z n))
    (hmom : ∀ r : Finset ι, r.Nonempty → ∀ w : X → ℝ,
      RealBounded w → Measurable[m.ms] w →
      (∫ y, w (π y) * ∏ n ∈ r, Z n y ∂ν) = 0)
    (w : X → ℝ) (hw : RealBounded w) (hwm : Measurable[m.ms] w) :
    (∫ y, w (π y) * ∏ n ∈ s, (1 + Z n y) ∂ν) = ∫ x, w x ∂μ := by
  classical
  have heq (y : Ω) :
      w (π y) * ∏ n ∈ s, (1 + Z n y) =
        ∑ r ∈ s.powerset, w (π y) * ∏ n ∈ r, Z n y := by
    rw [show (∏ n ∈ s, (1 + Z n y)) = ∏ n ∈ s, (Z n y + 1) from
      Finset.prod_congr rfl (fun _ _ => add_comm _ _)]
    rw [Finset.prod_add, Finset.mul_sum]
    simp
  simp_rw [heq]
  rw [integral_finsetSum]
  · rw [Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset s)]
    · simpa using integral_comp_preserving hπ hw.1
    · intro r _ hne
      exact hmom r (Finset.ne_empty_iff_nonempty.mp hne) w hw hwm
  · intro r _
    exact realBounded_integrable (realBounded_mul
      (realBounded_comp hw hπ.measurable)
      (realBounded_prod r Z (fun n _ => hZ n)))

private lemma binary_word_entropy_bound
    {π : Ω → X} (hπ : MeasurePreserving π ν μ)
    {T : Ω → Ω} (hT : MeasurePreserving T ν ν)
    {S : X → X} (hS : Measurable S)
    (hcomm : ∀ y, π (T y) = S (π y))
    (m : SubSigmaAlgebra X) (b : X → Bool)
    (hb : ∀ a : Bool, MeasurableSet {x | b x = a})
    (z : Ω → ℝ) (hz : RealBounded z) (B : ℝ) (hB : 0 < B)
    (hzb : ∀ y, |z y| ≤ B)
    (hmom : ∀ (H : ℕ) (r : Finset (Fin H)), r.Nonempty →
      ∀ w : X → ℝ, RealBounded w → Measurable[m.ms] w →
      (∫ y, w (π y) * ∏ n ∈ r, z (T^[n.1] y) ∂ν) = 0)
    (t : ℝ) (ht : |t| * B ≤ 1 / 2) (H : ℕ) :
    (H : ℝ) * (t * (∫ y, (if b (π y) then z y else 0) ∂ν) -
      2 * (t * B) ^ 2) ≤
      condShannonEntropy μ (fun x (n : Fin H) => b (S^[n.1] x)) m := by
  classical
  let word : X → Fin H → Bool := fun x n => b (S^[n.1] x)
  let A := fun a : Fin H → Bool => {x : X | word x = a}
  have hA (a : Fin H → Bool) : MeasurableSet (A a) := by
    have heq : A a = ⋂ n : Fin H, (S^[n.1]) ⁻¹' {x | b x = a n} := by
      ext x
      simp [A, word, funext_iff]
    rw [heq]
    exact MeasurableSet.iInter (fun n => (hS.iterate n.1) (hb (a n)))
  let p := fun a : Fin H → Bool => (A a).indicator (fun _ : X => (1 : ℝ))
  let q := fun a : Fin H → Bool => μ[p a | m.ms]
  let Z := fun (a : Fin H → Bool) (n : Fin H) (y : Ω) =>
    (if a n then t else 0) * z (T^[n.1] y)
  let D := fun (a : Fin H → Bool) (y : Ω) =>
    ∑ n : Fin H, (Z a n y - 2 * (t * B) ^ 2)
  let L := fun (a : Fin H → Bool) (y : Ω) =>
    ∏ n : Fin H, (1 + Z a n y)
  have hZ (a : Fin H → Bool) (n : Fin H) : RealBounded (Z a n) :=
    realBounded_mul (realBounded_const _)
      (realBounded_comp hz (hT.measurable.iterate n.1))
  have hD (a : Fin H → Bool) : RealBounded (D a) :=
    realBounded_sum Finset.univ
      (fun n y => Z a n y - 2 * (t * B) ^ 2)
      (fun n _ => realBounded_sub (hZ a n) (realBounded_const _))
  have hL (a : Fin H → Bool) : RealBounded (L a) :=
    realBounded_prod Finset.univ (fun n y => 1 + Z a n y)
      (fun n _ => realBounded_add (realBounded_const _) (hZ a n))
  have hZb (a : Fin H → Bool) (n : Fin H) (y : Ω) :
      |Z a n y| ≤ |t| * B := by
    dsimp [Z]
    split
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hzb _) (abs_nonneg _)
    · simp only [zero_mul, abs_zero]
      positivity
  have hlog (a : Fin H → Bool) (y : Ω) :
      0 < L a y ∧ D a y ≤ Real.log (L a y) := by
    apply log_prod_lower Finset.univ (fun n => Z a n y) (2 * (t * B) ^ 2)
    · exact fun n _ => (hZb a n y).trans ht
    · intro n _
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hZb a n y) 2
      rw [sq_abs] at h1
      have h2 : (|t| * B) ^ 2 = (t * B) ^ 2 := by rw [mul_pow, sq_abs, mul_pow]
      linarith
  have hmean (a : Fin H → Bool) (w : X → ℝ)
      (hw : RealBounded w) (hwm : Measurable[m.ms] w) :
      (∫ y, w (π y) * L a y ∂ν) = ∫ x, w x ∂μ := by
    apply likelihood_mean hπ m Finset.univ (Z a) (hZ a) _ w hw hwm
    intro r hr v hv hvm
    have heq (y : Ω) :
        v (π y) * ∏ n ∈ r, Z a n y =
          (∏ n ∈ r, (if a n then t else 0)) *
          (v (π y) * ∏ n ∈ r, z (T^[n.1] y)) := by
      dsimp [Z]
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [heq]
    rw [integral_const_mul, hmom H r hr v hv hvm, mul_zero]
  have hatom (a : Fin H → Bool) :
      Integrable (fun x => Real.negMulLog (q a x)) μ ∧
        (∫ y, p a (π y) * D a y ∂ν) ≤ ∫ x, Real.negMulLog (q a x) ∂μ :=
    entropy_atom_estimate hπ m (A a) (hA a) (D a) (L a) (hD a) (hL a)
      (fun y => (hlog a y).1) (fun y => (hlog a y).2) (hmean a)
  have hp (a : Fin H → Bool) : RealBounded (p a) := by
    refine ⟨measurable_const.indicator (hA a), 1, fun x => ?_⟩
    by_cases hx : x ∈ A a <;> simp [p, hx]
  have hsum :
      (∫ y, ∑ a : Fin H → Bool, p a (π y) * D a y ∂ν) ≤
        ∫ x, ∑ a : Fin H → Bool, Real.negMulLog (q a x) ∂μ := by
    rw [integral_finsetSum, integral_finsetSum]
    · exact Finset.sum_le_sum (fun a _ => (hatom a).2)
    · exact fun a _ => (hatom a).1
    · exact fun a _ => realBounded_integrable
        (realBounded_mul (realBounded_comp (hp a) hπ.measurable) (hD a))
  have hsingle (y : Ω) :
      (∑ a : Fin H → Bool, p a (π y) * D a y) = D (word (π y)) y := by
    rw [Finset.sum_eq_single (word (π y))]
    · simp [p, A]
    · intro a _ hne
      have hnot : π y ∉ A a := fun h => hne (Eq.symm h)
      simp [p, hnot]
    · simp
  have hiter (n : ℕ) (y : Ω) : π (T^[n] y) = S^[n] (π y) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
  let F := fun y : Ω => if b (π y) then z y else 0
  have hF : RealBounded F := by
    have hs : MeasurableSet {y : Ω | b (π y) = true} :=
      hπ.measurable (hb true)
    refine ⟨Measurable.ite hs hz.1 measurable_const, B, fun y => ?_⟩
    dsimp [F]
    split
    · exact hzb _
    · simpa using hB.le
  have hrewrite (y : Ω) :
      D (word (π y)) y =
        ∑ n : Fin H, (t * F (T^[n.1] y) - 2 * (t * B) ^ 2) := by
    apply Finset.sum_congr rfl
    intro n _
    dsimp [Z, word, F]
    rw [hiter]
    split <;> simp
  simp_rw [hsingle, hrewrite] at hsum
  have hterm (n : Fin H) :
      RealBounded (fun y => t * F (T^[n.1] y) - 2 * (t * B) ^ 2) :=
    realBounded_sub (realBounded_mul (realBounded_const _)
      (realBounded_comp hF (hT.measurable.iterate n.1))) (realBounded_const _)
  have hint (n : Fin H) :
      (∫ y, (t * F (T^[n.1] y) - 2 * (t * B) ^ 2) ∂ν) =
        t * (∫ y, F y ∂ν) - 2 * (t * B) ^ 2 := by
    rw [integral_sub
      (realBounded_integrable (realBounded_mul (realBounded_const _)
        (realBounded_comp hF (hT.measurable.iterate n.1))))
      (integrable_const _), integral_const_mul,
      integral_comp_preserving (hT.iterate n.1) hF.1]
    simp
  rw [integral_finsetSum Finset.univ (fun n _ => realBounded_integrable (hterm n))] at hsum
  simp_rw [hint] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hsum

private lemma zero_entropy_binary_test
    {π : Ω → X} (hπ : MeasurePreserving π ν μ)
    {T : Ω → Ω} (hT : MeasurePreserving T ν ν)
    {S : X → X} (hS : Measurable S)
    (hcomm : ∀ y, π (T y) = S (π y))
    (m : SubSigmaAlgebra X) (b : X → Bool)
    (hb : ∀ a : Bool, MeasurableSet {x | b x = a})
    (hentropy : Tendsto (fun H : ℕ => (H : ℝ)⁻¹ *
      condShannonEntropy μ (fun x (n : Fin H) => b (S^[n.1] x)) m) atTop (𝓝 0))
    (z : Ω → ℝ) (hz : RealBounded z)
    (hmom : ∀ (H : ℕ) (r : Finset (Fin H)), r.Nonempty →
      ∀ w : X → ℝ, RealBounded w → Measurable[m.ms] w →
      (∫ y, w (π y) * ∏ n ∈ r, z (T^[n.1] y) ∂ν) = 0) :
    (∫ y, (if b (π y) then z y else 0) ∂ν) = 0 := by
  obtain ⟨C, hC⟩ := hz.2
  let B := |C| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hzb : ∀ y, |z y| ≤ B := fun y =>
    (hC y).trans ((le_abs_self _).trans (by dsimp [B]; linarith))
  have hbound : ∀ y, |if b (π y) then z y else 0| ≤ B := by
    intro y
    split
    · exact hzb y
    · simpa using hB.le
  have hf : RealBounded (fun y => if b (π y) then z y else 0) :=
    ⟨Measurable.ite (hπ.measurable (hb true)) hz.1 measurable_const, B, hbound⟩
  exact entropy_rate_forces_zero hB (realBounded_integral_abs hf hbound)
    _ hentropy (fun t ht H =>
      binary_word_entropy_bound hπ hT hS hcomm m b hb z hz B hB hzb hmom t ht H)

end EntropyEstimate

section Joining

variable {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}
    {pinsker : Fin k → SubSigmaAlgebra X}

private lemma joining_marginal (lam : SelectedJoining sys W) (i : Fin k) :
    MeasurePreserving (fun y : Fin k → X => y i) lam.law μ :=
  ⟨measurable_pi_apply i, lam.marginal i⟩

omit [StandardBorelSpace X] [Nonempty X] in
private lemma comap_iterate_mono {S : X ≃ᵐ X} (F : SubSigmaAlgebra X)
    (hFS : MeasurableSpace.comap S.symm F.ms ≤ F.ms) :
    ∀ {a b : ℕ}, a ≤ b →
      MeasurableSpace.comap (S^[a]) F.ms ≤ MeasurableSpace.comap (S^[b]) F.ms := by
  have hstep : ∀ n : ℕ,
      MeasurableSpace.comap (S^[n]) F.ms ≤ MeasurableSpace.comap (S^[n + 1]) F.ms := by
    intro n
    have h0 : F.ms ≤ MeasurableSpace.comap S F.ms := by
      have h1 := MeasurableSpace.comap_mono (g := S) hFS
      rw [MeasurableSpace.comap_comp] at h1
      have hid : (S.symm ∘ S) = id := funext fun x => S.symm_apply_apply x
      rwa [hid, MeasurableSpace.comap_id] at h1
    have h2 := MeasurableSpace.comap_mono (g := S^[n]) h0
    have hcomp : (S ∘ S^[n]) = S^[n + 1] :=
      funext fun x => (Function.iterate_succ_apply' S n x).symm
    rwa [MeasurableSpace.comap_comp, hcomp] at h2
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hstep _)

private lemma finset_prod_measurable_real {ι Y : Type} {m : MeasurableSpace Y}
    (s : Finset ι) (f : ι → Y → ℝ) (hf : ∀ n ∈ s, Measurable[m] (f n)) :
    Measurable[m] (fun x => ∏ n ∈ s, f n x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul
      (ih (fun n hn => hf n (Finset.mem_insert_of_mem hn)))

private lemma martingale_product_centered
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (i : Fin k) {u : X → ℝ} {B : ℝ}
    (hu : IsBoundedMartingaleDiff μ (sys.S i) (pinsker i) B u)
    {H : ℕ} (r : Finset (Fin H)) (hr : r.Nonempty) :
    μ[(fun x => ∏ n ∈ r, u ((sys.S i)^[n.1] x)) |
      (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 := by
  classical
  rcases hu with ⟨_, hu_meas, hu_bd, F₀, hPF, hFS, huF, hcond0⟩
  let S := sys.S i
  have hS_mp : MeasurePreserving S μ μ := sys.measurePreserving i
  let nmax : Fin H := r.max' hr
  let mPrev : SubSigmaAlgebra X :=
    ⟨MeasurableSpace.comap S.symm F₀.ms, hFS.trans F₀.le⟩
  let G : SubSigmaAlgebra X :=
    ⟨MeasurableSpace.comap (S^[nmax.1]) mPrev.ms,
      (MeasurableSpace.comap_mono mPrev.le).trans (S.measurable.iterate nmax.1).comap_le⟩
  have hS_inv_iter : ∀ (n : ℕ) (s : Set X), MeasurableSet[(pinsker i).ms] s →
      MeasurableSet[(pinsker i).ms] (S.symm^[n] ⁻¹' s) := by
    intro n
    induction n with
    | zero => intro s hs; simpa using hs
    | succ n ih =>
      intro s hs
      have h1 : MeasurableSet[(pinsker i).ms] (S.symm ⁻¹' (S.symm^[n] ⁻¹' s)) :=
        (hPinsker.S_inv i _ (ih s hs)).2
      rwa [← Set.preimage_comp, ← Function.iterate_succ] at h1
  have hP_le_G : (pinsker i).ms ≤ G.ms := by
    intro s hs
    let v : Set X := S ⁻¹' (S.symm^[nmax.1] ⁻¹' s)
    have hv : MeasurableSet[F₀.ms] v :=
      hPF _ ((hPinsker.S_inv i _ (hS_inv_iter nmax.1 s hs)).1)
    refine ⟨S.symm ⁻¹' v, ⟨v, hv, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_preimage, v]
    have hcancel : S.symm^[nmax.1] (S^[nmax.1] x) = x := by
      have : ∀ n : ℕ, S.symm^[n] (S^[n] x) = x := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
            S.symm_apply_apply, ih]
      exact this nmax.1
    rw [S.apply_symm_apply, hcancel]
  have hW_le_G : (W i).sigmaAlgebra.ms ≤ G.ms := (hPinsker.W_le i).trans hP_le_G
  have hlt_le_G : ∀ n ∈ r.erase nmax,
      MeasurableSpace.comap (S^[n.1]) F₀.ms ≤ G.ms := by
    intro n hn
    have hle : n ≤ nmax := r.le_max' n (Finset.mem_of_mem_erase hn)
    have hne : n ≠ nmax := (Finset.mem_erase.mp hn).1
    have hlt : n.1 < nmax.1 := lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    have hsub : n.1 ≤ nmax.1 - 1 := Nat.le_sub_one_of_lt hlt
    have hmono := comap_iterate_mono F₀ hFS hsub
    have heqG : MeasurableSpace.comap (S^[nmax.1 - 1]) F₀.ms = G.ms := by
      have hpos : 1 ≤ nmax.1 := by omega
      have hcomp : S.symm ∘ S^[nmax.1] = S^[nmax.1 - 1] := by
        funext x
        conv_lhs => rw [show nmax.1 = (nmax.1 - 1) + 1 by omega]
        rw [Function.comp_apply, Function.iterate_succ_apply', S.symm_apply_apply]
      change MeasurableSpace.comap (S^[nmax.1 - 1]) F₀.ms =
        MeasurableSpace.comap (S^[nmax.1]) (MeasurableSpace.comap S.symm F₀.ms)
      rw [MeasurableSpace.comap_comp, hcomp]
    exact hmono.trans heqG.le
  have hu_bd' : RealBounded u := ⟨hu_meas, B, hu_bd⟩
  let uMax : X → ℝ := fun x => u (S^[nmax.1] x)
  have huMax_bd : RealBounded uMax :=
    realBounded_comp hu_bd' (S.measurable.iterate nmax.1)
  have huMax_zero : ∀ s : Set X, MeasurableSet[G.ms] s →
      (∫ x in s, uMax x ∂μ) = 0 := by
    rintro s ⟨t, ht, rfl⟩
    have ht_meas : MeasurableSet t := mPrev.le _ ht
    have h_mp : MeasurePreserving (S^[nmax.1]) μ μ := hS_mp.iterate nmax.1
    have h_ind : (∫ x in (S^[nmax.1]) ⁻¹' t, uMax x ∂μ) = ∫ x in t, u x ∂μ := by
      rw [← integral_indicator ((S.measurable.iterate nmax.1) ht_meas),
        ← integral_indicator ht_meas]
      have h1 := integral_comp_preserving h_mp (hu_meas.indicator ht_meas)
      convert h1 using 1
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : S^[nmax.1] x ∈ t <;> simp [Set.indicator, uMax, hx]
    rw [h_ind, ← setIntegral_condExp mPrev.le (realBounded_integrable hu_bd') ht]
    rw [setIntegral_congr_ae ht_meas (by filter_upwards [hcond0] with x hx _; exact hx)]
    simp
  let rest : X → ℝ := fun x => ∏ n ∈ r.erase nmax, u (S^[n.1] x)
  have hrest_bd : RealBounded rest :=
    realBounded_prod (r.erase nmax) (fun n x => u (S^[n.1] x))
      (fun n _ => realBounded_comp hu_bd' (S.measurable.iterate n.1))
  have hrest_G : Measurable[G.ms] rest := by
    refine finset_prod_measurable_real (r.erase nmax) (fun n x => u (S^[n.1] x)) ?_
    intro n hn
    have h1 : Measurable[MeasurableSpace.comap (S^[n.1]) F₀.ms] (fun x => u (S^[n.1] x)) :=
      huF.comp (comap_measurable _)
    exact h1.mono (hlt_le_G n hn) le_rfl
  let prodAll : X → ℝ := fun x => ∏ n ∈ r, u (S^[n.1] x)
  have hprod_bd : RealBounded prodAll :=
    realBounded_prod r (fun n x => u (S^[n.1] x))
      (fun n _ => realBounded_comp hu_bd' (S.measurable.iterate n.1))
  have hprod_eq : ∀ x, prodAll x = rest x * uMax x := by
    intro x
    dsimp [prodAll, rest, uMax]
    rw [mul_comm]
    exact (Finset.mul_prod_erase r (fun n => u (S^[n.1] x)) (r.max'_mem hr)).symm
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (W i).sigmaAlgebra.le
    (realBounded_integrable hprod_bd)
    (fun _ _ _ => (integrable_zero _ _ _).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable
  intro s hs _
  simp only [Pi.zero_apply, integral_zero]
  have hs_X : MeasurableSet s := (W i).sigmaAlgebra.le _ hs
  have hs_G : MeasurableSet[G.ms] s := hW_le_G _ hs
  let g : X → ℝ := fun x => s.indicator (fun _ => (1 : ℝ)) x * rest x
  have hg_bd : RealBounded g :=
    realBounded_mul ⟨measurable_const.indicator hs_X, 1, fun x => by
      by_cases hx : x ∈ s <;> simp [hx]⟩ hrest_bd
  have hg_G : Measurable[G.ms] g :=
    ((@measurable_const ℝ X _ G.ms 1).indicator hs_G).mul hrest_G
  have hint_eq : (∫ x in s, prodAll x ∂μ) = ∫ x, g x * uMax x ∂μ := by
    rw [← integral_indicator hs_X]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_mem hx, g, hprod_eq x]
    · simp [Set.indicator_of_notMem hx, g]
  rw [hint_eq]
  exact (test_zero_of_setIntegral_zero G huMax_bd hg_bd hg_G huMax_zero).symm

private lemma fiber_integral_eq_condExp
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (π : X → Y) (hπ : Measurable π)
    (f : X → ℂ) (hf : IsBoundedMeasurable f) :
    (fun x => ∫ y, f y ∂(condDistrib id π μ (π x))) =ᵐ[μ]
      μ[f | (SubSigmaAlgebra.comap π hπ).ms] := by
  let h : Y → ℂ := fun w => ∫ y, f y ∂(condDistrib id π μ w)
  have hh_meas : Measurable h := by
    apply StronglyMeasurable.measurable
    exact hf.1.stronglyMeasurable.integral_kernel
  obtain ⟨C, hC⟩ := hf.2
  have hh_bd : ∀ w, ‖h w‖ ≤ C := fun w => by
    calc
      ‖h w‖ ≤ ∫ y, ‖f y‖ ∂(condDistrib id π μ w) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, C ∂(condDistrib id π μ w) :=
        integral_mono hf.integrable.norm (integrable_const C) hC
      _ = C := by simp
  have hcomp_bd : IsBoundedMeasurable (fun x => h (π x)) :=
    ⟨hh_meas.comp hπ, C, fun x => hh_bd (π x)⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hπ.comap_le hf.integrable
    (fun _ _ _ => hcomp_bd.integrable.integrableOn) ?_
    (hh_meas.comp (comap_measurable π)).stronglyMeasurable.aestronglyMeasurable
  rintro _ ⟨s, hs, rfl⟩ _
  let F : Y × X → ℂ := fun z => s.indicator (fun _ => (1 : ℂ)) z.1 * f z.2
  have hF_meas : Measurable F :=
    ((measurable_const.indicator hs).comp measurable_fst).mul (hf.1.comp measurable_snd)
  have hF_bd : IsBoundedMeasurable F := by
    refine ⟨hF_meas, |C|, fun z => ?_⟩
    dsimp [F]
    rw [norm_mul]
    by_cases hz : z.1 ∈ s
    · simp only [Set.indicator_of_mem hz, norm_one, one_mul]
      exact (hC z.2).trans (le_abs_self C)
    · simp only [Set.indicator_of_notMem hz, norm_zero, zero_mul]
      exact abs_nonneg C
  have hdist : (μ.map π) ⊗ₘ condDistrib id π μ = μ.map (fun x => (π x, id x)) :=
    compProd_map_condDistrib hπ.aemeasurable aemeasurable_id
  have hLHS : (∫ x in π ⁻¹' s, f x ∂μ) = ∫ z, F z ∂(μ.map (fun x => (π x, id x))) := by
    rw [integral_map (hπ.prodMk measurable_id).aemeasurable hF_meas.aestronglyMeasurable,
      ← integral_indicator (hπ hs)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : π x ∈ s <;> simp [F, Set.indicator, hx]
  have hRHS : (∫ x in π ⁻¹' s, h (π x) ∂μ) =
      ∫ w, ∫ y, F (w, y) ∂(condDistrib id π μ w) ∂(μ.map π) := by
    rw [← integral_indicator (hπ hs)]
    have h1 : (∫ w, s.indicator (fun _ => (1 : ℂ)) w * h w ∂(μ.map π)) =
        ∫ x, (π ⁻¹' s).indicator (fun x => h (π x)) x ∂μ := by
      rw [integral_map hπ.aemeasurable
        (f := fun w => s.indicator (fun _ => (1 : ℂ)) w * h w)
        ((measurable_const.indicator hs).mul hh_meas).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : π x ∈ s <;> simp [Set.indicator, hx]
    rw [← h1]
    apply integral_congr_ae
    filter_upwards with w
    simp only [F, h, integral_const_mul]
  rw [hRHS, ← Measure.integral_compProd hF_bd.integrable, hdist, ← hLHS]

private lemma proper_subset_real_zero
    (lam : SelectedJoining sys W) (i j : Fin k) (hij : i ≠ j)
    (g : Fin k → X → ℝ) (hg : ∀ l, RealBounded (g l))
    (hi : μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (w : X → ℝ) (hw : RealBounded w)
    (hwm : Measurable[(W j).sigmaAlgebra.ms] w) :
    (∫ y, w (y j) * ∏ l ∈ Finset.univ.erase j, g l (y l) ∂lam.law) = 0 := by
  let gC : Fin k → X → ℂ := fun l x => (g l x : ℂ)
  have hgC : ∀ l, IsBoundedMeasurable (gC l) := fun l => realBounded_complex (hg l)
  let wC : X → ℂ := fun x => (w x : ℂ)
  have hwC : IsBoundedMeasurable wC := realBounded_complex hw
  have hwCm : Measurable[(W j).sigmaAlgebra.ms] wC :=
    Complex.continuous_ofReal.measurable.comp hwm
  let hj : (W j).Y → ℂ := fun u => ∫ x, wC x ∂((W j).fiberLaw u)
  have hhj_meas : Measurable hj :=
    (hwC.1.stronglyMeasurable.integral_kernel).measurable
  obtain ⟨Cw, hCw⟩ := hwC.2
  have hhj_bd : ∀ u, ‖hj u‖ ≤ Cw := fun u => by
    dsimp only [hj, DirectionalFactor.fiberLaw]
    calc
      ‖∫ x, wC x ∂(condDistrib id (W j).proj μ u)‖ ≤
          ∫ x, ‖wC x‖ ∂(condDistrib id (W j).proj μ u) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, Cw ∂(condDistrib id (W j).proj μ u) :=
        integral_mono hwC.integrable.norm (integrable_const Cw) hCw
      _ = Cw := by simp
  have hw_ae : (fun x => hj ((W j).proj x)) =ᵐ[μ] wC := by
    have h1 := fiber_integral_eq_condExp (μ := μ) (W j).proj (W j).measurable_proj wC hwC
    have h2 : μ[wC | (W j).sigmaAlgebra.ms] = wC :=
      condExp_of_stronglyMeasurable (W j).sigmaAlgebra.le hwCm.stronglyMeasurable hwC.integrable
    exact h1.trans (EventuallyEq.of_eq h2)
  have hw_ae_lam : ∀ᵐ y : Fin k → X ∂lam.law, hj ((W j).proj (y j)) = wC (y j) :=
    (joining_marginal lam j).quasiMeasurePreserving.ae hw_ae
  let H : (∀ l : Fin k, (W l).Y) → ℂ := fun v => hj (v j)
  have hH_meas : Measurable H := hhj_meas.comp (measurable_pi_apply j)
  have hH_bd : ∃ C : ℝ, ∀ v, ‖H v‖ ≤ C := ⟨Cw, fun v => hhj_bd (v j)⟩
  have hgi_zero : μ[gC i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 := by
    have hcomp := (clm_comp_condExp (W i).sigmaAlgebra Complex.ofRealCLM
      (realBounded_integrable (ν := μ) (hg i))).symm
    filter_upwards [hcomp, hi] with x hx hy
    change μ[gC i | (W i).sigmaAlgebra.ms] x = 0
    rw [show gC i = (fun z => Complex.ofRealCLM (g i z)) from rfl, hx, hy]
    simp
  have hfib_zero : ∀ᵐ x ∂μ, (∫ z, gC i z ∂((W i).fiberLaw ((W i).proj x))) = 0 :=
    (fiber_integral_eq_condExp (μ := μ) (W i).proj (W i).measurable_proj (gC i) (hgC i)).trans hgi_zero
  have hfib_zero_lam : ∀ᵐ y : Fin k → X ∂lam.law,
      (∫ z, gC i z ∂((W i).fiberLaw ((W i).proj (y i)))) = 0 :=
    (joining_marginal lam i).quasiMeasurePreserving.ae hfib_zero
  have hI_ne : (Finset.univ.erase j : Finset (Fin k)) ≠ Finset.univ := by
    intro he
    have hj_mem : j ∈ (Finset.univ.erase j : Finset (Fin k)) := by
      rw [he]; exact Finset.mem_univ j
    exact (Finset.mem_erase.mp hj_mem).1 rfl
  have hC_zero : (∫ y, wC (y j) * ∏ l ∈ Finset.univ.erase j, gC l (y l) ∂lam.law) = 0 := by
    calc
      (∫ y, wC (y j) * ∏ l ∈ Finset.univ.erase j, gC l (y l) ∂lam.law) =
          ∫ y, H (fun l => (W l).proj (y l)) *
            ∏ l ∈ Finset.univ.erase j, gC l (y l) ∂lam.law := by
        apply integral_congr_ae
        filter_upwards [hw_ae_lam] with y hy
        dsimp [H]
        rw [hy]
      _ = ∫ y, H (fun l => (W l).proj (y l)) *
            ∏ l ∈ Finset.univ.erase j,
              (∫ z, gC l z ∂((W l).fiberLaw ((W l).proj (y l)))) ∂lam.law :=
        lam.proper_subset_fiber_law (Finset.univ.erase j) hI_ne gC
          (fun l _ => hgC l) H hH_meas hH_bd
      _ = ∫ _ : Fin k → X, (0 : ℂ) ∂lam.law := by
        apply integral_congr_ae
        filter_upwards [hfib_zero_lam] with y hy
        have hi_mem : i ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [Finset.prod_eq_zero hi_mem hy, mul_zero]
      _ = 0 := integral_zero _ _
  have hcast : ((∫ y, w (y j) * ∏ l ∈ Finset.univ.erase j, g l (y l) ∂lam.law : ℝ) : ℂ) = 0 := by
    rw [← integral_complex_ofReal]
    convert hC_zero using 1
    apply integral_congr_ae
    filter_upwards with y
    simp [wC, gC]
  exact_mod_cast hcast

private lemma joining_product_moments
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (lam : SelectedJoining sys W) (i j : Fin k) (hij : i ≠ j)
    (g : Fin k → X → ℝ) (hg : ∀ l, RealBounded (g l))
    {B : ℝ} (hi : IsBoundedMartingaleDiff μ (sys.S i) (pinsker i) B (g i))
    (H : ℕ) (r : Finset (Fin H)) (hr : r.Nonempty)
    (w : X → ℝ) (hw : RealBounded w)
    (hwm : Measurable[(W j).sigmaAlgebra.ms] w) :
    let T := fun y : Fin k → X => fun l => sys.S l (y l)
    let z := fun y : Fin k → X => ∏ l ∈ Finset.univ.erase j, g l (y l)
    (∫ y, w (y j) * ∏ n ∈ r, z (T^[n.1] y) ∂lam.law) = 0 := by
  intro T z
  let G := fun l : Fin k => fun x : X => ∏ n ∈ r, g l ((sys.S l)^[n.1] x)
  have hG (l : Fin k) : RealBounded (G l) :=
    realBounded_prod r (fun n x => g l ((sys.S l)^[n.1] x))
      (fun n _ => realBounded_comp (hg l) ((sys.S l).measurable.iterate n.1))
  have hGi : μ[G i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 :=
    martingale_product_centered hPinsker i hi r hr
  have hiter (n : ℕ) (y : Fin k → X) (l : Fin k) :
      (T^[n] y) l = (sys.S l)^[n] (y l) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (sys.S l) ih
  have heq (y : Fin k → X) :
      (∏ n ∈ r, z (T^[n.1] y)) = ∏ l ∈ Finset.univ.erase j, G l (y l) := by
    dsimp [z, G]
    simp_rw [hiter]
    rw [Finset.prod_comm]
  simp_rw [heq]
  exact proper_subset_real_zero lam i j hij G hG hGi w hw hwm

private lemma joining_martingale_indicator
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (lam : SelectedJoining sys W) (i j : Fin k) (hij : i ≠ j)
    (g : Fin k → X → ℝ) (hg : ∀ l, RealBounded (g l))
    {B : ℝ} (hi : IsBoundedMartingaleDiff μ (sys.S i) (pinsker i) B (g i))
    (s : Set X) (hs : MeasurableSet[(pinsker j).ms] s) :
    (∫ y in (fun y : Fin k → X => y j) ⁻¹' s,
      ∏ l ∈ Finset.univ.erase j, g l (y l) ∂lam.law) = 0 := by
  classical
  let b := fun x : X => decide (x ∈ s)
  have hb (a : Bool) : MeasurableSet[(pinsker j).ms] {x | b x = a} := by
    cases a
    · have heq : {x | b x = false} = sᶜ := by ext x; simp [b]
      rw [heq]
      exact hs.compl
    · have heq : {x | b x = true} = s := by ext x; simp [b]
      rw [heq]
      exact hs
  let z := fun y : Fin k → X => ∏ l ∈ Finset.univ.erase j, g l (y l)
  have hz : RealBounded z :=
    realBounded_prod (Finset.univ.erase j) (fun l (y : Fin k → X) => g l (y l))
      (fun l _ => realBounded_comp (hg l) (measurable_pi_apply l))
  have hzero := zero_entropy_binary_test (joining_marginal lam j) lam.invariant
    (sys.S j).measurable (fun _ => rfl) (W j).sigmaAlgebra b
    (fun a => (pinsker j).le _ (hb a))
    (hPinsker.word_entropy_sublinear j Bool b hb) z hz
    (joining_product_moments hPinsker lam i j hij g hg hi)
  have hmeas : MeasurableSet ((fun y : Fin k → X => y j) ⁻¹' s) :=
    (measurable_pi_apply j) ((pinsker j).le _ hs)
  rw [← integral_indicator hmeas]
  convert hzero using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    by_cases hy : y j ∈ s <;> simp [Set.indicator, b, z, hy]

private lemma joining_martingale_real
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (lam : SelectedJoining sys W) (i j : Fin k) (hij : i ≠ j)
    (g : Fin k → X → ℝ) (hg : ∀ l, RealBounded (g l))
    {B : ℝ} (hi : IsBoundedMartingaleDiff μ (sys.S i) (pinsker i) B (g i))
    (hj : Measurable[(pinsker j).ms] (g j)) :
    (∫ y, ∏ l : Fin k, g l (y l) ∂lam.law) = 0 := by
  let π := fun y : Fin k → X => y j
  let m : SubSigmaAlgebra (Fin k → X) :=
    ⟨MeasurableSpace.comap π (pinsker j).ms, by
      rintro s ⟨t, ht, rfl⟩
      exact (measurable_pi_apply j) ((pinsker j).le _ ht)⟩
  let z := fun y : Fin k → X => ∏ l ∈ Finset.univ.erase j, g l (y l)
  have hz : RealBounded z :=
    realBounded_prod (Finset.univ.erase j) (fun l (y : Fin k → X) => g l (y l))
      (fun l _ => realBounded_comp (hg l) (measurable_pi_apply l))
  have hz0 : ∀ s : Set (Fin k → X), MeasurableSet[m.ms] s →
      (∫ y in s, z y ∂lam.law) = 0 := by
    rintro s ⟨t, ht, rfl⟩
    exact joining_martingale_indicator hPinsker lam i j hij g hg hi t ht
  have hgm : Measurable[m.ms] (fun y => g j (y j)) := by
    intro s hs
    exact ⟨(g j) ⁻¹' s, hj hs, rfl⟩
  have hzero := test_zero_of_setIntegral_zero m hz
    (realBounded_comp (hg j) (measurable_pi_apply j)) hgm hz0
  have heq (y : Fin k → X) :
      (∏ l : Fin k, g l (y l)) = g j (y j) * z y :=
    (Finset.mul_prod_erase Finset.univ (fun l => g l (y l))
      (Finset.mem_univ j)).symm
  simp_rw [heq]
  exact hzero

private lemma joining_centered_real
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (lam : SelectedJoining sys W) (i j : Fin k) (hij : i ≠ j)
    (g : Fin k → X → ℝ) (hg : ∀ l, RealBounded (g l))
    (hi : μ[g i | (pinsker i).ms] =ᵐ[μ] 0)
    (hj : Measurable[(pinsker j).ms] (g j)) :
    (∫ y, ∏ l : Fin k, g l (y l) ∂lam.law) = 0 := by
  classical
  choose C hC using fun l => (hg l).2
  let M : ℝ := ∏ l ∈ Finset.univ.erase i, (|C l| + 1)
  have hM_pos : 0 < M :=
    Finset.prod_pos fun l _ => by positivity
  let rest : (Fin k → X) → ℝ := fun y => ∏ l ∈ Finset.univ.erase i, g l (y l)
  have hrest_bd : RealBounded rest :=
    realBounded_prod (Finset.univ.erase i) (fun l (y : Fin k → X) => g l (y l))
      (fun l _ => realBounded_comp (hg l) (measurable_pi_apply l))
  have hrest_le : ∀ y, |rest y| ≤ M := fun y => by
    dsimp [rest, M]
    rw [Finset.abs_prod]
    have hprod_mono : ∀ (s : Finset (Fin k)),
        (∏ l ∈ s, |g l (y l)|) ≤ ∏ l ∈ s, (|C l| + 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul
          ((hC a (y a)).trans ((le_abs_self _).trans (by linarith)))
          ih
          (Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (by positivity)
    exact hprod_mono (Finset.univ.erase i)
  apply eq_zero_of_abs_le_eps
  · intro ε hε
    obtain ⟨m, u, B, hu, hL2⟩ := hPinsker.martingale_diff_dense i (g i)
      (realBounded_memLp_two (hg i)) hi (ε / M) (div_pos hε hM_pos)
    have hu_bd : ∀ r : Fin m, RealBounded (u r) := fun r =>
      ⟨(hu r).2.1, B r, (hu r).2.2.1⟩
    let S : X → ℝ := fun x => ∑ r : Fin m, u r x
    have hS_bd : RealBounded S :=
      realBounded_sum Finset.univ u (fun r _ => hu_bd r)
    have hS_zero : (∫ y, S (y i) * rest y ∂lam.law) = 0 := by
      have hexp : ∀ y, S (y i) * rest y = ∑ r : Fin m, u r (y i) * rest y := by
        intro y
        dsimp [S]
        rw [Finset.sum_mul]
      simp_rw [hexp]
      rw [integral_finsetSum Finset.univ (fun r _ =>
        realBounded_integrable (realBounded_mul
          (realBounded_comp (hu_bd r) (measurable_pi_apply i)) hrest_bd))]
      apply Finset.sum_eq_zero
      intro r _
      let g' : Fin k → X → ℝ := Function.update g i (u r)
      have hg' : ∀ l, RealBounded (g' l) := fun l => by
        by_cases hl : l = i
        · subst hl; simpa [g'] using hu_bd r
        · simpa [g', hl] using hg l
      have hgi' : IsBoundedMartingaleDiff μ (sys.S i) (pinsker i) (B r) (g' i) := by
        simpa [g'] using hu r
      have hgj' : Measurable[(pinsker j).ms] (g' j) := by
        simpa [g', hij.symm] using hj
      have hprod_eq : ∀ y, u r (y i) * rest y = ∏ l : Fin k, g' l (y l) := fun y => by
        have h1 := (Finset.mul_prod_erase Finset.univ (fun l => g' l (y l))
          (Finset.mem_univ i)).symm
        rw [h1]
        simp only [g', Function.update_self]
        congr 1
        apply Finset.prod_congr rfl
        intro l hl
        rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
      simp_rw [hprod_eq]
      exact joining_martingale_real hPinsker lam i j hij g' hg' hgi' hgj'
    have hdiff_eq : (∫ y, ∏ l : Fin k, g l (y l) ∂lam.law) =
        ∫ y, (g i (y i) - S (y i)) * rest y ∂lam.law := by
      have hsub : (∫ y, (g i (y i) - S (y i)) * rest y ∂lam.law) =
          (∫ y, g i (y i) * rest y ∂lam.law) - ∫ y, S (y i) * rest y ∂lam.law := by
        simp_rw [sub_mul]
        exact integral_sub
          (realBounded_integrable (realBounded_mul
            (realBounded_comp (hg i) (measurable_pi_apply i)) hrest_bd))
          (realBounded_integrable (realBounded_mul
            (realBounded_comp hS_bd (measurable_pi_apply i)) hrest_bd))
      rw [hsub, hS_zero, sub_zero]
      apply integral_congr_ae
      filter_upwards with y
      exact (Finset.mul_prod_erase Finset.univ (fun l => g l (y l))
        (Finset.mem_univ i)).symm
    let diff : X → ℝ := fun x => g i x - S x
    have hdiff_bd : RealBounded diff := realBounded_sub (hg i) hS_bd
    have hL1 : (∫ x, |diff x| ∂μ) ≤ ε / M := by
      have hcs : (∫ x, |diff x| ∂μ) ^ 2 ≤ ∫ x, (diff x) ^ 2 ∂μ := by
        have h_int_abs : Integrable (fun x => |diff x|) μ :=
          (realBounded_integrable hdiff_bd).abs
        have h_int_sq : Integrable (fun x => (diff x) ^ 2) μ := by
          simpa only [pow_two] using realBounded_integrable (realBounded_mul hdiff_bd hdiff_bd)
        have h_nonneg : 0 ≤ ∫ x, (|diff x| - ∫ z, |diff z| ∂μ) ^ 2 ∂μ :=
          integral_nonneg fun _ => sq_nonneg _
        have h_exp : (∫ x, (|diff x| - ∫ z, |diff z| ∂μ) ^ 2 ∂μ) =
            (∫ x, (diff x) ^ 2 ∂μ) - (∫ x, |diff x| ∂μ) ^ 2 := by
          let c := ∫ z, |diff z| ∂μ
          change (∫ x, (|diff x| - c) ^ 2 ∂μ) = (∫ x, (diff x) ^ 2 ∂μ) - c ^ 2
          have hexp2 : ∀ x, (|diff x| - c) ^ 2 = (diff x) ^ 2 - 2 * c * |diff x| + c ^ 2 := by
            intro x; rw [sub_sq, sq_abs]; ring
          simp_rw [hexp2]
          have hsub_int : Integrable (fun x => diff x ^ 2 - 2 * c * |diff x|) μ := by
            have h1 : Integrable (fun x => 2 * c * |diff x|) μ := h_int_abs.const_mul (2 * c)
            exact h_int_sq.sub h1
          have hmul_int : Integrable (fun x => 2 * c * |diff x|) μ := h_int_abs.const_mul (2 * c)
          rw [integral_add hsub_int (integrable_const (c ^ 2)),
            integral_sub h_int_sq hmul_int,
            integral_const_mul, integral_const, probReal_univ, one_smul]
          dsimp [c]
          ring
        linarith
      have h_int_nn : 0 ≤ ∫ x, |diff x| ∂μ := integral_nonneg fun _ => abs_nonneg _
      have h_lt : (∫ x, |diff x| ∂μ) ^ 2 < (ε / M) ^ 2 := hcs.trans_lt hL2
      nlinarith [div_pos hε hM_pos]
    rw [hdiff_eq]
    calc
      |∫ y, diff (y i) * rest y ∂lam.law| =
          ‖∫ y, diff (y i) * rest y ∂lam.law‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖diff (y i) * rest y‖ ∂lam.law := norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * |diff (y i)| ∂lam.law := by
        apply integral_mono
          (realBounded_integrable (realBounded_mul
            (realBounded_comp hdiff_bd (measurable_pi_apply i)) hrest_bd)).norm
          ((realBounded_integrable (realBounded_comp hdiff_bd (measurable_pi_apply i))).abs.const_mul M)
        intro y
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hrest_le y) (abs_nonneg _)
      _ = M * ∫ y, |diff (y i)| ∂lam.law := integral_const_mul _ _
      _ = M * ∫ x, |diff x| ∂μ := by
        rw [integral_comp_preserving (joining_marginal lam i) (f := fun x => |diff x|)
          (continuous_abs.measurable.comp hdiff_bd.1)]
      _ ≤ M * (ε / M) := mul_le_mul_of_nonneg_left hL1 hM_pos.le
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
where
  eq_zero_of_abs_le_eps {x : ℝ} (h : ∀ ε > 0, |x| ≤ ε) : x = 0 := by
    by_contra hx
    have hpos : 0 < |x| := abs_pos.mpr hx
    linarith [h (|x| / 2) (half_pos hpos)]

private lemma joining_centered_complex
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (lam : SelectedJoining sys W) (i j : Fin k) (hij : i ≠ j)
    (g : Fin k → X → ℂ) (hg : ∀ l, IsBoundedMeasurable (g l))
    (hi : μ[g i | (pinsker i).ms] =ᵐ[μ] 0)
    (hj : Measurable[(pinsker j).ms] (g j)) :
    (∫ y, ∏ l : Fin k, g l (y l) ∂lam.law) = 0 := by
  classical
  let comp (c : Fin k → Bool) (l : Fin k) (x : X) : ℝ :=
    if c l then (g l x).re else (g l x).im
  have hcomp_bd (c : Fin k → Bool) (l : Fin k) : RealBounded (comp c l) := by
    obtain ⟨hm, C, hC⟩ := hg l
    dsimp [comp]
    split
    · exact ⟨Complex.continuous_re.measurable.comp hm, C,
        fun x => (Complex.abs_re_le_norm _).trans (hC x)⟩
    · exact ⟨Complex.continuous_im.measurable.comp hm, C,
        fun x => (Complex.abs_im_le_norm _).trans (hC x)⟩
  have hre_zero : μ[(fun x => (g i x).re) | (pinsker i).ms] =ᵐ[μ] 0 := by
    have h1 := (clm_comp_condExp (pinsker i) Complex.reCLM ((hg i).integrable (μ := μ))).symm
    filter_upwards [h1, hi] with x hx hy
    change μ[(fun z => Complex.reCLM (g i z)) | (pinsker i).ms] x = 0
    rw [hx, hy, Pi.zero_apply, map_zero]
  have him_zero : μ[(fun x => (g i x).im) | (pinsker i).ms] =ᵐ[μ] 0 := by
    have h1 := (clm_comp_condExp (pinsker i) Complex.imCLM ((hg i).integrable (μ := μ))).symm
    filter_upwards [h1, hi] with x hx hy
    change μ[(fun z => Complex.imCLM (g i z)) | (pinsker i).ms] x = 0
    rw [hx, hy, Pi.zero_apply, map_zero]
  have hcomp_hi (c : Fin k → Bool) : μ[comp c i | (pinsker i).ms] =ᵐ[μ] 0 := by
    dsimp [comp]
    split
    · exact hre_zero
    · exact him_zero
  have hcomp_hj (c : Fin k → Bool) : Measurable[(pinsker j).ms] (comp c j) := by
    dsimp [comp]
    split
    · exact Complex.continuous_re.measurable.comp hj
    · exact Complex.continuous_im.measurable.comp hj
  let coeff (c : Fin k → Bool) : ℂ := ∏ l : Fin k, if c l then (1 : ℂ) else Complex.I
  have hexp (y : Fin k → X) :
      (∏ l : Fin k, g l (y l)) =
        ∑ c : Fin k → Bool, coeff c * ((∏ l : Fin k, comp c l (y l) : ℝ) : ℂ) := by
    have hsplit (l : Fin k) :
        g l (y l) = ∑ b : Bool, (if b then (1 : ℂ) else Complex.I) *
          ((if b then (g l (y l)).re else (g l (y l)).im : ℝ) : ℂ) := by
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, one_mul]
      rw [mul_comm Complex.I]
      exact (Complex.re_add_im (g l (y l))).symm
    trans (∏ l : Fin k, ∑ b : Bool, (if b then (1 : ℂ) else Complex.I) *
        ((if b then (g l (y l)).re else (g l (y l)).im : ℝ) : ℂ))
    · exact Finset.prod_congr rfl fun l _ => hsplit l
    · rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro c _
      dsimp [coeff, comp]
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
  simp_rw [hexp]
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro c _
    rw [integral_const_mul, integral_complex_ofReal]
    have hzero := joining_centered_real hPinsker lam i j hij (comp c)
      (hcomp_bd c) (hcomp_hi c) (hcomp_hj c)
    rw [hzero, Complex.ofReal_zero, mul_zero]
  · intro c _
    exact ((realBounded_complex (realBounded_prod Finset.univ (fun l (y : Fin k → X) => comp c l (y l))
      (fun l _ => realBounded_comp (hcomp_bd c l) (measurable_pi_apply l)))).integrable).const_mul _

end Joining

section Averages

variable {k : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X}

private lemma averages_congr_ae (sys : CommutingSystem k X μ)
    {f g : Fin k → X → ℂ} (h : ∀ i, f i =ᵐ[μ] g i) :
    ∀ᵐ x ∂μ, ∀ N : ℕ, ergodicAverage sys f N x = ergodicAverage sys g N x := by
  have hall : ∀ᵐ x ∂μ, ∀ i : Fin k, ∀ n : ℕ,
      f i ((sys.S i)^[n] x) = g i ((sys.S i)^[n] x) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro n
    exact ((sys.measurePreserving i).iterate n).quasiMeasurePreserving.ae (h i)
  filter_upwards [hall] with x hx
  intro N
  unfold ergodicAverage
  exact congrArg ((N : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun n _ =>
    Finset.prod_congr rfl fun i _ => hx i (n + 1))

private lemma averages_zero_coordinate (sys : CommutingSystem k X μ)
    (g : Fin k → X → ℂ) (j : Fin k) (hj : g j =ᵐ[μ] 0) :
    ∀ᵐ x ∂μ, ∀ N : ℕ, ergodicAverage sys g N x = 0 := by
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, g j ((sys.S j)^[n] x) = 0 := by
    rw [ae_all_iff]
    intro n
    exact ((sys.measurePreserving j).iterate n).quasiMeasurePreserving.ae hj
  filter_upwards [hall] with x hx
  intro N
  unfold ergodicAverage
  have hz (n : ℕ) : (∏ i : Fin k, g i ((sys.S i)^[n + 1] x)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hx (n + 1))
  simp_rw [hz]
  simp

private lemma convergesAE_congr (sys : CommutingSystem k X μ)
    {f g : Fin k → X → ℂ} (h : ∀ i, f i =ᵐ[μ] g i)
    (hf : ConvergesAE sys f) : ConvergesAE sys g := by
  filter_upwards [hf, averages_congr_ae sys h] with x hx heq
  obtain ⟨L, hL⟩ := hx
  exact ⟨L, hL.congr' (Eventually.of_forall heq)⟩

private lemma prod_subset_choice (s : Finset (Fin k)) (a b : Fin k → ℂ) :
    (∏ i : Fin k, if i ∈ s then a i else b i) =
      (∏ i ∈ s, a i) * ∏ i ∈ Finset.univ \ s, b i := by
  classical
  rw [← Finset.prod_sdiff (Finset.subset_univ s)
    (f := fun i => if i ∈ s then a i else b i), mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]

private lemma averages_expansion (sys : CommutingSystem k X μ)
    (f p d : Fin k → X → ℂ) (h : ∀ i x, f i x = p i x + d i x)
    (N : ℕ) (x : X) :
    ergodicAverage sys f N x =
      ∑ s : Finset (Fin k),
        ergodicAverage sys (fun i => if i ∈ s then p i else d i) N x := by
  classical
  have hpow : (Finset.univ : Finset (Fin k)).powerset =
      (Finset.univ : Finset (Finset (Fin k))) := by
    ext s
    simp
  have heq (n : ℕ) :
      (∏ i : Fin k, f i ((sys.S i)^[n + 1] x)) =
        ∑ s : Finset (Fin k), ∏ i : Fin k,
          (if i ∈ s then p i else d i) ((sys.S i)^[n + 1] x) := by
    simp_rw [h]
    rw [Finset.prod_add, hpow]
    apply Finset.sum_congr rfl
    intro s _
    have hchoice := prod_subset_choice s
      (fun i => p i ((sys.S i)^[n + 1] x))
      (fun i => d i ((sys.S i)^[n + 1] x))
    simpa only [ite_apply] using hchoice.symm
  unfold ergodicAverage
  simp_rw [heq]
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma averages_mixed_expansion (hk : 3 ≤ k) (sys : CommutingSystem k X μ)
    (f p d : Fin k → X → ℂ) (h : ∀ i x, f i x = p i x + d i x)
    (N : ℕ) (x : X) :
    ergodicAverage sys f N x - ergodicAverage sys p N x - ergodicAverage sys d N x =
      ∑ s ∈ ((Finset.univ : Finset (Finset (Fin k))).erase Finset.univ).erase ∅,
        ergodicAverage sys (fun i => if i ∈ s then p i else d i) N x := by
  classical
  have hne : (∅ : Finset (Fin k)) ≠ Finset.univ := by
    intro he
    have hi : (⟨0, by omega⟩ : Fin k) ∈ (∅ : Finset (Fin k)) := by
      rw [he]
      exact Finset.mem_univ _
    simp at hi
  have hmem : (∅ : Finset (Fin k)) ∈
      (Finset.univ : Finset (Finset (Fin k))).erase Finset.univ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [Finset.sum_erase_eq_sub hmem,
    Finset.sum_erase_eq_sub (Finset.mem_univ (Finset.univ : Finset (Fin k))),
    averages_expansion sys f p d h]
  simp

private lemma mixed_implies_remainder (hk : 3 ≤ k) (sys : CommutingSystem k X μ)
    (f p d : Fin k → X → ℂ) (h : ∀ i x, f i x = p i x + d i x)
    (hmix : ∀ mask : Fin k → Bool, (∃ i, mask i = true) → (∃ j, mask j = false) →
      ∀ᵐ x ∂μ, Tendsto
        (fun N : ℕ => ergodicAverage sys (fun i => if mask i then p i else d i) N x)
        atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto
      (fun N : ℕ => ergodicAverage sys f N x - ergodicAverage sys p N x -
        ergodicAverage sys d N x) atTop (𝓝 0) := by
  classical
  let M := ((Finset.univ : Finset (Finset (Fin k))).erase Finset.univ).erase ∅
  have hall : ∀ᵐ x ∂μ, ∀ s : Finset (Fin k), s ∈ M →
      Tendsto (fun N : ℕ =>
        ergodicAverage sys (fun i => if i ∈ s then p i else d i) N x)
        atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro s
    by_cases hs : s ∈ M
    · have hs0 : s ≠ ∅ := (Finset.mem_erase.mp hs).1
      have hs1 : s ≠ Finset.univ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hs0
      have hex : ∃ j : Fin k, j ∉ s := by
        by_contra hcontra
        push Not at hcontra
        exact hs1 (Finset.eq_univ_of_forall hcontra)
      obtain ⟨j, hj⟩ := hex
      have hmask := hmix (fun l => decide (l ∈ s))
        ⟨i, by simp [hi]⟩ ⟨j, by simp [hj]⟩
      filter_upwards [hmask] with x hx
      intro _
      simpa using hx
    · exact Eventually.of_forall (fun _ h' => (hs h').elim)
  filter_upwards [hall] with x hx
  have hsum := tendsto_finsetSum M (fun s hs => hx s hs)
  have heq (N : ℕ) :
      ergodicAverage sys f N x - ergodicAverage sys p N x - ergodicAverage sys d N x =
        ∑ s ∈ M, ergodicAverage sys (fun i => if i ∈ s then p i else d i) N x :=
    averages_mixed_expansion hk sys f p d h N x
  simp_rw [heq]
  simpa using hsum

end Averages

section Reduction

variable {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]

private lemma mixed_term_zero (hk : 3 ≤ k)
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (pinsker : Fin k → SubSigmaAlgebra X)
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (f : Fin k → X → ℂ) (hf : ∀ i, IsBoundedMeasurable (f i))
    (p' : Fin k → X → ℂ) (hp' : ∀ i, IsBoundedMeasurable (p' i))
    (hp'm : ∀ i, Measurable[(pinsker i).ms] (p' i))
    (hp'e : ∀ i, p' i =ᵐ[μ] μ[f i | (pinsker i).ms])
    (mask : Fin k → Bool) (htrue : ∃ j, mask j = true)
    (hfalse : ∃ i, mask i = false) :
    let p := fun i => μ[f i | (pinsker i).ms]
    let d := fun i x => f i x - p i x
    ∀ᵐ x ∂μ, Tendsto
      (fun N : ℕ => ergodicAverage sys (fun i => if mask i then p i else d i) N x)
      atTop (𝓝 0) := by
  intro p d
  obtain ⟨j, hj⟩ := htrue
  obtain ⟨i, hi⟩ := hfalse
  have hij : i ≠ j := by
    intro he
    subst j
    simp [hi] at hj
  let d' := fun l x => f l x - p' l x
  let g := fun l => if mask l then p' l else d' l
  have hd' (l : Fin k) : IsBoundedMeasurable (d' l) :=
    complexBounded_sub (hf l) (hp' l)
  have hg (l : Fin k) : IsBoundedMeasurable (g l) := by
    dsimp [g]
    split
    · exact hp' l
    · exact hd' l
  have hgi : g i = d' i := by simp [g, hi]
  have hgj : g j = p' j := by simp [g, hj]
  have hdi : d' i =ᵐ[μ] (fun x => f i x - μ[f i | (pinsker i).ms] x) := by
    filter_upwards [hp'e i] with x hx
    simp [d', hx]
  have hcenter : μ[g i | (pinsker i).ms] =ᵐ[μ] 0 := by
    rw [hgi]
    exact (condExp_congr_ae hdi).trans
      (centered_condExp (hf i).integrable (pinsker i))
  have hcenterW : μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 :=
    centered_smaller (m := (W i).sigmaAlgebra) (M := pinsker i)
      (hPinsker.W_le i) hcenter
  have hnorm := hW.ps_sec11_norm_zero g hg ⟨i, hcenterW⟩
  have hzero : ∀ lam : SelectedJoining sys W, lam.HasPairMarginals →
      (∫ y, ∏ l : Fin k, g l (y l) ∂lam.law) = 0 := by
    intro lam _
    exact joining_centered_complex hPinsker lam i j hij g hg hcenter
      (by rw [hgj]; exact hp'm j)
  have ht := ae_tendsto_zero_of_all_selected_zero hk sys hPk W hW g hg hnorm hzero
  have heq (l : Fin k) : g l =ᵐ[μ] (if mask l then p l else d l) := by
    filter_upwards [hp'e l] with x hx
    cases hml : mask l <;> simp [g, d', d, p, hml, hx]
  filter_upwards [ht, averages_congr_ae sys heq] with x hx he
  exact hx.congr' (Eventually.of_forall he)

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma convergence_from_remainder (sys : CommutingSystem k X μ)
    (f p d : Fin k → X → ℂ)
    (hr : ∀ᵐ x ∂μ, Tendsto
      (fun N : ℕ => ergodicAverage sys f N x - ergodicAverage sys p N x -
        ergodicAverage sys d N x) atTop (𝓝 0))
    (hp : ConvergesAE sys p)
    (j : Fin k) (hj : d j =ᵐ[μ] 0) :
    ConvergesAE sys f := by
  filter_upwards [hr, hp, averages_zero_coordinate sys d j hj] with x hx hy hz
  obtain ⟨L, hL⟩ := hy
  refine ⟨L, ?_⟩
  have ht := hx.add hL
  rw [zero_add] at ht
  apply ht.congr'
  exact Eventually.of_forall fun N => by simp [hz N]

end Reduction

/-- **Theorem 7 (`thm:entropy`, §6)**:
Relative Pinsker factor projection and mixed-term vanishing without any periodicity assumption. -/
theorem theorem_7_relative_entropy
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (pinsker : Fin k → SubSigmaAlgebra X)
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    let p : Fin k → X → ℂ := fun i => μ[f i | (pinsker i).ms]
    let d : Fin k → X → ℂ := fun i x => f i x - p i x
    (∀ᵐ x ∂μ, Tendsto
      (fun N : ℕ => ergodicAverage sys f N x - ergodicAverage sys p N x - ergodicAverage sys d N x)
      atTop (𝓝 0)) ∧
    (∀ (mask : Fin k → Bool), (∃ i : Fin k, mask i = true) → (∃ j : Fin k, mask j = false) →
      let g : Fin k → X → ℂ := fun i => if mask i then p i else d i
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => ergodicAverage sys g N x) atTop (𝓝 0)) ∧
    ((∃ (i j : Fin k), i ≠ j ∧
      (pinsker i).AEEq μ (W i).sigmaAlgebra ∧
      f j =ᵐ[μ] p j) → ConvergesAE sys f) := by
  classical
  intro p d
  choose p' hp' hp'm hp'e using
    (fun i => bounded_condExp_version (μ := μ) (hf i) (pinsker i))
  have hmix : ∀ mask : Fin k → Bool, (∃ i, mask i = true) → (∃ j, mask j = false) →
      ∀ᵐ x ∂μ, Tendsto
        (fun N : ℕ => ergodicAverage sys (fun i => if mask i then p i else d i) N x)
        atTop (𝓝 0) := by
    intro mask ht hfals
    exact mixed_term_zero hk sys hPk W hW pinsker hPinsker f hf p' hp' hp'm hp'e
      mask ht hfals
  have hsplit : ∀ i x, f i x = p i x + d i x := by
    intro i x
    dsimp [d]
    ring
  have hr := mixed_implies_remainder hk sys f p d hsplit hmix
  refine ⟨hr, hmix, ?_⟩
  rintro ⟨i, j, hij, hEq, hj⟩
  have hfix : p' i =ᵐ[μ] μ[p' i | (W i).sigmaAlgebra.ms] :=
    condExp_fixed_of_AELe hEq.1 (hp' i) (hp'm i)
  have hconv' : ConvergesAE sys p' :=
    hW.ps_thm28_factor_conv hPk p' hp' ⟨i, hfix⟩
  have hconv : ConvergesAE sys p := convergesAE_congr sys hp'e hconv'
  have hdj : d j =ᵐ[μ] 0 := by
    filter_upwards [hj] with x hx
    change f j x - p j x = 0
    exact sub_eq_zero.mpr hx
  exact convergence_from_remainder sys f p d hr hconv j hdj

end SpectralErgodicAverages
