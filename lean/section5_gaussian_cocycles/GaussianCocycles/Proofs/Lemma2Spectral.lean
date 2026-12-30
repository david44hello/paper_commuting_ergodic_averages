-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GaussianCocycles.Defs
public import GaussianCocycles.Infra.Birkhoff
public import GaussianCocycles.Infra.Complexify
public import GaussianCocycles.Infra.ErgodicTools
public import GaussianCocycles.Infra.Spectral
public import GaussianCocycles.Infra.SpectralExists
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic

/-!
# Spectral decomposition and discrete-tail decay for Lemma 2 (`lem:gaussian-pairs`)

Provides Steps 2 and 3 of Lemma 2:
1. `measurable_spectral_atoms_decomp`: measurable enumeration of spectral atoms of a measurable
   family of orthogonal operators `V(y) : H ≃ₗᵢ[ℝ] H` via spectral-measure quantiles and
   von Neumann mean ergodic eigenprojections, producing pairwise orthogonal eigenvectors
   `f_atom a y` and a real continuous component `f_cont y` satisfying Wiener's lemma on every fiber.
2. `discrete_tail_cesaro_ae_zero`: Cauchy–Schwarz bound `∑_{a < m} ‖b a y‖ ≤ ‖v_i‖ * ‖v_j‖` and
   almost-sure decay of the Cesàro tail sums via Birkhoff and conditional dominated convergence.
-/

@[expose] public section

namespace GaussianCocycles

open MeasureTheory Filter Topology Complex

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν]
  {R : Z ≃ᵐ Z}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

private lemma spectral_sm_sum {X E ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (stronglyMeasurable_const :
      StronglyMeasurable (fun _ : X => (0 : E)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma spectral_sm_limit {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [TopologicalSpace.SeparableSpace E]
    (f : ℕ → X → E) (hf : ∀ n, StronglyMeasurable (f n))
    {g : X → E} (h : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    StronglyMeasurable g := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  exact (measurable_of_tendsto_metrizable (fun n => (hf n).measurable)
    (tendsto_pi_nhds.mpr h)).stronglyMeasurable

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma spectral_inner_self (x : E) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x

private lemma spectral_norm_le_of_inner {x y : E}
    (h : inner ℂ x y = inner ℂ x x) : ‖x‖ ≤ ‖y‖ := by
  have hh := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [h, spectral_inner_self, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hh
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact norm_nonneg _
  · rw [sq] at hh
    exact le_of_mul_le_mul_left hh (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))

private lemma spectral_inner_sum_self (f : ℕ → E)
    (ho : ∀ a b, a ≠ b → inner ℂ (f a) (f b) = 0)
    (s : Finset ℕ) :
    inner ℂ (∑ a ∈ s, f a) (∑ a ∈ s, f a) =
      ∑ a ∈ s, inner ℂ (f a) (f a) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [inner_sum, Finset.sum_eq_single_of_mem a ha]
  intro b _ hba
  exact ho a b (Ne.symm hba)

private lemma spectral_norm_sum_sq (f : ℕ → E)
    (ho : ∀ a b, a ≠ b → inner ℂ (f a) (f b) = 0)
    (s : Finset ℕ) :
    ‖∑ a ∈ s, f a‖ ^ 2 = ∑ a ∈ s, ‖f a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← spectral_inner_self, spectral_inner_sum_self f ho]
  exact Finset.sum_congr rfl (fun a _ => spectral_inner_self (f a))

private lemma spectral_orthogonal_summable [CompleteSpace E]
    (f : ℕ → E) (v : E)
    (ho : ∀ a b, a ≠ b → inner ℂ (f a) (f b) = 0)
    (hp : ∀ a, inner ℂ (f a) v = inner ℂ (f a) (f a)) :
    Summable f := by
  have hb (s : Finset ℕ) : ∑ a ∈ s, ‖f a‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← spectral_norm_sum_sq f ho s]
    have h : ‖∑ a ∈ s, f a‖ ≤ ‖v‖ := by
      apply spectral_norm_le_of_inner
      rw [spectral_inner_sum_self f ho s, sum_inner]
      exact Finset.sum_congr rfl (fun a _ => hp a)
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hs : Summable (fun a => ‖f a‖ ^ 2) :=
    summable_of_sum_range_le (fun a => sq_nonneg _) (fun m => hb (Finset.range m))
  rw [summable_iff_vanishing_norm] at hs ⊢
  intro ε hε
  obtain ⟨s, hs⟩ := hs (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t ht => ?_⟩
  have h := hs t ht
  rw [Real.norm_eq_abs, abs_of_nonneg
    (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h
  rw [← spectral_norm_sum_sq f ho t] at h
  nlinarith [norm_nonneg (∑ i ∈ t, f i)]

private lemma spectral_coeff_bound (f : ℕ → E) (v : E)
    (ho : ∀ a b, a ≠ b → inner ℂ (f a) (f b) = 0)
    (s : Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∑ a ∈ s, ‖f a‖ ^ 2 ≤ C ^ 2) :
    ∑ a ∈ s, ‖inner ℂ v (f a)‖ ≤ C * ‖v‖ := by
  classical
  let b : ℕ → ℂ := fun a => inner ℂ v (f a)
  let d : ℕ → ℂ := fun a => (‖b a‖ : ℂ) / b a
  let g : ℕ → E := fun a => d a • f a
  have hd (a : ℕ) : d a * b a = (‖b a‖ : ℂ) := by
    by_cases h : b a = 0
    · simp [d, h]
    · exact div_mul_cancel₀ _ h
  have hd' (a : ℕ) : ‖d a‖ ≤ 1 := by
    by_cases h : b a = 0
    · simp [d, h]
    · simp [d, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), norm_ne_zero_iff.mpr h]
  have hg (a b : ℕ) (h : a ≠ b) : inner ℂ (g a) (g b) = 0 := by
    simp only [g, inner_smul_left, inner_smul_right, ho a b h, mul_zero]
  have hgn (a : ℕ) : ‖g a‖ ≤ ‖f a‖ := by
    dsimp [g]
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hd' a)
  have hsum : ‖∑ a ∈ s, g a‖ ≤ C := by
    have hsq : ‖∑ a ∈ s, g a‖ ^ 2 ≤ C ^ 2 := by
      rw [spectral_norm_sum_sq g hg]
      exact (Finset.sum_le_sum (fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hgn a) 2)).trans hb
    nlinarith [norm_nonneg (∑ a ∈ s, g a)]
  have heq : inner ℂ v (∑ a ∈ s, g a) =
      ((∑ a ∈ s, ‖b a‖ : ℝ) : ℂ) := by
    rw [inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [show g a = d a • f a from rfl, inner_smul_right]
    exact hd a
  have hcs := norm_inner_le_norm (𝕜 := ℂ) v (∑ a ∈ s, g a)
  rw [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun a _ => norm_nonneg _))] at hcs
  change ∑ a ∈ s, ‖b a‖ ≤ C * ‖v‖
  exact hcs.trans ((mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans_eq (mul_comm _ _))

end Hilbert

private lemma spectral_ec_home (t : CircleT) :
    eCircle t =
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero t : Circle) : ℂ) := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let c : ℂ := (e t : Circle)
  have hc : ‖c‖ = 1 := by simp [c]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  let U : ℂ ≃ₗᵢ[ℂ] ℂ :=
    { toFun := fun x => c * x
      invFun := fun x => c⁻¹ * x
      left_inv := fun x => by
        change c⁻¹ * (c * x) = x
        rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      right_inv := fun x => by
        change c * (c⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      map_add' := fun x y => mul_add c x y
      map_smul' := fun a x => by
        change c * (a * x) = a * (c * x)
        exact mul_left_comm _ _ _
      norm_map' := fun x => by
        change ‖c * x‖ = ‖x‖
        rw [norm_mul, hc, one_mul] }
  have hop : CSZPort.op U = algebraMap ℂ (ℂ →L[ℂ] ℂ) c := by
    rw [Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext
    intro x
    rfl
  have hs : c ∈ spectrum ℂ (CSZPort.op U) := by
    rw [hop]
    change ¬ IsUnit (algebraMap ℂ (ℂ →L[ℂ] ℂ) c -
      algebraMap ℂ (ℂ →L[ℂ] ℂ) c)
    rw [sub_self]
    exact not_isUnit_zero
  let z : spectrum ℂ (CSZPort.op U) := ⟨c, hs⟩
  have hz : CSZPort.specToCircle U z = e t := Subtype.ext rfl
  have ht : CSZPort.specToTorus U z = t := by
    change e.symm (CSZPort.specToCircle U z) = t
    rw [hz, e.symm_apply_apply]
  have he := CSZPort.fourier_specToTorus U z
  rw [ht] at he
  exact he

private lemma spectral_ec_norm (t : CircleT) : ‖eCircle t‖ = 1 := by
  rw [spectral_ec_home]
  simp

private lemma spectral_ec_injective : Function.Injective eCircle := by
  intro s t h
  rw [spectral_ec_home, spectral_ec_home] at h
  exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).injective
    (Subtype.ext h)

private lemma spectral_ec_star (t : CircleT) :
    (starRingEnd ℂ) (eCircle t) * eCircle t = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, spectral_ec_norm]
  simp

private lemma spectral_ec_conj (t : CircleT) :
    ∃ s : CircleT, eCircle s = (starRingEnd ℂ) (eCircle t) := by
  let z : Circle := ⟨(starRingEnd ℂ) (eCircle t), by
    change (starRingEnd ℂ) (eCircle t) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    simp [spectral_ec_norm]⟩
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  refine ⟨e.symm z, ?_⟩
  rw [spectral_ec_home]
  change ((e (e.symm z) : Circle) : ℂ) = _
  rw [e.apply_symm_apply]

section Eigenprojections

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma spectral_eigen_orth (U : E ≃ₗᵢ[ℂ] E)
    {s t : CircleT} {x y : E}
    (hx : U x = eCircle s • x) (hy : U y = eCircle t • y)
    (hst : s ≠ t) : inner ℂ x y = 0 := by
  have h := U.inner_map_map x y
  rw [hx, hy, inner_smul_left, inner_smul_right, ← mul_assoc] at h
  have hc : (starRingEnd ℂ) (eCircle s) * eCircle t ≠ 1 := by
    intro he
    apply hst
    apply spectral_ec_injective
    have hn : (starRingEnd ℂ) (eCircle s) ≠ 0 := by
      intro hh
      have h1 := spectral_ec_star s
      rw [hh, zero_mul] at h1
      exact zero_ne_one h1
    exact mul_left_cancel₀ hn ((spectral_ec_star s).trans he.symm)
  have hz : ((starRingEnd ℂ) (eCircle s) * eCircle t - 1) * inner ℂ x y = 0 := by
    rw [sub_mul, one_mul, sub_eq_zero]
    exact h
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

private noncomputable def spectral_wave (U : E ≃ₗᵢ[ℂ] E) (v : E)
    (t : CircleT) (N : ℕ) : E :=
  ∑ n ∈ Finset.range N,
    ((N : ℂ)⁻¹ * (starRingEnd ℂ) (AddCircle.fourier (n : ℤ) t)) • (U ^ (n : ℤ)) v

variable [CompleteSpace E]

private lemma spectral_wave_limit (U : E ≃ₗᵢ[ℂ] E) (v : E) (t : CircleT) :
    ∃ w : E, Tendsto (spectral_wave U v t) atTop (𝓝 w) ∧
      U w = eCircle t • w ∧
      ∀ z : E, U z = eCircle t • z → inner ℂ z w = inner ℂ z v := by
  let T : E →L[ℂ] E := (starRingEnd ℂ) (eCircle t) • (U : E →L[ℂ] E)
  have hnorm (x : E) : ‖T x‖ = ‖x‖ := by
    change ‖(starRingEnd ℂ) (eCircle t) • U x‖ = _
    rw [norm_smul, U.norm_map]
    simp [spectral_ec_norm]
  have hT : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro x
    rw [hnorm, one_mul]
  have hex : ∃ w : E, Tendsto
      (fun n : ℕ => birkhoffAverage ℂ T id n v) atTop (𝓝 w) := by
    exact ⟨_, T.tendsto_birkhoffAverage_orthogonalProjection hT v⟩
  obtain ⟨w, hw⟩ := hex
  let B : ℕ → E := fun n => ∑ i ∈ Finset.range n, T^[i] v
  have hA : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • B n) atTop (𝓝 w) := by
    simpa only [birkhoffAverage, birkhoffSum, id_eq, B] using hw
  have hit (n : ℕ) :
      T^[n] v = (starRingEnd ℂ) (AddCircle.fourier (n : ℤ) t) •
        (U ^ (n : ℤ)) v := by
    rw [CSZPort.fourier_eq_pow, map_pow, zpow_natCast]
    change T^[n] v = ((starRingEnd ℂ) (eCircle t)) ^ n • (U ^ n) v
    induction n with
    | zero =>
      rw [Function.iterate_zero_apply, pow_zero, pow_zero, one_smul]
      rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, pow_succ, pow_succ' U]
      exact smul_smul _ _ _
  have hWave : Tendsto (spectral_wave U v t) atTop (𝓝 w) := by
    refine hA.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [B, spectral_wave]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hit, smul_smul]
  have hiter (n : ℕ) : ‖T^[n] v‖ = ‖v‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hnorm, ih]
  have htel (n : ℕ) : T (B n) - B n = T^[n] v - v := by
    dsimp [B]
    rw [map_sum, ← Finset.sum_sub_distrib]
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
      (Finset.sum_range_sub (fun i => T^[i] v) n)
  have hzero : Tendsto
      (fun n : ℕ => ‖T ((n : ℂ)⁻¹ • B n) - (n : ℂ)⁻¹ • B n‖)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (‖v‖ + ‖v‖)) atTop (𝓝 0) := by
      simpa using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).mul_const
            (‖v‖ + ‖v‖)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    rw [map_smul, ← smul_sub, htel, norm_smul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans_eq (by rw [hiter])
  have hfix : T w = w := by
    have hlim := (((T.continuous.tendsto w).comp hA).sub hA).norm
    have he : ‖T w - w‖ = 0 := tendsto_nhds_unique hlim hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp he)
  have heig : U w = eCircle t • w := by
    calc
      U w = eCircle t • T w := by
        change U w = eCircle t • ((starRingEnd ℂ) (eCircle t) • U w)
        rw [smul_smul, mul_comm, spectral_ec_star, one_smul]
      _ = eCircle t • w := by rw [hfix]
  refine ⟨w, hWave, heig, ?_⟩
  intro z hz
  have hstep (x : E) : inner ℂ z (T x) = inner ℂ z x := by
    change inner ℂ z ((starRingEnd ℂ) (eCircle t) • U x) = _
    rw [inner_smul_right]
    have h := U.inner_map_map z x
    rw [hz, inner_smul_left] at h
    exact h
  have hi (n : ℕ) : inner ℂ z (T^[n] v) = inner ℂ z v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', hstep, ih]
  have hc : Continuous (fun x : E => inner ℂ z x) :=
    continuous_const.inner continuous_id
  have hlim : Tendsto (fun n : ℕ => inner ℂ z ((n : ℂ)⁻¹ • B n))
      atTop (𝓝 (inner ℂ z w)) := (hc.tendsto w).comp hA
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  dsimp [B]
  rw [inner_smul_right, inner_sum]
  simp only [hi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]

private noncomputable def spectral_proj (U : E ≃ₗᵢ[ℂ] E) (v : E) (t : CircleT) : E :=
  (spectral_wave_limit U v t).choose

private lemma spectral_proj_lim (U : E ≃ₗᵢ[ℂ] E) (v : E) (t : CircleT) :
    Tendsto (spectral_wave U v t) atTop (𝓝 (spectral_proj U v t)) :=
  (spectral_wave_limit U v t).choose_spec.1

private lemma spectral_proj_eigen (U : E ≃ₗᵢ[ℂ] E) (v : E) (t : CircleT) :
    U (spectral_proj U v t) = eCircle t • spectral_proj U v t :=
  (spectral_wave_limit U v t).choose_spec.2.1

private lemma spectral_proj_inner (U : E ≃ₗᵢ[ℂ] E) (v : E) (t : CircleT)
    {z : E} (hz : U z = eCircle t • z) :
    inner ℂ z (spectral_proj U v t) = inner ℂ z v :=
  (spectral_wave_limit U v t).choose_spec.2.2 z hz

private lemma spectral_no_atoms (U : E ≃ₗᵢ[ℂ] E) (v : E)
    (hv : ∀ t : CircleT, ∀ z : E, U z = eCircle t • z → inner ℂ z v = 0)
    (t : CircleT) :
    CSZPort.specMeasure U v {t} = 0 := by
  let σ := CSZPort.specMeasure U v
  have hs := CSZPort.hasSpectralMeasure_specMeasure U v
  letI : IsFiniteMeasure σ := hs.isFinite
  have hp : spectral_proj U v t = 0 := by
    have hh := spectral_proj_inner U v t (spectral_proj_eigen U v t)
    rw [hv t _ (spectral_proj_eigen U v t)] at hh
    exact inner_self_eq_zero.mp hh
  have ht : Tendsto (fun n => ‖spectral_wave U v t n‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hp, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (spectral_proj_lim U v t).norm.pow 2
  have he : (σ {t}).toReal = 0 :=
    tendsto_nhds_unique (hs.tendsto_norm_birkhoff_sq t) ht
  change σ {t} = 0
  rw [← ENNReal.ofReal_toReal (measure_ne_top σ {t}), he, ENNReal.ofReal_zero]

end Eigenprojections

private lemma spectral_sm_apply
    (V : Z → (H ≃ₗᵢ[ℝ] H))
    (hV : ∀ v : H, StronglyMeasurable (fun y => V y v))
    {g : Z → H} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun y => V y (g y)) := by
  classical
  let u := hg.approx
  have hm (n : ℕ) : StronglyMeasurable (fun y => V y (u n y)) := by
    let F : H → Z → H := fun x =>
      Set.indicator {y | u n y = x} (fun y => V y x)
    have hF (x : H) : StronglyMeasurable (F x) := by
      exact (hV x).indicator ((u n).measurableSet_fiber x)
    have he : (fun y => V y (u n y)) = fun y => ∑ x ∈ (u n).range, F x y := by
      funext y
      rw [Finset.sum_eq_single_of_mem (u n y) ((u n).mem_range_self y)]
      · simp [F]
      · intro x _ hx
        simp [F, Ne.symm hx]
    rw [he]
    exact spectral_sm_sum _ _ hF
  refine spectral_sm_limit (fun n y => V y (u n y)) hm ?_
  intro y
  exact ((V y).continuous.tendsto (g y)).comp (hg.tendsto_approx y)

private lemma spectral_sm_pow
    (V : Z → (H ≃ₗᵢ[ℝ] H))
    (hV : ∀ v : H, StronglyMeasurable (fun y => V y v))
    (v : H) (n : ℕ) :
    StronglyMeasurable (fun y => (V y ^ (n : ℤ)) v) := by
  simp only [zpow_natCast]
  induction n with
  | zero =>
    simp only [pow_zero]
    exact stronglyMeasurable_const
  | succ n ih =>
    simp only [pow_succ']
    exact spectral_sm_apply V hV ih

private lemma spectral_sm_proj
    (V : Z → (H ≃ₗᵢ[ℝ] H))
    (hV : ∀ v : H, StronglyMeasurable (fun y => V y v))
    (v : H) :
    StronglyMeasurable (fun p : Z × CircleT =>
      spectral_proj (Complexify.liftIso (V p.1)) (Complexify.ofReal v) p.2) := by
  let A : ℕ → Z × CircleT → Complexify H := fun N p =>
    spectral_wave (Complexify.liftIso (V p.1)) (Complexify.ofReal v) p.2 N
  have hA (N : ℕ) : StronglyMeasurable (A N) := by
    unfold A spectral_wave
    refine spectral_sm_sum (Finset.range N)
      (fun n (p : Z × CircleT) =>
        ((N : ℂ)⁻¹ * (starRingEnd ℂ) (AddCircle.fourier (n : ℤ) p.2)) •
          (Complexify.liftIso (V p.1) ^ (n : ℤ)) (Complexify.ofReal v)) ?_
    intro n
    have hc : Measurable (fun p : Z × CircleT =>
        (N : ℂ)⁻¹ * (starRingEnd ℂ) (AddCircle.fourier (n : ℤ) p.2)) := by
      exact measurable_const.mul
        (Complex.continuous_conj.measurable.comp
          ((AddCircle.fourier (n : ℤ)).continuous.measurable.comp measurable_snd))
    have hv : StronglyMeasurable (fun p : Z × CircleT =>
        (Complexify.liftIso (V p.1) ^ (n : ℤ)) (Complexify.ofReal v)) := by
      simp only [Complexify.liftIso_zpow_ofReal]
      exact Complexify.ofReal.continuous.comp_stronglyMeasurable
        ((spectral_sm_pow V hV v n).comp_measurable measurable_fst)
    exact hc.stronglyMeasurable.smul hv
  exact spectral_sm_limit A hA (fun p =>
    spectral_proj_lim (Complexify.liftIso (V p.1)) (Complexify.ofReal v) p.2)

private lemma spectral_singleton_selection
    (s : Set (Z × CircleT)) (hs : MeasurableSet s)
    (hu : ∀ y t u, (y, t) ∈ s → (y, u) ∈ s → t = u) :
    ∃ a : Z → CircleT, Measurable a ∧ ∀ y t, (y, t) ∈ s → a y = t := by
  classical
  letI : StandardBorelSpace s := hs.standardBorel
  let g : s → Z := fun x => x.val.1
  let f : s → CircleT := fun x => x.val.2
  have hg : Measurable g := measurable_fst.comp measurable_subtype_coe
  have hf : Measurable f := measurable_snd.comp measurable_subtype_coe
  have hi : Function.Injective g := by
    rintro ⟨⟨y, t⟩, ht⟩ ⟨⟨z, u⟩, hu'⟩ h
    change y = z at h
    subst z
    have he := hu y t u ht hu'
    subst u
    rfl
  have he : MeasurableEmbedding g := hg.measurableEmbedding hi
  refine ⟨Function.extend g f (fun _ => 0), ?_, ?_⟩
  · exact he.measurable_extend hf measurable_const
  · intro y t h
    exact hi.extend_apply f (fun _ => 0) (⟨(y, t), h⟩ : s)

private lemma spectral_enumerate
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace.SeparableSpace E]
    (p : Z × CircleT → E) (hp : StronglyMeasurable p)
    (ho : ∀ y s t, s ≠ t → inner ℂ (p (y, s)) (p (y, t)) = 0) :
    ∃ a : ℕ → Z → CircleT, (∀ n, Measurable (a n)) ∧
      ∀ y t, p (y, t) ≠ 0 → ∃ n, a n y = t := by
  classical
  let d : ℕ → E := TopologicalSpace.denseSeq E
  let S : ℕ → Set (Z × CircleT) := fun n =>
    {x | 2 * ‖p x - d n‖ < ‖p x‖}
  have hS (n : ℕ) : MeasurableSet (S n) := by
    exact measurableSet_lt
      (measurable_const.mul (hp.sub stronglyMeasurable_const).norm.measurable)
      hp.norm.measurable
  have hu (n : ℕ) (y : Z) (s t : CircleT)
      (hs : (y, s) ∈ S n) (ht : (y, t) ∈ S n) : s = t := by
    by_contra hne
    let x := p (y, s)
    let z := p (y, t)
    have hx : ‖x‖ ≤ ‖x - z‖ := by
      apply spectral_norm_le_of_inner
      rw [inner_sub_right, show inner ℂ x z = 0 from ho y s t hne, sub_zero]
    have hz : ‖z‖ ≤ ‖z - x‖ := by
      apply spectral_norm_le_of_inner
      rw [inner_sub_right, show inner ℂ z x = 0 from ho y t s (Ne.symm hne), sub_zero]
    rw [norm_sub_rev] at hz
    have hdist : ‖x - z‖ ≤ ‖x - d n‖ + ‖z - d n‖ := by
      have he : x - z = (x - d n) - (z - d n) := by abel
      calc
        ‖x - z‖ = ‖(x - d n) - (z - d n)‖ := congrArg norm he
        _ ≤ _ := norm_sub_le _ _
    change 2 * ‖x - d n‖ < ‖x‖ at hs
    change 2 * ‖z - d n‖ < ‖z‖ at ht
    linarith
  choose a ha ha' using fun n => spectral_singleton_selection (S n) (hS n) (hu n)
  refine ⟨a, ha, ?_⟩
  intro y t ht
  have hpos : 0 < ‖p (y, t)‖ / 2 := half_pos (norm_pos_iff.mpr ht)
  obtain ⟨n, hn⟩ :=
    (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt (p (y, t)) hpos
  refine ⟨n, ha' n y t ?_⟩
  change 2 * ‖p (y, t) - d n‖ < ‖p (y, t)‖
  have h : ‖p (y, t) - d n‖ < ‖p (y, t)‖ / 2 := by
    simpa only [d, dist_eq_norm, norm_sub_rev] using hn
  linarith

private lemma spectral_real_residual
    (V : H ≃ₗᵢ[ℝ] H) (v : H) (r : Complexify H)
    (f : ℕ → Complexify H) (a : ℕ → CircleT)
    (he : ∀ n, Complexify.liftIso V (f n) = eCircle (a n) • f n)
    (hs : HasSum f (Complexify.ofReal v - r))
    (hr : ∀ t : CircleT, ∀ z : Complexify H,
      Complexify.liftIso V z = eCircle t • z → inner ℂ z r = 0) :
    r = Complexify.ofReal r.re ∧ ‖r‖ ≤ ‖v‖ := by
  have hc : ∀ t : CircleT, ∀ z : Complexify H,
      Complexify.liftIso V z = eCircle t • z →
        inner ℂ z (Complexify.conj r) = 0 := by
    intro t z hz
    obtain ⟨s, hst⟩ := spectral_ec_conj t
    have he' : Complexify.liftIso V (Complexify.conj z) =
        eCircle s • Complexify.conj z := by
      rw [Complexify.liftIso_conj, hz, Complexify.conj_smul, hst]
    have h := hr s _ he'
    apply Complex.ext
    · have hh := congrArg Complex.re h
      simpa [Complexify.inner_re_eq, inner_neg_left, inner_neg_right] using hh
    · have hh := congrArg Complex.im h
      simp only [Complexify.inner_im_eq, Complexify.conj_re, Complexify.conj_im,
        inner_neg_left, inner_neg_right, Complex.zero_im] at hh ⊢
      linarith
  have hd (w : Complexify H)
      (hw : ∀ t : CircleT, ∀ z : Complexify H,
        Complexify.liftIso V z = eCircle t • z → inner ℂ z w = 0) :
      inner ℂ (Complexify.ofReal v - r) w = 0 := by
    have hcont : Continuous (fun x : Complexify H => inner ℂ x w) :=
      continuous_id.inner continuous_const
    have hlim := (hcont.tendsto (Complexify.ofReal v - r)).comp hs.tendsto_sum_nat
    have hz : Tendsto (fun m : ℕ => inner ℂ (∑ i ∈ Finset.range m, f i) w)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
      change 0 = inner ℂ (∑ i ∈ Finset.range m, f i) w
      rw [sum_inner]
      exact (Finset.sum_eq_zero (fun i _ => hw (a i) (f i) (he i))).symm
    exact tendsto_nhds_unique hlim hz
  have h1 := hd r hr
  have h2 := hd (Complexify.conj r) hc
  have ha := congrArg Complex.re h1
  have hb := congrArg Complex.re h2
  simp only [Complexify.inner_re_eq, Complexify.sub_re, Complexify.sub_im,
    Complexify.ofReal_re, Complexify.ofReal_im, Complexify.conj_re, Complexify.conj_im,
    zero_sub, inner_neg_left, inner_neg_right, Complex.zero_re,
    real_inner_self_eq_norm_sq] at ha hb
  have him : r.im = 0 := by
    have hsq : ‖r.im‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg r.im])
  have hr' : r = Complexify.ofReal r.re := by
    apply Complexify.ext
    · simp
    · simp [him]
  have hn : ‖r‖ ≤ ‖Complexify.ofReal v‖ := by
    apply spectral_norm_le_of_inner
    have hh : inner ℂ r (Complexify.ofReal v - r) = 0 :=
      inner_eq_zero_symm.mp h1
    rw [inner_sub_right, sub_eq_zero] at hh
    exact hh
  rw [Complexify.ofReal.norm_map] at hn
  exact ⟨hr', hn⟩

private lemma spectral_wiener_real
    (V : H ≃ₗᵢ[ℝ] H) (v : H)
    (hv : ∀ t : CircleT, ∀ z : Complexify H,
      Complexify.liftIso V z = eCircle t • z →
        inner ℂ z (Complexify.ofReal v) = 0) :
    Tendsto (fun N : ℕ =>
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N,
        (inner ℝ ((V ^ (n : ℤ)) v) v) ^ 2) atTop (𝓝 0) := by
  let U := Complexify.liftIso V
  let u := Complexify.ofReal v
  let σ := CSZPort.specMeasure U u
  have hs := CSZPort.hasSpectralMeasure_specMeasure U u
  letI : IsFiniteMeasure σ := hs.isFinite
  have hz (t : CircleT) : σ {t} = 0 := spectral_no_atoms U u hv t
  have hw : Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖CSZPort.sigmaHat σ (n : ℤ)‖ ^ 2)
      atTop (𝓝 0) := by
    by_contra h
    obtain ⟨t, ht⟩ := CSZPort.exists_atom_of_not_tendsto_cesaro_zero (σ := σ) h
    exact ht (hz t)
  let g : ℕ → ℝ := fun n => (inner ℝ ((V ^ (n : ℤ)) v) v) ^ 2
  have hg (n : ℕ) : 0 ≤ g n := sq_nonneg _
  have he (n : ℕ) : ‖CSZPort.sigmaHat σ (n : ℤ)‖ ^ 2 = g n := by
    unfold CSZPort.sigmaHat
    rw [← hs.inner_eq]
    change ‖inner ℂ (Complexify.ofReal v)
      ((Complexify.liftIso V ^ (n : ℤ)) (Complexify.ofReal v))‖ ^ 2 = _
    rw [Complexify.liftIso_zpow_ofReal, Complexify.inner_ofReal,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hw' : Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g n) atTop (𝓝 0) := by
    simpa only [he] using hw
  have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * g 0) atTop (𝓝 0) := by
    simpa using
      (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).mul_const
          (g 0)
  have hlim : Tendsto (fun N : ℕ =>
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g n + (N : ℝ)⁻¹ * g 0) atTop (𝓝 0) := by
    simpa only [add_zero] using hw'.add h0
  change Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g n) atTop (𝓝 0)
  refine squeeze_zero
    (fun N => mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ => hg n)))
    (fun N => ?_) hlim
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum := Finset.sum_range_succ g N
  rw [hset, Finset.sum_insert (by simp)] at hsum
  linarith [hg N]

/-- Step 2 of Lemma 2: measurable spectral decomposition of `ofReal v_i` under the measurable
family of orthogonal operators `V(y) : H ≃ₗᵢ[ℝ] H`.
Produces measurable frequencies `α : ℕ → Z → CircleT`, strongly measurable pairwise orthogonal
eigenvectors `f_atom : ℕ → Z → Complexify H`, and a strongly measurable real continuous component
`f_cont : Z → H` with `‖f_cont y‖ ≤ ‖v_i‖`, orthogonal to all `f_atom a y`, summing with
`f_atom` to `ofReal v_i`, and satisfying Wiener's lemma on every fiber `y`. -/
theorem measurable_spectral_atoms_decomp
    (V : Z → (H ≃ₗᵢ[ℝ] H))
    (hV_meas : ∀ v : H, StronglyMeasurable (fun z : Z => V z v))
    (hV_symm_meas : ∀ v : H, StronglyMeasurable (fun z : Z => (V z).symm v))
    (v_i : H) :
    ∃ (α : ℕ → Z → CircleT) (f_atom : ℕ → Z → Complexify H) (f_cont : Z → H),
      (∀ a : ℕ, Measurable (α a)) ∧
      (∀ a : ℕ, StronglyMeasurable (f_atom a)) ∧
      StronglyMeasurable f_cont ∧
      (∀ y : Z, ‖f_cont y‖ ≤ ‖v_i‖) ∧
      (∀ (a : ℕ) (y : Z),
        Complexify.liftIso (V y) (f_atom a y) = eCircle (α a y) • f_atom a y) ∧
      (∀ (a b : ℕ) (y : Z), a ≠ b → inner ℂ (f_atom a y) (f_atom b y) = 0) ∧
      (∀ (a : ℕ) (y : Z), inner ℂ (f_atom a y) (Complexify.ofReal (f_cont y)) = 0) ∧
      (∀ y : Z, HasSum (fun a : ℕ => f_atom a y)
        (Complexify.ofReal v_i - Complexify.ofReal (f_cont y))) ∧
      (∀ y : Z, Tendsto (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N,
          (inner ℝ ((V y ^ (n : ℤ)) (f_cont y)) (f_cont y)) ^ 2) atTop (𝓝 0)) := by
  classical
  let U : Z → Complexify H ≃ₗᵢ[ℂ] Complexify H := fun y => Complexify.liftIso (V y)
  let u := Complexify.ofReal v_i
  let p : Z × CircleT → Complexify H := fun x => spectral_proj (U x.1) u x.2
  have hp : StronglyMeasurable p := spectral_sm_proj V hV_meas v_i
  have pe (y : Z) (t : CircleT) :
      U y (p (y, t)) = eCircle t • p (y, t) := spectral_proj_eigen (U y) u t
  have po (y : Z) (s t : CircleT) (hne : s ≠ t) :
      inner ℂ (p (y, s)) (p (y, t)) = 0 :=
    spectral_eigen_orth (U y) (pe y s) (pe y t) hne
  obtain ⟨α, hα, hcover⟩ := spectral_enumerate p hp po
  let D : ℕ → Set Z := fun a => {y | ∃ m < a, α m y = α a y}
  have hD (a : ℕ) : MeasurableSet (D a) := by
    have he : D a = ⋃ m : ℕ, ⋃ (_ : m < a), {y | α m y = α a y} := by
      ext y
      simp [D]
    rw [he]
    exact MeasurableSet.iUnion fun m =>
      MeasurableSet.iUnion fun _ => measurableSet_eq_fun (hα m) (hα a)
  let f : ℕ → Z → Complexify H := fun a y =>
    if y ∈ D a then 0 else p (y, α a y)
  have hfm (a : ℕ) : StronglyMeasurable (f a) := by
    have hm : StronglyMeasurable (fun y => p (y, α a y)) :=
      hp.comp_measurable (measurable_id.prodMk (hα a))
    exact stronglyMeasurable_const.piecewise (hD a) hm
  have hfe (a : ℕ) (y : Z) : U y (f a y) = eCircle (α a y) • f a y := by
    dsimp [f]
    split
    · simp
    · exact pe y _
  have hdup (a b : ℕ) (y : Z) (hab : a < b) (he : α a y = α b y) :
      f b y = 0 := by
    have hd : y ∈ D b := ⟨a, hab, he⟩
    simp [f, hd]
  have hfo (a b : ℕ) (y : Z) (hab : a ≠ b) :
      inner ℂ (f a y) (f b y) = 0 := by
    by_cases h : α a y = α b y
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [hdup a b y hlt h, inner_zero_right]
      · rw [hdup b a y hgt h.symm, inner_zero_left]
    · exact spectral_eigen_orth (U y) (hfe a y) (hfe b y) h
  have hfp (a : ℕ) (y : Z) :
      inner ℂ (f a y) u = inner ℂ (f a y) (f a y) := by
    by_cases hd : y ∈ D a
    · simp [f, hd]
    · have heq : f a y = p (y, α a y) := if_neg hd
      rw [heq]
      exact (spectral_proj_inner (U y) u (α a y) (pe y (α a y))).symm
  have hsum (y : Z) : Summable (fun a => f a y) :=
    spectral_orthogonal_summable (fun a => f a y) u
      (fun a b => hfo a b y) (fun a => hfp a y)
  let d : Z → Complexify H := fun y => ∑' a, f a y
  have hdm : StronglyMeasurable d := by
    exact spectral_sm_limit (fun m y => ∑ a ∈ Finset.range m, f a y)
      (fun m => spectral_sm_sum _ f hfm)
      (fun y => (hsum y).hasSum.tendsto_sum_nat)
  let r : Z → Complexify H := fun y => u - d y
  have hrm : StronglyMeasurable r := stronglyMeasurable_const.sub hdm
  have hrs (y : Z) : HasSum (fun a => f a y) (u - r y) := by
    simpa only [r, sub_sub_cancel, d] using (hsum y).hasSum
  have hr (y : Z) (t : CircleT) (z : Complexify H)
      (hz : U y z = eCircle t • z) : inner ℂ z (r y) = 0 := by
    have hc : Continuous (fun x : Complexify H => inner ℂ z x) :=
      continuous_const.inner continuous_id
    have hlim : Tendsto
        (fun m : ℕ => ∑ a ∈ Finset.range m, inner ℂ z (f a y))
        atTop (𝓝 (inner ℂ z (d y))) := by
      simp_rw [← inner_sum]
      exact (hc.tendsto (d y)).comp (hsum y).hasSum.tendsto_sum_nat
    have hlim' : Tendsto
        (fun m : ℕ => ∑ a ∈ Finset.range m, inner ℂ z (f a y))
        atTop (𝓝 (inner ℂ z u)) := by
      by_cases h : ∃ n, α n y = t
      · let k := Nat.find h
        have hk : α k y = t := Nat.find_spec h
        have hkd : y ∉ D k := by
          rintro ⟨m, hm, he⟩
          have hle : k ≤ m := Nat.find_min' h (he.trans hk)
          exact (not_lt_of_ge hle) hm
        have hkf : f k y = p (y, t) := by
          simp only [f, if_neg hkd, hk]
        have hother (a : ℕ) (ha : a ≠ k) :
            inner ℂ z (f a y) = 0 := by
          by_cases ht : α a y = t
          · have hle : k ≤ a := Nat.find_min' h ht
            have hlt : k < a := lt_of_le_of_ne hle (Ne.symm ha)
            rw [hdup k a y hlt (hk.trans ht.symm), inner_zero_right]
          · exact spectral_eigen_orth (U y) hz (hfe a y) (Ne.symm ht)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop k] with m hm
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hm)]
        · rw [hkf]
          exact (spectral_proj_inner (U y) u t hz).symm
        · exact fun a _ ha => hother a ha
      · have hp0 : p (y, t) = 0 := by
          by_contra hne
          exact h (hcover y t hne)
        have hu : inner ℂ z u = 0 := by
          rw [← spectral_proj_inner (U y) u t hz]
          change inner ℂ z (p (y, t)) = 0
          rw [hp0, inner_zero_right]
        rw [hu]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
        symm
        exact Finset.sum_eq_zero fun a _ =>
          spectral_eigen_orth (U y) hz (hfe a y) (fun he => h ⟨a, he.symm⟩)
    have he := tendsto_nhds_unique hlim hlim'
    change inner ℂ z (u - d y) = 0
    rw [inner_sub_right, he, sub_self]
  have hreal (y : Z) : r y = Complexify.ofReal (r y).re ∧ ‖r y‖ ≤ ‖v_i‖ :=
    spectral_real_residual (V y) v_i (r y) (fun a => f a y) (fun a => α a y)
      (fun a => hfe a y) (hrs y) (hr y)
  let c : Z → H := fun y => (r y).re
  have hcm : StronglyMeasurable c :=
    Complexify.continuous_re.comp_stronglyMeasurable hrm
  have hrc (y : Z) : Complexify.ofReal (c y) = r y := (hreal y).1.symm
  refine ⟨α, f, c, hα, hfm, hcm, ?_, hfe, hfo, ?_, ?_, ?_⟩
  · intro y
    rw [← Complexify.ofReal.norm_map (c y), hrc]
    exact (hreal y).2
  · intro a y
    rw [hrc]
    exact hr y (α a y) (f a y) (hfe a y)
  · intro y
    rw [hrc]
    exact hrs y
  · intro y
    apply spectral_wiener_real (V y) (c y)
    intro t z hz
    rw [hrc]
    exact hr y t z hz

private lemma spectral_tail_decay
    (hR : MeasurePreserving R ν ν)
    (b : ℕ → Z → ℂ) (hb : ∀ a, Measurable (b a))
    (C : ℝ)
    (hbound : ∀ m y, ∑ a ∈ Finset.range m, ‖b a y‖ ≤ C)
    (hs : ∀ y, Summable (fun a => ‖b a y‖)) :
    ∀ᵐ z ∂ν, Tendsto (fun m : ℕ =>
      Filter.limsup (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          ∑' a : ℕ, ‖b (m + a) (R^[n] z)‖) atTop) atTop (𝓝 0) := by
  let total : Z → ℝ := fun y => ∑' a, ‖b a y‖
  let part : ℕ → Z → ℝ := fun m y => ∑ a ∈ Finset.range m, ‖b a y‖
  let tail : ℕ → Z → ℝ := fun m y => ∑' a : ℕ, ‖b (m + a) y‖
  have hpart (m : ℕ) : StronglyMeasurable (part m) :=
    spectral_sm_sum (Finset.range m) (fun a y => ‖b a y‖)
      (fun a => (hb a).norm.stronglyMeasurable)
  have hconv (y : Z) : Tendsto (fun m => part m y) atTop (𝓝 (total y)) :=
    (hs y).hasSum.tendsto_sum_nat
  have htotal : StronglyMeasurable total := spectral_sm_limit part hpart hconv
  have htotal_le (y : Z) : total y ≤ C :=
    le_of_tendsto (hconv y) (Eventually.of_forall fun m => hbound m y)
  have htail (m : ℕ) (y : Z) : tail m y = total y - part m y := by
    have h := (hs y).sum_add_tsum_nat_add m
    rw [eq_sub_iff_add_eq]
    simpa only [tail, total, part, add_comm] using h
  have htail_nonneg (m : ℕ) (y : Z) : 0 ≤ tail m y :=
    tsum_nonneg (fun _ => norm_nonneg _)
  have htail_le (m : ℕ) (y : Z) : tail m y ≤ C := by
    rw [htail]
    exact (sub_le_self _ (Finset.sum_nonneg (fun a _ => norm_nonneg _))).trans
      (htotal_le y)
  have htail_meas (m : ℕ) : StronglyMeasurable (tail m) := by
    have he : tail m = fun y => total y - part m y := funext (htail m)
    rw [he]
    exact htotal.sub (hpart m)
  have hdom (m : ℕ) : ∀ᵐ y ∂ν, |tail m y| ≤ C := by
    exact Eventually.of_forall fun y => by
      rw [abs_of_nonneg (htail_nonneg m y)]
      exact htail_le m y
  have hint (m : ℕ) : Integrable (tail m) ν := by
    apply (integrable_const C).mono' (htail_meas m).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hdom m
  have hlim (y : Z) : Tendsto (fun m => tail m y) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := total y)).sub (hconv y)
    simpa only [htail, sub_self] using h
  have hM : MeasurableSpace.invariants (⇑R) ≤
      (inferInstance : MeasurableSpace Z) := by
    intro s hs'
    exact hs'.1
  have hce : ∀ᵐ z ∂ν, Tendsto
      (fun m => (ν[tail m | MeasurableSpace.invariants (⇑R)]) z)
      atTop (𝓝 0) := by
    have h := condExp_ae_tendsto_of_dom_real hM (μ := ν)
      (A := tail) (L := (0 : Z → ℝ)) (g := fun _ => C)
      (fun m => (htail_meas m).aestronglyMeasurable)
      (integrable_const C) hdom (Eventually.of_forall hlim)
    simpa only [condExp_zero, Pi.zero_apply] using h
  have hbk : ∀ᵐ z ∂ν, ∀ m : ℕ,
      Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, tail m (R^[n] z))
        atTop (𝓝 ((ν[tail m | MeasurableSpace.invariants (⇑R)]) z)) := by
    rw [ae_all_iff]
    intro m
    exact birkhoff_ae_Icc hR (hint m)
  filter_upwards [hce, hbk] with z hz hzb
  refine hz.congr' (Eventually.of_forall fun m => ?_)
  exact (hzb m).limsup_eq.symm

/-- Step 3 of Lemma 2: given the orthogonal eigenprojections `f_atom a y` of `ofReal v_i` with
`∑_{a < m} ‖f_atom a y‖^2 ≤ ‖v_i‖^2`, the coefficients `b a y = ⟪ofReal v_j, f_atom a y⟫_ℂ`
satisfy `∑_{a < m} ‖b a y‖ ≤ ‖v_i‖ * ‖v_j‖`, and the Cesàro averages of the tails
`∑'_{a ≥ m} ‖b a (R^n z)‖` tend to `0` as `m → ∞` for `ν`-a.e. `z`. -/
theorem discrete_tail_cesaro_ae_zero
    (hR : MeasurePreserving R ν ν)
    (v_i v_j : H)
    (f_atom : ℕ → Z → Complexify H)
    (hf_meas : ∀ a : ℕ, StronglyMeasurable (f_atom a))
    (hf_orth : ∀ (a b : ℕ) (y : Z), a ≠ b → inner ℂ (f_atom a y) (f_atom b y) = 0)
    (hf_norm : ∀ (m : ℕ) (y : Z), ∑ a ∈ Finset.range m, ‖f_atom a y‖ ^ 2 ≤ ‖v_i‖ ^ 2) :
    let b : ℕ → Z → ℂ := fun a y => inner ℂ (Complexify.ofReal v_j) (f_atom a y)
    (∀ a : ℕ, Measurable (b a)) ∧
    (∀ (m : ℕ) (y : Z), ∑ a ∈ Finset.range m, ‖b a y‖ ≤ ‖v_i‖ * ‖v_j‖) ∧
    (∀ y : Z, Summable (fun a : ℕ => ‖b a y‖)) ∧
    (∀ᵐ z ∂ν, Tendsto (fun m : ℕ =>
      Filter.limsup (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          ∑' a : ℕ, ‖b (m + a) (R^[n] z)‖) atTop) atTop (𝓝 0)) := by
  let b : ℕ → Z → ℂ := fun a y => inner ℂ (Complexify.ofReal v_j) (f_atom a y)
  have hb (a : ℕ) : Measurable (b a) := by
    have hc : Continuous (fun x : Complexify H => inner ℂ (Complexify.ofReal v_j) x) :=
      continuous_const.inner continuous_id
    exact (hc.comp_stronglyMeasurable (hf_meas a)).measurable
  have hbound (m : ℕ) (y : Z) :
      ∑ a ∈ Finset.range m, ‖b a y‖ ≤ ‖v_i‖ * ‖v_j‖ := by
    have h := spectral_coeff_bound (fun a => f_atom a y) (Complexify.ofReal v_j)
      (fun a c => hf_orth a c y) (Finset.range m) (norm_nonneg v_i) (hf_norm m y)
    simpa only [b, Complexify.ofReal.norm_map] using h
  have hs (y : Z) : Summable (fun a => ‖b a y‖) :=
    summable_of_sum_range_le (fun a => norm_nonneg _) (fun m => hbound m y)
  exact ⟨hb, hbound, hs, spectral_tail_decay hR b hb (‖v_i‖ * ‖v_j‖) hbound hs⟩

end GaussianCocycles
