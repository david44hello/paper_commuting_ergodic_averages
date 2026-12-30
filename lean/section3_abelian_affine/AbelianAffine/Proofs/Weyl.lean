-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Quantitative Weyl Polynomial Bound, Correlated-Phase Covering, and Lemma 5

Proves:
* `(W)` (`weyl_poly_approx`): quantitative Weyl bound on finite polynomial exponential sums
  by degree induction, differencing, pigeonholing, short-gap rotation, periodic Fourier
  expansion, and summation by parts.
* `correlated_poly_covering`: polynomial-size sup-norm ball covering of correlated polynomial
  phases on an interval of length `L`.
* `lem_5_scalarperiod_bound` and `lem_5_scalarperiod_mean`: Lemma 5 (`lem:scalarperiod`).
* `poly_const_on_ap_periodic`: a circle polynomial constant on an arithmetic progression is
  periodic on `ℤ`.
-/

@[expose] public section

open Filter Topology

namespace AbelianAffine

/-! ### Private Helpers: Powers, Distance to Nearest Integer, and Circle Exponential Bounds -/

private lemma inv_eq_of_mul_eq_one {x y : ℝ} (hy : y ≠ 0) (h : x * y = 1) : y⁻¹ = x := by
  calc y⁻¹ = 1 * y⁻¹ := (one_mul _).symm
    _ = (x * y) * y⁻¹ := by rw [h]
    _ = x * (y * y⁻¹) := mul_assoc _ _ _
    _ = x := by rw [mul_inv_cancel₀ hy, mul_one]

private lemma zpow_neg_succ_nat (x : ℝ) (m : ℕ) :
    x ^ (-(m + 1 : ℤ)) = (x ^ (m + 1))⁻¹ := by
  have h : (-(m + 1 : ℤ)) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h, zpow_neg, zpow_natCast]

private lemma one_le_rpow_neg {ρ C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 0 ≤ C) :
    1 ≤ ρ ^ (-C) := by
  simpa using Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (neg_nonpos.mpr hC)

private lemma rpow_le_one_of_nonneg {ρ E : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hE : 0 ≤ E) :
    ρ ^ E ≤ 1 := by
  simpa using Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 hE

private lemma rpow_neg_mono {ρ C₁ C₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : C₁ ≤ C₂) :
    ρ ^ (-C₁) ≤ ρ ^ (-C₂) :=
  Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (neg_le_neg hC)

private lemma mul_rpow_neg_le {ρ A₁ E₁ A₂ E₂ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hA₁ : 0 ≤ A₁) (hA : A₁ ≤ A₂) (hE : E₁ ≤ E₂) :
    A₁ * ρ ^ (-E₁) ≤ A₂ * ρ ^ (-E₂) :=
  mul_le_mul hA (rpow_neg_mono hρ0 hρ1 hE) (Real.rpow_nonneg hρ0.le _) (hA₁.trans hA)

private noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

private lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x :=
  abs_nonneg _

private lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 :=
  abs_sub_round x

private lemma distInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distInt x ≤ |x - (z : ℝ)| :=
  round_le x z

private lemma exists_int_abs_sub_le_iff (x ε : ℝ) :
    (∃ k : ℤ, |x - (k : ℝ)| ≤ ε) ↔ distInt x ≤ ε :=
  ⟨fun ⟨k, hk⟩ => (round_le x k).trans hk, fun h => ⟨round x, h⟩⟩

private lemma distInt_add_int (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  congr 1
  push_cast
  ring

private lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  apply le_antisymm
  · refine (distInt_le_abs_sub_int (-x) (-round x)).trans ?_
    have h : -x - ((-round x : ℤ) : ℝ) = -(x - (round x : ℝ)) := by push_cast; ring
    rw [h, abs_neg]
    exact le_rfl
  · refine (distInt_le_abs_sub_int x (-round (-x))).trans ?_
    have h : x - ((-round (-x) : ℤ) : ℝ) = -(-x - (round (-x) : ℝ)) := by push_cast; ring
    rw [h, abs_neg]
    exact le_rfl

private lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  refine (distInt_le_abs_sub_int (x + y) (round x + round y)).trans ?_
  have h : x + y - ((round x + round y : ℤ) : ℝ) =
      (x - (round x : ℝ)) + (y - (round y : ℝ)) := by push_cast; ring
  rw [h]
  exact abs_add_le _ _

private lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  rw [sub_eq_add_neg, ← distInt_neg y]
  exact distInt_add_le x (-y)

private lemma distInt_nat_mul_le (n : ℕ) (x : ℝ) :
    distInt ((n : ℝ) * x) ≤ (n : ℝ) * distInt x := by
  refine (distInt_le_abs_sub_int ((n : ℝ) * x) ((n : ℤ) * round x)).trans ?_
  have h : (n : ℝ) * x - (((n : ℤ) * round x : ℤ) : ℝ) =
      (n : ℝ) * (x - (round x : ℝ)) := by push_cast; ring
  rw [h, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  exact le_rfl

private lemma distInt_eq_zero_iff (x : ℝ) : distInt x = 0 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    exact ⟨round x, sub_eq_zero.mp (abs_eq_zero.mp h)⟩
  · rintro ⟨k, rfl⟩
    refine le_antisymm ?_ (distInt_nonneg _)
    simpa using distInt_le_abs_sub_int (k : ℝ) k

private lemma abs_sin_le_abs_self (x : ℝ) : |Real.sin x| ≤ |x| := by
  suffices h : ∀ u : ℝ, 0 ≤ u → |Real.sin u| ≤ u by
    rcases le_total 0 x with hx | hx
    · simpa [abs_of_nonneg hx] using h x hx
    · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
      have h1 := h (-x) hnx
      rw [Real.sin_neg, abs_neg] at h1
      simpa [abs_of_nonpos hx] using h1
  intro u hu0
  by_cases hu1 : u ≤ 1
  · rcases eq_or_lt_of_le hu0 with rfl | hupos
    · simp
    · have hpos : 0 < Real.sin u := Real.sin_pos_of_pos_of_le_one hupos hu1
      have habs : |u| ≤ 1 := by rwa [abs_of_nonneg hu0]
      have hb := abs_le.mp (Real.sin_bound habs)
      rw [abs_of_nonneg hu0] at hb
      rw [abs_of_pos hpos]
      have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
      have hu30 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
      have h35 : u ^ 5 ≤ u ^ 3 := by
        calc u ^ 5 = u ^ 3 * u ^ 2 := by ring
          _ ≤ u ^ 3 * 1 := mul_le_mul_of_nonneg_left hu2 hu30
          _ = u ^ 3 := mul_one _
      linarith [hb.1, hb.2]
  · have hu1' : 1 < u := lt_of_not_ge hu1
    exact abs_le.mpr ⟨by linarith [Real.neg_one_le_sin u], by linarith [Real.sin_le_one u]⟩

private lemma abs_le_abs_sin_pi {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |t| ≤ |Real.sin (Real.pi * t)| := by
  suffices h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → s ≤ |Real.sin (Real.pi * s)| by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at ht ⊢
      exact h t ht0 ht
    · have hnt0 : 0 ≤ -t := neg_nonneg.mpr ht0
      have hnt : -t ≤ 1 / 2 := by rwa [abs_of_nonpos ht0] at ht
      have h1 := h (-t) hnt0 hnt
      have hneg : Real.pi * (-t) = -(Real.pi * t) := by ring
      rw [hneg, Real.sin_neg, abs_neg] at h1
      rwa [abs_of_nonpos ht0]
  intro s hs0 hs1
  set u : ℝ := Real.pi * s
  have hu0 : 0 ≤ u := mul_nonneg Real.pi_nonneg hs0
  have h2s : 2 * s ≤ u := by
    calc 2 * s ≤ Real.pi * s := mul_le_mul_of_nonneg_right Real.two_le_pi hs0
      _ = u := rfl
  have hupi : u ≤ Real.pi / 2 := by
    have hmul : Real.pi * s ≤ Real.pi * (1 / 2) :=
      mul_le_mul_of_nonneg_left hs1 Real.pi_nonneg
    linarith
  by_cases hu1 : u ≤ 1
  · have habs : |u| ≤ 1 := by rwa [abs_of_nonneg hu0]
    have hb := abs_le.mp (Real.sin_bound habs)
    rw [abs_of_nonneg hu0] at hb
    have hu2 : u ^ 2 ≤ 1 := pow_le_one₀ hu0 hu1
    have hu3 : u ^ 3 ≤ u := by
      calc u ^ 3 = u * u ^ 2 := by ring
        _ ≤ u * 1 := mul_le_mul_of_nonneg_left hu2 hu0
        _ = u := mul_one _
    have hu30 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
    have hu5 : u ^ 5 ≤ u ^ 3 := by
      calc u ^ 5 = u ^ 3 * u ^ 2 := by ring
        _ ≤ u ^ 3 * 1 := mul_le_mul_of_nonneg_left hu2 hu30
        _ = u ^ 3 := mul_one _
    have hsin : s ≤ Real.sin u := by linarith [hb.1, hb.2]
    exact hsin.trans (le_abs_self _)
  · have hu1' : 1 ≤ u := le_of_not_ge hu1
    have hb1 := abs_le.mp (Real.sin_bound (x := (1 : ℝ)) (by norm_num))
    have hsin1 : (1 / 2 : ℝ) ≤ Real.sin 1 := by
      norm_num at hb1
      linarith [hb1.1]
    have hmono : Real.sin 1 ≤ Real.sin u :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hupi hu1'
    have hsin : s ≤ Real.sin u := by linarith
    exact hsin.trans (le_abs_self _)

private lemma ePhase_ne_zero (t : ℝ) : ePhase t ≠ 0 := by
  intro h
  have hn := norm_ePhase t
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma conj_ePhase (t : ℝ) : starRingEnd ℂ (ePhase t) = ePhase (-t) := by
  have h1 : ePhase t * starRingEnd ℂ (ePhase t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ePhase]
    norm_num
  have h2 : ePhase t * ePhase (-t) = 1 := by
    rw [← ePhase_add, add_neg_cancel, ePhase_zero]
  exact mul_left_cancel₀ (ePhase_ne_zero t) (h1.trans h2.symm)

private lemma ePhase_nat_mul (t : ℝ) (n : ℕ) : ePhase ((n : ℝ) * t) = (ePhase t) ^ n := by
  induction n with
  | zero => simp [ePhase_zero]
  | succ k ih =>
    have h : ((k + 1 : ℕ) : ℝ) * t = (k : ℝ) * t + t := by push_cast; ring
    rw [h, ePhase_add, ih, pow_succ]

private lemma norm_ePhase_sub_one (θ : ℝ) :
    ‖ePhase θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hsplit : ePhase θ - 1 = ePhase (θ / 2) * (ePhase (θ / 2) - ePhase (-(θ / 2))) := by
    rw [mul_sub, ← ePhase_add, ← ePhase_add]
    have h1 : θ / 2 + θ / 2 = θ := by ring
    have h2 : θ / 2 + -(θ / 2) = 0 := by ring
    rw [h1, h2, ePhase_zero]
  have hexp1 : ePhase (θ / 2) =
      ((Real.cos (Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    unfold ePhase
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((θ / 2 : ℝ) : ℂ) =
        ((Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : ePhase (-(θ / 2)) =
      ((Real.cos (Real.pi * θ) : ℝ) : ℂ) - ((Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    unfold ePhase
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((-(θ / 2) : ℝ) : ℂ) =
        ((-(Real.pi * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hdiff : ePhase (θ / 2) - ePhase (-(θ / 2)) =
      ((2 * Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    rw [hexp1, hexp2]
    push_cast
    ring
  rw [hsplit, hdiff, norm_mul, norm_ePhase, one_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_I, mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma norm_ePhase_sub_le (s t : ℝ) :
    ‖ePhase s - ePhase t‖ ≤ 2 * Real.pi * |s - t| := by
  have hfac : ePhase s - ePhase t = ePhase t * (ePhase (s - t) - 1) := by
    rw [mul_sub, mul_one, ← ePhase_add]
    have hEq : t + (s - t) = s := by ring
    rw [hEq]
  rw [hfac, norm_mul, norm_ePhase, one_mul, norm_ePhase_sub_one]
  have hsin := abs_sin_le_abs_self (Real.pi * (s - t))
  rw [abs_mul, abs_of_pos Real.pi_pos] at hsin
  linarith

private lemma two_mul_distInt_le_norm_ePhase_sub_one (θ : ℝ) :
    2 * distInt θ ≤ ‖ePhase θ - 1‖ := by
  set δ : ℝ := θ - (round θ : ℝ)
  have hθ : ePhase θ = ePhase δ := by
    have hEq : θ = δ + (round θ : ℝ) := by simp [δ]
    conv_lhs => rw [hEq]
    exact ePhase_add_int δ (round θ)
  have hδ : |δ| ≤ 1 / 2 := abs_sub_round θ
  rw [hθ, norm_ePhase_sub_one]
  have hsin := abs_le_abs_sin_pi hδ
  change 2 * |δ| ≤ 2 * |Real.sin (Real.pi * δ)|
  linarith

private lemma geom_ePhase_Icc_bound (L : ℕ) (θ : ℝ) :
    ‖∑ n ∈ Finset.Icc 1 L, ePhase (θ * (n : ℝ))‖ * distInt θ ≤ 1 := by
  have hIcc : Finset.Icc 1 L = Finset.Ico 1 (L + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsum : ∑ n ∈ Finset.Icc 1 L, ePhase (θ * (n : ℝ)) =
      ePhase θ * ∑ k ∈ Finset.range L, (ePhase θ) ^ k := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range, show L + 1 - 1 = L by omega, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have harg : θ * ((1 + k : ℕ) : ℝ) = θ + (k : ℝ) * θ := by push_cast; ring
    rw [harg, ePhase_add, ePhase_nat_mul]
  have hgeom : (∑ n ∈ Finset.Icc 1 L, ePhase (θ * (n : ℝ))) * (ePhase θ - 1) =
      ePhase θ * ((ePhase θ) ^ L - 1) := by
    rw [hsum, mul_assoc, geom_sum_mul]
  have hnorm : ‖∑ n ∈ Finset.Icc 1 L, ePhase (θ * (n : ℝ))‖ * ‖ePhase θ - 1‖ ≤ 2 := by
    have h1 := congrArg (‖·‖) hgeom
    rw [norm_mul, norm_mul, norm_ePhase, one_mul] at h1
    rw [h1]
    calc ‖(ePhase θ) ^ L - 1‖ ≤ ‖(ePhase θ) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ePhase, one_pow, norm_one]; norm_num
  have hlow := two_mul_distInt_le_norm_ePhase_sub_one θ
  have hnn : 0 ≤ ‖∑ n ∈ Finset.Icc 1 L, ePhase (θ * (n : ℝ))‖ := norm_nonneg _
  have hmul : ‖∑ n ∈ Finset.Icc 1 L, ePhase (θ * (n : ℝ))‖ * (2 * distInt θ) ≤
      ‖∑ n ∈ Finset.Icc 1 L, ePhase (θ * (n : ℝ))‖ * ‖ePhase θ - 1‖ :=
    mul_le_mul_of_nonneg_left hlow hnn
  linarith

/-! ### Private Helpers: Polynomial Shifting, Differencing, and Pigeonholing -/

private def shiftScalePoly {d : ℕ} (α : Fin (d + 1) → ℝ) (a b : ℝ) : Fin (d + 1) → ℝ :=
  fun k => ∑ i : Fin (d + 1),
    if k.1 ≤ i.1 then α i * (b ^ k.1 * a ^ (i.1 - k.1) * (i.1.choose k.1 : ℝ)) else 0

private lemma eval_shiftScalePoly {d : ℕ} (α : Fin (d + 1) → ℝ) (a b x : ℝ) :
    ∑ k : Fin (d + 1), shiftScalePoly α a b k * x ^ (k : ℕ) =
      ∑ i : Fin (d + 1), α i * (a + b * x) ^ (i : ℕ) := by
  unfold shiftScalePoly
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hpow : (a + b * x) ^ (i : ℕ) =
      ∑ r ∈ Finset.range (i.1 + 1), (b * x) ^ r * a ^ (i.1 - r) * (i.1.choose r : ℝ) := by
    rw [add_comm a (b * x), add_pow]
  rw [hpow, Finset.mul_sum]
  let F : ℕ → ℝ := fun r =>
    if r ≤ i.1 then α i * (b ^ r * a ^ (i.1 - r) * (i.1.choose r : ℝ)) * x ^ r else 0
  have hfin : (∑ k : Fin (d + 1),
      (if k.1 ≤ i.1 then α i * (b ^ k.1 * a ^ (i.1 - k.1) * (i.1.choose k.1 : ℝ)) else 0) *
        x ^ (k : ℕ)) = ∑ r ∈ Finset.range (d + 1), F r := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [F]
    split_ifs <;> ring
  rw [hfin, ← Finset.sum_range_add_sum_Ico F (by omega : i.1 + 1 ≤ d + 1)]
  have hzero : ∑ r ∈ Finset.Ico (i.1 + 1) (d + 1), F r = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    have hgt : ¬ (r ≤ i.1) := by
      have := (Finset.mem_Ico.mp hr).1
      omega
    dsimp only [F]
    rw [if_neg hgt]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hle : r ≤ i.1 := by
    have := Finset.mem_range.mp hr
    omega
  dsimp only [F]
  rw [if_pos hle, mul_pow]
  ring

private def diffPoly {m : ℕ} (α : Fin (m + 2) → ℝ) (y : ℝ) : Fin (m + 1) → ℝ :=
  fun k => ∑ i : Fin (m + 2),
    if k.1 < i.1 then α i * y ^ (i.1 - k.1) * (i.1.choose k.1 : ℝ) else 0

private lemma evalPoly_diffPoly {m : ℕ} (α : Fin (m + 2) → ℝ) (h : ℕ) (n : ℤ) :
    evalPoly (diffPoly α (h : ℝ)) n = evalPoly α (n + (h : ℤ)) - evalPoly α n := by
  unfold evalPoly diffPoly
  rw [← Finset.sum_sub_distrib]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let F : ℕ → ℝ := fun r =>
    if r < i.1 then α i * (h : ℝ) ^ (i.1 - r) * (i.1.choose r : ℝ) * (n : ℝ) ^ r else 0
  have hfin : (∑ k : Fin (m + 1),
      (if k.1 < i.1 then α i * (h : ℝ) ^ (i.1 - k.1) * (i.1.choose k.1 : ℝ) else 0) *
        (n : ℝ) ^ (k : ℕ)) = ∑ r ∈ Finset.range (m + 1), F r := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    dsimp only [F]
    split_ifs <;> ring
  rw [hfin, ← Finset.sum_range_add_sum_Ico F (by omega : i.1 ≤ m + 1)]
  have hzero : ∑ r ∈ Finset.Ico i.1 (m + 1), F r = 0 := by
    refine Finset.sum_eq_zero (fun r hr => ?_)
    have hge : ¬ (r < i.1) := by
      have := (Finset.mem_Ico.mp hr).1
      omega
    dsimp only [F]
    rw [if_neg hge]
  rw [hzero, add_zero]
  have hcast : ((n + (h : ℤ) : ℤ) : ℝ) = (n : ℝ) + (h : ℝ) := by push_cast; ring
  rw [hcast, add_pow (n : ℝ) (h : ℝ) i.1, Finset.sum_range_succ, Nat.sub_self, pow_zero,
    Nat.choose_self, Nat.cast_one, mul_one, mul_one]
  have hsub : α i * ((∑ r ∈ Finset.range i.1,
        (n : ℝ) ^ r * (h : ℝ) ^ (i.1 - r) * (i.1.choose r : ℝ)) + (n : ℝ) ^ (i : ℕ)) -
      α i * (n : ℝ) ^ (i : ℕ) =
      α i * ∑ r ∈ Finset.range i.1,
        (n : ℝ) ^ r * (h : ℝ) ^ (i.1 - r) * (i.1.choose r : ℝ) := by ring
  rw [hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hlt : r < i.1 := Finset.mem_range.mp hr
  dsimp only [F]
  rw [if_pos hlt]
  ring

private lemma diffPoly_last {m : ℕ} (α : Fin (m + 2) → ℝ) (y : ℝ) :
    diffPoly α y ⟨m, Nat.lt_succ_self m⟩ =
      y * ((m + 1 : ℕ) : ℝ) * α ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
  unfold diffPoly
  rw [Finset.sum_eq_single ⟨m + 1, Nat.lt_succ_self (m + 1)⟩]
  · simp only [Nat.lt_succ_self, ↓reduceIte, Nat.add_sub_cancel_left, pow_one,
      Nat.choose_succ_self_right]
    ring
  · intro i _ hi
    have hne : i.1 ≠ m + 1 := fun h => hi (Fin.ext h)
    have hle : ¬ (m < i.1) := by omega
    simp [hle]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma finset_pigeonhole_real {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β)
    (ht : t.Nonempty) (hf : ∀ a ∈ s, f a ∈ t) :
    ∃ b ∈ t, (s.card : ℝ) ≤ (t.card : ℝ) * ((s.filter (fun a => f a = b)).card : ℝ) := by
  obtain ⟨b, hb, hmax⟩ :=
    Finset.exists_max_image t (fun y => (s.filter (fun a => f a = y)).card) ht
  refine ⟨b, hb, ?_⟩
  have hsum : s.card = ∑ y ∈ t, (s.filter (fun a => f a = y)).card :=
    Finset.card_eq_sum_card_fiberwise (fun a ha => hf a ha)
  have hle : ∑ y ∈ t, (s.filter (fun a => f a = y)).card ≤
      ∑ _y ∈ t, (s.filter (fun a => f a = b)).card :=
    Finset.sum_le_sum (fun y hy => hmax y hy)
  rw [Finset.sum_const, Nat.nsmul_eq_mul] at hle
  exact_mod_cast hsum.le.trans hle

/-! ### Private Helpers: Weyl Differencing, Short-Gap Rotation, DFT, and Abel Summation -/

private lemma sum_Icc_reflect_one (N : ℕ) (g : ℕ → ℂ) :
    ∑ h ∈ Finset.Icc 1 N, g (N + 1 - h) = ∑ h ∈ Finset.Icc 1 N, g h := by
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  have href := Finset.sum_Ico_reflect g 1 (by omega : N + 1 ≤ (N + 1) + 1)
  simpa [show (N + 1) + 1 - (N + 1) = 1 by omega, show (N + 1) + 1 - 1 = N + 1 by omega] using href

private lemma double_sum_Icc_split (k : ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 (k + 1), ∑ m ∈ Finset.Icc 1 (k + 1), f n m =
      (∑ n ∈ Finset.Icc 1 (k + 1), f n n) +
        ∑ h ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 (k + 1 - h),
          (f (m + h) m + f m (m + h)) := by
  induction k with
  | zero =>
    have h10 : Finset.Icc 1 0 = ∅ := by ext x; simp
    simp [h10]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1)]
    have hinner : ∑ n ∈ Finset.Icc 1 (k + 1), ∑ m ∈ Finset.Icc 1 (k + 2), f n m =
        (∑ n ∈ Finset.Icc 1 (k + 1), ∑ m ∈ Finset.Icc 1 (k + 1), f n m) +
          ∑ n ∈ Finset.Icc 1 (k + 1), f n (k + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      exact Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1) (fun m => f n m)
    have htop : ∑ m ∈ Finset.Icc 1 (k + 2), f (k + 2) m =
        (∑ m ∈ Finset.Icc 1 (k + 1), f (k + 2) m) + f (k + 2) (k + 2) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1) (fun m => f (k + 2) m)
    rw [hinner, htop, ih]
    have hdiag : ∑ n ∈ Finset.Icc 1 (k + 2), f n n =
        (∑ n ∈ Finset.Icc 1 (k + 1), f n n) + f (k + 2) (k + 2) :=
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1) (fun n => f n n)
    have hoff : ∑ h ∈ Finset.Icc 1 (k + 1), ∑ m ∈ Finset.Icc 1 (k + 2 - h),
          (f (m + h) m + f m (m + h)) =
        (∑ h ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 (k + 1 - h),
          (f (m + h) m + f m (m + h))) +
        ∑ m ∈ Finset.Icc 1 (k + 1), (f (k + 2) m + f m (k + 2)) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hsplit_h : ∑ h ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 (k + 2 - h),
            (f (m + h) m + f m (m + h)) =
          (∑ h ∈ Finset.Icc 1 k, ∑ m ∈ Finset.Icc 1 (k + 1 - h),
            (f (m + h) m + f m (m + h))) +
          ∑ h ∈ Finset.Icc 1 k,
            (f (k + 2) (k + 1 + 1 - h) + f (k + 1 + 1 - h) (k + 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun h hh => ?_)
        have hh_mem := Finset.mem_Icc.mp hh
        have hEq1 : k + 2 - h = (k + 1 - h) + 1 := by omega
        have hEq2 : (k + 1 - h + 1) + h = k + 2 := by omega
        have hEq3 : k + 1 - h + 1 = k + 1 + 1 - h := by omega
        rw [hEq1, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1 - h + 1), hEq2, hEq3]
      have hlast_h : ∑ m ∈ Finset.Icc 1 (k + 2 - (k + 1)), (f (m + (k + 1)) m + f m (m + (k + 1))) =
          f (k + 2) (k + 1 + 1 - (k + 1)) + f (k + 1 + 1 - (k + 1)) (k + 2) := by
        have h1 : k + 2 - (k + 1) = 1 := by omega
        have h2 : 1 + (k + 1) = k + 2 := by omega
        rw [h1, Finset.Icc_self, Finset.sum_singleton, h2]
      rw [hsplit_h, hlast_h, add_assoc]
      congr 1
      have hrecomb := (Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)
        (fun h => f (k + 2) (k + 1 + 1 - h) + f (k + 1 + 1 - h) (k + 2))).symm
      rw [hrecomb]
      exact sum_Icc_reflect_one (k + 1) (fun m => f (k + 2) m + f m (k + 2))
    rw [hdiag, hoff, Finset.sum_add_distrib]
    ring

private lemma norm_sq_sum_Icc_le (L : ℕ) (z : ℕ → ℂ) (hL1 : 1 ≤ L)
    (hz : ∀ n : ℕ, ‖z n‖ = 1) :
    ‖∑ n ∈ Finset.Icc 1 L, z n‖ ^ 2 ≤
      (L : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (L - 1),
        ‖∑ n ∈ Finset.Icc 1 (L - h), z (n + h) * starRingEnd ℂ (z n)‖ := by
  set k : ℕ := L - 1
  have hkL : k + 1 = L := Nat.sub_add_cancel hL1
  set S : ℂ := ∑ n ∈ Finset.Icc 1 L, z n
  have hSsq : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hexp : S * starRingEnd ℂ S =
      ∑ n ∈ Finset.Icc 1 (k + 1), ∑ m ∈ Finset.Icc 1 (k + 1), z n * starRingEnd ℂ (z m) := by
    dsimp only [S]
    rw [← hkL, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum]
  rw [hSsq, hexp, double_sum_Icc_split, Complex.add_re, Complex.re_sum, Complex.re_sum]
  have hdiag : ∑ n ∈ Finset.Icc 1 (k + 1), (z n * starRingEnd ℂ (z n)).re = (L : ℝ) := by
    rw [hkL]
    have hterm : ∀ n ∈ Finset.Icc 1 L, (z n * starRingEnd ℂ (z n)).re = (1 : ℝ) := by
      intro n _
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, hz n, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
      show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_one]
  rw [hdiag, hkL]
  have hoff : ∑ h ∈ Finset.Icc 1 k,
        (∑ m ∈ Finset.Icc 1 (L - h),
          (z (m + h) * starRingEnd ℂ (z m) + z m * starRingEnd ℂ (z (m + h)))).re ≤
      2 * ∑ h ∈ Finset.Icc 1 k,
        ‖∑ m ∈ Finset.Icc 1 (L - h), z (m + h) * starRingEnd ℂ (z m)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun h _ => ?_)
    have hre : (∑ m ∈ Finset.Icc 1 (L - h),
          (z (m + h) * starRingEnd ℂ (z m) + z m * starRingEnd ℂ (z (m + h)))).re =
        2 * (∑ m ∈ Finset.Icc 1 (L - h), z (m + h) * starRingEnd ℂ (z m)).re := by
      rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hconj : z m * starRingEnd ℂ (z (m + h)) =
          starRingEnd ℂ (z (m + h) * starRingEnd ℂ (z m)) := by
        rw [map_mul, starRingEnd_self_apply, mul_comm]
      rw [hconj, Complex.add_re, Complex.conj_re]
      ring
    rw [hre]
    have hle := Complex.re_le_norm (∑ m ∈ Finset.Icc 1 (L - h), z (m + h) * starRingEnd ℂ (z m))
    linarith
  linarith

private lemma weyl_differencing_step (L : ℕ) (ρ : ℝ) (P : ℤ → ℝ)
    (hL1 : 1 ≤ L) (hρ0 : 0 < ρ) (hL_big : 4 * ρ ^ (-2 : ℝ) ≤ (L : ℝ))
    (hsum : ρ ≤ ‖((L : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 L, ePhase (P (n : ℤ))‖) :
    ∃ H : Finset ℕ,
      H ⊆ Finset.Icc 1 (L - 1) ∧
      (ρ ^ 2 / 8) * (L : ℝ) ≤ (H.card : ℝ) ∧
      ∀ h ∈ H,
        1 ≤ L - h ∧
        (ρ ^ 2 / 8) * (L : ℝ) ≤ ((L - h : ℕ) : ℝ) ∧
        ρ ^ 2 / 8 ≤ ‖(((L - h : ℕ) : ℂ)⁻¹) *
          ∑ n ∈ Finset.Icc 1 (L - h), ePhase (P ((n + h : ℕ) : ℤ) - P (n : ℤ))‖ := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast ( Nat.pos_of_ne_zero (by omega) )
  rw [norm_mul, norm_inv, Complex.norm_natCast] at hsum
  have hsumL : ρ * (L : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 L, ePhase (P (n : ℤ))‖ := by
    calc ρ * (L : ℝ) ≤ ((L : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 L, ePhase (P (n : ℤ))‖) * (L : ℝ) :=
          mul_le_mul_of_nonneg_right hsum hL_pos.le
      _ = ‖∑ n ∈ Finset.Icc 1 L, ePhase (P (n : ℤ))‖ := by
          rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
  have hsq : ρ ^ 2 * (L : ℝ) ^ 2 ≤ ‖∑ n ∈ Finset.Icc 1 L, ePhase (P (n : ℤ))‖ ^ 2 := by
    calc ρ ^ 2 * (L : ℝ) ^ 2 = (ρ * (L : ℝ)) ^ 2 := (mul_pow ρ (L : ℝ) 2).symm
      _ ≤ ‖∑ n ∈ Finset.Icc 1 L, ePhase (P (n : ℤ))‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsumL 2
  let W : ℕ → ℝ := fun h =>
    ‖∑ n ∈ Finset.Icc 1 (L - h), ePhase (P ((n + h : ℕ) : ℤ) - P (n : ℤ))‖
  have hdiff := norm_sq_sum_Icc_le L (fun n => ePhase (P (n : ℤ))) hL1 (fun n => norm_ePhase _)
  have hW_eq : ∀ h : ℕ,
      ‖∑ n ∈ Finset.Icc 1 (L - h),
        ePhase (P ((n + h : ℕ) : ℤ)) * starRingEnd ℂ (ePhase (P (n : ℤ)))‖ = W h := by
    intro h
    dsimp only [W]
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [conj_ePhase, ← ePhase_add, sub_eq_add_neg]
  have hdiff' : ‖∑ n ∈ Finset.Icc 1 L, ePhase (P (n : ℤ))‖ ^ 2 ≤
      (L : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 (L - 1), W h := by
    refine hdiff.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)))
    refine Finset.sum_le_sum (fun h _ => ?_)
    exact (hW_eq h).le
  have hL_le_sq : (L : ℝ) ≤ ρ ^ 2 * (L : ℝ) ^ 2 / 2 := by
    have hρ2 : ρ ^ (-2 : ℝ) * ρ ^ 2 = 1 := by
      have hneg2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
      rw [hneg2, Real.rpow_neg hρ0.le, Real.rpow_natCast,
        inv_mul_cancel₀ (pow_ne_zero 2 hρ0.ne')]
    have hmul : (4 * ρ ^ (-2 : ℝ)) * (ρ ^ 2 * (L : ℝ)) ≤ (L : ℝ) * (ρ ^ 2 * (L : ℝ)) :=
      mul_le_mul_of_nonneg_right hL_big (by positivity)
    have h4L : 4 * (L : ℝ) ≤ ρ ^ 2 * (L : ℝ) ^ 2 := by
      calc 4 * (L : ℝ) = 4 * (ρ ^ (-2 : ℝ) * ρ ^ 2) * (L : ℝ) := by rw [hρ2, mul_one]
        _ = (4 * ρ ^ (-2 : ℝ)) * (ρ ^ 2 * (L : ℝ)) := by ring
        _ ≤ (L : ℝ) * (ρ ^ 2 * (L : ℝ)) := hmul
        _ = ρ ^ 2 * (L : ℝ) ^ 2 := by ring
    linarith
  have hW_sum : ρ ^ 2 * (L : ℝ) ^ 2 / 4 ≤ ∑ h ∈ Finset.Icc 1 (L - 1), W h := by
    linarith
  have hW_le_Lh : ∀ h : ℕ, W h ≤ ((L - h : ℕ) : ℝ) := by
    intro h
    dsimp only [W]
    calc ‖∑ n ∈ Finset.Icc 1 (L - h), ePhase (P ((n + h : ℕ) : ℤ) - P (n : ℤ))‖
        ≤ ∑ n ∈ Finset.Icc 1 (L - h), ‖ePhase (P ((n + h : ℕ) : ℤ) - P (n : ℤ))‖ :=
          norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc 1 (L - h), (1 : ℝ) :=
          Finset.sum_congr rfl (fun _ _ => norm_ePhase _)
      _ = ((L - h : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hW_le_L : ∀ h : ℕ, W h ≤ (L : ℝ) := fun h =>
    (hW_le_Lh h).trans (by exact_mod_cast Nat.sub_le L h)
  let H : Finset ℕ := (Finset.Icc 1 (L - 1)).filter (fun h => (ρ ^ 2 / 8) * (L : ℝ) ≤ W h)
  let Hbad : Finset ℕ := (Finset.Icc 1 (L - 1)).filter (fun h => ¬ ((ρ ^ 2 / 8) * (L : ℝ) ≤ W h))
  have hsplit : ∑ h ∈ Finset.Icc 1 (L - 1), W h = (∑ h ∈ H, W h) + (∑ h ∈ Hbad, W h) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (L - 1))
      (fun h => (ρ ^ 2 / 8) * (L : ℝ) ≤ W h) W).symm
  have hH_upper : ∑ h ∈ H, W h ≤ (H.card : ℝ) * (L : ℝ) := by
    calc ∑ h ∈ H, W h ≤ ∑ _h ∈ H, (L : ℝ) := Finset.sum_le_sum (fun h _ => hW_le_L h)
      _ = (H.card : ℝ) * (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hHbad_upper : ∑ h ∈ Hbad, W h ≤ ρ ^ 2 * (L : ℝ) ^ 2 / 8 := by
    have hcard : (Hbad.card : ℝ) ≤ (L : ℝ) := by
      have hc1 : Hbad.card ≤ (Finset.Icc 1 (L - 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hc2 : (Finset.Icc 1 (L - 1)).card ≤ L := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.sub_le L 1
      exact_mod_cast hc1.trans hc2
    calc ∑ h ∈ Hbad, W h ≤ ∑ _h ∈ Hbad, ((ρ ^ 2 / 8) * (L : ℝ)) := by
          refine Finset.sum_le_sum (fun h hh => ?_)
          exact le_of_not_ge (Finset.mem_filter.mp hh).2
      _ = (Hbad.card : ℝ) * ((ρ ^ 2 / 8) * (L : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * ((ρ ^ 2 / 8) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ρ ^ 2 * (L : ℝ) ^ 2 / 8 := by ring
  have hH_card_L : (ρ ^ 2 / 8) * (L : ℝ) * (L : ℝ) ≤ (H.card : ℝ) * (L : ℝ) := by
    linarith
  have hH_card : (ρ ^ 2 / 8) * (L : ℝ) ≤ (H.card : ℝ) :=
    le_of_mul_le_mul_right hH_card_L hL_pos
  refine ⟨H, Finset.filter_subset _ _, hH_card, ?_⟩
  intro h hh
  have hWh : (ρ ^ 2 / 8) * (L : ℝ) ≤ W h := (Finset.mem_filter.mp hh).2
  have hLh_ge : (ρ ^ 2 / 8) * (L : ℝ) ≤ ((L - h : ℕ) : ℝ) := hWh.trans (hW_le_Lh h)
  have hLh_pos_real : (0 : ℝ) < ((L - h : ℕ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hLh_ge
  have hLh_pos : 1 ≤ L - h := by
    have : 0 < L - h := Nat.cast_pos.mp hLh_pos_real
    omega
  refine ⟨hLh_pos, hLh_ge, ?_⟩
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hinv : (L : ℝ)⁻¹ ≤ ((L - h : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ hLh_pos_real (by exact_mod_cast Nat.sub_le L h)
  calc ρ ^ 2 / 8 = (L : ℝ)⁻¹ * ((ρ ^ 2 / 8) * (L : ℝ)) := by
        rw [← mul_assoc, mul_comm (L : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hL_pos.ne', mul_one]
    _ ≤ ((L - h : ℕ) : ℝ)⁻¹ * W h :=
        mul_le_mul hinv hWh (by positivity) (inv_nonneg.mpr hLh_pos_real.le)

private lemma rotation_boost (L : ℕ) (θ₀ σ ξ : ℝ)
    (hL1 : 1 ≤ L) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hξ0 : 0 ≤ ξ)
    (hξσ : ξ ≤ σ / 40) (hLσ : 160 / σ ^ 2 ≤ (L : ℝ))
    (H₀ : Finset ℕ) (hH₀_sub : H₀ ⊆ Finset.Icc 1 L)
    (hH₀_card : σ * (L : ℝ) ≤ (H₀.card : ℝ))
    (hH₀_approx : ∀ h ∈ H₀, distInt ((h : ℝ) * θ₀) ≤ ξ) :
    ∃ l : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ 2 / σ ∧
      distInt ((l : ℝ) * θ₀) ≤ (160 / σ ^ 2) * ξ / (L : ℝ) := by
  classical
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hσL_ge : 160 ≤ σ * (L : ℝ) := by
    have h1 : 160 ≤ σ ^ 2 * (L : ℝ) := by
      have := (div_le_iff₀ (pow_pos hσ0 2)).mp hLσ
      linarith
    have h2 : σ ^ 2 * (L : ℝ) ≤ 1 * (σ * (L : ℝ)) := by
      calc σ ^ 2 * (L : ℝ) = σ * (σ * (L : ℝ)) := by ring
        _ ≤ 1 * (σ * (L : ℝ)) := mul_le_mul_of_nonneg_right hσ1 (by positivity)
    linarith
  set B : ℕ := ⌊2 / σ⌋₊
  have h2σ : (2 : ℝ) ≤ 2 / σ := by
    rw [le_div_iff₀ hσ0]
    linarith
  have hB2 : 2 ≤ B := Nat.le_floor (by exact_mod_cast h2σ)
  have hB_pos : 0 < B := by omega
  have hB_le : (B : ℝ) ≤ 2 / σ := Nat.floor_le (by positivity)
  have hB_gt : 2 / σ < (B : ℝ) + 1 := Nat.lt_floor_add_one (2 / σ)
  have hσB_gt : (4 / 3 : ℝ) < σ * (B : ℝ) := by
    have hB_real2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
    have h4 : 4 / σ = 2 * (2 / σ) := by ring
    have h3B : 4 / σ < 3 * (B : ℝ) := by linarith
    have hmul : σ * (4 / σ) < σ * (3 * (B : ℝ)) := mul_lt_mul_of_pos_left h3B hσ0
    rw [mul_div_cancel₀ 4 hσ0.ne'] at hmul
    linarith
  have hcard_lt : (Finset.range (L / B + 1)).card < H₀.card := by
    rw [Finset.card_range]
    have hdiv_le : (B : ℝ) * ((L / B : ℕ) : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.mul_div_le L B
    have hσdiv : (4 / 3 : ℝ) * ((L / B : ℕ) : ℝ) ≤ σ * (L : ℝ) := by
      calc (4 / 3 : ℝ) * ((L / B : ℕ) : ℝ)
          ≤ (σ * (B : ℝ)) * ((L / B : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hσB_gt.le (Nat.cast_nonneg _)
        _ = σ * ((B : ℝ) * ((L / B : ℕ) : ℝ)) := by ring
        _ ≤ σ * (L : ℝ) := mul_le_mul_of_nonneg_left hdiv_le hσ0.le
    have hlt_real : ((L / B + 1 : ℕ) : ℝ) < (H₀.card : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hlt_real
  have hmaps_B : Set.MapsTo (fun h => (h - 1) / B) H₀ (Finset.range (L / B + 1)) := by
    intro h hh
    have hleL : h ≤ L := (Finset.mem_Icc.mp (hH₀_sub hh)).2
    have hdiv : (h - 1) / B ≤ L / B := Nat.div_le_div_right (by omega)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)
  obtain ⟨a, ha, b, hb, hab_ne, hab_div⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps_B
  obtain ⟨h₁, hh₁, h₂, hh₂, hlt, hdiv⟩ :
      ∃ h₁ ∈ H₀, ∃ h₂ ∈ H₀, h₁ < h₂ ∧ (h₁ - 1) / B = (h₂ - 1) / B := by
    rcases lt_or_gt_of_ne hab_ne with h | h
    · exact ⟨a, ha, b, hb, h, hab_div⟩
    · exact ⟨b, hb, a, ha, h, hab_div.symm⟩
  set l : ℕ := h₂ - h₁
  have hl1 : 1 ≤ l := by omega
  have hl_le_B : l ≤ B := by
    have hd1 := Nat.div_add_mod (h₁ - 1) B
    have hd2 := Nat.div_add_mod (h₂ - 1) B
    have hm1 : (h₁ - 1) % B < B := Nat.mod_lt (h₁ - 1) hB_pos
    have hm2 : (h₂ - 1) % B < B := Nat.mod_lt (h₂ - 1) hB_pos
    have hh1_ge : 1 ≤ h₁ := (Finset.mem_Icc.mp (hH₀_sub hh₁)).1
    rw [hdiv] at hd1
    set qB : ℕ := B * ((h₂ - 1) / B)
    omega
  have hl_le : (l : ℝ) ≤ 2 / σ := (by exact_mod_cast hl_le_B : (l : ℝ) ≤ (B : ℝ)).trans hB_le
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  refine ⟨l, hl1, hl_le, ?_⟩
  set β : ℝ := distInt ((l : ℝ) * θ₀)
  have hβ_le : β ≤ 2 * ξ := by
    have hsub : (l : ℝ) * θ₀ = (h₂ : ℝ) * θ₀ - (h₁ : ℝ) * θ₀ := by
      dsimp only [l]
      rw [Nat.cast_sub hlt.le]
      ring
    dsimp only [β]
    rw [hsub]
    calc distInt ((h₂ : ℝ) * θ₀ - (h₁ : ℝ) * θ₀)
        ≤ distInt ((h₂ : ℝ) * θ₀) + distInt ((h₁ : ℝ) * θ₀) := distInt_sub_le _ _
      _ ≤ ξ + ξ := add_le_add (hH₀_approx h₂ hh₂) (hH₀_approx h₁ hh₁)
      _ = 2 * ξ := by ring
  rcases eq_or_lt_of_le (distInt_nonneg ((l : ℝ) * θ₀)) with hβ0 | hβ_pos
  · show distInt ((l : ℝ) * θ₀) ≤ _
    rw [← hβ0]
    positivity
  change β ≤ (160 / σ ^ 2) * ξ / (L : ℝ)
  have hξ_pos : 0 < ξ := by linarith
  obtain ⟨r, hr_mem, hr_card⟩ := finset_pigeonhole_real H₀ (Finset.range l)
    (fun h => (h - 1) % l) ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun h _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [Finset.card_range] at hr_card
  let H₁ : Finset ℕ := H₀.filter (fun h => (h - 1) % l = r)
  set K : ℝ := (L : ℝ) / (l : ℝ)
  have hK_pos : 0 < K := div_pos hL_pos hl_pos
  have hσK_ge : 80 ≤ σ * K := by
    have h1 : (l : ℝ) * (80 / σ) ≤ (L : ℝ) := by
      calc (l : ℝ) * (80 / σ) ≤ (2 / σ) * (80 / σ) :=
            mul_le_mul_of_nonneg_right hl_le (by positivity)
        _ = 160 / σ ^ 2 := by ring
        _ ≤ (L : ℝ) := hLσ
    have h2 : 80 / σ ≤ K := (le_div_iff₀' hl_pos).mpr h1
    have h3 : σ * (80 / σ) ≤ σ * K := mul_le_mul_of_nonneg_left h2 hσ0.le
    rwa [mul_div_cancel₀ 80 hσ0.ne'] at h3
  have hH₁_card : σ * K ≤ (H₁.card : ℝ) := by
    have h1 : (l : ℝ) * (σ * K) ≤ (l : ℝ) * (H₁.card : ℝ) := by
      calc (l : ℝ) * (σ * K) = σ * ((l : ℝ) * ((L : ℝ) / (l : ℝ))) := by ring
        _ = σ * (L : ℝ) := by rw [mul_div_cancel₀ (L : ℝ) hl_pos.ne']
        _ ≤ (H₀.card : ℝ) := hH₀_card
        _ ≤ (l : ℝ) * (H₁.card : ℝ) := hr_card
    exact le_of_mul_le_mul_left h1 hl_pos
  let J : Finset ℕ := H₁.image (fun h => (h - 1) / l)
  have hinj : Set.InjOn (fun h => (h - 1) / l) H₁ := by
    intro x hx y hy hxy
    have hx_mod : (x - 1) % l = r := (Finset.mem_filter.mp hx).2
    have hy_mod : (y - 1) % l = r := (Finset.mem_filter.mp hy).2
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (hH₀_sub (Finset.mem_filter.mp hx).1)).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (hH₀_sub (Finset.mem_filter.mp hy).1)).1
    have hdx := Nat.div_add_mod (x - 1) l
    have hdy := Nat.div_add_mod (y - 1) l
    dsimp only at hxy
    rw [hxy, hx_mod] at hdx
    rw [hy_mod] at hdy
    omega
  have hJ_card : σ * K ≤ (J.card : ℝ) := by
    rw [Finset.card_image_of_injOn hinj]
    exact hH₁_card
  have hJ_prop : ∀ m ∈ J, (m : ℝ) ≤ K ∧
      distInt (((r + 1 : ℕ) : ℝ) * θ₀ + (m : ℝ) * ((l : ℝ) * θ₀)) ≤ ξ := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨h, hh₁, rfl⟩
    have hh₀ : h ∈ H₀ := (Finset.mem_filter.mp hh₁).1
    have hmod : (h - 1) % l = r := (Finset.mem_filter.mp hh₁).2
    have hh_bounds := Finset.mem_Icc.mp (hH₀_sub hh₀)
    have hdivmod := Nat.div_add_mod (h - 1) l
    rw [hmod] at hdivmod
    have hh_eq : h = (r + 1) + l * ((h - 1) / l) := by omega
    have hlm_le : l * ((h - 1) / l) ≤ L := by omega
    have hm_le : (((h - 1) / l : ℕ) : ℝ) ≤ K := by
      rw [le_div_iff₀' hl_pos]
      exact_mod_cast hlm_le
    refine ⟨hm_le, ?_⟩
    have hcast : ((r + 1 : ℕ) : ℝ) * θ₀ + (((h - 1) / l : ℕ) : ℝ) * ((l : ℝ) * θ₀) =
        (h : ℝ) * θ₀ := by
      conv_rhs => rw [hh_eq]
      push_cast
      ring
    rw [hcast]
    exact hH₀_approx h hh₀
  set k_l : ℤ := round ((l : ℝ) * θ₀)
  set δ : ℝ := (l : ℝ) * θ₀ - (k_l : ℝ)
  set α₀ : ℝ := ((r + 1 : ℕ) : ℝ) * θ₀
  set c₀ : ℝ := if 0 ≤ δ then α₀ else -α₀
  have hJ_c0 : ∀ m ∈ J, distInt (c₀ + (m : ℝ) * β) ≤ ξ := by
    intro m hm
    have h1 := (hJ_prop m hm).2
    have hshift : α₀ + (m : ℝ) * ((l : ℝ) * θ₀) =
        (α₀ + (m : ℝ) * δ) + (((m : ℤ) * k_l : ℤ) : ℝ) := by
      dsimp only [δ]
      push_cast
      ring
    rw [hshift, distInt_add_int] at h1
    have hβ_abs : β = |δ| := rfl
    by_cases hδ0 : 0 ≤ δ
    · have hc : c₀ = α₀ := if_pos hδ0
      have hb : β = δ := by rw [hβ_abs, abs_of_nonneg hδ0]
      rw [hc, hb]
      exact h1
    · have hc : c₀ = -α₀ := if_neg hδ0
      have hδneg : δ < 0 := lt_of_not_ge hδ0
      have hb : β = -δ := by rw [hβ_abs, abs_of_neg hδneg]
      have hneg_eq : c₀ + (m : ℝ) * β = -(α₀ + (m : ℝ) * δ) := by
        rw [hc, hb]; ring
      rw [hneg_eq, distInt_neg]
      exact h1
  let idx : ℕ → ℕ := fun m => (round (c₀ + (m : ℝ) * β) - ⌈c₀ - ξ⌉).toNat
  let T_idx : Finset ℕ := Finset.range (⌊K * β + 2 * ξ⌋₊ + 1)
  have hidx_prop : ∀ m ∈ J,
      0 ≤ round (c₀ + (m : ℝ) * β) - ⌈c₀ - ξ⌉ ∧ idx m ∈ T_idx := by
    intro m hm
    have hmK : (m : ℝ) ≤ K := (hJ_prop m hm).1
    have hdist := abs_le.mp (hJ_c0 m hm)
    set n_m : ℤ := round (c₀ + (m : ℝ) * β)
    have hmβ0 : 0 ≤ (m : ℝ) * β := mul_nonneg (Nat.cast_nonneg m) hβ_pos.le
    have hmβK : (m : ℝ) * β ≤ K * β := mul_le_mul_of_nonneg_right hmK hβ_pos.le
    have hn_low : c₀ - ξ ≤ (n_m : ℝ) := by linarith [hdist.1, hdist.2]
    have hn_high : (n_m : ℝ) ≤ c₀ + K * β + ξ := by linarith [hdist.1, hdist.2]
    have hceil : ⌈c₀ - ξ⌉ ≤ n_m := Int.ceil_le.mpr hn_low
    have hsub_nn : 0 ≤ n_m - ⌈c₀ - ξ⌉ := sub_nonneg.mpr hceil
    refine ⟨hsub_nn, ?_⟩
    have hcast_idx : ((idx m : ℕ) : ℤ) = n_m - ⌈c₀ - ξ⌉ := Int.toNat_of_nonneg hsub_nn
    have hidx_le_real : ((idx m : ℕ) : ℝ) ≤ K * β + 2 * ξ := by
      have h1 : ((idx m : ℕ) : ℝ) = (n_m : ℝ) - (⌈c₀ - ξ⌉ : ℝ) := by
        exact_mod_cast hcast_idx
      have h2 : c₀ - ξ ≤ (⌈c₀ - ξ⌉ : ℝ) := Int.le_ceil (c₀ - ξ)
      linarith
    have hfloor : idx m ≤ ⌊K * β + 2 * ξ⌋₊ := Nat.le_floor hidx_le_real
    exact Finset.mem_range.mpr (by omega)
  have hfiber_le : ∀ u ∈ T_idx,
      (((J.filter (fun m => idx m = u)).card : ℕ) : ℝ) ≤ 2 * ξ / β + 1 := by
    intro u _
    set F : Finset ℕ := J.filter (fun m => idx m = u)
    by_cases hF : F.Nonempty
    · set m₁ : ℕ := F.min' hF
      set m₂ : ℕ := F.max' hF
      have hm₁F : m₁ ∈ F := Finset.min'_mem F hF
      have hm₂F : m₂ ∈ F := Finset.max'_mem F hF
      have hm₁_le_m₂ : m₁ ≤ m₂ := Finset.min'_le F m₂ hm₂F
      have hsub_Icc : F ⊆ Finset.Icc m₁ m₂ := fun m hm =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le F m hm, Finset.le_max' F m hm⟩
      have hcard_Icc : F.card ≤ m₂ + 1 - m₁ := by
        have hc := Finset.card_le_card hsub_Icc
        rwa [Nat.card_Icc] at hc
      have hcard_real : (F.card : ℝ) ≤ (m₂ : ℝ) - (m₁ : ℝ) + 1 := by
        have h1 : (F.card : ℝ) ≤ ((m₂ + 1 - m₁ : ℕ) : ℝ) := by exact_mod_cast hcard_Icc
        rw [Nat.cast_sub (by omega : m₁ ≤ m₂ + 1)] at h1
        push_cast at h1
        linarith
      have hm₁J : m₁ ∈ J := (Finset.mem_filter.mp hm₁F).1
      have hm₂J : m₂ ∈ J := (Finset.mem_filter.mp hm₂F).1
      have hidx_eq : idx m₁ = idx m₂ := by
        rw [(Finset.mem_filter.mp hm₁F).2, (Finset.mem_filter.mp hm₂F).2]
      have hround_eq : round (c₀ + (m₁ : ℝ) * β) = round (c₀ + (m₂ : ℝ) * β) := by
        have hnn1 := (hidx_prop m₁ hm₁J).1
        have hnn2 := (hidx_prop m₂ hm₂J).1
        have heq_z : ((idx m₁ : ℕ) : ℤ) = ((idx m₂ : ℕ) : ℤ) := by rw [hidx_eq]
        rw [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at heq_z
        linarith
      have hd1 := abs_le.mp (hJ_c0 m₁ hm₁J)
      have hd2 := abs_le.mp (hJ_c0 m₂ hm₂J)
      rw [← hround_eq] at hd2
      have hdiff_β : ((m₂ : ℝ) - (m₁ : ℝ)) * β ≤ 2 * ξ := by
        linarith [hd1.1, hd1.2, hd2.1, hd2.2]
      have hdiff_m : (m₂ : ℝ) - (m₁ : ℝ) ≤ 2 * ξ / β :=
        (le_div_iff₀ hβ_pos).mpr hdiff_β
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.card_empty, Nat.cast_zero]
      positivity
  have hJ_upper : (J.card : ℝ) ≤ (K * β + 2 * ξ + 1) * (2 * ξ / β + 1) := by
    have hsum_nat : J.card = ∑ u ∈ T_idx, (J.filter (fun m => idx m = u)).card :=
      Finset.card_eq_sum_card_fiberwise (fun m hm => (hidx_prop m hm).2)
    have hsum_real : (J.card : ℝ) =
        ∑ u ∈ T_idx, (((J.filter (fun m => idx m = u)).card : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have hT_card : (T_idx.card : ℝ) ≤ K * β + 2 * ξ + 1 := by
      dsimp only [T_idx]
      rw [Finset.card_range]
      push_cast
      have hf : (⌊K * β + 2 * ξ⌋₊ : ℝ) ≤ K * β + 2 * ξ := Nat.floor_le (by positivity)
      linarith
    rw [hsum_real]
    calc ∑ u ∈ T_idx, (((J.filter (fun m => idx m = u)).card : ℕ) : ℝ)
        ≤ ∑ _u ∈ T_idx, (2 * ξ / β + 1) := Finset.sum_le_sum hfiber_le
      _ = (T_idx.card : ℝ) * (2 * ξ / β + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K * β + 2 * ξ + 1) * (2 * ξ / β + 1) :=
          mul_le_mul_of_nonneg_right hT_card (by positivity)
  have hβ_ne : β ≠ 0 := hβ_pos.ne'
  have hexp : (K * β + 2 * ξ + 1) * (2 * ξ / β + 1) =
      2 * K * ξ + K * β + 2 * ξ + 1 + (4 * ξ + 2) * (ξ / β) := by
    field_simp
    ring
  have ht1 : 2 * K * ξ ≤ (1 / 20) * (σ * K) := by
    have := mul_le_mul_of_nonneg_left hξσ (show 0 ≤ 2 * K by positivity)
    linarith
  have ht2 : K * β ≤ (1 / 20) * (σ * K) := by
    have hβσ : β ≤ σ / 20 := by linarith
    have := mul_le_mul_of_nonneg_left hβσ hK_pos.le
    linarith
  have ht3 : 2 * ξ + 1 ≤ (1 / 40) * (σ * K) := by
    have hξ1 : ξ ≤ 1 / 40 := by linarith
    linarith
  have ht4 : (4 * ξ + 2) * (ξ / β) ≤ 3 * (ξ / β) := by
    have h4ξ : 4 * ξ + 2 ≤ 3 := by linarith
    exact mul_le_mul_of_nonneg_right h4ξ (by positivity)
  have hσK_half : (1 / 2) * (σ * K) ≤ 3 * (ξ / β) := by
    linarith [hJ_card, hJ_upper, hexp, ht1, ht2, ht3, ht4]
  have hσKβ : (σ * K) * β ≤ 6 * ξ := by
    have hmul := mul_le_mul_of_nonneg_right hσK_half (show 0 ≤ 2 * β by positivity)
    have hrhs : (3 * (ξ / β)) * (2 * β) = 6 * ξ := by
      field_simp
      ring
    linarith
  have hσLβ : (σ * (L : ℝ)) * β ≤ (12 / σ) * ξ := by
    have h1 : (l : ℝ) * ((σ * K) * β) ≤ (l : ℝ) * (6 * ξ) :=
      mul_le_mul_of_nonneg_left hσKβ hl_pos.le
    have hlhs : (l : ℝ) * ((σ * K) * β) = (σ * (L : ℝ)) * β := by
      dsimp only [K]
      have : (l : ℝ) * ((L : ℝ) / (l : ℝ)) = (L : ℝ) := mul_div_cancel₀ (L : ℝ) hl_pos.ne'
      calc (l : ℝ) * ((σ * ((L : ℝ) / (l : ℝ))) * β)
          = (σ * ((l : ℝ) * ((L : ℝ) / (l : ℝ)))) * β := by ring
        _ = (σ * (L : ℝ)) * β := by rw [this]
    rw [hlhs] at h1
    calc (σ * (L : ℝ)) * β ≤ (l : ℝ) * (6 * ξ) := h1
      _ ≤ (2 / σ) * (6 * ξ) := mul_le_mul_of_nonneg_right hl_le (by positivity)
      _ = (12 / σ) * ξ := by ring
  rw [le_div_iff₀ hL_pos]
  have hgoal1 : (σ * (L : ℝ)) * (β * (L : ℝ)) ≤ (σ * (L : ℝ)) * ((160 / σ ^ 2) * ξ) := by
    have h12_le : (12 / σ) * ξ ≤ σ * ((160 / σ ^ 2) * ξ) := by
      have h12 : 12 / σ ≤ σ * (160 / σ ^ 2) := by
        have hσ_ne : σ ≠ 0 := hσ0.ne'
        rw [div_le_iff₀ hσ0]
        have : σ * (160 / σ ^ 2) * σ = 160 := by field_simp
        linarith
      exact (mul_le_mul_of_nonneg_right h12 hξ0).trans_eq (by ring)
    calc (σ * (L : ℝ)) * (β * (L : ℝ)) = ((σ * (L : ℝ)) * β) * (L : ℝ) := by ring
      _ ≤ ((12 / σ) * ξ) * (L : ℝ) := mul_le_mul_of_nonneg_right hσLβ hL_pos.le
      _ ≤ (σ * ((160 / σ ^ 2) * ξ)) * (L : ℝ) := mul_le_mul_of_nonneg_right h12_le hL_pos.le
      _ = (σ * (L : ℝ)) * ((160 / σ ^ 2) * ξ) := by ring
  exact le_of_mul_le_mul_left hgoal1 (mul_pos hσ0 hL_pos)

private lemma periodic_fourier_pigeonhole {q : ℕ} (hq : 1 ≤ q)
    (f w : ℕ → ℂ) (L : ℕ)
    (hper : ∀ n : ℕ, f (n + q) = f n)
    (hnorm : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    ∃ r ∈ Finset.range q,
      ‖∑ n ∈ Finset.Icc 1 L, f n * w n‖ ≤
        (q : ℝ) * ‖∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r : ℝ) / (q : ℝ)) * (n : ℝ))‖ := by
  classical
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hq_ne_c : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hmod : ∀ n : ℕ, f n = f (n % q) := by
    have hmul : ∀ k s : ℕ, f (s + q * k) = f s := by
      intro k
      induction k with
      | zero => intro s; simp
      | succ k ih =>
        intro s
        rw [Nat.mul_succ, ← add_assoc, hper, ih]
    intro n
    conv_lhs => rw [← Nat.div_add_mod n q, add_comm]
    exact hmul (n / q) (n % q)
  have horth : ∀ k : ℤ,
      ∑ r ∈ Finset.range q, ePhase ((r : ℝ) * (k : ℝ) / (q : ℝ)) =
        if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
    intro k
    have hpow : ∑ r ∈ Finset.range q, ePhase ((r : ℝ) * (k : ℝ) / (q : ℝ)) =
        ∑ r ∈ Finset.range q, (ePhase ((k : ℝ) / (q : ℝ))) ^ r := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      have hEq : (r : ℝ) * (k : ℝ) / (q : ℝ) = (r : ℝ) * ((k : ℝ) / (q : ℝ)) := by ring
      rw [hEq, ePhase_nat_mul]
    rw [hpow]
    split_ifs with hdvd
    · rcases hdvd with ⟨t, rfl⟩
      have hdiv : (((q : ℤ) * t : ℤ) : ℝ) / (q : ℝ) = (t : ℝ) := by
        push_cast
        exact mul_div_cancel_left₀ (t : ℝ) hq_pos_real.ne'
      rw [hdiv, ePhase_int]
      simp
    · set ω : ℂ := ePhase ((k : ℝ) / (q : ℝ))
      have hωq : ω ^ q = 1 := by
        dsimp only [ω]
        rw [← ePhase_nat_mul, mul_div_cancel₀ _ hq_pos_real.ne', ePhase_int]
      have hω1 : ω ≠ 1 := by
        intro h1
        have hle := two_mul_distInt_le_norm_ePhase_sub_one ((k : ℝ) / (q : ℝ))
        change 2 * distInt ((k : ℝ) / (q : ℝ)) ≤ ‖ω - 1‖ at hle
        rw [h1, sub_self, norm_zero] at hle
        have hdist0 : distInt ((k : ℝ) / (q : ℝ)) = 0 :=
          le_antisymm (by linarith) (distInt_nonneg _)
        rcases (distInt_eq_zero_iff _).mp hdist0 with ⟨t, ht⟩
        have hkt_real : (k : ℝ) = (((q : ℤ) * t : ℤ) : ℝ) := by
          have := (div_eq_iff hq_pos_real.ne').mp ht
          push_cast
          linarith
        exact hdvd ⟨t, Int.cast_injective hkt_real⟩
      have hgeom := geom_sum_mul ω q
      rw [hωq, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω1)
  let c : ℕ → ℂ := fun r =>
    ((q : ℂ)⁻¹) * ∑ s ∈ Finset.range q, f s * ePhase (-((r : ℝ) * (s : ℝ) / (q : ℝ)))
  have hc_norm : ∀ r : ℕ, ‖c r‖ ≤ 1 := by
    intro r
    dsimp only [c]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_le : ‖∑ s ∈ Finset.range q, f s * ePhase (-((r : ℝ) * (s : ℝ) / (q : ℝ)))‖ ≤
        (q : ℝ) := by
      calc ‖∑ s ∈ Finset.range q, f s * ePhase (-((r : ℝ) * (s : ℝ) / (q : ℝ)))‖
          ≤ ∑ s ∈ Finset.range q, ‖f s * ePhase (-((r : ℝ) * (s : ℝ) / (q : ℝ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _s ∈ Finset.range q, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun s _ => ?_)
            rw [norm_mul, norm_ePhase, mul_one]
            exact hnorm s
        _ = (q : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    calc (q : ℝ)⁻¹ * ‖∑ s ∈ Finset.range q, f s * ePhase (-((r : ℝ) * (s : ℝ) / (q : ℝ)))‖
        ≤ (q : ℝ)⁻¹ * (q : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ hq_pos_real.ne'
  have hinv : ∀ n : ℕ, f n =
      ∑ r ∈ Finset.range q, c r * ePhase (((r : ℝ) / (q : ℝ)) * (n : ℝ)) := by
    intro n
    dsimp only [c]
    have hpull : ∑ r ∈ Finset.range q,
          (((q : ℂ)⁻¹) * ∑ s ∈ Finset.range q, f s * ePhase (-((r : ℝ) * (s : ℝ) / (q : ℝ)))) *
            ePhase (((r : ℝ) / (q : ℝ)) * (n : ℝ)) =
        ((q : ℂ)⁻¹) * ∑ s ∈ Finset.range q,
          f s * ∑ r ∈ Finset.range q,
            ePhase ((r : ℝ) * (((n : ℤ) - (s : ℤ) : ℤ) : ℝ) / (q : ℝ)) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [mul_assoc, ← ePhase_add]
      congr 2
      push_cast
      ring
    rw [hpull]
    simp_rw [horth]
    rw [Finset.sum_eq_single (n % q)]
    · have hdvd_mod : (q : ℤ) ∣ ((n : ℤ) - ((n % q : ℕ) : ℤ)) := by
        refine ⟨((n / q : ℕ) : ℤ), ?_⟩
        have hdm : (q : ℤ) * ((n / q : ℕ) : ℤ) + ((n % q : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast Nat.div_add_mod n q
        linarith
      rw [if_pos hdvd_mod, ← mul_assoc, mul_comm ((q : ℂ)⁻¹), mul_assoc,
        inv_mul_cancel₀ hq_ne_c, mul_one, ← hmod n]
    · intro s hs hs_ne
      have hndvd : ¬ ((q : ℤ) ∣ ((n : ℤ) - (s : ℤ))) := by
        rintro ⟨t, ht⟩
        have hs_lt : s < q := Finset.mem_range.mp hs
        have hm_lt : n % q < q := Nat.mod_lt n (by omega)
        have hdm : (q : ℤ) * ((n / q : ℕ) : ℤ) + ((n % q : ℕ) : ℤ) = (n : ℤ) := by
          exact_mod_cast Nat.div_add_mod n q
        set u : ℤ := t - ((n / q : ℕ) : ℤ)
        have hu_eq : ((n % q : ℕ) : ℤ) - (s : ℤ) = (q : ℤ) * u := by
          dsimp only [u]; linarith
        rcases lt_trichotomy u 0 with hu_neg | hu_zero | hu_pos
        · have hle : (q : ℤ) * u ≤ (q : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left (by omega : u ≤ -1) (by omega)
          omega
        · rw [hu_zero, mul_zero] at hu_eq
          omega
        · have hge : (q : ℤ) * 1 ≤ (q : ℤ) * u :=
            mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ u) (by omega)
          omega
      rw [if_neg hndvd, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.mod_lt n (by omega))))
  have hrewrite : ∑ n ∈ Finset.Icc 1 L, f n * w n =
      ∑ r ∈ Finset.range q, c r *
        ∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r : ℝ) / (q : ℝ)) * (n : ℝ)) := by
    conv_lhs =>
      arg 2
      ext n
      rw [hinv n, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  obtain ⟨r₀, hr₀, hmax⟩ := Finset.exists_max_image (Finset.range q)
    (fun r => ‖∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r : ℝ) / (q : ℝ)) * (n : ℝ))‖)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine ⟨r₀, hr₀, ?_⟩
  rw [hrewrite]
  calc ‖∑ r ∈ Finset.range q, c r *
          ∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r : ℝ) / (q : ℝ)) * (n : ℝ))‖
      ≤ ∑ r ∈ Finset.range q,
          ‖c r * ∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r : ℝ) / (q : ℝ)) * (n : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.range q,
          ‖∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r₀ : ℝ) / (q : ℝ)) * (n : ℝ))‖ := by
        refine Finset.sum_le_sum (fun r hr => ?_)
        rw [norm_mul]
        calc ‖c r‖ * ‖∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r : ℝ) / (q : ℝ)) * (n : ℝ))‖
            ≤ 1 * ‖∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r₀ : ℝ) / (q : ℝ)) * (n : ℝ))‖ :=
              mul_le_mul (hc_norm r) (hmax r hr) (norm_nonneg _) zero_le_one
          _ = ‖∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r₀ : ℝ) / (q : ℝ)) * (n : ℝ))‖ :=
              one_mul _
    _ = (q : ℝ) * ‖∑ n ∈ Finset.Icc 1 L, w n * ePhase (((r₀ : ℝ) / (q : ℝ)) * (n : ℝ))‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_Icc_by_parts_succ (k : ℕ) (g a : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 (k + 1), g n * a n =
      g (k + 1) * (∑ n ∈ Finset.Icc 1 (k + 1), a n) +
        ∑ j ∈ Finset.Icc 1 k, (g j - g (j + 1)) * (∑ n ∈ Finset.Icc 1 j, a n) := by
  induction k with
  | zero =>
    have h10 : Finset.Icc 1 0 = ∅ := by ext x; simp
    simp [h10]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1), ih]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1) a]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)
      (fun j => (g j - g (j + 1)) * ∑ n ∈ Finset.Icc 1 j, a n)]
    ring

private lemma sum_Icc_pow_diff_le (k p : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (((j + 1 : ℕ) : ℝ) ^ p - (j : ℝ) ^ p) ≤ ((k + 1 : ℕ) : ℝ) ^ p := by
  induction k with
  | zero =>
    have h10 : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [h10, Finset.sum_empty]
    positivity
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    linarith

private lemma int_dvd_add_pow_sub_pow (n q : ℤ) (p : ℕ) :
    q ∣ ((n + q) ^ p - n ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨(n + q) * t + n ^ p, ?_⟩
    calc (n + q) ^ (p + 1) - n ^ (p + 1)
        = (n + q) * ((n + q) ^ p - n ^ p) + q * n ^ p := by ring
      _ = (n + q) * (q * t) + q * n ^ p := by rw [ht]
      _ = q * ((n + q) * t + n ^ p) := by ring

private lemma small_L_shortcut {d L : ℕ} {ρ M E C : ℝ} (α : Fin (d + 1) → ℝ)
    (hL1 : 1 ≤ L) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hM1 : 1 ≤ M) (hE0 : 0 ≤ E) (hC1 : 1 ≤ C)
    (hCM : M ^ d ≤ C) (hCE : E * (d : ℝ) ≤ C)
    (hL_le : (L : ℝ) ≤ M * ρ ^ (-E)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * ρ ^ (-C) ∧
      ∀ j : Fin d, ∃ k : ℤ,
        |(q : ℝ) * α j.succ - (k : ℝ)| ≤ C * ρ ^ (-C) * (L : ℝ) ^ (-(j.1 + 1 : ℤ)) := by
  refine ⟨1, le_rfl, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ ρ ^ (-C) := one_le_rpow_neg hρ0 hρ1.le (by linarith)
    push_cast
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C * ρ ^ (-C) := mul_le_mul hC1 h1 zero_le_one (by linarith)
  · intro j
    rw [exists_int_abs_sub_le_iff, zpow_neg_succ_nat]
    set p : ℕ := j.1 + 1
    have hp_le : p ≤ d := Nat.succ_le_of_lt j.2
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hLp_pos : 0 < (L : ℝ) ^ p := pow_pos hL_pos p
    have hLp_le : (L : ℝ) ^ p ≤ C * ρ ^ (-C) := by
      calc (L : ℝ) ^ p ≤ (M * ρ ^ (-E)) ^ p := pow_le_pow_left₀ hL_pos.le hL_le p
        _ = M ^ p * (ρ ^ (-E)) ^ p := mul_pow M (ρ ^ (-E)) p
        _ = M ^ p * ρ ^ (-(E * (p : ℝ))) := by
          rw [← Real.rpow_natCast (ρ ^ (-E)) p, ← Real.rpow_mul hρ0.le, neg_mul]
        _ ≤ M ^ d * ρ ^ (-(E * (d : ℝ))) := by
          refine mul_le_mul (pow_le_pow_right₀ hM1 hp_le) ?_
            (Real.rpow_nonneg hρ0.le _) (pow_nonneg (by linarith) d)
          refine rpow_neg_mono hρ0 hρ1.le ?_
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp_le) hE0
        _ ≤ C * ρ ^ (-C) :=
          mul_rpow_neg_le hρ0 hρ1.le (pow_nonneg (by linarith) d) hCM hCE
    have hone_le : (1 : ℝ) ≤ C * ρ ^ (-C) * ((L : ℝ) ^ p)⁻¹ := by
      calc (1 : ℝ) = (L : ℝ) ^ p * ((L : ℝ) ^ p)⁻¹ := (mul_inv_cancel₀ hLp_pos.ne').symm
        _ ≤ (C * ρ ^ (-C)) * ((L : ℝ) ^ p)⁻¹ :=
          mul_le_mul_of_nonneg_right hLp_le (inv_nonneg.mpr hLp_pos.le)
    push_cast
    calc distInt ((1 : ℝ) * α j.succ) ≤ 1 / 2 := distInt_le_half _
      _ ≤ 1 := by norm_num
      _ ≤ C * ρ ^ (-C) * ((L : ℝ) ^ p)⁻¹ := hone_le

/-! ### Part 1: Quantitative Weyl Bound `(W)` -/

/-- Quantitative Weyl bound `(W)`: if a polynomial exponential sum of degree at most `d` over
`[1, L]` has average magnitude at least `ρ ∈ (0, 1)`, then there exists a positive integer `q`
of polynomial size in `1/ρ` such that `‖q α_j‖_{ℝ/ℤ} ≤ C_d ρ^{-C_d} L^{-j}` for `1 ≤ j ≤ d`. -/
theorem weyl_poly_approx (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (L : ℕ) (ρ : ℝ) (α : Fin (d + 1) → ℝ),
        1 ≤ L → 0 < ρ → ρ < 1 →
        ρ ≤ ‖((L : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly α (n : ℤ))‖ →
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ C * ρ ^ (-C) ∧
          ∀ j : Fin d, ∃ k : ℤ,
            |(q : ℝ) * α j.succ - (k : ℝ)| ≤ C * ρ ^ (-C) * (L : ℝ) ^ (-(j.1 + 1 : ℤ)) := by
  induction d with
  | zero =>
    refine ⟨1, le_rfl, fun _L ρ _α _hL hρ0 hρ1 _hsum => ⟨1, le_rfl, ?_, fun j => Fin.elim0 j⟩⟩
    simpa using one_le_rpow_neg hρ0 hρ1.le zero_le_one
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm_ne
    · -- Case `d = 1`
      refine ⟨1, le_rfl, ?_⟩
      intro L ρ α hL hρ0 hρ1 hsum
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      refine ⟨1, le_rfl, ?_, ?_⟩
      · simpa using one_le_rpow_neg hρ0 hρ1.le zero_le_one
      · intro j
        have hj0 : j = 0 := Fin.eq_zero j
        subst hj0
        rw [exists_int_abs_sub_le_iff, zpow_neg_succ_nat]
        simp only [Fin.val_zero, zero_add, pow_one, one_mul, Real.rpow_neg_one]
        have hfac : ∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly α (n : ℤ)) =
            ePhase (α 0) * ∑ n ∈ Finset.Icc 1 L, ePhase (α 1 * (n : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          have hev : evalPoly α (n : ℤ) = α 0 + α 1 * (n : ℝ) := by
            unfold evalPoly
            rw [Fin.sum_univ_two]
            simp
          rw [hev, ePhase_add]
        rw [hfac, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_ePhase, one_mul] at hsum
        have hρL : ρ * (L : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 L, ePhase (α 1 * (n : ℝ))‖ := by
          calc ρ * (L : ℝ) ≤ ((L : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 L, ePhase (α 1 * (n : ℝ))‖) * (L : ℝ) :=
                mul_le_mul_of_nonneg_right hsum hL_pos.le
            _ = ‖∑ n ∈ Finset.Icc 1 L, ePhase (α 1 * (n : ℝ))‖ := by
                rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
        have hgeom := geom_ePhase_Icc_bound L (α 1)
        have hmul : (ρ * (L : ℝ)) * distInt (α 1) ≤ 1 :=
          (mul_le_mul_of_nonneg_right hρL (distInt_nonneg _)).trans hgeom
        simp only [Nat.cast_one, one_mul]
        change distInt (α 1) ≤ ρ⁻¹ * (L : ℝ)⁻¹
        calc distInt (α 1) = (ρ * (L : ℝ))⁻¹ * ((ρ * (L : ℝ)) * distInt (α 1)) := by
              rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hρ0 hL_pos).ne', one_mul]
          _ ≤ (ρ * (L : ℝ))⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (mul_pos hρ0 hL_pos).le)
          _ = ρ⁻¹ * (L : ℝ)⁻¹ := by rw [mul_one, mul_inv]
    · -- Inductive step `d = m + 1` with `1 ≤ m`
      classical
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm_ne
      obtain ⟨C', hC'1, hIH⟩ := ih
      have h8C' : (8 : ℝ) ≤ (8 : ℝ) ^ C' := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) hC'1
      set B₀ : ℝ := C' * (8 : ℝ) ^ C'
      have hB₀_ge : 8 ≤ B₀ := by
        calc (8 : ℝ) = 1 * 8 := by ring
          _ ≤ C' * (8 : ℝ) ^ C' := mul_le_mul hC'1 h8C' (by norm_num) (by linarith)
      set A_ξ : ℝ := B₀ * (8 : ℝ) ^ m
      have hA_ξ_pos : 0 < A_ξ := by positivity
      set E_ξ : ℝ := 2 * C' + 2 * (m : ℝ)
      have hE_ξ_pos : 0 < E_ξ := by positivity
      set A_σ : ℝ := 8 * B₀
      have hA_σ_ge : 64 ≤ A_σ := by dsimp only [A_σ]; linarith
      set E_σ : ℝ := 2 + 2 * C'
      have hE_σ_pos : 0 < E_σ := by linarith
      set M_thr : ℝ := 40 * A_σ * A_ξ + 160 * A_σ ^ 2 + 4
      have hM_thr1 : 1 ≤ M_thr := by
        have : 0 ≤ 40 * A_σ * A_ξ + 160 * A_σ ^ 2 := by positivity
        dsimp only [M_thr]; linarith
      set E_thr : ℝ := E_ξ + 2 * E_σ + 2
      have hE_thr0 : 0 ≤ E_thr := by positivity
      set A₃ : ℝ := 2 * A_σ * B₀ * ((m + 1 : ℕ) : ℝ) + 160 * A_σ ^ 2 * A_ξ
      have hA₃_ge1 : 1 ≤ A₃ := by
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
        have h2 : (1 : ℝ) ≤ 2 * A_σ * B₀ := by nlinarith
        have h3 : 0 ≤ 160 * A_σ ^ 2 * A_ξ := by positivity
        calc (1 : ℝ) = 1 * 1 + 0 := by ring
          _ ≤ (2 * A_σ * B₀) * ((m + 1 : ℕ) : ℝ) + 160 * A_σ ^ 2 * A_ξ :=
              add_le_add (mul_le_mul h2 h1 zero_le_one (by positivity)) h3
      set E₃ : ℝ := 2 * E_σ + E_ξ + 2 * C'
      have hE₃_pos : 0 < E₃ := by positivity
      set A₄ : ℝ := 2 * A₃ * (1 + 8 * A₃)
      have hA₄_ge2 : 2 ≤ A₄ := by dsimp only [A₄]; nlinarith
      set E₄ : ℝ := 1 + 2 * E₃
      have hE₄_pos : 0 < E₄ := by positivity
      set A₅ : ℝ := C' * A₄ ^ C'
      have hA₅_ge1 : 1 ≤ A₅ := by
        have hA₄_C' : (1 : ℝ) ≤ A₄ ^ C' := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ A₄)
            (by linarith : (0 : ℝ) ≤ C')
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ C' * A₄ ^ C' := mul_le_mul hC'1 hA₄_C' zero_le_one (by linarith)
      set E₅ : ℝ := E₄ * C'
      have hE₅_pos : 0 < E₅ := mul_pos hE₄_pos (by linarith)
      set C_final : ℝ :=
        max 1 (max (M_thr ^ (m + 1)) (max (E_thr * ((m + 1 : ℕ) : ℝ))
          (max (A₃ * A₅ * A₄ ^ m) (E₃ + E₅ + E₄ * (m : ℝ)))))
      have hCf_1 : 1 ≤ C_final := le_max_left _ _
      have hCf_M : M_thr ^ (m + 1) ≤ C_final :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hCf_E : E_thr * ((m + 1 : ℕ) : ℝ) ≤ C_final :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hCf_A : A₃ * A₅ * A₄ ^ m ≤ C_final :=
        (le_max_left _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      have hCf_exp : E₃ + E₅ + E₄ * (m : ℝ) ≤ C_final :=
        (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      refine ⟨C_final, hCf_1, ?_⟩
      intro L ρ α hL1 hρ0 hρ1 hsum
      by_cases hL_small : (L : ℝ) ≤ M_thr * ρ ^ (-E_thr)
      · exact small_L_shortcut α hL1 hρ0 hρ1 hM_thr1 hE_thr0 hCf_1 hCf_M hCf_E hL_small
      have hL_large : M_thr * ρ ^ (-E_thr) < (L : ℝ) := lt_of_not_ge hL_small
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      -- Step 1: Weyl differencing
      have hL_ge_4ρ : 4 * ρ ^ (-2 : ℝ) ≤ (L : ℝ) := by
        refine (mul_rpow_neg_le hρ0 hρ1.le (by norm_num) ?_ ?_).trans hL_large.le
        · have : 0 ≤ 40 * A_σ * A_ξ + 160 * A_σ ^ 2 := by positivity
          dsimp only [M_thr]; linarith
        · dsimp only [E_thr]; linarith
      obtain ⟨H, hH_sub, hH_card, hH_good⟩ :=
        weyl_differencing_step L ρ (evalPoly α) hL1 hρ0 hL_ge_4ρ hsum
      -- Step 2: Apply IH to difference polynomials `diffPoly α h`
      set ρ₁ : ℝ := ρ ^ 2 / 8
      have hρ₁0 : 0 < ρ₁ := by positivity
      have hρ₁1 : ρ₁ < 1 := by
        have hsq1 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
        dsimp only [ρ₁]; linarith
      set Q_real : ℝ := B₀ * ρ ^ (-(2 * C'))
      have hQ_eq : C' * ρ₁ ^ (-C') = Q_real := by
        have hρ₁_eq : ρ₁ = (8 : ℝ)⁻¹ * ρ ^ ((2 : ℕ) : ℝ) := by
          dsimp only [ρ₁]
          rw [Real.rpow_natCast]
          ring
        rw [hρ₁_eq, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρ0.le _)]
        have h8inv : ((8 : ℝ)⁻¹) ^ (-C') = (8 : ℝ) ^ C' := by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
          congr 1; ring
        have hρpow : (ρ ^ ((2 : ℕ) : ℝ)) ^ (-C') = ρ ^ (-(2 * C')) := by
          rw [← Real.rpow_mul hρ0.le]
          congr 1; push_cast; ring
        rw [h8inv, hρpow]
        dsimp only [Q_real, B₀]
        ring
      have hQ_ge1 : 1 ≤ Q_real := by
        have h1 : (1 : ℝ) ≤ ρ ^ (-(2 * C')) := one_le_rpow_neg hρ0 hρ1.le (by linarith)
        calc (1 : ℝ) ≤ 8 * 1 := by norm_num
          _ ≤ B₀ * ρ ^ (-(2 * C')) := mul_le_mul hB₀_ge h1 zero_le_one (by linarith)
      set ξ : ℝ := A_ξ * ρ ^ (-E_ξ) * ((L : ℝ) ^ m)⁻¹
      have hξ0 : 0 ≤ ξ := by positivity
      set α_top : ℝ := α ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      have hH_ih : ∀ h ∈ H, ∃ q_h ∈ Finset.Icc 1 ⌊Q_real⌋₊,
          distInt ((h : ℝ) * ((q_h * (m + 1) : ℕ) : ℝ) * α_top) ≤ ξ := by
        intro h hh
        obtain ⟨hLh1, hLh_ge, hLh_avg⟩ := hH_good h hh
        have hLh_eq : ∑ n ∈ Finset.Icc 1 (L - h),
              ePhase (evalPoly (diffPoly α (h : ℝ)) (n : ℤ)) =
            ∑ n ∈ Finset.Icc 1 (L - h),
              ePhase (evalPoly α ((n + h : ℕ) : ℤ) - evalPoly α (n : ℤ)) := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          congr 1
          rw [evalPoly_diffPoly]
          push_cast
          rfl
        rw [← hLh_eq] at hLh_avg
        obtain ⟨q_h, hqh1, hqh_le, hqh_approx⟩ :=
          hIH (L - h) ρ₁ (diffPoly α (h : ℝ)) hLh1 hρ₁0 hρ₁1 hLh_avg
        rw [hQ_eq] at hqh_le
        have hqh_mem : q_h ∈ Finset.Icc 1 ⌊Q_real⌋₊ :=
          Finset.mem_Icc.mpr ⟨hqh1, Nat.le_floor hqh_le⟩
        let j_top : Fin m := ⟨m - 1, by omega⟩
        obtain ⟨k_top, hk_top⟩ := hqh_approx j_top
        have hdist_top : distInt ((q_h : ℝ) * diffPoly α (h : ℝ) j_top.succ) ≤
            Q_real * (((L - h : ℕ) : ℝ) ^ m)⁻¹ := by
          have h1 := (exists_int_abs_sub_le_iff _ _).mp ⟨k_top, hk_top⟩
          rw [hQ_eq, zpow_neg_succ_nat] at h1
          have hj_eq : j_top.1 + 1 = m := by dsimp only [j_top]; omega
          rwa [hj_eq] at h1
        have hjsucc : j_top.succ = ⟨m, Nat.lt_succ_self m⟩ := by
          ext; dsimp only [j_top, Fin.val_succ]; omega
        rw [hjsucc, diffPoly_last] at hdist_top
        have hmul_eq : (q_h : ℝ) * ((h : ℝ) * ((m + 1 : ℕ) : ℝ) * α_top) =
            (h : ℝ) * ((q_h * (m + 1) : ℕ) : ℝ) * α_top := by push_cast; ring
        rw [hmul_eq] at hdist_top
        have hLh_inv : (((L - h : ℕ) : ℝ) ^ m)⁻¹ ≤
            (8 : ℝ) ^ m * ρ ^ (-(2 * (m : ℝ))) * ((L : ℝ) ^ m)⁻¹ := by
          have hpos_low : 0 < (ρ₁ * (L : ℝ)) ^ m := pow_pos (mul_pos hρ₁0 hL_pos) m
          have hpow_le : (ρ₁ * (L : ℝ)) ^ m ≤ ((L - h : ℕ) : ℝ) ^ m :=
            pow_le_pow_left₀ (by positivity) hLh_ge m
          have hinv_le : (((L - h : ℕ) : ℝ) ^ m)⁻¹ ≤ ((ρ₁ * (L : ℝ)) ^ m)⁻¹ :=
            inv_anti₀ hpos_low hpow_le
          have hinv_eq : ((ρ₁ * (L : ℝ)) ^ m)⁻¹ =
              (8 : ℝ) ^ m * ρ ^ (-(2 * (m : ℝ))) * ((L : ℝ) ^ m)⁻¹ := by
            refine inv_eq_of_mul_eq_one hpos_low.ne' ?_
            dsimp only [ρ₁]
            have hρ2m : ρ ^ (-(2 * (m : ℝ))) * (ρ ^ 2) ^ m = 1 := by
              rw [← pow_mul, ← Real.rpow_natCast ρ (2 * m), Nat.cast_mul, Nat.cast_ofNat,
                ← Real.rpow_add hρ0, neg_add_cancel, Real.rpow_zero]
            calc ((8 : ℝ) ^ m * ρ ^ (-(2 * (m : ℝ))) * ((L : ℝ) ^ m)⁻¹) *
                  ((ρ ^ 2 / 8 * (L : ℝ)) ^ m)
                = ((8 : ℝ) ^ m * ((8 : ℝ) ^ m)⁻¹) * (ρ ^ (-(2 * (m : ℝ))) * (ρ ^ 2) ^ m) *
                    (((L : ℝ) ^ m)⁻¹ * (L : ℝ) ^ m) := by
                  rw [mul_pow, div_pow, div_eq_mul_inv]
                  ring
              _ = 1 := by
                  rw [mul_inv_cancel₀ (pow_ne_zero m (by norm_num)), hρ2m,
                    inv_mul_cancel₀ (pow_ne_zero m hL_pos.ne'), mul_one, mul_one]
          rwa [hinv_eq] at hinv_le
        refine ⟨q_h, hqh_mem, hdist_top.trans ?_⟩
        calc Q_real * (((L - h : ℕ) : ℝ) ^ m)⁻¹
            ≤ Q_real * ((8 : ℝ) ^ m * ρ ^ (-(2 * (m : ℝ))) * ((L : ℝ) ^ m)⁻¹) :=
              mul_le_mul_of_nonneg_left hLh_inv (by positivity)
          _ = ξ := by
              dsimp only [Q_real, ξ, A_ξ, E_ξ]
              have hadd : ρ ^ (-(2 * C')) * ρ ^ (-(2 * (m : ℝ))) =
                  ρ ^ (-(2 * C' + 2 * (m : ℝ))) := by
                rw [← Real.rpow_add hρ0]
                congr 1; ring
              calc (B₀ * ρ ^ (-(2 * C'))) *
                    ((8 : ℝ) ^ m * ρ ^ (-(2 * (m : ℝ))) * ((L : ℝ) ^ m)⁻¹)
                  = (B₀ * (8 : ℝ) ^ m) * (ρ ^ (-(2 * C')) * ρ ^ (-(2 * (m : ℝ)))) *
                      ((L : ℝ) ^ m)⁻¹ := by ring
                _ = (B₀ * (8 : ℝ) ^ m) * ρ ^ (-(2 * C' + 2 * (m : ℝ))) *
                      ((L : ℝ) ^ m)⁻¹ := by rw [hadd]
      -- Step 3: Pigeonhole `q₀`
      let qOf : ℕ → ℕ := fun h =>
        if hh : h ∈ H then Classical.choose (hH_ih h hh) else 1
      have hqOf_mem : ∀ h ∈ H, qOf h ∈ Finset.Icc 1 ⌊Q_real⌋₊ := by
        intro h hh
        dsimp only [qOf]
        rw [dif_pos hh]
        exact (Classical.choose_spec (hH_ih h hh)).1
      have hqOf_dist : ∀ h ∈ H,
          distInt ((h : ℝ) * ((qOf h * (m + 1) : ℕ) : ℝ) * α_top) ≤ ξ := by
        intro h hh
        dsimp only [qOf]
        rw [dif_pos hh]
        exact (Classical.choose_spec (hH_ih h hh)).2
      have hQ_floor1 : 1 ≤ ⌊Q_real⌋₊ := Nat.le_floor (by exact_mod_cast hQ_ge1)
      obtain ⟨q₀, hq₀_mem, hq₀_card⟩ := finset_pigeonhole_real H (Finset.Icc 1 ⌊Q_real⌋₊) qOf
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ_floor1⟩⟩ hqOf_mem
      have hq₀1 : 1 ≤ q₀ := (Finset.mem_Icc.mp hq₀_mem).1
      have hq₀_le : (q₀ : ℝ) ≤ Q_real :=
        (by exact_mod_cast (Finset.mem_Icc.mp hq₀_mem).2 : (q₀ : ℝ) ≤ (⌊Q_real⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      let H₀ : Finset ℕ := H.filter (fun h => qOf h = q₀)
      set σ : ℝ := A_σ⁻¹ * ρ ^ E_σ
      have hσ0 : 0 < σ := by positivity
      have hσ1 : σ ≤ 1 := by
        have h1 : ρ ^ E_σ ≤ 1 := rpow_le_one_of_nonneg hρ0 hρ1.le hE_σ_pos.le
        have h2 : A_σ⁻¹ ≤ 1 := by
          rw [inv_le_one_iff₀]
          right; linarith
        calc σ = A_σ⁻¹ * ρ ^ E_σ := rfl
          _ ≤ 1 * 1 := mul_le_mul h2 h1 (by positivity) zero_le_one
          _ = 1 := mul_one 1
      have hσ_inv : σ⁻¹ = A_σ * ρ ^ (-E_σ) := by
        refine inv_eq_of_mul_eq_one hσ0.ne' ?_
        dsimp only [σ]
        calc (A_σ * ρ ^ (-E_σ)) * (A_σ⁻¹ * ρ ^ E_σ)
            = (A_σ * A_σ⁻¹) * (ρ ^ (-E_σ) * ρ ^ E_σ) := by ring
          _ = 1 := by
              rw [mul_inv_cancel₀ (by positivity), ← Real.rpow_add hρ0,
                neg_add_cancel, Real.rpow_zero, mul_one]
      have hH₀_card : σ * (L : ℝ) ≤ (H₀.card : ℝ) := by
        have hT_le : ((Finset.Icc 1 ⌊Q_real⌋₊).card : ℝ) ≤ Q_real := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (by positivity)
        have hQ_H₀ : (H.card : ℝ) ≤ Q_real * (H₀.card : ℝ) :=
          hq₀_card.trans (mul_le_mul_of_nonneg_right hT_le (Nat.cast_nonneg _))
        have hσQ : Q_real * (σ * (L : ℝ)) = ρ₁ * (L : ℝ) := by
          dsimp only [Q_real, σ, A_σ, E_σ, ρ₁]
          have hρ_eq : ρ ^ (-(2 * C')) * ρ ^ (2 + 2 * C') = ρ ^ 2 := by
            rw [← Real.rpow_add hρ0, show -(2 * C') + (2 + 2 * C') = ((2 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
          calc (B₀ * ρ ^ (-(2 * C'))) * ((8 * B₀)⁻¹ * ρ ^ (2 + 2 * C') * (L : ℝ))
              = (B₀ * B₀⁻¹) * (8 : ℝ)⁻¹ * (ρ ^ (-(2 * C')) * ρ ^ (2 + 2 * C')) * (L : ℝ) := by
                rw [mul_inv]; ring
            _ = ρ ^ 2 / 8 * (L : ℝ) := by
                rw [mul_inv_cancel₀ (by positivity), hρ_eq]; ring
        have hmul : Q_real * (σ * (L : ℝ)) ≤ Q_real * (H₀.card : ℝ) := by
          rw [hσQ]
          exact hH_card.trans hQ_H₀
        exact le_of_mul_le_mul_left hmul (by positivity)
      -- Step 4: Short-gap rotation bound on `θ₀ = q₀ * (m + 1) * α_top`
      set θ₀ : ℝ := ((q₀ * (m + 1) : ℕ) : ℝ) * α_top
      have hH₀_sub : H₀ ⊆ Finset.Icc 1 L :=
        (Finset.filter_subset _ _).trans
          (hH_sub.trans (Finset.Icc_subset_Icc_right (Nat.sub_le L 1)))
      have hH₀_approx : ∀ h ∈ H₀, distInt ((h : ℝ) * θ₀) ≤ ξ := by
        intro h hh
        obtain ⟨hhH, hqeq⟩ := Finset.mem_filter.mp hh
        dsimp only [θ₀]
        rw [← hqeq, ← mul_assoc]
        exact hqOf_dist h hhH
      have h160_σ2 : 160 / σ ^ 2 = (160 * A_σ ^ 2) * ρ ^ (-(2 * E_σ)) := by
        have h1 : 160 / σ ^ 2 = 160 * (σ⁻¹) ^ 2 := by rw [div_eq_mul_inv, inv_pow]
        rw [h1, hσ_inv, mul_pow, ← Real.rpow_natCast (ρ ^ (-E_σ)) 2, ← Real.rpow_mul hρ0.le]
        have hexp : (-E_σ) * ((2 : ℕ) : ℝ) = -(2 * E_σ) := by push_cast; ring
        rw [hexp]
        ring
      have hL_ge_160 : 160 / σ ^ 2 ≤ (L : ℝ) := by
        rw [h160_σ2]
        refine (mul_rpow_neg_le hρ0 hρ1.le (by positivity) ?_ ?_).trans hL_large.le
        · have : 0 ≤ 40 * A_σ * A_ξ := by positivity
          dsimp only [M_thr]; linarith
        · dsimp only [E_thr]; linarith
      have hξ_le_σ40 : ξ ≤ σ / 40 := by
        have hLm_ge : (L : ℝ) ≤ (L : ℝ) ^ m :=
          le_self_pow₀ (by exact_mod_cast hL1) hm_ne
        have hLm_inv : ((L : ℝ) ^ m)⁻¹ ≤ (L : ℝ)⁻¹ := inv_anti₀ hL_pos hLm_ge
        have hL_ge_40 : (40 * A_σ * A_ξ) * ρ ^ (-(E_ξ + E_σ)) ≤ (L : ℝ) := by
          refine (mul_rpow_neg_le hρ0 hρ1.le (by positivity) ?_ ?_).trans hL_large.le
          · have : 0 ≤ 160 * A_σ ^ 2 := by positivity
            dsimp only [M_thr]; linarith
          · dsimp only [E_thr]; linarith
        have h1 : A_ξ * ρ ^ (-E_ξ) * (L : ℝ)⁻¹ ≤ σ / 40 := by
          have hmul : (A_ξ * ρ ^ (-E_ξ)) ≤ (σ / 40) * (L : ℝ) := by
            calc A_ξ * ρ ^ (-E_ξ)
                = (σ / 40) * ((40 * A_σ * A_ξ) * ρ ^ (-(E_ξ + E_σ))) := by
                  dsimp only [σ]
                  have hρ_eq : ρ ^ E_σ * ρ ^ (-(E_ξ + E_σ)) = ρ ^ (-E_ξ) := by
                    rw [← Real.rpow_add hρ0]
                    congr 1; ring
                  calc A_ξ * ρ ^ (-E_ξ)
                      = (A_σ⁻¹ * (40 : ℝ)⁻¹ * (40 * A_σ * A_ξ)) *
                          (ρ ^ E_σ * ρ ^ (-(E_ξ + E_σ))) := by
                        rw [hρ_eq]
                        have hAσ_ne : A_σ ≠ 0 := by positivity
                        field_simp
                    _ = (A_σ⁻¹ * ρ ^ E_σ / 40) * ((40 * A_σ * A_ξ) * ρ ^ (-(E_ξ + E_σ))) := by
                        ring
              _ ≤ (σ / 40) * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge_40 (by positivity)
          calc A_ξ * ρ ^ (-E_ξ) * (L : ℝ)⁻¹
              ≤ ((σ / 40) * (L : ℝ)) * (L : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hL_pos.le)
            _ = σ / 40 := by rw [mul_assoc, mul_inv_cancel₀ hL_pos.ne', mul_one]
        calc ξ = A_ξ * ρ ^ (-E_ξ) * ((L : ℝ) ^ m)⁻¹ := rfl
          _ ≤ A_ξ * ρ ^ (-E_ξ) * (L : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left hLm_inv (by positivity)
          _ ≤ σ / 40 := h1
      obtain ⟨l, hl1, hl_le, hl_dist⟩ := rotation_boost L θ₀ σ ξ hL1 hσ0 hσ1 hξ0
        hξ_le_σ40 hL_ge_160 H₀ hH₀_sub hH₀_card hH₀_approx
      set q₁ : ℕ := l * (q₀ * (m + 1))
      have hq₁1 : 1 ≤ q₁ := by
        have : 0 < l * (q₀ * (m + 1)) :=
          Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
        omega
      have hq₁_pos_real : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      have hq₁_le : (q₁ : ℝ) ≤ A₃ * ρ ^ (-E₃) := by
        have hl_bound : (l : ℝ) ≤ (2 * A_σ) * ρ ^ (-E_σ) := by
          calc (l : ℝ) ≤ 2 / σ := hl_le
            _ = 2 * σ⁻¹ := div_eq_mul_inv 2 σ
            _ = (2 * A_σ) * ρ ^ (-E_σ) := by rw [hσ_inv]; ring
        calc (q₁ : ℝ) = (l : ℝ) * (q₀ : ℝ) * ((m + 1 : ℕ) : ℝ) := by
              dsimp only [q₁]; push_cast; ring
          _ ≤ ((2 * A_σ) * ρ ^ (-E_σ)) * (B₀ * ρ ^ (-(2 * C'))) * ((m + 1 : ℕ) : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              exact mul_le_mul hl_bound hq₀_le (Nat.cast_nonneg _) (by positivity)
          _ = (2 * A_σ * B₀ * ((m + 1 : ℕ) : ℝ)) * ρ ^ (-(E_σ + 2 * C')) := by
              have hadd : ρ ^ (-E_σ) * ρ ^ (-(2 * C')) = ρ ^ (-(E_σ + 2 * C')) := by
                rw [← Real.rpow_add hρ0]; congr 1; ring
              calc ((2 * A_σ) * ρ ^ (-E_σ)) * (B₀ * ρ ^ (-(2 * C'))) * ((m + 1 : ℕ) : ℝ)
                  = (2 * A_σ * B₀ * ((m + 1 : ℕ) : ℝ)) * (ρ ^ (-E_σ) * ρ ^ (-(2 * C'))) := by ring
                _ = (2 * A_σ * B₀ * ((m + 1 : ℕ) : ℝ)) * ρ ^ (-(E_σ + 2 * C')) := by rw [hadd]
          _ ≤ A₃ * ρ ^ (-E₃) := by
              refine mul_rpow_neg_le hρ0 hρ1.le (by positivity) ?_ ?_
              · have : 0 ≤ 160 * A_σ ^ 2 * A_ξ := by positivity
                dsimp only [A₃]; linarith
              · dsimp only [E₃]; linarith
      have hq₁_dist : distInt ((q₁ : ℝ) * α_top) ≤
          A₃ * ρ ^ (-E₃) * ((L : ℝ) ^ (m + 1))⁻¹ := by
        have hmul_eq : (q₁ : ℝ) * α_top = (l : ℝ) * θ₀ := by
          dsimp only [q₁, θ₀]; push_cast; ring
        rw [hmul_eq]
        refine hl_dist.trans ?_
        rw [h160_σ2]
        have hprod : ((160 * A_σ ^ 2) * ρ ^ (-(2 * E_σ))) * ξ / (L : ℝ) =
            (160 * A_σ ^ 2 * A_ξ) * ρ ^ (-(2 * E_σ + E_ξ)) * ((L : ℝ) ^ (m + 1))⁻¹ := by
          dsimp only [ξ]
          have hadd : ρ ^ (-(2 * E_σ)) * ρ ^ (-E_ξ) = ρ ^ (-(2 * E_σ + E_ξ)) := by
            rw [← Real.rpow_add hρ0]; congr 1; ring
          rw [div_eq_mul_inv, pow_succ (L : ℝ) m, mul_inv]
          calc ((160 * A_σ ^ 2) * ρ ^ (-(2 * E_σ))) *
                (A_ξ * ρ ^ (-E_ξ) * ((L : ℝ) ^ m)⁻¹) * (L : ℝ)⁻¹
              = (160 * A_σ ^ 2 * A_ξ) * (ρ ^ (-(2 * E_σ)) * ρ ^ (-E_ξ)) *
                  (((L : ℝ) ^ m)⁻¹ * (L : ℝ)⁻¹) := by ring
            _ = (160 * A_σ ^ 2 * A_ξ) * ρ ^ (-(2 * E_σ + E_ξ)) *
                  (((L : ℝ) ^ m)⁻¹ * (L : ℝ)⁻¹) := by rw [hadd]
        rw [hprod]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_rpow_neg_le hρ0 hρ1.le (by positivity) ?_ ?_
        · have : 0 ≤ 2 * A_σ * B₀ * ((m + 1 : ℕ) : ℝ) := by positivity
          dsimp only [A₃]; linarith
        · dsimp only [E₃]; linarith
      -- Step 5: Periodic Fourier expansion + Abel summation + IH on lower degree
      set a_top : ℤ := round ((q₁ : ℝ) * α_top)
      set δ_top : ℝ := α_top - (a_top : ℝ) / (q₁ : ℝ)
      have hδ_top_bound : |δ_top| * (L : ℝ) ^ (m + 1) ≤ A₃ * ρ ^ (-E₃) := by
        have hδ_eq : |δ_top| = distInt ((q₁ : ℝ) * α_top) / (q₁ : ℝ) := by
          have h1 : δ_top = ((q₁ : ℝ) * α_top - (a_top : ℝ)) / (q₁ : ℝ) := by
            dsimp only [δ_top]
            field_simp
          rw [h1, abs_div, abs_of_pos hq₁_pos_real]
          rfl
        have hq₁_ge1_r : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁1
        have hδ_le : |δ_top| ≤ distInt ((q₁ : ℝ) * α_top) := by
          rw [hδ_eq, div_le_iff₀ hq₁_pos_real]
          exact le_mul_of_one_le_right (distInt_nonneg _) hq₁_ge1_r
        calc |δ_top| * (L : ℝ) ^ (m + 1)
            ≤ (A₃ * ρ ^ (-E₃) * ((L : ℝ) ^ (m + 1))⁻¹) * (L : ℝ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_right (hδ_le.trans hq₁_dist) (by positivity)
          _ = A₃ * ρ ^ (-E₃) := by
              rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL_pos.ne'), mul_one]
      let α_low : Fin (m + 1) → ℝ := fun j => α j.castSucc
      let f_per : ℕ → ℂ := fun n =>
        ePhase (((a_top : ℝ) * ((n ^ (m + 1) : ℕ) : ℝ)) / (q₁ : ℝ))
      let w_rem : ℕ → ℂ := fun n =>
        ePhase (δ_top * (n : ℝ) ^ (m + 1)) * ePhase (evalPoly α_low (n : ℤ))
      have hf_per : ∀ n : ℕ, f_per (n + q₁) = f_per n := by
        intro n
        dsimp only [f_per]
        obtain ⟨t, ht⟩ := int_dvd_add_pow_sub_pow (n : ℤ) (q₁ : ℤ) (m + 1)
        have harg : ((a_top : ℝ) * (((n + q₁) ^ (m + 1) : ℕ) : ℝ)) / (q₁ : ℝ) =
            ((a_top : ℝ) * ((n ^ (m + 1) : ℕ) : ℝ)) / (q₁ : ℝ) + ((a_top * t : ℤ) : ℝ) := by
          have ht_r : (((n + q₁) ^ (m + 1) : ℕ) : ℝ) - ((n ^ (m + 1) : ℕ) : ℝ) =
              (q₁ : ℝ) * (t : ℝ) := by
            exact_mod_cast ht
          have h1 : (((n + q₁) ^ (m + 1) : ℕ) : ℝ) =
              ((n ^ (m + 1) : ℕ) : ℝ) + (q₁ : ℝ) * (t : ℝ) := by linarith
          rw [h1]
          push_cast
          field_simp
        rw [harg, ePhase_add_int]
      have hsplit_eval : ∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly α (n : ℤ)) =
          ∑ n ∈ Finset.Icc 1 L, f_per n * w_rem n := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        dsimp only [f_per, w_rem]
        rw [← ePhase_add, ← ePhase_add]
        congr 1
        unfold evalPoly
        rw [Fin.sum_univ_castSucc]
        have hlast : Fin.last (m + 1) = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
        rw [hlast]
        change (∑ i : Fin (m + 1), α_low i * (n : ℝ) ^ (i : ℕ)) +
            α_top * (n : ℝ) ^ (m + 1) =
          (a_top : ℝ) * ((n ^ (m + 1) : ℕ) : ℝ) / (q₁ : ℝ) +
            (δ_top * (n : ℝ) ^ (m + 1) + ∑ j : Fin (m + 1), α_low j * (n : ℝ) ^ (j : ℕ))
        push_cast
        dsimp only [δ_top]
        ring
      obtain ⟨r₀, _hr₀, hr₀_bound⟩ := periodic_fourier_pigeonhole hq₁1 f_per w_rem L hf_per
        (fun n => (norm_ePhase _).le)
      let j₁ : Fin (m + 1) := ⟨1, by omega⟩
      let β : Fin (m + 1) → ℝ := fun j =>
        α_low j + if j = j₁ then (r₀ : ℝ) / (q₁ : ℝ) else 0
      have heval_β : ∀ n : ℕ,
          evalPoly β (n : ℤ) = evalPoly α_low (n : ℤ) + ((r₀ : ℝ) / (q₁ : ℝ)) * (n : ℝ) := by
        intro n
        unfold evalPoly
        dsimp only [β]
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single j₁]
        · simp [j₁]
        · intro j _ hj
          simp [hj]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      let g_mod : ℕ → ℂ := fun n => ePhase (δ_top * (n : ℝ) ^ (m + 1))
      let a_osc : ℕ → ℂ := fun n => ePhase (evalPoly β (n : ℤ))
      have hw_eq : ∑ n ∈ Finset.Icc 1 L, w_rem n * ePhase (((r₀ : ℝ) / (q₁ : ℝ)) * (n : ℝ)) =
          ∑ n ∈ Finset.Icc 1 L, g_mod n * a_osc n := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        dsimp only [w_rem, g_mod, a_osc]
        rw [mul_assoc, ← ePhase_add, heval_β n]
      rw [hw_eq] at hr₀_bound
      have hρL_le : ρ * (L : ℝ) ≤ (q₁ : ℝ) * ‖∑ n ∈ Finset.Icc 1 L, g_mod n * a_osc n‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast] at hsum
        have h1 : ρ * (L : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly α (n : ℤ))‖ := by
          calc ρ * (L : ℝ)
              ≤ ((L : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly α (n : ℤ))‖) * (L : ℝ) :=
                mul_le_mul_of_nonneg_right hsum hL_pos.le
            _ = ‖∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly α (n : ℤ))‖ := by
                rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
        rw [hsplit_eval] at h1
        exact h1.trans hr₀_bound
      -- Abel summation
      let S_part : ℕ → ℂ := fun k => ∑ n ∈ Finset.Icc 1 k, a_osc n
      obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image (Finset.Icc 1 L)
        (fun k => ‖S_part k‖) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩⟩
      have hk₀1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀_mem).1
      have hk₀_le_L : k₀ ≤ L := (Finset.mem_Icc.mp hk₀_mem).2
      have hk₀_pos_real : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
      have habel_bound : ‖∑ n ∈ Finset.Icc 1 L, g_mod n * a_osc n‖ ≤
          ((1 + 8 * A₃) * ρ ^ (-E₃)) * ‖S_part k₀‖ := by
        set k_L : ℕ := L - 1
        have hkL_eq : k_L + 1 = L := Nat.sub_add_cancel hL1
        have hbyparts := sum_Icc_by_parts_succ k_L g_mod a_osc
        rw [hkL_eq] at hbyparts
        change ∑ n ∈ Finset.Icc 1 L, g_mod n * a_osc n =
          g_mod L * S_part L +
            ∑ j ∈ Finset.Icc 1 k_L, (g_mod j - g_mod (j + 1)) * S_part j at hbyparts
        rw [hbyparts]
        have hSL : ‖S_part L‖ ≤ ‖S_part k₀‖ :=
          hk₀_max L (Finset.mem_Icc.mpr ⟨hL1, le_rfl⟩)
        have hSj : ∀ j ∈ Finset.Icc 1 k_L, ‖S_part j‖ ≤ ‖S_part k₀‖ := by
          intro j hj
          have hj_b := Finset.mem_Icc.mp hj
          exact hk₀_max j (Finset.mem_Icc.mpr ⟨hj_b.1, hj_b.2.trans (Nat.sub_le L 1)⟩)
        have hstep1 : ‖g_mod L * S_part L +
              ∑ j ∈ Finset.Icc 1 k_L, (g_mod j - g_mod (j + 1)) * S_part j‖ ≤
            (1 + ∑ j ∈ Finset.Icc 1 k_L, ‖g_mod j - g_mod (j + 1)‖) * ‖S_part k₀‖ := by
          calc ‖g_mod L * S_part L +
                ∑ j ∈ Finset.Icc 1 k_L, (g_mod j - g_mod (j + 1)) * S_part j‖
              ≤ ‖g_mod L * S_part L‖ +
                  ‖∑ j ∈ Finset.Icc 1 k_L, (g_mod j - g_mod (j + 1)) * S_part j‖ :=
                norm_add_le _ _
            _ ≤ 1 * ‖S_part k₀‖ +
                  ∑ j ∈ Finset.Icc 1 k_L, ‖g_mod j - g_mod (j + 1)‖ * ‖S_part k₀‖ := by
                refine add_le_add ?_ ?_
                · rw [norm_mul, norm_ePhase]
                  exact mul_le_mul_of_nonneg_left hSL zero_le_one
                · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left (hSj j hj) (norm_nonneg _)
            _ = (1 + ∑ j ∈ Finset.Icc 1 k_L, ‖g_mod j - g_mod (j + 1)‖) * ‖S_part k₀‖ := by
                rw [← Finset.sum_mul, add_mul]
        have hvar : ∑ j ∈ Finset.Icc 1 k_L, ‖g_mod j - g_mod (j + 1)‖ ≤
            8 * A₃ * ρ ^ (-E₃) := by
          calc ∑ j ∈ Finset.Icc 1 k_L, ‖g_mod j - g_mod (j + 1)‖
              ≤ ∑ j ∈ Finset.Icc 1 k_L,
                  (8 * |δ_top|) * (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1)) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                dsimp only [g_mod]
                have hlip := norm_ePhase_sub_le
                  (δ_top * (j : ℝ) ^ (m + 1)) (δ_top * ((j + 1 : ℕ) : ℝ) ^ (m + 1))
                have hpow_ge : (j : ℝ) ^ (m + 1) ≤ ((j + 1 : ℕ) : ℝ) ^ (m + 1) :=
                  pow_le_pow_left₀ (Nat.cast_nonneg j) (by exact_mod_cast Nat.le_succ j) (m + 1)
                have habs_eq : |δ_top * (j : ℝ) ^ (m + 1) - δ_top * ((j + 1 : ℕ) : ℝ) ^ (m + 1)| =
                    |δ_top| * (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1)) := by
                  have hsub : δ_top * (j : ℝ) ^ (m + 1) - δ_top * ((j + 1 : ℕ) : ℝ) ^ (m + 1) =
                      (-δ_top) * (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1)) := by ring
                  rw [hsub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hpow_ge)]
                rw [habs_eq] at hlip
                have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
                refine hlip.trans ?_
                have : (2 * Real.pi) * (|δ_top| * (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1))) ≤
                    8 * (|δ_top| * (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1))) :=
                  mul_le_mul_of_nonneg_right h2pi
                    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hpow_ge))
                linarith
            _ = (8 * |δ_top|) *
                  ∑ j ∈ Finset.Icc 1 k_L, (((j + 1 : ℕ) : ℝ) ^ (m + 1) - (j : ℝ) ^ (m + 1)) := by
                rw [← Finset.mul_sum]
            _ ≤ (8 * |δ_top|) * ((k_L + 1 : ℕ) : ℝ) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left (sum_Icc_pow_diff_le k_L (m + 1)) (by positivity)
            _ = 8 * (|δ_top| * (L : ℝ) ^ (m + 1)) := by rw [hkL_eq]; ring
            _ ≤ 8 * (A₃ * ρ ^ (-E₃)) := mul_le_mul_of_nonneg_left hδ_top_bound (by norm_num)
            _ = 8 * A₃ * ρ ^ (-E₃) := by ring
        have h1_le : (1 : ℝ) ≤ ρ ^ (-E₃) := one_le_rpow_neg hρ0 hρ1.le hE₃_pos.le
        have hcoef : 1 + ∑ j ∈ Finset.Icc 1 k_L, ‖g_mod j - g_mod (j + 1)‖ ≤
            (1 + 8 * A₃) * ρ ^ (-E₃) := by linarith
        exact hstep1.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
      set ρ₂ : ℝ := A₄⁻¹ * ρ ^ E₄
      have hρ₂0 : 0 < ρ₂ := by positivity
      have hρ₂1 : ρ₂ < 1 := by
        have h1 : ρ ^ E₄ ≤ 1 := rpow_le_one_of_nonneg hρ0 hρ1.le hE₄_pos.le
        have h2 : A₄⁻¹ ≤ 1 / 2 := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          linarith
        calc ρ₂ = A₄⁻¹ * ρ ^ E₄ := rfl
          _ ≤ (1 / 2) * 1 := mul_le_mul h2 h1 (by positivity) (by norm_num)
          _ < 1 := by norm_num
      have hSk₀_ge : ρ₂ * (L : ℝ) ≤ ‖S_part k₀‖ := by
        have hdenom_pos : 0 < (q₁ : ℝ) * ((1 + 8 * A₃) * ρ ^ (-E₃)) := by positivity
        have hchain : ρ * (L : ℝ) ≤
            ((q₁ : ℝ) * ((1 + 8 * A₃) * ρ ^ (-E₃))) * ‖S_part k₀‖ := by
          calc ρ * (L : ℝ) ≤ (q₁ : ℝ) * ‖∑ n ∈ Finset.Icc 1 L, g_mod n * a_osc n‖ := hρL_le
            _ ≤ (q₁ : ℝ) * (((1 + 8 * A₃) * ρ ^ (-E₃)) * ‖S_part k₀‖) :=
                mul_le_mul_of_nonneg_left habel_bound hq₁_pos_real.le
            _ = ((q₁ : ℝ) * ((1 + 8 * A₃) * ρ ^ (-E₃))) * ‖S_part k₀‖ := by ring
        have hprod_le : ((q₁ : ℝ) * ((1 + 8 * A₃) * ρ ^ (-E₃))) * (ρ₂ * (L : ℝ)) ≤
            ρ * (L : ℝ) := by
          have h1 : (q₁ : ℝ) * ((1 + 8 * A₃) * ρ ^ (-E₃)) ≤
              (A₃ * (1 + 8 * A₃)) * ρ ^ (-(2 * E₃)) := by
            calc (q₁ : ℝ) * ((1 + 8 * A₃) * ρ ^ (-E₃))
                ≤ (A₃ * ρ ^ (-E₃)) * ((1 + 8 * A₃) * ρ ^ (-E₃)) :=
                  mul_le_mul_of_nonneg_right hq₁_le (by positivity)
              _ = (A₃ * (1 + 8 * A₃)) * (ρ ^ (-E₃) * ρ ^ (-E₃)) := by ring
              _ = (A₃ * (1 + 8 * A₃)) * ρ ^ (-(2 * E₃)) := by
                  rw [← Real.rpow_add hρ0]; congr 2; ring
          calc ((q₁ : ℝ) * ((1 + 8 * A₃) * ρ ^ (-E₃))) * (ρ₂ * (L : ℝ))
              ≤ ((A₃ * (1 + 8 * A₃)) * ρ ^ (-(2 * E₃))) * (ρ₂ * (L : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 / 2) * ρ * (L : ℝ) := by
                dsimp only [ρ₂, A₄, E₄]
                have hρ_eq : ρ ^ (-(2 * E₃)) * ρ ^ (1 + 2 * E₃) = ρ := by
                  rw [← Real.rpow_add hρ0, show -(2 * E₃) + (1 + 2 * E₃) = 1 by ring,
                    Real.rpow_one]
                have hA_ne : A₃ * (1 + 8 * A₃) ≠ 0 := by positivity
                calc ((A₃ * (1 + 8 * A₃)) * ρ ^ (-(2 * E₃))) *
                      ((2 * A₃ * (1 + 8 * A₃))⁻¹ * ρ ^ (1 + 2 * E₃) * (L : ℝ))
                    = ((A₃ * (1 + 8 * A₃)) * (2 * (A₃ * (1 + 8 * A₃)))⁻¹) *
                        (ρ ^ (-(2 * E₃)) * ρ ^ (1 + 2 * E₃)) * (L : ℝ) := by ring
                  _ = (1 / 2) * ρ * (L : ℝ) := by
                      rw [hρ_eq]
                      field_simp
            _ ≤ ρ * (L : ℝ) := by
                have hρL_pos : 0 < ρ * (L : ℝ) := by positivity
                linarith
        exact le_of_mul_le_mul_left (hprod_le.trans hchain) hdenom_pos
      have hk₀_ge : ρ₂ * (L : ℝ) ≤ (k₀ : ℝ) := by
        have hSk₀_le : ‖S_part k₀‖ ≤ (k₀ : ℝ) := by
          dsimp only [S_part, a_osc]
          calc ‖∑ n ∈ Finset.Icc 1 k₀, ePhase (evalPoly β (n : ℤ))‖
              ≤ ∑ n ∈ Finset.Icc 1 k₀, ‖ePhase (evalPoly β (n : ℤ))‖ := norm_sum_le _ _
            _ = ∑ _n ∈ Finset.Icc 1 k₀, (1 : ℝ) :=
                Finset.sum_congr rfl (fun _ _ => norm_ePhase _)
            _ = (k₀ : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        exact hSk₀_ge.trans hSk₀_le
      have hk₀_avg : ρ₂ ≤ ‖((k₀ : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 k₀, ePhase (evalPoly β (n : ℤ))‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hinv : (L : ℝ)⁻¹ ≤ (k₀ : ℝ)⁻¹ :=
          inv_anti₀ hk₀_pos_real (by exact_mod_cast hk₀_le_L)
        calc ρ₂ = (L : ℝ)⁻¹ * (ρ₂ * (L : ℝ)) := by
              rw [← mul_assoc, mul_comm (L : ℝ)⁻¹, mul_assoc, inv_mul_cancel₀ hL_pos.ne', mul_one]
          _ ≤ (k₀ : ℝ)⁻¹ * ‖S_part k₀‖ :=
              mul_le_mul hinv hSk₀_ge (by positivity) (inv_nonneg.mpr hk₀_pos_real.le)
      obtain ⟨q₂, hq₂1, hq₂_le, hq₂_approx⟩ := hIH k₀ ρ₂ β hk₀1 hρ₂0 hρ₂1 hk₀_avg
      have hA₅_eq : C' * ρ₂ ^ (-C') = A₅ * ρ ^ (-E₅) := by
        dsimp only [ρ₂, A₅, E₅]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ0.le _)]
        have hA₄_inv : (A₄⁻¹) ^ (-C') = A₄ ^ C' := by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul (by positivity : 0 ≤ A₄)]
          congr 1; ring
        have hρ_mul : (ρ ^ E₄) ^ (-C') = ρ ^ (-(E₄ * C')) := by
          rw [← Real.rpow_mul hρ0.le, mul_neg]
        rw [hA₄_inv, hρ_mul, mul_assoc]
      rw [hA₅_eq] at hq₂_le
      set q : ℕ := q₁ * q₂
      have hq1 : 1 ≤ q := by
        have : 0 < q₁ * q₂ := Nat.mul_pos (by omega) (by omega)
        omega
      have hq_le : (q : ℝ) ≤ C_final * ρ ^ (-C_final) := by
        have hA₄m_ge1 : (1 : ℝ) ≤ A₄ ^ m := one_le_pow₀ (by linarith)
        calc (q : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by dsimp only [q]; push_cast; rfl
          _ ≤ (A₃ * ρ ^ (-E₃)) * (A₅ * ρ ^ (-E₅)) :=
              mul_le_mul hq₁_le hq₂_le (Nat.cast_nonneg _) (by positivity)
          _ = (A₃ * A₅) * ρ ^ (-(E₃ + E₅)) := by
              have hadd : ρ ^ (-E₃) * ρ ^ (-E₅) = ρ ^ (-(E₃ + E₅)) := by
                rw [← Real.rpow_add hρ0]; congr 1; ring
              calc (A₃ * ρ ^ (-E₃)) * (A₅ * ρ ^ (-E₅))
                  = (A₃ * A₅) * (ρ ^ (-E₃) * ρ ^ (-E₅)) := by ring
                _ = (A₃ * A₅) * ρ ^ (-(E₃ + E₅)) := by rw [hadd]
          _ ≤ C_final * ρ ^ (-C_final) := by
              refine mul_rpow_neg_le hρ0 hρ1.le (by positivity) ?_ ?_
              · have h1 : A₃ * A₅ ≤ A₃ * A₅ * A₄ ^ m :=
                  le_mul_of_one_le_right (by positivity) hA₄m_ge1
                exact h1.trans hCf_A
              · have h2 : 0 ≤ E₄ * (m : ℝ) := by positivity
                linarith [hCf_exp]
      refine ⟨q, hq1, hq_le, ?_⟩
      intro j
      rw [exists_int_abs_sub_le_iff, zpow_neg_succ_nat]
      by_cases hj_lt : j.1 < m
      · -- Lower coefficient `1 ≤ j.1 + 1 ≤ m`
        let i : Fin m := ⟨j.1, hj_lt⟩
        have hα_eq : α j.succ = α_low i.succ := rfl
        rw [hα_eq]
        have hdist_eq : distInt ((q : ℝ) * α_low i.succ) = distInt ((q : ℝ) * β i.succ) := by
          dsimp only [β]
          rw [mul_add]
          by_cases hi : i.succ = j₁
          · rw [if_pos hi]
            have hq_r : (q : ℝ) * ((r₀ : ℝ) / (q₁ : ℝ)) = (((q₂ * r₀ : ℕ) : ℤ) : ℝ) := by
              dsimp only [q]
              push_cast
              field_simp
            rw [hq_r, distInt_add_int]
          · rw [if_neg hi, mul_zero, add_zero]
        rw [hdist_eq]
        obtain ⟨k_i, hk_i⟩ := hq₂_approx i
        have hdist_i : distInt ((q₂ : ℝ) * β i.succ) ≤
            A₅ * ρ ^ (-E₅) * ((k₀ : ℝ) ^ (i.1 + 1))⁻¹ := by
          have h1 := (exists_int_abs_sub_le_iff _ _).mp ⟨k_i, hk_i⟩
          rwa [hA₅_eq, zpow_neg_succ_nat] at h1
        have hk₀_pow_inv : ((k₀ : ℝ) ^ (i.1 + 1))⁻¹ ≤
            A₄ ^ m * ρ ^ (-(E₄ * (m : ℝ))) * ((L : ℝ) ^ (j.1 + 1))⁻¹ := by
          have hip_le : i.1 + 1 ≤ m := Nat.succ_le_of_lt hj_lt
          have hpos_low : 0 < (ρ₂ * (L : ℝ)) ^ (i.1 + 1) :=
            pow_pos (mul_pos hρ₂0 hL_pos) (i.1 + 1)
          have h1 : ((k₀ : ℝ) ^ (i.1 + 1))⁻¹ ≤ ((ρ₂ * (L : ℝ)) ^ (i.1 + 1))⁻¹ :=
            inv_anti₀ hpos_low (pow_le_pow_left₀ (by positivity) hk₀_ge (i.1 + 1))
          have h2 : (ρ₂ ^ (i.1 + 1))⁻¹ ≤ (ρ₂ ^ m)⁻¹ :=
            inv_anti₀ (pow_pos hρ₂0 m) (pow_le_pow_of_le_one hρ₂0.le hρ₂1.le hip_le)
          have h3 : (ρ₂ ^ m)⁻¹ = A₄ ^ m * ρ ^ (-(E₄ * (m : ℝ))) := by
            refine inv_eq_of_mul_eq_one (pow_ne_zero m hρ₂0.ne') ?_
            dsimp only [ρ₂]
            have hρ_m : ρ ^ (-(E₄ * (m : ℝ))) * (ρ ^ E₄) ^ m = 1 := by
              rw [← Real.rpow_natCast (ρ ^ E₄) m, ← Real.rpow_mul hρ0.le,
                ← Real.rpow_add hρ0, neg_add_cancel, Real.rpow_zero]
            calc (A₄ ^ m * ρ ^ (-(E₄ * (m : ℝ)))) * ((A₄⁻¹ * ρ ^ E₄) ^ m)
                = ((A₄ * A₄⁻¹) ^ m) * (ρ ^ (-(E₄ * (m : ℝ))) * (ρ ^ E₄) ^ m) := by
                  rw [mul_pow A₄⁻¹ (ρ ^ E₄) m, mul_pow A₄ A₄⁻¹ m]; ring
              _ = 1 := by
                  rw [mul_inv_cancel₀ (by positivity), one_pow, hρ_m, mul_one]
          have h_ij : i.1 + 1 = j.1 + 1 := rfl
          calc ((k₀ : ℝ) ^ (i.1 + 1))⁻¹
              ≤ ((ρ₂ * (L : ℝ)) ^ (i.1 + 1))⁻¹ := h1
            _ = (ρ₂ ^ (i.1 + 1))⁻¹ * ((L : ℝ) ^ (j.1 + 1))⁻¹ := by
                rw [mul_pow, mul_inv, h_ij]
            _ ≤ (ρ₂ ^ m)⁻¹ * ((L : ℝ) ^ (j.1 + 1))⁻¹ :=
                mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = A₄ ^ m * ρ ^ (-(E₄ * (m : ℝ))) * ((L : ℝ) ^ (j.1 + 1))⁻¹ := by rw [h3]
        calc distInt ((q : ℝ) * β i.succ)
            = distInt ((q₁ : ℝ) * ((q₂ : ℝ) * β i.succ)) := by
              dsimp only [q]; push_cast; rw [mul_assoc]
          _ ≤ (q₁ : ℝ) * distInt ((q₂ : ℝ) * β i.succ) := distInt_nat_mul_le q₁ _
          _ ≤ (A₃ * ρ ^ (-E₃)) * (A₅ * ρ ^ (-E₅) * ((k₀ : ℝ) ^ (i.1 + 1))⁻¹) :=
              mul_le_mul hq₁_le hdist_i (distInt_nonneg _) (by positivity)
          _ ≤ (A₃ * ρ ^ (-E₃)) * (A₅ * ρ ^ (-E₅) *
                (A₄ ^ m * ρ ^ (-(E₄ * (m : ℝ))) * ((L : ℝ) ^ (j.1 + 1))⁻¹)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hk₀_pow_inv (by positivity)) (by positivity)
          _ = (A₃ * A₅ * A₄ ^ m) * ρ ^ (-(E₃ + E₅ + E₄ * (m : ℝ))) *
                ((L : ℝ) ^ (j.1 + 1))⁻¹ := by
              have hadd : ρ ^ (-E₃) * ρ ^ (-E₅) * ρ ^ (-(E₄ * (m : ℝ))) =
                  ρ ^ (-(E₃ + E₅ + E₄ * (m : ℝ))) := by
                rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]; congr 1; ring
              calc (A₃ * ρ ^ (-E₃)) * (A₅ * ρ ^ (-E₅) *
                    (A₄ ^ m * ρ ^ (-(E₄ * (m : ℝ))) * ((L : ℝ) ^ (j.1 + 1))⁻¹))
                  = (A₃ * A₅ * A₄ ^ m) *
                      (ρ ^ (-E₃) * ρ ^ (-E₅) * ρ ^ (-(E₄ * (m : ℝ)))) *
                      ((L : ℝ) ^ (j.1 + 1))⁻¹ := by ring
                _ = (A₃ * A₅ * A₄ ^ m) * ρ ^ (-(E₃ + E₅ + E₄ * (m : ℝ))) *
                      ((L : ℝ) ^ (j.1 + 1))⁻¹ := by rw [hadd]
          _ ≤ C_final * ρ ^ (-C_final) * ((L : ℝ) ^ (j.1 + 1))⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_rpow_neg_le hρ0 hρ1.le (by positivity) hCf_A hCf_exp) (by positivity)
      · -- Top coefficient `j.1 = m`
        have hj_eq : j.1 = m := by omega
        have hjsucc : j.succ = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := by
          ext; simp [hj_eq]
        rw [hjsucc, hj_eq]
        have hA₄m_ge1 : (1 : ℝ) ≤ A₄ ^ m := one_le_pow₀ (by linarith)
        calc distInt ((q : ℝ) * α_top)
            = distInt ((q₂ : ℝ) * ((q₁ : ℝ) * α_top)) := by
              dsimp only [q]; push_cast; ring_nf
          _ ≤ (q₂ : ℝ) * distInt ((q₁ : ℝ) * α_top) := distInt_nat_mul_le q₂ _
          _ ≤ (A₅ * ρ ^ (-E₅)) * (A₃ * ρ ^ (-E₃) * ((L : ℝ) ^ (m + 1))⁻¹) :=
              mul_le_mul hq₂_le hq₁_dist (distInt_nonneg _) (by positivity)
          _ = (A₃ * A₅) * ρ ^ (-(E₃ + E₅)) * ((L : ℝ) ^ (m + 1))⁻¹ := by
              have hadd : ρ ^ (-E₅) * ρ ^ (-E₃) = ρ ^ (-(E₃ + E₅)) := by
                rw [← Real.rpow_add hρ0]; congr 1; ring
              calc (A₅ * ρ ^ (-E₅)) * (A₃ * ρ ^ (-E₃) * ((L : ℝ) ^ (m + 1))⁻¹)
                  = (A₃ * A₅) * (ρ ^ (-E₅) * ρ ^ (-E₃)) * ((L : ℝ) ^ (m + 1))⁻¹ := by ring
                _ = (A₃ * A₅) * ρ ^ (-(E₃ + E₅)) * ((L : ℝ) ^ (m + 1))⁻¹ := by rw [hadd]
          _ ≤ C_final * ρ ^ (-C_final) * ((L : ℝ) ^ (m + 1))⁻¹ := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              refine mul_rpow_neg_le hρ0 hρ1.le (by positivity) ?_ ?_
              · exact (le_mul_of_one_le_right (by positivity) hA₄m_ge1).trans hCf_A
              · have : 0 ≤ E₄ * (m : ℝ) := by positivity
                linarith [hCf_exp]

/-! ### Part 2: Sup-Norm Covering of Correlated Polynomial Phases -/

/-- Sup-norm covering of correlated polynomial phases of degree at most `d` on an interval
`[a, a + L)` by at most `C_d (ρ t)^{-C_d}` balls of radius `t`. -/
theorem correlated_poly_covering (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (a L : ℕ) (ρ t : ℝ) (α : Fin (d + 1) → ℝ),
        1 ≤ L → 0 < ρ → ρ < 1 → 0 < t → t < 1 →
        ∃ (S : Finset (Fin (d + 1) → ℝ)),
          (S.card : ℝ) ≤ C * (ρ * t) ^ (-C) ∧
          ∀ β : Fin (d + 1) → ℝ,
            ρ ≤ ‖((L : ℂ)⁻¹) * ∑ u ∈ Finset.Ico a (a + L),
              ePhase (evalPoly α (u : ℤ)) * starRingEnd ℂ (ePhase (evalPoly β (u : ℤ)))‖ →
            ∃ γ ∈ S, ∀ u ∈ Finset.Ico a (a + L),
              ‖ePhase (evalPoly β (u : ℤ)) - ePhase (evalPoly γ (u : ℤ))‖ ≤ t := by
  classical
  obtain ⟨C₀, hC₀1, hWeyl⟩ := weyl_poly_approx d
  set D1 : ℝ := ((d + 1 : ℕ) : ℝ)
  have hD1_ge1 : 1 ≤ D1 := by
    dsimp only [D1]
    exact_mod_cast (show 1 ≤ d + 1 by omega)
  set A_cov : ℝ := C₀ * C₀ ^ d * (16 * D1) * (24 * D1 * C₀) ^ d
  have hA_cov1 : 1 ≤ A_cov := by
    have hC₀d : (1 : ℝ) ≤ C₀ ^ d := one_le_pow₀ hC₀1
    have h16 : (1 : ℝ) ≤ 16 * D1 := by linarith
    have h24 : (1 : ℝ) ≤ (24 * D1 * C₀) ^ d := one_le_pow₀ (by nlinarith)
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ C₀ * C₀ ^ d * (16 * D1) * (24 * D1 * C₀) ^ d :=
          mul_le_mul (mul_le_mul (mul_le_mul hC₀1 hC₀d zero_le_one (by linarith)) h16
            zero_le_one (by positivity)) h24 zero_le_one (by positivity)
  set E_cov : ℝ := C₀ + C₀ * (d : ℝ) + 1 + (C₀ + 1) * (d : ℝ)
  have hE_cov1 : 1 ≤ E_cov := by
    have : 0 ≤ C₀ + C₀ * (d : ℝ) + (C₀ + 1) * (d : ℝ) := by positivity
    dsimp only [E_cov]; linarith
  set C : ℝ := max A_cov E_cov
  have hC1 : 1 ≤ C := hA_cov1.trans (le_max_left _ _)
  refine ⟨C, hC1, ?_⟩
  intro a L ρ t α hL1 hρ0 hρ1 ht0 ht1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  set u_rt : ℝ := ρ * t
  have hurt0 : 0 < u_rt := mul_pos hρ0 ht0
  have hurt_le_ρ : u_rt ≤ ρ := mul_le_of_le_one_right hρ0.le ht1.le
  have hurt_le_t : u_rt ≤ t := mul_le_of_le_one_left ht0.le hρ1.le
  have hurt1 : u_rt ≤ 1 := hurt_le_ρ.trans hρ1.le
  set W : ℝ := C₀ * ρ ^ (-C₀)
  have hW1 : 1 ≤ W := by
    have h1 : (1 : ℝ) ≤ ρ ^ (-C₀) := one_le_rpow_neg hρ0 hρ1.le (by linarith)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C₀ * ρ ^ (-C₀) := mul_le_mul hC₀1 h1 zero_le_one (by linarith)
  have hW_u : W ≤ C₀ * u_rt ^ (-C₀) := by
    dsimp only [W]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [Real.rpow_neg hρ0.le, Real.rpow_neg hurt0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hurt0 C₀)
      (Real.rpow_le_rpow hurt0.le hurt_le_ρ (by linarith))
  set Q_max : ℕ := ⌊W⌋₊
  have hQ_max1 : 1 ≤ Q_max := Nat.le_floor (by exact_mod_cast hW1)
  have hQ_max_le : (Q_max : ℝ) ≤ W := Nat.floor_le (by linarith)
  set η : ℝ := t / (8 * D1)
  have hη_pos : 0 < η := by positivity
  have hη_inv_ge1 : 1 ≤ 1 / η := by
    have h1 : η ≤ 1 := by
      dsimp only [η]
      rw [div_le_iff₀ (by positivity)]
      linarith
    rw [le_div_iff₀ hη_pos]
    linarith
  have hη_inv_u : 1 / η ≤ (8 * D1) * u_rt ^ (-1 : ℝ) := by
    have h1 : 1 / η = (8 * D1) * t⁻¹ := by
      dsimp only [η]
      field_simp
    rw [h1, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hurt0 hurt_le_t) (by positivity)
  let toShifted : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun P => shiftScalePoly P ((a : ℝ) - 1) 1
  let fromShifted : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun Q => shiftScalePoly Q (1 - (a : ℝ)) 1
  let α' : Fin (d + 1) → ℝ := toShifted α
  let Q_set : Finset ℕ := Finset.Icc 1 Q_max
  let R_set : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.range Q_max)
  let G₀ : Finset ℕ := Finset.range (⌊1 / η⌋₊ + 1)
  let G_pos : Finset ℕ := Finset.range (⌊2 * W / η⌋₊ + 1)
  let G_vec : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => G_pos)
  let Idx := Q_set ×ˢ R_set ×ˢ G₀ ×ˢ G_vec
  let mkShifted : ℕ × (Fin d → ℕ) × ℕ × (Fin d → ℕ) → (Fin (d + 1) → ℝ) :=
    fun p =>
      Fin.cons ((p.2.2.1 : ℝ) * η)
        (fun j : Fin d =>
          (α' j.succ - (p.2.1 j : ℝ) / (p.1 : ℝ) - W * ((L : ℝ) ^ (j.1 + 1))⁻¹) +
            (p.2.2.2 j : ℝ) * (η * ((L : ℝ) ^ (j.1 + 1))⁻¹))
  let S : Finset (Fin (d + 1) → ℝ) := Idx.image (fun p => fromShifted (mkShifted p))
  refine ⟨S, ?_, ?_⟩
  · -- Cardinality bound on `S`
    have hS_le_Idx : (S.card : ℝ) ≤ (Idx.card : ℝ) := by
      exact_mod_cast Finset.card_image_le
    have hIdx_eq : (Idx.card : ℝ) =
        (Q_set.card : ℝ) * (R_set.card : ℝ) * (G₀.card : ℝ) * (G_vec.card : ℝ) := by
      dsimp only [Idx]
      rw [Finset.card_product, Finset.card_product, Finset.card_product]
      push_cast
      ring
    have hQ_card : (Q_set.card : ℝ) ≤ C₀ * u_rt ^ (-C₀) := by
      dsimp only [Q_set]
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact hQ_max_le.trans hW_u
    have hR_card : (R_set.card : ℝ) ≤ C₀ ^ d * u_rt ^ (-(C₀ * (d : ℝ))) := by
      dsimp only [R_set]
      rw [Fintype.card_piFinset_const, Finset.card_range, Nat.cast_pow]
      calc (Q_max : ℝ) ^ d ≤ (C₀ * u_rt ^ (-C₀)) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (hQ_max_le.trans hW_u) d
        _ = C₀ ^ d * u_rt ^ (-(C₀ * (d : ℝ))) := by
            rw [mul_pow, ← Real.rpow_natCast (u_rt ^ (-C₀)) d, ← Real.rpow_mul hurt0.le, neg_mul]
    have hG₀_card : (G₀.card : ℝ) ≤ (16 * D1) * u_rt ^ (-1 : ℝ) := by
      dsimp only [G₀]
      rw [Finset.card_range]
      push_cast
      have hf : (⌊1 / η⌋₊ : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
      calc (⌊1 / η⌋₊ : ℝ) + 1 ≤ 1 / η + 1 / η := add_le_add hf hη_inv_ge1
        _ = 2 * (1 / η) := by ring
        _ ≤ 2 * ((8 * D1) * u_rt ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left hη_inv_u (by norm_num)
        _ = (16 * D1) * u_rt ^ (-1 : ℝ) := by ring
    have hGvec_card : (G_vec.card : ℝ) ≤
        (24 * D1 * C₀) ^ d * u_rt ^ (-((C₀ + 1) * (d : ℝ))) := by
      have hGpos_card : (G_pos.card : ℝ) ≤ (24 * D1 * C₀) * u_rt ^ (-(C₀ + 1)) := by
        dsimp only [G_pos]
        rw [Finset.card_range]
        push_cast
        have hf : (⌊2 * W / η⌋₊ : ℝ) ≤ 2 * W * (1 / η) := by
          have := Nat.floor_le (show 0 ≤ 2 * W / η by positivity)
          linarith [show 2 * W / η = 2 * W * (1 / η) by ring]
        have h1_le_Wη : 1 ≤ W * (1 / η) :=
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ W * (1 / η) := mul_le_mul hW1 hη_inv_ge1 zero_le_one (by linarith)
        calc (⌊2 * W / η⌋₊ : ℝ) + 1 ≤ 2 * W * (1 / η) + W * (1 / η) :=
              add_le_add hf h1_le_Wη
          _ = 3 * (W * (1 / η)) := by ring
          _ ≤ 3 * ((C₀ * u_rt ^ (-C₀)) * ((8 * D1) * u_rt ^ (-1 : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hW_u hη_inv_u (by positivity) (by positivity)) (by norm_num)
          _ = (24 * D1 * C₀) * u_rt ^ (-(C₀ + 1)) := by
              have hadd : u_rt ^ (-C₀) * u_rt ^ (-1 : ℝ) = u_rt ^ (-(C₀ + 1)) := by
                rw [← Real.rpow_add hurt0]; congr 1; ring
              calc 3 * ((C₀ * u_rt ^ (-C₀)) * ((8 * D1) * u_rt ^ (-1 : ℝ)))
                  = (24 * D1 * C₀) * (u_rt ^ (-C₀) * u_rt ^ (-1 : ℝ)) := by ring
                _ = (24 * D1 * C₀) * u_rt ^ (-(C₀ + 1)) := by rw [hadd]
      dsimp only [G_vec]
      rw [Fintype.card_piFinset_const, Nat.cast_pow]
      calc (G_pos.card : ℝ) ^ d
          ≤ ((24 * D1 * C₀) * u_rt ^ (-(C₀ + 1))) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hGpos_card d
        _ = (24 * D1 * C₀) ^ d * u_rt ^ (-((C₀ + 1) * (d : ℝ))) := by
            rw [mul_pow, ← Real.rpow_natCast (u_rt ^ (-(C₀ + 1))) d,
              ← Real.rpow_mul hurt0.le, neg_mul]
    calc (S.card : ℝ) ≤ (Idx.card : ℝ) := hS_le_Idx
      _ = (Q_set.card : ℝ) * (R_set.card : ℝ) * (G₀.card : ℝ) * (G_vec.card : ℝ) := hIdx_eq
      _ ≤ (C₀ * u_rt ^ (-C₀)) * (C₀ ^ d * u_rt ^ (-(C₀ * (d : ℝ)))) *
            ((16 * D1) * u_rt ^ (-1 : ℝ)) *
            ((24 * D1 * C₀) ^ d * u_rt ^ (-((C₀ + 1) * (d : ℝ)))) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hQ_card hR_card (Nat.cast_nonneg _)
            (by positivity)) hG₀_card (Nat.cast_nonneg _) (by positivity))
            hGvec_card (Nat.cast_nonneg _) (by positivity)
      _ = A_cov * u_rt ^ (-E_cov) := by
          dsimp only [A_cov, E_cov]
          have hadd : u_rt ^ (-C₀) * u_rt ^ (-(C₀ * (d : ℝ))) * u_rt ^ (-1 : ℝ) *
                u_rt ^ (-((C₀ + 1) * (d : ℝ))) =
              u_rt ^ (-(C₀ + C₀ * (d : ℝ) + 1 + (C₀ + 1) * (d : ℝ))) := by
            rw [← Real.rpow_add hurt0, ← Real.rpow_add hurt0, ← Real.rpow_add hurt0]
            congr 1; ring
          calc (C₀ * u_rt ^ (-C₀)) * (C₀ ^ d * u_rt ^ (-(C₀ * (d : ℝ)))) *
                ((16 * D1) * u_rt ^ (-1 : ℝ)) *
                ((24 * D1 * C₀) ^ d * u_rt ^ (-((C₀ + 1) * (d : ℝ))))
              = (C₀ * C₀ ^ d * (16 * D1) * (24 * D1 * C₀) ^ d) *
                  (u_rt ^ (-C₀) * u_rt ^ (-(C₀ * (d : ℝ))) * u_rt ^ (-1 : ℝ) *
                    u_rt ^ (-((C₀ + 1) * (d : ℝ)))) := by ring
            _ = (C₀ * C₀ ^ d * (16 * D1) * (24 * D1 * C₀) ^ d) *
                  u_rt ^ (-(C₀ + C₀ * (d : ℝ) + 1 + (C₀ + 1) * (d : ℝ))) := by rw [hadd]
      _ ≤ C * u_rt ^ (-C) :=
          mul_rpow_neg_le hurt0 hurt1 (by positivity) (le_max_left _ _) (le_max_right _ _)
  · -- Covering property for any correlated `β`
    intro β hcorr
    let β' : Fin (d + 1) → ℝ := toShifted β
    let Δ : Fin (d + 1) → ℝ := fun i => α' i - β' i
    have htoShifted_eval : ∀ (P : Fin (d + 1) → ℝ) (m : ℕ),
        evalPoly (toShifted P) ((1 + m : ℕ) : ℤ) = evalPoly P ((a + m : ℕ) : ℤ) := by
      intro P m
      unfold evalPoly
      dsimp only [toShifted]
      rw [eval_shiftScalePoly]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2
      push_cast
      ring
    have hcorr_Δ : ρ ≤ ‖((L : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly Δ (n : ℤ))‖ := by
      have hsum_eq : ∑ u ∈ Finset.Ico a (a + L),
            ePhase (evalPoly α (u : ℤ)) * starRingEnd ℂ (ePhase (evalPoly β (u : ℤ))) =
          ∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly Δ (n : ℤ)) := by
        have hIcc : Finset.Icc 1 L = Finset.Ico 1 (L + 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show a + L - a = L by omega, show L + 1 - 1 = L by omega]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [conj_ePhase, ← ePhase_add, ← htoShifted_eval α m, ← htoShifted_eval β m]
        congr 1
        unfold evalPoly
        dsimp only [Δ, α', β']
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rwa [← hsum_eq]
    obtain ⟨q, hq1, hq_le, hq_approx⟩ := hWeyl L ρ Δ hL1 hρ0 hρ1 hcorr_Δ
    have hq_mem : q ∈ Q_set := Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hq_le⟩
    have hq_pos_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hq_ge1_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    let k_of : Fin d → ℤ := fun j => Classical.choose (hq_approx j)
    have hk_of : ∀ j : Fin d,
        |(q : ℝ) * (α' j.succ - β' j.succ) - (k_of j : ℝ)| ≤ W * ((L : ℝ) ^ (j.1 + 1))⁻¹ := by
      intro j
      have hspec : |(q : ℝ) * (α' j.succ - β' j.succ) - (k_of j : ℝ)| ≤
          C₀ * ρ ^ (-C₀) * (L : ℝ) ^ (-(j.1 + 1 : ℤ)) := Classical.choose_spec (hq_approx j)
      rwa [zpow_neg_succ_nat] at hspec
    let m_of : Fin d → ℤ := fun j => ⌊(k_of j : ℝ) / (q : ℝ)⌋
    let r_of : Fin d → ℕ := fun j => (k_of j - (q : ℤ) * m_of j).toNat
    have hr_prop : ∀ j : Fin d,
        r_of j < Q_max ∧ (r_of j : ℝ) / (q : ℝ) = (k_of j : ℝ) / (q : ℝ) - (m_of j : ℝ) := by
      intro j
      have hfr0 : 0 ≤ Int.fract ((k_of j : ℝ) / (q : ℝ)) := Int.fract_nonneg _
      have hfr1 : Int.fract ((k_of j : ℝ) / (q : ℝ)) < 1 := Int.fract_lt_one _
      have hfr_eq : (q : ℝ) * Int.fract ((k_of j : ℝ) / (q : ℝ)) =
          ((k_of j - (q : ℤ) * m_of j : ℤ) : ℝ) := by
        dsimp only [Int.fract, m_of]
        push_cast
        field_simp
      have hnn_r : (0 : ℝ) ≤ ((k_of j - (q : ℤ) * m_of j : ℤ) : ℝ) := by
        rw [← hfr_eq]; positivity
      have hlt_r : ((k_of j - (q : ℤ) * m_of j : ℤ) : ℝ) < (q : ℝ) := by
        rw [← hfr_eq]
        calc (q : ℝ) * Int.fract ((k_of j : ℝ) / (q : ℝ))
            < (q : ℝ) * 1 := mul_lt_mul_of_pos_left hfr1 hq_pos_real
          _ = (q : ℝ) := mul_one _
      have hnn_z : 0 ≤ k_of j - (q : ℤ) * m_of j := by exact_mod_cast hnn_r
      have hlt_z : k_of j - (q : ℤ) * m_of j < (q : ℤ) := by exact_mod_cast hlt_r
      have hcast_r : ((r_of j : ℕ) : ℤ) = k_of j - (q : ℤ) * m_of j :=
        Int.toNat_of_nonneg hnn_z
      have hr_lt_q : r_of j < q := by
        have : ((r_of j : ℕ) : ℤ) < (q : ℤ) := by rwa [hcast_r]
        exact_mod_cast this
      have hr_lt_Q : r_of j < Q_max := lt_of_lt_of_le hr_lt_q (Finset.mem_Icc.mp hq_mem).2
      refine ⟨hr_lt_Q, ?_⟩
      have hcast_real : (r_of j : ℝ) = (q : ℝ) * ((k_of j : ℝ) / (q : ℝ) - (m_of j : ℝ)) := by
        have h1 : (r_of j : ℝ) = ((k_of j - (q : ℤ) * m_of j : ℤ) : ℝ) := by
          exact_mod_cast hcast_r
        rw [h1, ← hfr_eq]
        rfl
      rw [hcast_real, mul_div_cancel_left₀ _ hq_pos_real.ne']
    have hr_mem : r_of ∈ R_set := by
      rw [Fintype.mem_piFinset]
      exact fun j => Finset.mem_range.mpr (hr_prop j).1
    let β'' : Fin (d + 1) → ℝ :=
      Fin.cons (Int.fract (β' 0)) (fun j : Fin d => β' j.succ + (m_of j : ℝ))
    have hβ''_phase : ∀ n : ℤ, ePhase (evalPoly β' n) = ePhase (evalPoly β'' n) := by
      intro n
      have hdiff_int : ∃ z : ℤ, evalPoly β'' n = evalPoly β' n + (z : ℝ) := by
        refine ⟨-⌊β' 0⌋ + ∑ j : Fin d, m_of j * n ^ (j.1 + 1), ?_⟩
        unfold evalPoly
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        dsimp only [β'']
        rw [Fin.cons_zero]
        simp_rw [Fin.cons_succ]
        have h0 : Int.fract (β' 0) = β' 0 - (⌊β' 0⌋ : ℝ) := rfl
        rw [h0]
        push_cast
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
        ring
      rcases hdiff_int with ⟨z, hz⟩
      rw [hz, ePhase_add_int]
    have hβ''_approx : ∀ j : Fin d,
        |β'' j.succ - (α' j.succ - (r_of j : ℝ) / (q : ℝ))| ≤ W * ((L : ℝ) ^ (j.1 + 1))⁻¹ := by
      intro j
      dsimp only [β'']
      rw [Fin.cons_succ, (hr_prop j).2]
      have hEq : (β' j.succ + (m_of j : ℝ)) -
            (α' j.succ - ((k_of j : ℝ) / (q : ℝ) - (m_of j : ℝ))) =
          -(((q : ℝ) * (α' j.succ - β' j.succ) - (k_of j : ℝ)) / (q : ℝ)) := by
        field_simp
        ring
      rw [hEq, abs_neg, abs_div, abs_of_pos hq_pos_real, div_le_iff₀ hq_pos_real]
      calc |(q : ℝ) * (α' j.succ - β' j.succ) - (k_of j : ℝ)|
          ≤ W * ((L : ℝ) ^ (j.1 + 1))⁻¹ := hk_of j
        _ ≤ (W * ((L : ℝ) ^ (j.1 + 1))⁻¹) * (q : ℝ) :=
            le_mul_of_one_le_right (by positivity) hq_ge1_real
    set g₀ : ℕ := ⌊β'' 0 / η⌋₊
    have hg₀_mem : g₀ ∈ G₀ := by
      have h0_lt : β'' 0 < 1 := by
        dsimp only [β'']
        rw [Fin.cons_zero]
        exact Int.fract_lt_one _
      have hdiv_le : β'' 0 / η ≤ 1 / η :=
        div_le_div_of_nonneg_right h0_lt.le hη_pos.le
      have hf : g₀ ≤ ⌊1 / η⌋₊ := Nat.floor_mono hdiv_le
      exact Finset.mem_range.mpr (by omega)
    have hg₀_err : |β'' 0 - (g₀ : ℝ) * η| ≤ η := by
      have h0_nn : 0 ≤ β'' 0 := by
        dsimp only [β'']; rw [Fin.cons_zero]; exact Int.fract_nonneg _
      have hlow : (g₀ : ℝ) ≤ β'' 0 / η := Nat.floor_le (by positivity)
      have hhigh : β'' 0 / η < (g₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (g₀ : ℝ) * η ≤ β'' 0 := (le_div_iff₀ hη_pos).mp hlow
      have h2 : β'' 0 < ((g₀ : ℝ) + 1) * η := (div_lt_iff₀ hη_pos).mp hhigh
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    let x_of : Fin d → ℝ := fun j =>
      (β'' j.succ - (α' j.succ - (r_of j : ℝ) / (q : ℝ) - W * ((L : ℝ) ^ (j.1 + 1))⁻¹)) /
        (η * ((L : ℝ) ^ (j.1 + 1))⁻¹)
    let g_vec : Fin d → ℕ := fun j => ⌊x_of j⌋₊
    have hg_prop : ∀ j : Fin d, g_vec j ∈ G_pos ∧
        |β'' j.succ - ((α' j.succ - (r_of j : ℝ) / (q : ℝ) - W * ((L : ℝ) ^ (j.1 + 1))⁻¹) +
          (g_vec j : ℝ) * (η * ((L : ℝ) ^ (j.1 + 1))⁻¹))| ≤ η * ((L : ℝ) ^ (j.1 + 1))⁻¹ := by
      intro j
      set s_j : ℝ := η * ((L : ℝ) ^ (j.1 + 1))⁻¹
      have hsj_pos : 0 < s_j := by positivity
      have habs := abs_le.mp (hβ''_approx j)
      have hnum_nn : 0 ≤ β'' j.succ -
          (α' j.succ - (r_of j : ℝ) / (q : ℝ) - W * ((L : ℝ) ^ (j.1 + 1))⁻¹) := by
        linarith [habs.1, habs.2]
      have hnum_le : β'' j.succ -
          (α' j.succ - (r_of j : ℝ) / (q : ℝ) - W * ((L : ℝ) ^ (j.1 + 1))⁻¹) ≤
          2 * W * ((L : ℝ) ^ (j.1 + 1))⁻¹ := by
        linarith [habs.1, habs.2]
      have hx_nn : 0 ≤ x_of j := div_nonneg hnum_nn hsj_pos.le
      have hx_le : x_of j ≤ 2 * W / η := by
        dsimp only [x_of]
        calc (β'' j.succ - (α' j.succ - (r_of j : ℝ) / (q : ℝ) - W * ((L : ℝ) ^ (j.1 + 1))⁻¹)) /
              (η * ((L : ℝ) ^ (j.1 + 1))⁻¹)
            ≤ (2 * W * ((L : ℝ) ^ (j.1 + 1))⁻¹) / (η * ((L : ℝ) ^ (j.1 + 1))⁻¹) :=
              div_le_div_of_nonneg_right hnum_le hsj_pos.le
          _ = 2 * W / η :=
              mul_div_mul_right (2 * W) η (inv_ne_zero (pow_ne_zero _ hL_pos.ne'))
      have hg_le : g_vec j ≤ ⌊2 * W / η⌋₊ := Nat.floor_mono hx_le
      have hg_mem : g_vec j ∈ G_pos := Finset.mem_range.mpr (by omega)
      have hfl_low : (g_vec j : ℝ) ≤ x_of j := Nat.floor_le hx_nn
      have hfl_high : x_of j < (g_vec j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm1 := (le_div_iff₀ hsj_pos).mp hfl_low
      have hm2 := (div_lt_iff₀ hsj_pos).mp hfl_high
      refine ⟨hg_mem, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hgvec_mem : g_vec ∈ G_vec := by
      rw [Fintype.mem_piFinset]
      exact fun j => (hg_prop j).1
    let idx_pt : ℕ × (Fin d → ℕ) × ℕ × (Fin d → ℕ) := (q, r_of, g₀, g_vec)
    have hidx_mem : idx_pt ∈ Idx :=
      Finset.mem_product.mpr ⟨hq_mem, Finset.mem_product.mpr
        ⟨hr_mem, Finset.mem_product.mpr ⟨hg₀_mem, hgvec_mem⟩⟩⟩
    let γ' : Fin (d + 1) → ℝ := mkShifted idx_pt
    let γ : Fin (d + 1) → ℝ := fromShifted γ'
    have hγ_mem : γ ∈ S := Finset.mem_image.mpr ⟨idx_pt, hidx_mem, rfl⟩
    refine ⟨γ, hγ_mem, ?_⟩
    intro u hu
    have hu_b := Finset.mem_Ico.mp hu
    set n : ℕ := u - a + 1
    have hn_le_L : n ≤ L := by omega
    have hβ_u : evalPoly β (u : ℤ) = evalPoly β' (n : ℤ) := by
      unfold evalPoly
      dsimp only [β', toShifted]
      rw [eval_shiftScalePoly]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2
      dsimp only [n]
      push_cast [Nat.cast_sub hu_b.1]
      ring
    have hγ_u : evalPoly γ (u : ℤ) = evalPoly γ' (n : ℤ) := by
      unfold evalPoly
      dsimp only [γ, fromShifted]
      rw [eval_shiftScalePoly]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2
      dsimp only [n]
      push_cast [Nat.cast_sub hu_b.1]
      ring
    rw [hβ_u, hβ''_phase (n : ℤ), hγ_u]
    have hpoly_diff : |evalPoly β'' (n : ℤ) - evalPoly γ' (n : ℤ)| ≤ D1 * η := by
      unfold evalPoly
      rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      have htri : |(β'' 0 * ((n : ℤ) : ℝ) ^ (0 : ℕ) - γ' 0 * ((n : ℤ) : ℝ) ^ (0 : ℕ)) +
            ∑ j : Fin d, (β'' j.succ * ((n : ℤ) : ℝ) ^ (j.1 + 1) -
              γ' j.succ * ((n : ℤ) : ℝ) ^ (j.1 + 1))| ≤
          |β'' 0 - γ' 0| +
            ∑ j : Fin d, |β'' j.succ - γ' j.succ| * (n : ℝ) ^ (j.1 + 1) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · simp
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
          have h1 : β'' j.succ * ((n : ℤ) : ℝ) ^ (j.1 + 1) -
              γ' j.succ * ((n : ℤ) : ℝ) ^ (j.1 + 1) =
              (β'' j.succ - γ' j.succ) * (n : ℝ) ^ (j.1 + 1) := by push_cast; ring
          rw [h1, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) (j.1 + 1))]
      have h0_le : |β'' 0 - γ' 0| ≤ η := by
        dsimp only [γ', mkShifted, idx_pt]
        rw [Fin.cons_zero]
        exact hg₀_err
      have hsum_j : ∑ j : Fin d, |β'' j.succ - γ' j.succ| * (n : ℝ) ^ (j.1 + 1) ≤
          (d : ℝ) * η := by
        calc ∑ j : Fin d, |β'' j.succ - γ' j.succ| * (n : ℝ) ^ (j.1 + 1)
            ≤ ∑ _j : Fin d, η := by
              refine Finset.sum_le_sum (fun j _ => ?_)
              have hgj : |β'' j.succ - γ' j.succ| ≤ η * ((L : ℝ) ^ (j.1 + 1))⁻¹ := by
                dsimp only [γ', mkShifted, idx_pt]
                rw [Fin.cons_succ]
                exact (hg_prop j).2
              have hn_pow : (n : ℝ) ^ (j.1 + 1) ≤ (L : ℝ) ^ (j.1 + 1) :=
                pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn_le_L) (j.1 + 1)
              calc |β'' j.succ - γ' j.succ| * (n : ℝ) ^ (j.1 + 1)
                  ≤ (η * ((L : ℝ) ^ (j.1 + 1))⁻¹) * (L : ℝ) ^ (j.1 + 1) :=
                    mul_le_mul hgj hn_pow (pow_nonneg (Nat.cast_nonneg n) _) (by positivity)
                _ = η := by
                    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL_pos.ne'), mul_one]
          _ = (d : ℝ) * η := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc |(β'' 0 * ((n : ℤ) : ℝ) ^ (0 : ℕ) - γ' 0 * ((n : ℤ) : ℝ) ^ (0 : ℕ)) +
              ∑ j : Fin d, (β'' j.succ * ((n : ℤ) : ℝ) ^ (j.1 + 1) -
                γ' j.succ * ((n : ℤ) : ℝ) ^ (j.1 + 1))|
          ≤ η + (d : ℝ) * η := htri.trans (add_le_add h0_le hsum_j)
        _ = D1 * η := by dsimp only [D1]; push_cast; ring
    have h2pi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    calc ‖ePhase (evalPoly β'' (n : ℤ)) - ePhase (evalPoly γ' (n : ℤ))‖
        ≤ 2 * Real.pi * |evalPoly β'' (n : ℤ) - evalPoly γ' (n : ℤ)| :=
          norm_ePhase_sub_le _ _
      _ ≤ 8 * (D1 * η) :=
          mul_le_mul h2pi hpoly_diff (abs_nonneg _) (by norm_num)
      _ = t := by
          dsimp only [η]
          field_simp

/-! ### Part 3: Lemma 5 (`lem:scalarperiod`) and Periodicity from Arithmetic Progressions -/

private lemma ePhase_evalPoly_periodic_of_int_mul {d : ℕ} (α : Fin (d + 1) → ℝ) (q : ℕ)
    (hk : ∀ j : Fin d, ∃ k : ℤ, (q : ℝ) * α j.succ = (k : ℝ)) :
    ∀ n : ℤ, ePhase (evalPoly α (n + (q : ℤ))) = ePhase (evalPoly α n) := by
  choose k_of hk_of using hk
  intro n
  have hdvd : ∀ j : Fin d, ∃ m_j : ℤ,
      (n + (q : ℤ)) ^ (j.1 + 1) - n ^ (j.1 + 1) = (q : ℤ) * m_j :=
    fun j => int_dvd_add_pow_sub_pow n (q : ℤ) (j.1 + 1)
  choose m_of hm_of using hdvd
  have hdiff_int : evalPoly α (n + (q : ℤ)) =
      evalPoly α n + ((∑ j : Fin d, k_of j * m_of j : ℤ) : ℝ) := by
    unfold evalPoly
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, add_assoc]
    congr 1
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hm_r : (((n + (q : ℤ) : ℤ) : ℝ) ^ (j.1 + 1) - (n : ℝ) ^ (j.1 + 1)) =
        (q : ℝ) * (m_of j : ℝ) := by
      exact_mod_cast hm_of j
    have h1 : ((n + (q : ℤ) : ℤ) : ℝ) ^ (j.1 + 1) =
        (n : ℝ) ^ (j.1 + 1) + (q : ℝ) * (m_of j : ℝ) := by
      push_cast at hm_r ⊢
      linarith
    push_cast at h1 ⊢
    simp only [Fin.val_succ]
    rw [h1]
    calc α j.succ * ((n : ℝ) ^ (j.1 + 1) + (q : ℝ) * (m_of j : ℝ))
        = α j.succ * (n : ℝ) ^ (j.1 + 1) + ((q : ℝ) * α j.succ) * (m_of j : ℝ) := by ring
      _ = α j.succ * (n : ℝ) ^ (j.1 + 1) + (k_of j : ℝ) * (m_of j : ℝ) := by rw [hk_of j]
  rw [hdiff_int, ePhase_add_int]

private lemma exists_rat_coeffs_of_frequently_large (d : ℕ) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ (α : Fin (d + 1) → ℝ),
        (∀ N₀ : ℕ, ∃ L : ℕ, N₀ ≤ L ∧ 1 ≤ L ∧
          ρ ≤ ‖((L : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly α (n : ℤ))‖) →
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧
          ∀ j : Fin d, ∃ k : ℤ, (q : ℝ) * α j.succ = (k : ℝ) := by
  classical
  obtain ⟨C, hC1, hWeyl⟩ := weyl_poly_approx d
  set W : ℝ := C * ρ ^ (-C)
  have hW1 : 1 ≤ W := by
    have h1 : (1 : ℝ) ≤ ρ ^ (-C) := one_le_rpow_neg hρ0 hρ1.le (by linarith)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C * ρ ^ (-C) := mul_le_mul hC1 h1 zero_le_one (by linarith)
  set Q : ℕ := ⌊W⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by exact_mod_cast hW1)
  refine ⟨Q, hQ1, ?_⟩
  intro α hfreq
  by_contra! hno
  have hbad : ∀ q ∈ Finset.Icc 1 Q, ∃ j : Fin d, 0 < distInt ((q : ℝ) * α j.succ) := by
    intro q hq
    have hq_b := Finset.mem_Icc.mp hq
    obtain ⟨j, hj⟩ := hno q hq_b.1 hq_b.2
    refine ⟨j, ?_⟩
    rcases eq_or_lt_of_le (distInt_nonneg ((q : ℝ) * α j.succ)) with h0 | hpos
    · exfalso
      rcases (distInt_eq_zero_iff _).mp h0.symm with ⟨k, hk⟩
      exact hj k hk
    · exact hpos
  let badN : ℕ → ℕ := fun q =>
    if hq : q ∈ Finset.Icc 1 Q then
      let j := Classical.choose (hbad q hq)
      ⌊W / distInt ((q : ℝ) * α j.succ)⌋₊ + 1
    else 0
  set N_big : ℕ := 1 + ∑ q ∈ Finset.Icc 1 Q, badN q
  obtain ⟨L, hL_ge, hL1, hL_avg⟩ := hfreq N_big
  obtain ⟨q, hq1, hq_le, hq_approx⟩ := hWeyl L ρ α hL1 hρ0 hρ1 hL_avg
  have hq_mem : q ∈ Finset.Icc 1 Q := Finset.mem_Icc.mpr ⟨hq1, Nat.le_floor hq_le⟩
  set j_q : Fin d := Classical.choose (hbad q hq_mem)
  have hj_pos : 0 < distInt ((q : ℝ) * α j_q.succ) :=
    Classical.choose_spec (hbad q hq_mem)
  obtain ⟨k_q, hk_q⟩ := hq_approx j_q
  have hdist_le : distInt ((q : ℝ) * α j_q.succ) ≤ W * ((L : ℝ) ^ (j_q.1 + 1))⁻¹ := by
    have h1 := (exists_int_abs_sub_le_iff _ _).mp ⟨k_q, hk_q⟩
    rwa [zpow_neg_succ_nat] at h1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hL_pow_ge : (L : ℝ) ≤ (L : ℝ) ^ (j_q.1 + 1) :=
    le_self_pow₀ (by exact_mod_cast hL1) (Nat.succ_ne_zero _)
  have hdist_L : distInt ((q : ℝ) * α j_q.succ) ≤ W / (L : ℝ) := by
    rw [div_eq_mul_inv]
    exact hdist_le.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hL_pos hL_pow_ge) (by positivity))
  have hL_le_W : (L : ℝ) ≤ W / distInt ((q : ℝ) * α j_q.succ) := by
    rw [le_div_iff₀ hj_pos]
    have := (le_div_iff₀ hL_pos).mp hdist_L
    linarith
  have hbad_lt : W / distInt ((q : ℝ) * α j_q.succ) < (badN q : ℝ) := by
    dsimp only [badN]
    rw [dif_pos hq_mem]
    change W / distInt ((q : ℝ) * α j_q.succ) <
      ((⌊W / distInt ((q : ℝ) * α j_q.succ)⌋₊ + 1 : ℕ) : ℝ)
    push_cast
    exact Nat.lt_floor_add_one _
  have hbad_le_Nbig : badN q ≤ N_big := by
    have h1 : badN q ≤ ∑ q' ∈ Finset.Icc 1 Q, badN q' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq_mem
    dsimp only [N_big]
    omega
  have hNbig_le_L : (badN q : ℝ) ≤ (L : ℝ) := by exact_mod_cast (hbad_le_Nbig.trans hL_ge)
  linarith

/-- Lemma 5 (`lem:scalarperiod`), period bound: if `limsup_N |N^{-1} ∑_{n=1}^N e(P(n))| > δ > 0`,
then the circle polynomial `P` of degree at most `d` has a positive period bounded in terms of
`d` and `δ` alone. -/
theorem lem_5_scalarperiod_bound (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ (α : Fin (d + 1) → ℝ),
        δ < Filter.limsup
          (fun N : ℕ => ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ePhase (evalPoly α (n : ℤ))‖)
          Filter.atTop →
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧
          ∀ n : ℤ, ePhase (evalPoly α (n + (q : ℤ))) = ePhase (evalPoly α n) := by
  set ρ : ℝ := min δ (1 / 2)
  have hρ0 : 0 < ρ := lt_min hδ (by norm_num)
  have hρ1 : ρ < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  obtain ⟨Q, hQ1, hRat⟩ := exists_rat_coeffs_of_frequently_large d ρ hρ0 hρ1
  refine ⟨Q, hQ1, ?_⟩
  intro α hlim
  let u : ℕ → ℝ := fun N =>
    ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ePhase (evalPoly α (n : ℤ))‖
  have hu_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun _ => norm_nonneg _)
  have hρ_lt : ρ < Filter.limsup u Filter.atTop := (min_le_left δ (1 / 2)).trans_lt hlim
  have hfreq := Filter.frequently_atTop.mp (Filter.frequently_lt_of_lt_limsup hu_cobdd hρ_lt)
  have hfreq' : ∀ N₀ : ℕ, ∃ L : ℕ, N₀ ≤ L ∧ 1 ≤ L ∧ ρ ≤ u L := by
    intro N₀
    obtain ⟨L, hL_ge, hL_gt⟩ := hfreq (max 1 N₀)
    exact ⟨L, (le_max_right 1 N₀).trans hL_ge, (le_max_left 1 N₀).trans hL_ge, hL_gt.le⟩
  obtain ⟨q, hq1, hqQ, hq_int⟩ := hRat α hfreq'
  exact ⟨q, hq1, hqQ, ePhase_evalPoly_periodic_of_int_mul α q hq_int⟩

private lemma cesaro_tendsto_of_periodic {f : ℕ → ℂ} {q : ℕ} (hq : 1 ≤ q)
    (hper : ∀ n : ℕ, f (n + q) = f n) (hnorm : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    Filter.Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n)
      Filter.atTop (𝓝 (((q : ℂ)⁻¹) * ∑ r ∈ Finset.Icc 1 q, f r)) := by
  have hq_pos_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hq_ne_c : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  let S_q : ℂ := ∑ r ∈ Finset.Icc 1 q, f r
  have hSq_norm : ‖S_q‖ ≤ (q : ℝ) := by
    dsimp only [S_q]
    calc ‖∑ r ∈ Finset.Icc 1 q, f r‖ ≤ ∑ r ∈ Finset.Icc 1 q, ‖f r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 q, (1 : ℝ) := Finset.sum_le_sum (fun r _ => hnorm r)
      _ = (q : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  have hf_shift : ∀ k n : ℕ, f (q * k + n) = f n := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ih =>
      intro n
      have hEq : q * (k + 1) + n = (q * k + n) + q := by ring
      rw [hEq, hper, ih]
  have hsum_mul : ∀ m : ℕ, ∑ n ∈ Finset.Icc 1 (q * m), f n = (m : ℂ) * S_q := by
    intro m
    induction m with
    | zero =>
      have h10 : Finset.Icc 1 (q * 0) = ∅ := by ext x; simp
      rw [h10]
      simp
    | succ m ih =>
      have hIcc1 : Finset.Icc 1 (q * (m + 1)) = Finset.Ico 1 (q * m + q + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; rw [Nat.mul_succ]; omega
      have hIcc2 : Finset.Ico 1 (q * m + 1) = Finset.Icc 1 (q * m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc1, ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ q * m + 1)
        (by omega : q * m + 1 ≤ q * m + q + 1), hIcc2, ih]
      have hblock : ∑ n ∈ Finset.Ico (q * m + 1) (q * m + q + 1), f n = S_q := by
        dsimp only [S_q]
        have hIcc_q : Finset.Icc 1 q = Finset.Ico 1 (q + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc_q, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range,
          show (q * m + q + 1) - (q * m + 1) = q by omega, show q + 1 - 1 = q by omega]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hEq : q * m + 1 + k = q * m + (1 + k) := by omega
        rw [hEq, hf_shift]
      rw [hblock]
      push_cast
      ring
  have herr : ∀ N : ℕ, 1 ≤ N →
      ‖(((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n) - ((q : ℂ)⁻¹) * S_q‖ ≤
        2 * (q : ℝ) / (N : ℝ) := by
    intro N hN1
    have hN_pos_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hN_ne_c : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    set m : ℕ := N / q
    set rem : ℕ := N % q
    have hqm : q * m + rem = N := Nat.div_add_mod N q
    have hrem_lt : rem < q := Nat.mod_lt N (by omega)
    have hIccN : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have hIcc_qm : Finset.Ico 1 (q * m + 1) = Finset.Icc 1 (q * m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    let R_N : ℂ := ∑ n ∈ Finset.Ico (q * m + 1) (N + 1), f n
    have hsplitN : ∑ n ∈ Finset.Icc 1 N, f n = (m : ℂ) * S_q + R_N := by
      rw [hIccN, ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ q * m + 1)
        (by omega : q * m + 1 ≤ N + 1), hIcc_qm, hsum_mul m]
    have hRN_norm : ‖R_N‖ ≤ (q : ℝ) := by
      dsimp only [R_N]
      calc ‖∑ n ∈ Finset.Ico (q * m + 1) (N + 1), f n‖
          ≤ ∑ n ∈ Finset.Ico (q * m + 1) (N + 1), ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico (q * m + 1) (N + 1), (1 : ℝ) :=
            Finset.sum_le_sum (fun n _ => hnorm n)
        _ = (rem : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, show N + 1 - (q * m + 1) = rem by omega,
              nsmul_eq_mul, mul_one]
        _ ≤ (q : ℝ) := by exact_mod_cast hrem_lt.le
    rw [hsplitN]
    have halg : ((N : ℂ)⁻¹) * ((m : ℂ) * S_q + R_N) - ((q : ℂ)⁻¹) * S_q =
        -(((rem : ℂ) / ((N : ℂ) * (q : ℂ))) * S_q) + ((N : ℂ)⁻¹) * R_N := by
      have hqm_c : (N : ℂ) = (q : ℂ) * (m : ℂ) + (rem : ℂ) := by exact_mod_cast hqm.symm
      field_simp
      linear_combination -S_q * hqm_c
    rw [halg]
    have hrem_le : (rem : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrem_lt.le
    calc ‖-(((rem : ℂ) / ((N : ℂ) * (q : ℂ))) * S_q) + ((N : ℂ)⁻¹) * R_N‖
        ≤ ‖-(((rem : ℂ) / ((N : ℂ) * (q : ℂ))) * S_q)‖ + ‖((N : ℂ)⁻¹) * R_N‖ :=
          norm_add_le _ _
      _ = ((rem : ℝ) / ((N : ℝ) * (q : ℝ))) * ‖S_q‖ + (N : ℝ)⁻¹ * ‖R_N‖ := by
          rw [norm_neg, norm_mul, norm_div, norm_mul, Complex.norm_natCast,
            Complex.norm_natCast, Complex.norm_natCast, norm_mul, norm_inv,
            Complex.norm_natCast]
      _ ≤ ((q : ℝ) / ((N : ℝ) * (q : ℝ))) * (q : ℝ) + (N : ℝ)⁻¹ * (q : ℝ) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hRN_norm (by positivity))
          exact mul_le_mul (div_le_div_of_nonneg_right hrem_le (by positivity))
            hSq_norm (norm_nonneg _) (by positivity)
      _ = 2 * (q : ℝ) / (N : ℝ) := by
          field_simp
          ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨⌊2 * (q : ℝ) / ε⌋₊ + 1, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hN_gt : 2 * (q : ℝ) / ε < (N : ℝ) := by
    calc 2 * (q : ℝ) / ε < (⌊2 * (q : ℝ) / ε⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      _ ≤ (N : ℝ) := by exact_mod_cast hN
  have hlt : 2 * (q : ℝ) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  rw [dist_eq_norm]
  exact (herr N hN1).trans_lt hlt

/-- Lemma 5 (`lem:scalarperiod`), existence of the mean: for any circle polynomial `P` of degree
at most `d`, the Cesàro averages `N^{-1} ∑_{n=1}^N e(P(n))` always converge. -/
theorem lem_5_scalarperiod_mean (d : ℕ) (α : Fin (d + 1) → ℝ) :
    ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ePhase (evalPoly α (n : ℤ)))
      Filter.atTop (𝓝 L) := by
  let avg : ℕ → ℂ := fun N =>
    ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ePhase (evalPoly α (n : ℤ))
  let u : ℕ → ℝ := fun N => ‖avg N‖
  by_cases hpos : 0 < Filter.limsup u Filter.atTop
  · set δ : ℝ := Filter.limsup u Filter.atTop / 2
    have hδ0 : 0 < δ := half_pos hpos
    have hδ_lt : δ < Filter.limsup u Filter.atTop := half_lt_self hpos
    obtain ⟨_Q, _hQ1, hBound⟩ := lem_5_scalarperiod_bound d δ hδ0
    obtain ⟨q, hq1, _hqQ, hper⟩ := hBound α hδ_lt
    refine ⟨((q : ℂ)⁻¹) * ∑ r ∈ Finset.Icc 1 q, ePhase (evalPoly α (r : ℤ)), ?_⟩
    refine cesaro_tendsto_of_periodic hq1 (fun n => ?_) (fun n => (norm_ePhase _).le)
    simpa [Nat.cast_add] using hper (n : ℤ)
  · have hlim_le : Filter.limsup u Filter.atTop ≤ 0 := le_of_not_gt hpos
    have hu_le1 : ∀ N : ℕ, u N ≤ 1 := by
      intro N
      dsimp only [u, avg]
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, ePhase (evalPoly α (n : ℤ))‖
            ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖ePhase (evalPoly α (n : ℤ))‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ = (N : ℝ)⁻¹ * (N : ℝ) := by
              congr 1
              rw [Finset.sum_congr rfl (fun _ _ => norm_ePhase _), Finset.sum_const,
                Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
          _ = 1 := inv_mul_cancel₀ hN_pos.ne'
    have hu_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
      Filter.isBoundedUnder_of ⟨1, hu_le1⟩
    refine ⟨0, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hev := Filter.eventually_lt_of_limsup_lt (hlim_le.trans_lt hε) hu_bdd
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N₀, fun N hN => ?_⟩
    simpa [dist_zero_right, u, avg] using hN₀ N hN

/-- A circle polynomial of degree at most `d` that is constant on a full two-sided arithmetic
progression `t₀ + h ℤ` (`h ≥ 1`) is periodic on all of `ℤ`. -/
theorem poly_const_on_ap_periodic (d : ℕ) (α : Fin (d + 1) → ℝ) (t₀ : ℤ) (h : ℕ) (hh : 1 ≤ h)
    (hconst : ∀ m : ℤ, ePhase (evalPoly α (t₀ + m * (h : ℤ))) = ePhase (evalPoly α t₀)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ n : ℤ, ePhase (evalPoly α (n + (q : ℤ))) = ePhase (evalPoly α n) := by
  have hh_pos_real : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  let β : Fin (d + 1) → ℝ := shiftScalePoly α (t₀ : ℝ) (h : ℝ)
  have heval_β : ∀ m : ℤ, evalPoly β m = evalPoly α (t₀ + m * (h : ℤ)) := by
    intro m
    unfold evalPoly
    dsimp only [β]
    rw [eval_shiftScalePoly]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 2
    push_cast
    ring
  obtain ⟨_Q, _hQ1, hRat⟩ := exists_rat_coeffs_of_frequently_large d (1 / 2)
    (by norm_num) (by norm_num)
  have hfreq_β : ∀ N₀ : ℕ, ∃ L : ℕ, N₀ ≤ L ∧ 1 ≤ L ∧
      (1 / 2 : ℝ) ≤ ‖((L : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly β (n : ℤ))‖ := by
    intro N₀
    set L : ℕ := max 1 N₀
    have hL1 : 1 ≤ L := le_max_left 1 N₀
    have hL_ne_c : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    refine ⟨L, le_max_right 1 N₀, hL1, ?_⟩
    have hsum_const : ∑ n ∈ Finset.Icc 1 L, ePhase (evalPoly β (n : ℤ)) =
        (L : ℂ) * ePhase (evalPoly α t₀) := by
      have hterm : ∀ n ∈ Finset.Icc 1 L,
          ePhase (evalPoly β (n : ℤ)) = ePhase (evalPoly α t₀) := by
        intro n _
        rw [heval_β (n : ℤ), hconst (n : ℤ)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul]
    rw [hsum_const, ← mul_assoc, inv_mul_cancel₀ hL_ne_c, one_mul, norm_ePhase]
    norm_num
  obtain ⟨q₁, hq₁1, _hq₁Q, hk_β⟩ := hRat β hfreq_β
  choose k_β hk_β_eq using hk_β
  let α_rec : Fin (d + 1) → ℝ := shiftScalePoly β (-(t₀ : ℝ) / (h : ℝ)) ((h : ℝ)⁻¹)
  have heval_rec : ∀ n : ℤ, evalPoly α_rec n = evalPoly α n := by
    intro n
    unfold evalPoly
    dsimp only [α_rec]
    rw [eval_shiftScalePoly]
    dsimp only [β]
    rw [eval_shiftScalePoly]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    congr 2
    field_simp
    ring
  set q : ℕ := q₁ * h ^ d
  have hq1 : 1 ≤ q := by
    have hhd : 1 ≤ h ^ d := Nat.one_le_pow d h hh
    have hpos : 0 < q₁ * h ^ d := Nat.mul_pos (by omega) (by omega)
    omega
  have hq_rec_int : ∀ r : Fin d, ∃ K : ℤ, (q : ℝ) * α_rec r.succ = (K : ℝ) := by
    intro r
    let termZ : Fin (d + 1) → ℤ := fun i =>
      if hir : r.1 + 1 ≤ i.1 then
        k_β ⟨i.1 - 1, by omega⟩ *
          ((h : ℤ) ^ (d - i.1) * (-t₀) ^ (i.1 - (r.1 + 1)) *
            (i.1.choose (r.1 + 1) : ℤ))
      else 0
    refine ⟨∑ i : Fin (d + 1), termZ i, ?_⟩
    dsimp only [α_rec, shiftScalePoly]
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [termZ, Fin.val_succ]
    by_cases hir : r.1 + 1 ≤ i.1
    · rw [if_pos hir, dif_pos hir]
      let j_i : Fin d := ⟨i.1 - 1, by omega⟩
      have hji : j_i.succ = i := by
        ext; dsimp only [j_i, Fin.val_succ]; omega
      have hβi : (q₁ : ℝ) * β i = (k_β j_i : ℝ) := by
        rw [← hji]; exact hk_β_eq j_i
      have hhd_split : (h : ℝ) ^ d =
          (h : ℝ) ^ (r.1 + 1) * (h : ℝ) ^ (i.1 - (r.1 + 1)) * (h : ℝ) ^ (d - i.1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
      have hinv1 : (h : ℝ) ^ (r.1 + 1) * ((h : ℝ)⁻¹) ^ (r.1 + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hh_pos_real.ne', one_pow]
      have hinv2 : (h : ℝ) ^ (i.1 - (r.1 + 1)) * (-(t₀ : ℝ) / (h : ℝ)) ^ (i.1 - (r.1 + 1)) =
          (-(t₀ : ℝ)) ^ (i.1 - (r.1 + 1)) := by
        rw [← mul_pow, mul_div_cancel₀ _ hh_pos_real.ne']
      have hq_cast : (q : ℝ) = (q₁ : ℝ) * (h : ℝ) ^ d := by
        dsimp only [q]; push_cast; rfl
      rw [hq_cast, hhd_split]
      calc ((q₁ : ℝ) * ((h : ℝ) ^ (r.1 + 1) * (h : ℝ) ^ (i.1 - (r.1 + 1)) *
              (h : ℝ) ^ (d - i.1))) *
            (β i * (((h : ℝ)⁻¹) ^ (r.1 + 1) * (-(t₀ : ℝ) / (h : ℝ)) ^ (i.1 - (r.1 + 1)) *
              (i.1.choose (r.1 + 1) : ℝ)))
          = ((q₁ : ℝ) * β i) * ((h : ℝ) ^ (r.1 + 1) * ((h : ℝ)⁻¹) ^ (r.1 + 1)) *
              ((h : ℝ) ^ (i.1 - (r.1 + 1)) * (-(t₀ : ℝ) / (h : ℝ)) ^ (i.1 - (r.1 + 1))) *
              ((h : ℝ) ^ (d - i.1) * (i.1.choose (r.1 + 1) : ℝ)) := by ring
        _ = (k_β j_i : ℝ) * ((h : ℝ) ^ (d - i.1) * (-(t₀ : ℝ)) ^ (i.1 - (r.1 + 1)) *
              (i.1.choose (r.1 + 1) : ℝ)) := by
              rw [hβi, hinv1, hinv2]; ring
        _ = ((k_β j_i * ((h : ℤ) ^ (d - i.1) * (-t₀) ^ (i.1 - (r.1 + 1)) *
              (i.1.choose (r.1 + 1) : ℤ)) : ℤ) : ℝ) := by
              push_cast; ring
    · rw [if_neg hir, dif_neg hir, mul_zero, Int.cast_zero]
  have hper_rec := ePhase_evalPoly_periodic_of_int_mul α_rec q hq_rec_int
  refine ⟨q, hq1, fun n => ?_⟩
  rw [← heval_rec (n + (q : ℤ)), hper_rec n, heval_rec n]

end AbelianAffine
