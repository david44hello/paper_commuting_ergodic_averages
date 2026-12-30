-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic Tree Permanent Grouping, Entropy Bounds (E)–(J), and Lemma 2

Proves the finite dyadic-tree entropy bound `(E)` via convexity of `s log s`, the exceptional
node length bound `(F)`, the non-exceptional admissible interval approximation `(G)`, the
dyadic cutoff comparison `(H)`, the full-vs-cutoff bound `(J)`, and Lemma 2 (`lem:grouping`)
controlling expected covered jumps with an auxiliary probability variable `x`.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace AbelianAffine

/-! ### 1. Elementary Real, Logarithm, Geometric, and Ordered-Sum Inequalities -/

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2] at h
  have hnum : (1 / 2 : ℝ) < 2 * (1 : ℝ) / (1 + 2) := by norm_num
  exact lt_of_lt_of_le hnum h

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

private lemma kl_charge_lower_bound_unit {t : ℝ} (ht : 0 < t) :
    (t - 1) ^ 2 / (2 * (t + 1)) ≤ t * Real.log t - t + 1 := by
  have hdenom : 0 < 2 * (t + 1) := by linarith
  rw [div_le_iff₀ hdenom]
  rcases le_or_gt 1 t with ht1 | ht1
  · have hs : 0 ≤ t - 1 := by linarith
    have hlog0 := Real.le_log_one_add_of_nonneg hs
    have h1 : 1 + (t - 1) = t := by ring
    have h2 : (t - 1) + 2 = t + 1 := by ring
    rw [h1, h2] at hlog0
    have htp : 0 < t + 1 := by linarith
    have hlog1 : 2 * (t - 1) ≤ Real.log t * (t + 1) := (div_le_iff₀ htp).mp hlog0
    have hmul : 2 * t * (2 * (t - 1)) ≤ 2 * t * (Real.log t * (t + 1)) :=
      mul_le_mul_of_nonneg_left hlog1 (by linarith)
    nlinarith [sq_nonneg (t - 1)]
  · set r := Real.sqrt t
    have hr0 : 0 < r := Real.sqrt_pos.mpr ht
    have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.le
    have hr1 : r ≤ 1 := by nlinarith
    set v := -Real.log r
    have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
    have hv : 0 ≤ v := by linarith
    set q := 1 + v + v ^ 2 / 2
    have hq_pos : 0 < q := by positivity
    have hq_exp : q ≤ Real.exp v := Real.quadratic_le_exp_of_nonneg hv
    have hexp_r : Real.exp v * r = 1 := by
      change Real.exp (-Real.log r) * r = 1
      rw [Real.exp_neg, Real.exp_log hr0, inv_mul_cancel₀ hr0.ne']
    have hqr : q * r ≤ 1 := by
      calc q * r ≤ Real.exp v * r := mul_le_mul_of_nonneg_right hq_exp hr0.le
        _ = 1 := hexp_r
    have hpoly : 2 * v * q + 1 ≤ q ^ 2 := by
      have hid : q ^ 2 - (2 * v * q + 1) = (v ^ 2) ^ 2 / 4 := by
        dsimp only [q]
        ring
      nlinarith [sq_nonneg (v ^ 2)]
    have hstep1 : (2 * v * q + 1) * r ≤ q ^ 2 * r :=
      mul_le_mul_of_nonneg_right hpoly hr0.le
    have hstep2 : q ^ 2 * r ≤ q := by
      calc q ^ 2 * r = q * (q * r) := by ring
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left hqr hq_pos.le
        _ = q := mul_one q
    have hstep3 : q * r ^ 2 ≤ r := by
      calc q * r ^ 2 = (q * r) * r := by ring
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right hqr hr0.le
        _ = r := one_mul r
    have hvr_q : (2 * v * r) * q ≤ (1 - r ^ 2) * q := by linarith
    have hvr : 2 * v * r ≤ 1 - r ^ 2 := le_of_mul_le_mul_right hvr_q hq_pos
    have hvr2 : 2 * v * r ^ 2 ≤ (1 - r ^ 2) * r := by
      calc 2 * v * r ^ 2 = (2 * v * r) * r := by ring
        _ ≤ (1 - r ^ 2) * r := mul_le_mul_of_nonneg_right hvr hr0.le
    have hlogt : Real.log t = -(2 * v) := by
      rw [← hr_sq, Real.log_pow]
      dsimp only [v]
      push_cast
      ring
    have htlog : r ^ 3 - r ≤ t * Real.log t := by
      rw [hlogt, ← hr_sq]
      linarith
    have hfin : (r ^ 2 - 1) ^ 2 ≤ (r ^ 3 - r - r ^ 2 + 1) * (2 * (r ^ 2 + 1)) := by
      have hid2 : (r ^ 3 - r - r ^ 2 + 1) * (2 * (r ^ 2 + 1)) - (r ^ 2 - 1) ^ 2 =
          (1 - r) ^ 2 * (1 + r) * (2 * (r - 1 / 4) ^ 2 + 7 / 8) := by ring
      have h1r : 0 ≤ (1 - r) ^ 2 := sq_nonneg (1 - r)
      have h2r : 0 ≤ 1 + r := by linarith
      have h3r : 0 ≤ 2 * (r - 1 / 4) ^ 2 + 7 / 8 := by nlinarith [sq_nonneg (r - 1 / 4)]
      have hprod : 0 ≤ (1 - r) ^ 2 * (1 + r) * (2 * (r - 1 / 4) ^ 2 + 7 / 8) :=
        mul_nonneg (mul_nonneg h1r h2r) h3r
      linarith
    rw [hr_sq] at hfin
    have hsub : (r ^ 3 - r - t + 1) * (2 * (t + 1)) ≤ (t * Real.log t - t + 1) * (2 * (t + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hdenom.le
    exact le_trans hfin hsub

private lemma kl_charge_lower_bound {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (y - x) ^ 2 / (2 * (x + y)) ≤ y * Real.log y - y * Real.log x - y + x := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp only [zero_mul, zero_sub, sub_zero, add_zero]
    rw [div_le_iff₀ (by linarith : 0 < 2 * x)]
    nlinarith
  · have hxy : 0 < y / x := div_pos hy_pos hx
    have hu := kl_charge_lower_bound_unit hxy
    have hmul := mul_le_mul_of_nonneg_left hu hx.le
    have hdiv : y / x * x = y := div_mul_cancel₀ y hx.ne'
    have hrhs : x * (y / x * Real.log (y / x) - y / x + 1) =
        y * Real.log y - y * Real.log x - y + x := by
      rw [Real.log_div hy_pos.ne' hx.ne']
      calc x * (y / x * (Real.log y - Real.log x) - y / x + 1)
          = (y / x * x) * (Real.log y - Real.log x) - (y / x * x) + x := by ring
        _ = y * (Real.log y - Real.log x) - y + x := by rw [hdiv]
        _ = y * Real.log y - y * Real.log x - y + x := by ring
    have hlhs : x * ((y / x - 1) ^ 2 / (2 * (y / x + 1))) =
        (y - x) ^ 2 / (2 * (x + y)) := by
      have hd1 : 0 < 2 * (y / x + 1) := by linarith
      have hd2 : 0 < 2 * (x + y) := by linarith
      rw [eq_div_iff hd2.ne']
      have hden_eq : 2 * (x + y) = 2 * (y / x + 1) * x := by
        calc 2 * (x + y) = 2 * (x + y / x * x) := by rw [hdiv]
          _ = 2 * (y / x + 1) * x := by ring
      calc x * ((y / x - 1) ^ 2 / (2 * (y / x + 1))) * (2 * (x + y))
          = x * ((y / x - 1) ^ 2 / (2 * (y / x + 1))) * (2 * (y / x + 1) * x) := by rw [hden_eq]
        _ = ((y / x - 1) ^ 2 / (2 * (y / x + 1)) * (2 * (y / x + 1))) * x ^ 2 := by ring
        _ = (y / x - 1) ^ 2 * x ^ 2 := by rw [div_mul_cancel₀ _ hd1.ne']
        _ = (y / x * x - x) ^ 2 := by ring
        _ = (y - x) ^ 2 := by rw [hdiv]
    linarith

private lemma kl_charge_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    0 ≤ y * Real.log y - y * Real.log x - y + x := by
  refine le_trans ?_ (kl_charge_lower_bound hx hy)
  exact div_nonneg (sq_nonneg _) (by linarith)

private lemma mul_log_nonpos {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    y * Real.log y ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos hy0 (Real.log_nonpos hy0 hy1)

private lemma geom_sum_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
  have hid : (1 - q) * ∑ i ∈ Finset.range n, q ^ i = 1 - q ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q]
  linarith

private lemma geom_sum_Ico_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (r R : ℕ) :
    ∑ j ∈ Finset.Ico r R, q ^ (j - r) ≤ 1 / (1 - q) := by
  suffices heq : ∑ j ∈ Finset.Ico r R, q ^ (j - r) = ∑ i ∈ Finset.range (R - r), q ^ i by
    rw [heq]
    exact geom_sum_range_le hq0 hq1 (R - r)
  induction R with
  | zero =>
    have hempty : Finset.Ico r 0 = ∅ := by
      ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    simp [hempty]
  | succ R ih =>
    rcases lt_or_ge R r with hlt | hge
    · have hempty : Finset.Ico r (R + 1) = ∅ := by
        ext j; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      have hsub : R + 1 - r = 0 := by omega
      simp [hempty, hsub]
    · have hunion : Finset.Ico r (R + 1) = Finset.Ico r R ∪ {R} := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Ico r R) {R} := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Ico, Finset.mem_singleton] at hj1 hj2
        omega
      have hsub : R + 1 - r = (R - r) + 1 := by omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton, ih, hsub, Finset.sum_range_succ]

private lemma sum_sub_le_of_ordered {n : ℕ} (a b : Fin n → ℝ)
    (h_ord : ∀ i j : Fin n, i < j → b i ≤ a j) :
    ∀ (m_bound : ℕ) (T : Finset (Fin n)), (∀ i ∈ T, i.1 < m_bound) →
      ∀ (A B : ℝ), A ≤ B → (∀ i ∈ T, A ≤ a i ∧ a i ≤ b i ∧ b i ≤ B) →
        ∑ i ∈ T, (b i - a i) ≤ B - A
  | 0, T, hT, A, B, hAB, _ => by
    have hempty : T = ∅ := by
      ext i; simp only [Finset.notMem_empty, iff_false]
      intro hi; exact Nat.not_lt_zero i.1 (hT i hi)
    rw [hempty, Finset.sum_empty]
    linarith
  | m_bound + 1, T, hT, A, B, hAB, hbounds => by
    by_cases hex : ∃ i_max ∈ T, i_max.1 = m_bound
    · rcases hex with ⟨i_max, hi_max, him_eq⟩
      set T' := T.erase i_max
      have hT'_lt : ∀ j ∈ T', j.1 < m_bound := by
        intro j hj
        have hne : j ≠ i_max := (Finset.mem_erase.mp hj).1
        have hjT : j ∈ T := (Finset.mem_erase.mp hj).2
        have hlt1 : j.1 < m_bound + 1 := hT j hjT
        have hval_ne : j.1 ≠ m_bound := fun h => hne (Fin.ext (h.trans him_eq.symm))
        omega
      have him_b : A ≤ a i_max ∧ a i_max ≤ b i_max ∧ b i_max ≤ B := hbounds i_max hi_max
      have hT'_bounds : ∀ j ∈ T', A ≤ a j ∧ a j ≤ b j ∧ b j ≤ a i_max := by
        intro j hj
        have hjT : j ∈ T := (Finset.mem_erase.mp hj).2
        have hjb := hbounds j hjT
        have hj_lt_im : j < i_max := by
          rw [Fin.lt_def, him_eq]
          exact hT'_lt j hj
        exact ⟨hjb.1, hjb.2.1, h_ord j i_max hj_lt_im⟩
      have ih := sum_sub_le_of_ordered a b h_ord m_bound T' hT'_lt A (a i_max) him_b.1 hT'_bounds
      rw [← Finset.sum_erase_add T _ hi_max]
      linarith
    · push_neg at hex
      have hT_lt : ∀ j ∈ T, j.1 < m_bound := by
        intro j hj
        have h1 := hT j hj
        have h2 := hex j hj
        omega
      exact sum_sub_le_of_ordered a b h_ord m_bound T hT_lt A B hAB hbounds

/-! ### 2. Dyadic Cells, Coverage, and Interval Average Helpers -/

private lemma div_eq_iff_bounds {v q s : ℕ} (hs : 0 < s) :
    v / s = q ↔ q * s ≤ v ∧ v < (q + 1) * s := by
  have hmod : v % s < s := Nat.mod_lt v hs
  have hdiv : (v / s) * s + v % s = v := Nat.div_add_mod' v s
  constructor
  · rintro rfl
    have h1 : (v / s + 1) * s = (v / s) * s + s := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨hlo, hhi⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (v / s + 1) * s ≤ q * s := Nat.mul_le_mul_right s hlt
      have h1 : (v / s + 1) * s = (v / s) * s + s := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hle : (q + 1) * s ≤ (v / s) * s := Nat.mul_le_mul_right s hgt
      omega

private lemma Ico_two_pow_succ (q s : ℕ) :
    Disjoint (Finset.Ico (2 * q * 2 ^ s) ((2 * q + 1) * 2 ^ s))
      (Finset.Ico ((2 * q + 1) * 2 ^ s) ((2 * q + 1 + 1) * 2 ^ s)) ∧
    Finset.Ico (2 * q * 2 ^ s) ((2 * q + 1) * 2 ^ s) ∪
      Finset.Ico ((2 * q + 1) * 2 ^ s) ((2 * q + 1 + 1) * 2 ^ s) =
      Finset.Ico (q * 2 ^ (s + 1)) ((q + 1) * 2 ^ (s + 1)) := by
  have h1 : q * 2 ^ (s + 1) = 2 * q * 2 ^ s := by rw [pow_succ]; ring
  have h2 : (q + 1) * 2 ^ (s + 1) = (2 * q + 1 + 1) * 2 ^ s := by rw [pow_succ]; ring
  have h3 : 2 * q * 2 ^ s ≤ (2 * q + 1) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
  have h4 : (2 * q + 1) * 2 ^ s ≤ (2 * q + 1 + 1) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
  constructor
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico] at hx1 hx2
    omega
  · ext x
    simp only [Finset.mem_union, Finset.mem_Ico, h1, h2]
    omega

private lemma dyadicCell_card (M k q : ℕ) : (dyadicCell M k q).card = 2 ^ (M - k) := by
  simp only [dyadicCell, Nat.card_Ico]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

private lemma dyadicCell_card_pos (M k q : ℕ) : (0 : ℝ) < ((dyadicCell M k q).card : ℝ) := by
  rw [dyadicCell_card]
  positivity

private lemma mem_dyadicCell_iff {M k q v : ℕ} :
    v ∈ dyadicCell M k q ↔ v / 2 ^ (M - k) = q := by
  simp only [dyadicCell, Finset.mem_Ico]
  exact (div_eq_iff_bounds (Nat.pos_of_ne_zero (by positivity))).symm

private lemma mem_dyadicCell_self (M k u : ℕ) :
    u ∈ dyadicCell M k (u / 2 ^ (M - k)) :=
  mem_dyadicCell_iff.mpr rfl

private lemma dyadicCell_leaf (M q : ℕ) : dyadicCell M M q = {q} := by
  ext w
  simp only [dyadicCell, Nat.sub_self, pow_zero, mul_one, Finset.mem_Ico, Finset.mem_singleton]
  omega

private lemma dyadicCell_lt_two_pow {M k q v : ℕ} (hk : k ≤ M) (hq : q < 2 ^ k)
    (hv : v ∈ dyadicCell M k q) : v < 2 ^ M := by
  simp only [dyadicCell, Finset.mem_Ico] at hv
  have hle : (q + 1) * 2 ^ (M - k) ≤ 2 ^ k * 2 ^ (M - k) := Nat.mul_le_mul_right _ hq
  have hpow : 2 ^ k * 2 ^ (M - k) = 2 ^ M := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  omega

private lemma dyadicCell_subset_range {M k q : ℕ} (hk : k ≤ M) (hq : q < 2 ^ k) :
    dyadicCell M k q ⊆ Finset.range (2 ^ M) := by
  intro v hv
  exact Finset.mem_range.mpr (dyadicCell_lt_two_pow hk hq hv)

private lemma filter_range_mem_dyadicCell {M k q : ℕ} (hk : k ≤ M) (hq : q < 2 ^ k) :
    (Finset.range (2 ^ M)).filter (fun u => u ∈ dyadicCell M k q) = dyadicCell M k q := by
  ext u
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨dyadicCell_subset_range hk hq h, h⟩⟩

private lemma dyadicCell_split {M k q : ℕ} (hk : k < M) :
    Disjoint (dyadicCell M (k + 1) (2 * q)) (dyadicCell M (k + 1) (2 * q + 1)) ∧
    dyadicCell M (k + 1) (2 * q) ∪ dyadicCell M (k + 1) (2 * q + 1) = dyadicCell M k q := by
  have hsub : M - k = (M - (k + 1)) + 1 := by omega
  unfold dyadicCell
  rw [hsub]
  exact Ico_two_pow_succ q (M - (k + 1))

private lemma div_anc_of_mem_dyadicCell {M k₁ k₂ q₂ v : ℕ} (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ M)
    (hv : v ∈ dyadicCell M k₂ q₂) :
    v / 2 ^ (M - k₁) = q₂ / 2 ^ (k₂ - k₁) := by
  have hvq : v / 2 ^ (M - k₂) = q₂ := mem_dyadicCell_iff.mp hv
  have hexp : M - k₁ = (M - k₂) + (k₂ - k₁) := by omega
  rw [hexp, pow_add, ← Nat.div_div_eq_div_mul, hvq]

private lemma dyadicCell_subset_of_le {M k₁ k₂ q₂ : ℕ} (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ M) :
    dyadicCell M k₂ q₂ ⊆ dyadicCell M k₁ (q₂ / 2 ^ (k₂ - k₁)) := by
  intro v hv
  exact mem_dyadicCell_iff.mpr (div_anc_of_mem_dyadicCell hk12 hk2 hv)

private lemma dyadicCell_disjoint_of_ne {M k q₁ q₂ : ℕ} (hne : q₁ ≠ q₂) :
    Disjoint (dyadicCell M k q₁) (dyadicCell M k q₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact hne ((mem_dyadicCell_iff.mp hv1).symm.trans (mem_dyadicCell_iff.mp hv2))

private lemma dyadicCell_biUnion_desc {M k k' q : ℕ} (hkk' : k ≤ k') (hk' : k' ≤ M) :
    let D := Finset.Ico (q * 2 ^ (k' - k)) ((q + 1) * 2 ^ (k' - k))
    (D : Set ℕ).PairwiseDisjoint (dyadicCell M k') ∧
    D.biUnion (dyadicCell M k') = dyadicCell M k q := by
  intro D
  constructor
  · intro q₁ _ q₂ _ hne
    exact dyadicCell_disjoint_of_ne hne
  · ext v
    simp only [Finset.mem_biUnion, mem_dyadicCell_iff, D, Finset.mem_Ico]
    have hiff : (∃ a, (q * 2 ^ (k' - k) ≤ a ∧ a < (q + 1) * 2 ^ (k' - k)) ∧
        v / 2 ^ (M - k') = a) ↔
        q * 2 ^ (k' - k) ≤ v / 2 ^ (M - k') ∧ v / 2 ^ (M - k') < (q + 1) * 2 ^ (k' - k) :=
      ⟨fun ⟨_, h, he⟩ => he ▸ h, fun h => ⟨_, h, rfl⟩⟩
    rw [hiff, ← div_eq_iff_bounds (Nat.pow_pos (by decide : 0 < 2)), Nat.div_div_eq_div_mul,
      ← pow_add]
    have hexp : (M - k') + (k' - k) = M - k := by omega
    rw [hexp]

private lemma range_two_pow_biUnion_desc {k k' : ℕ} (hkk' : k ≤ k') :
    let F := fun q => Finset.Ico (q * 2 ^ (k' - k)) ((q + 1) * 2 ^ (k' - k))
    (Finset.range (2 ^ k) : Set ℕ).PairwiseDisjoint F ∧
    (Finset.range (2 ^ k)).biUnion F = Finset.range (2 ^ k') := by
  intro F
  have hs : 0 < 2 ^ (k' - k) := Nat.pos_of_ne_zero (by positivity)
  constructor
  · intro q₁ _ q₂ _ hne
    show Disjoint (F q₁) (F q₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [F, Finset.mem_Ico, ← div_eq_iff_bounds hs] at hx1 hx2
    exact hne (hx1.symm.trans hx2)
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, F, Finset.mem_Ico, ← div_eq_iff_bounds hs]
    constructor
    · rintro ⟨q, hq, hxq⟩
      have hdiv : (x / 2 ^ (k' - k)) * 2 ^ (k' - k) + x % 2 ^ (k' - k) = x :=
        Nat.div_add_mod' x (2 ^ (k' - k))
      have hmod : x % 2 ^ (k' - k) < 2 ^ (k' - k) := Nat.mod_lt x hs
      have hle : (q + 1) * 2 ^ (k' - k) ≤ 2 ^ k * 2 ^ (k' - k) := Nat.mul_le_mul_right _ hq
      have hpow : 2 ^ k * 2 ^ (k' - k) = 2 ^ k' := by
        rw [← pow_add, Nat.add_sub_of_le hkk']
      have h1 : (q + 1) * 2 ^ (k' - k) = q * 2 ^ (k' - k) + 2 ^ (k' - k) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hxq] at hdiv
      omega
    · intro hx
      refine ⟨x / 2 ^ (k' - k), ?_, rfl⟩
      by_contra hge
      push_neg at hge
      have hle : 2 ^ k * 2 ^ (k' - k) ≤ (x / 2 ^ (k' - k)) * 2 ^ (k' - k) :=
        Nat.mul_le_mul_right _ hge
      have hpow : 2 ^ k * 2 ^ (k' - k) = 2 ^ k' := by
        rw [← pow_add, Nat.add_sub_of_le hkk']
      have hdiv : (x / 2 ^ (k' - k)) * 2 ^ (k' - k) ≤ x := Nat.div_mul_le_self x _
      omega

private def IsAdmissible (I B : Finset ℕ) : Prop :=
  ∃ a₁ b₁ : ℕ, a₁ ≤ b₁ ∧ B = Finset.Icc a₁ b₁ ∧ B ⊆ I ∧ I.card ≤ 16 * B.card

private lemma IsAdmissible.nonempty {I B : Finset ℕ} (h : IsAdmissible I B) : B.Nonempty := by
  rcases h with ⟨a₁, b₁, hab, rfl, -, -⟩
  exact ⟨a₁, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩

private lemma leastPow2Ge8_bounds {N : ℕ} (hN : 1 ≤ N) :
    8 * N ≤ leastPow2Ge8 N ∧ leastPow2Ge8 N < 16 * N := by
  unfold leastPow2Ge8
  have h8 : 1 < 8 * N := by omega
  constructor
  · exact Nat.le_pow_clog (by decide : 1 < 2) (8 * N)
  · set d := Nat.clog 2 (8 * N)
    have hd_pos : 0 < d := Nat.clog_pos (by decide : 1 < 2) h8
    have hpred : 2 ^ d.pred < 8 * N := by
      by_contra hge
      have hle : 8 * N ≤ 2 ^ d.pred := Nat.le_of_not_lt hge
      have hclog : d ≤ d.pred := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle
      have hlt_pred : d.pred < d := Nat.pred_lt hd_pos.ne'
      omega
    have hd_eq : d = d.pred + 1 := (Nat.succ_pred_eq_of_pos hd_pos).symm
    rw [hd_eq, pow_succ]
    omega

private lemma isCovered_props {M u N : ℕ} (hu : u < 2 ^ M) (hcov : IsCovered M u N) :
    let d := Nat.clog 2 (8 * N)
    let k := M - d
    let q := u / 2 ^ (M - k)
    d ≤ M ∧ k ≤ M ∧ q < 2 ^ k ∧ u ∈ dyadicCell M k q ∧
    IsAdmissible (dyadicCell M k q) (Finset.Icc (u + 1) (u + N)) := by
  intro d k q
  rcases hcov with ⟨hN1, hpow_le, hsub⟩
  have hdM : d ≤ M := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have hkM : k ≤ M := Nat.sub_le M d
  have hMk : M - k = d := Nat.sub_sub_self hdM
  have hq_eq : q = u / leastPow2Ge8 N := by
    dsimp only [q, leastPow2Ge8, d]
    rw [hMk]
  have hq_lt : q < 2 ^ k := by
    dsimp only [q]
    by_contra hge
    push_neg at hge
    have h1 : 2 ^ k * 2 ^ (M - k) ≤ (u / 2 ^ (M - k)) * 2 ^ (M - k) :=
      Nat.mul_le_mul_right _ hge
    have h2 : 2 ^ k * 2 ^ (M - k) = 2 ^ M := by rw [← pow_add, Nat.add_sub_of_le hkM]
    have h3 : (u / 2 ^ (M - k)) * 2 ^ (M - k) ≤ u := Nat.div_mul_le_self u _
    omega
  refine ⟨hdM, hkM, hq_lt, mem_dyadicCell_self M k u, ?_⟩
  refine ⟨u + 1, u + N, by omega, rfl, ?_, ?_⟩
  · rw [hq_eq]
    exact hsub
  · rw [dyadicCell_card, hMk, Nat.card_Icc]
    have hcard : u + N + 1 - (u + 1) = N := by omega
    rw [hcard]
    exact (leastPow2Ge8_bounds hN1).2.le

private lemma norm_avg_sub_of_subset (f : ℕ → ℂ) (hf : ∀ v, ‖f v‖ ≤ 1)
    {B' B : Finset ℕ} (hsub : B' ⊆ B) (hB' : B'.Nonempty) :
    ‖((B.card : ℂ)⁻¹) * (∑ v ∈ B, f v) - ((B'.card : ℂ)⁻¹) * (∑ v ∈ B', f v)‖ ≤
      2 * (((B.card : ℝ) - (B'.card : ℝ)) / (B.card : ℝ)) := by
  have hcard_B'_pos : 0 < B'.card := Finset.Nonempty.card_pos hB'
  have hcard_le : B'.card ≤ B.card := Finset.card_le_card hsub
  have hB'_pos : (0 : ℝ) < (B'.card : ℝ) := Nat.cast_pos.mpr hcard_B'_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le hB'_pos (Nat.cast_le.mpr hcard_le)
  have hunion : B = B' ∪ (B \ B') := (Finset.union_sdiff_of_subset hsub).symm
  have hsum_split : ∑ v ∈ B, f v = (∑ v ∈ B', f v) + (∑ v ∈ B \ B', f v) := by
    conv_lhs => rw [hunion]
    exact Finset.sum_union Finset.disjoint_sdiff
  have halg : ((B.card : ℂ)⁻¹) * (∑ v ∈ B, f v) - ((B'.card : ℂ)⁻¹) * (∑ v ∈ B', f v) =
      (((B.card : ℂ)⁻¹ - (B'.card : ℂ)⁻¹) * (∑ v ∈ B', f v)) +
      (((B.card : ℂ)⁻¹) * (∑ v ∈ B \ B', f v)) := by
    rw [hsum_split]
    ring
  rw [halg]
  have hnorm_B' : ‖∑ v ∈ B', f v‖ ≤ (B'.card : ℝ) := by
    calc ‖∑ v ∈ B', f v‖ ≤ ∑ v ∈ B', ‖f v‖ := norm_sum_le B' f
      _ ≤ ∑ _v ∈ B', (1 : ℝ) := Finset.sum_le_sum (fun v _ => hf v)
      _ = (B'.card : ℝ) := by simp
  have hnorm_sdiff : ‖∑ v ∈ B \ B', f v‖ ≤ (B.card : ℝ) - (B'.card : ℝ) := by
    calc ‖∑ v ∈ B \ B', f v‖ ≤ ∑ v ∈ B \ B', ‖f v‖ := norm_sum_le (B \ B') f
      _ ≤ ∑ _v ∈ B \ B', (1 : ℝ) := Finset.sum_le_sum (fun v _ => hf v)
      _ = ((B \ B').card : ℝ) := by simp
      _ = (B.card : ℝ) - (B'.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub hcard_le]
  have hinv_diff : ‖(B.card : ℂ)⁻¹ - (B'.card : ℂ)⁻¹‖ = (B'.card : ℝ)⁻¹ - (B.card : ℝ)⁻¹ := by
    have hcast : (B.card : ℂ)⁻¹ - (B'.card : ℂ)⁻¹ =
        ((((B.card : ℝ)⁻¹ - (B'.card : ℝ)⁻¹) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hle_inv : (B.card : ℝ)⁻¹ ≤ (B'.card : ℝ)⁻¹ :=
      (inv_le_inv₀ hB_pos hB'_pos).mpr (Nat.cast_le.mpr hcard_le)
    rw [abs_of_nonpos (by linarith)]
    ring
  have hinv_B : ‖(B.card : ℂ)⁻¹‖ = (B.card : ℝ)⁻¹ := by
    have hcast : (B.card : ℂ)⁻¹ = (((B.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hterm1 : ‖((B.card : ℂ)⁻¹ - (B'.card : ℂ)⁻¹) * (∑ v ∈ B', f v)‖ ≤
      ((B.card : ℝ) - (B'.card : ℝ)) / (B.card : ℝ) := by
    rw [norm_mul, hinv_diff]
    have hnn : 0 ≤ (B'.card : ℝ)⁻¹ - (B.card : ℝ)⁻¹ := by
      have hle_inv : (B.card : ℝ)⁻¹ ≤ (B'.card : ℝ)⁻¹ :=
        (inv_le_inv₀ hB_pos hB'_pos).mpr (Nat.cast_le.mpr hcard_le)
      linarith
    calc ((B'.card : ℝ)⁻¹ - (B.card : ℝ)⁻¹) * ‖∑ v ∈ B', f v‖
        ≤ ((B'.card : ℝ)⁻¹ - (B.card : ℝ)⁻¹) * (B'.card : ℝ) :=
          mul_le_mul_of_nonneg_left hnorm_B' hnn
      _ = 1 - (B'.card : ℝ) / (B.card : ℝ) := by
          rw [sub_mul, inv_mul_cancel₀ hB'_pos.ne', div_eq_inv_mul]
      _ = ((B.card : ℝ) - (B'.card : ℝ)) / (B.card : ℝ) := by
          rw [sub_div, div_self hB_pos.ne']
  have hterm2 : ‖((B.card : ℂ)⁻¹) * (∑ v ∈ B \ B', f v)‖ ≤
      ((B.card : ℝ) - (B'.card : ℝ)) / (B.card : ℝ) := by
    rw [norm_mul, hinv_B]
    calc (B.card : ℝ)⁻¹ * ‖∑ v ∈ B \ B', f v‖
        ≤ (B.card : ℝ)⁻¹ * ((B.card : ℝ) - (B'.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hnorm_sdiff (by positivity)
      _ = ((B.card : ℝ) - (B'.card : ℝ)) / (B.card : ℝ) := by
          rw [div_eq_inv_mul]
  calc ‖(((B.card : ℂ)⁻¹ - (B'.card : ℂ)⁻¹) * (∑ v ∈ B', f v)) +
        (((B.card : ℂ)⁻¹) * (∑ v ∈ B \ B', f v))‖
      ≤ ‖((B.card : ℂ)⁻¹ - (B'.card : ℂ)⁻¹) * (∑ v ∈ B', f v)‖ +
        ‖((B.card : ℂ)⁻¹) * (∑ v ∈ B \ B', f v)‖ := norm_add_le _ _
    _ ≤ 2 * (((B.card : ℝ) - (B'.card : ℝ)) / (B.card : ℝ)) := by linarith

/-! ### 3. Cutoff Densities, Approximations, and Entropy Estimate `(E)` -/

private noncomputable def δ_cut (r : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (r + 1)

private lemma δ_cut_pos (r : ℕ) : 0 < δ_cut r := by
  unfold δ_cut; positivity

private lemma δ_cut_le_half (r : ℕ) : δ_cut r ≤ 1 / 2 := by
  unfold δ_cut
  rw [pow_succ']
  have h1 : ((2 : ℝ)⁻¹) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma one_div_δ_cut (r : ℕ) : 1 / δ_cut r = (2 : ℝ) ^ (r + 1) := by
  unfold δ_cut
  rw [inv_pow, one_div, inv_inv]

private lemma log_one_div_δ_cut_pos (r : ℕ) : 0 < Real.log (1 / δ_cut r) := by
  rw [one_div_δ_cut]
  apply Real.log_pos
  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (r + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

private lemma log_one_div_δ_cut_succ_le (r : ℕ) :
    1 + Real.log (1 / δ_cut (r + 1)) ≤ 2 * (1 + Real.log (1 / δ_cut r)) := by
  rw [one_div_δ_cut, one_div_δ_cut, Real.log_pow, Real.log_pow]
  push_cast
  have hlog2 : Real.log 2 ≤ 1 := log_two_le_one
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_half
  have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith

private def activeLabels {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) : Finset ℕ :=
  ((Finset.range (2 ^ M)).filter (fun v => sys.birthLevel r v ≤ M)).image (sys.label r)

private noncomputable def dens {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k q p : ℕ) : ℝ :=
  (((dyadicCell M k q).card : ℝ)⁻¹) *
    ∑ v ∈ (dyadicCell M k q).filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v

private noncomputable def l1Dist {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) (n₁ n₂ : ℕ × ℕ) : ℝ :=
  ∑ p ∈ activeLabels sys r, |dens sys r n₂.1 n₂.2 p - dens sys r n₁.1 n₁.2 p|

private noncomputable def S_cut {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k q : ℕ) (B : Finset ℕ) (u : ℕ) (x : X) : ℂ :=
  ((B.card : ℂ)⁻¹) *
    ∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k), (b v : ℂ) * φ v u x

private noncomputable def H_approx {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k q u : ℕ) (x : X) : ℂ :=
  ∑ p ∈ activeLabels sys r, (dens sys r k q p : ℂ) * sys.rep r p u x

private lemma l1Dist_nonneg {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) (n₁ n₂ : ℕ × ℕ) :
    0 ≤ l1Dist sys r n₁ n₂ :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private lemma l1Dist_self {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) (n : ℕ × ℕ) :
    l1Dist sys r n n = 0 := by
  simp [l1Dist]

private lemma dens_nonneg {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k q p : ℕ) :
    0 ≤ dens sys r k q p := by
  unfold dens
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun v _ => sys.hb_nonneg v))

private lemma dens_le_one {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k q p : ℕ) :
    dens sys r k q p ≤ 1 := by
  unfold dens
  have hpos : (0 : ℝ) < ((dyadicCell M k q).card : ℝ) := dyadicCell_card_pos M k q
  have hsum : ∑ v ∈ (dyadicCell M k q).filter
      (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v ≤
      ((dyadicCell M k q).card : ℝ) := by
    calc ∑ v ∈ (dyadicCell M k q).filter
          (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v
        ≤ ∑ v ∈ dyadicCell M k q, b v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun v _ _ => sys.hb_nonneg v)
      _ ≤ ∑ _v ∈ dyadicCell M k q, (1 : ℝ) := Finset.sum_le_sum (fun v _ => sys.hb_le_one v)
      _ = ((dyadicCell M k q).card : ℝ) := by simp
  calc (((dyadicCell M k q).card : ℝ)⁻¹) *
        ∑ v ∈ (dyadicCell M k q).filter
          (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v
      ≤ (((dyadicCell M k q).card : ℝ)⁻¹) * ((dyadicCell M k q).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma label_mem_activeLabels {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r k q v : ℕ} (hk : k ≤ M) (hq : q < 2 ^ k)
    (hvI : v ∈ dyadicCell M k q) (hbl : sys.birthLevel r v ≤ k) :
    sys.label r v ∈ activeLabels sys r := by
  unfold activeLabels
  refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ?_, rfl⟩
  exact ⟨dyadicCell_subset_range hk hq hvI, le_trans hbl hk⟩

private lemma sum_dens_le_one {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r k q : ℕ} (hk : k ≤ M) (hq : q < 2 ^ k) :
    ∑ p ∈ activeLabels sys r, dens sys r k q p ≤ 1 := by
  unfold dens
  rw [← Finset.mul_sum]
  have hpos : (0 : ℝ) < ((dyadicCell M k q).card : ℝ) := dyadicCell_card_pos M k q
  set E := (dyadicCell M k q).filter (fun v => sys.birthLevel r v ≤ k)
  have hrew : ∑ p ∈ activeLabels sys r,
      ∑ v ∈ (dyadicCell M k q).filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v =
      ∑ p ∈ activeLabels sys r, ∑ v ∈ E.filter (fun v => sys.label r v = p), b v := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    congr 1
    ext v
    simp only [E, Finset.mem_filter, and_assoc]
  rw [hrew, Finset.sum_fiberwise_of_maps_to (fun v hv => by
    have hv' := Finset.mem_filter.mp hv
    exact label_mem_activeLabels sys hk hq hv'.1 hv'.2) b]
  have hsum : ∑ v ∈ E, b v ≤ ((dyadicCell M k q).card : ℝ) := by
    calc ∑ v ∈ E, b v ≤ ∑ v ∈ dyadicCell M k q, b v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun v _ _ => sys.hb_nonneg v)
      _ ≤ ∑ _v ∈ dyadicCell M k q, (1 : ℝ) := Finset.sum_le_sum (fun v _ => sys.hb_le_one v)
      _ = ((dyadicCell M k q).card : ℝ) := by simp
  calc (((dyadicCell M k q).card : ℝ)⁻¹) * ∑ v ∈ E, b v
      ≤ (((dyadicCell M k q).card : ℝ)⁻¹) * ((dyadicCell M k q).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

private lemma norm_b_mul_φ_le_one {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (v u : ℕ) (x : X) :
    ‖(b v : ℂ) * φ v u x‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sys.hb_nonneg v)]
  calc b v * ‖φ v u x‖ ≤ 1 * 1 :=
        mul_le_mul (sys.hb_le_one v) (sys.hφ_bound v u x) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma norm_S_cut_le_one {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k q : ℕ) (B : Finset ℕ) (u : ℕ) (x : X) :
    ‖S_cut sys r k q B u x‖ ≤ 1 := by
  unfold S_cut
  rcases eq_or_ne B.card 0 with h0 | hpos
  · simp [h0]
  · have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)
    have hinv : ‖(B.card : ℂ)⁻¹‖ = (B.card : ℝ)⁻¹ := by
      have hcast : (B.card : ℂ)⁻¹ = (((B.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, hinv]
    have hsum : ‖∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k), (b v : ℂ) * φ v u x‖ ≤
        (B.card : ℝ) := by
      calc ‖∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k), (b v : ℂ) * φ v u x‖
          ≤ ∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k), ‖(b v : ℂ) * φ v u x‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _v ∈ B.filter (fun v => sys.birthLevel r v ≤ k), (1 : ℝ) :=
            Finset.sum_le_sum (fun v _ => norm_b_mul_φ_le_one sys v u x)
        _ = ((B.filter (fun v => sys.birthLevel r v ≤ k)).card : ℝ) := by simp
        _ ≤ (B.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
    calc (B.card : ℝ)⁻¹ *
          ‖∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k), (b v : ℂ) * φ v u x‖
        ≤ (B.card : ℝ)⁻¹ * (B.card : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hBpos.ne'

private lemma norm_H_approx_le_one {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r k q : ℕ} (hk : k ≤ M) (hq : q < 2 ^ k)
    (u : ℕ) (x : X) : ‖H_approx sys r k q u x‖ ≤ 1 := by
  unfold H_approx
  calc ‖∑ p ∈ activeLabels sys r, (dens sys r k q p : ℂ) * sys.rep r p u x‖
      ≤ ∑ p ∈ activeLabels sys r, ‖(dens sys r k q p : ℂ) * sys.rep r p u x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ activeLabels sys r, dens sys r k q p := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dens_nonneg sys r k q p)]
        calc dens sys r k q p * ‖sys.rep r p u x‖
            ≤ dens sys r k q p * 1 :=
              mul_le_mul_of_nonneg_left (sys.hrep_bound r p u x) (dens_nonneg sys r k q p)
          _ = dens sys r k q p := mul_one _
    _ ≤ 1 := sum_dens_le_one sys hk hq

private lemma norm_H_approx_sub_le {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k₁ q₁ k₂ q₂ u : ℕ) (x : X) :
    ‖H_approx sys r k₂ q₂ u x - H_approx sys r k₁ q₁ u x‖ ≤ l1Dist sys r (k₁, q₁) (k₂, q₂) := by
  unfold H_approx l1Dist
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ p ∈ activeLabels sys r,
          ((dens sys r k₂ q₂ p : ℂ) * sys.rep r p u x -
           (dens sys r k₁ q₁ p : ℂ) * sys.rep r p u x)‖
      ≤ ∑ p ∈ activeLabels sys r,
          ‖(dens sys r k₂ q₂ p : ℂ) * sys.rep r p u x -
           (dens sys r k₁ q₁ p : ℂ) * sys.rep r p u x‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ activeLabels sys r, |dens sys r k₂ q₂ p - dens sys r k₁ q₁ p| := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        have hsub : (dens sys r k₂ q₂ p : ℂ) * sys.rep r p u x -
            (dens sys r k₁ q₁ p : ℂ) * sys.rep r p u x =
            (((dens sys r k₂ q₂ p - dens sys r k₁ q₁ p : ℝ) : ℂ)) * sys.rep r p u x := by
          push_cast; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |dens sys r k₂ q₂ p - dens sys r k₁ q₁ p| * ‖sys.rep r p u x‖
            ≤ |dens sys r k₂ q₂ p - dens sys r k₁ q₁ p| * 1 :=
              mul_le_mul_of_nonneg_left (sys.hrep_bound r p u x) (abs_nonneg _)
          _ = |dens sys r k₂ q₂ p - dens sys r k₁ q₁ p| := mul_one _

private lemma approx_rep_on_cell {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r k q v u : ℕ}
    (hk : k ≤ M) (hq : q < 2 ^ k) (hvI : v ∈ dyadicCell M k q)
    (hbl : sys.birthLevel r v ≤ k) (huI : u ∈ dyadicCell M k q) (x : X) :
    ‖φ v u x - sys.rep r (sys.label r v) u x‖ ≤ (δ_cut r) ^ a := by
  have hv_lt : v < 2 ^ M := dyadicCell_lt_two_pow hk hq hvI
  have hblM : sys.birthLevel r v ≤ M := le_trans hbl hk
  have hv_anc : v / 2 ^ (M - sys.birthLevel r v) = q / 2 ^ (k - sys.birthLevel r v) :=
    div_anc_of_mem_dyadicCell hbl hk hvI
  have hu_anc : u / 2 ^ (M - sys.birthLevel r v) = q / 2 ^ (k - sys.birthLevel r v) :=
    div_anc_of_mem_dyadicCell hbl hk huI
  have hu_birth : u ∈ dyadicCell M (sys.birthLevel r v) (v / 2 ^ (M - sys.birthLevel r v)) :=
    mem_dyadicCell_iff.mpr (hu_anc.trans hv_anc.symm)
  exact sys.approx_on_birth r v hv_lt hblM u hu_birth x

private lemma norm_S_cut_sub_rep_avg {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r k q : ℕ} {B : Finset ℕ} {u : ℕ}
    (hk : k ≤ M) (hq : q < 2 ^ k) (hBI : B ⊆ dyadicCell M k q) (hB : B.Nonempty)
    (huI : u ∈ dyadicCell M k q) (x : X) :
    ‖S_cut sys r k q B u x -
      ((B.card : ℂ)⁻¹) * ∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k),
        (b v : ℂ) * sys.rep r (sys.label r v) u x‖ ≤ (δ_cut r) ^ a := by
  unfold S_cut
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hB)
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hinv : ‖(B.card : ℂ)⁻¹‖ = (B.card : ℝ)⁻¹ := by
    have hcast : (B.card : ℂ)⁻¹ = (((B.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hinv]
  have hsum : ‖∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k),
      ((b v : ℂ) * φ v u x - (b v : ℂ) * sys.rep r (sys.label r v) u x)‖ ≤
      (B.card : ℝ) * (δ_cut r) ^ a := by
    calc ‖∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k),
            ((b v : ℂ) * φ v u x - (b v : ℂ) * sys.rep r (sys.label r v) u x)‖
        ≤ ∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k),
            ‖(b v : ℂ) * φ v u x - (b v : ℂ) * sys.rep r (sys.label r v) u x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _v ∈ B.filter (fun v => sys.birthLevel r v ≤ k), (δ_cut r) ^ a := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          have hv' := Finset.mem_filter.mp hv
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sys.hb_nonneg v)]
          calc b v * ‖φ v u x - sys.rep r (sys.label r v) u x‖
              ≤ 1 * (δ_cut r) ^ a :=
                mul_le_mul (sys.hb_le_one v)
                  (approx_rep_on_cell sys hk hq (hBI hv'.1) hv'.2 huI x)
                  (norm_nonneg _) zero_le_one
            _ = (δ_cut r) ^ a := one_mul _
      _ = ((B.filter (fun v => sys.birthLevel r v ≤ k)).card : ℝ) * (δ_cut r) ^ a := by
          simp
      _ ≤ (B.card : ℝ) * (δ_cut r) ^ a :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
            (Real.rpow_nonneg (δ_cut_pos r).le a)
  calc (B.card : ℝ)⁻¹ *
        ‖∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k),
          ((b v : ℂ) * φ v u x - (b v : ℂ) * sys.rep r (sys.label r v) u x)‖
      ≤ (B.card : ℝ)⁻¹ * ((B.card : ℝ) * (δ_cut r) ^ a) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (δ_cut r) ^ a := by rw [← mul_assoc, inv_mul_cancel₀ hBpos.ne', one_mul]

private lemma rep_avg_self_eq_H_approx {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r k q : ℕ} (hk : k ≤ M) (hq : q < 2 ^ k)
    (u : ℕ) (x : X) :
    (((dyadicCell M k q).card : ℂ)⁻¹) *
      ∑ v ∈ (dyadicCell M k q).filter (fun v => sys.birthLevel r v ≤ k),
        (b v : ℂ) * sys.rep r (sys.label r v) u x =
    H_approx sys r k q u x := by
  unfold H_approx dens
  set I := dyadicCell M k q
  set E := I.filter (fun v => sys.birthLevel r v ≤ k)
  rw [← Finset.sum_fiberwise_of_maps_to (t := activeLabels sys r) (g := sys.label r)
    (fun v hv => by
      have hv' := Finset.mem_filter.mp hv
      exact label_mem_activeLabels sys hk hq hv'.1 hv'.2)
    (fun v => (b v : ℂ) * sys.rep r (sys.label r v) u x)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have hfilt : E.filter (fun v => sys.label r v = p) =
      I.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p) := by
    ext v; simp only [E, Finset.mem_filter, and_assoc]
  rw [hfilt]
  have hsum : ∑ v ∈ I.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p),
      (b v : ℂ) * sys.rep r (sys.label r v) u x =
      (∑ v ∈ I.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), (b v : ℂ)) *
        sys.rep r p u x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [(Finset.mem_filter.mp hv).2.2]
  rw [hsum]
  push_cast
  ring

private lemma norm_S_cut_self_sub_H_approx {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r k q u : ℕ}
    (hk : k ≤ M) (hq : q < 2 ^ k) (huI : u ∈ dyadicCell M k q) (x : X) :
    ‖S_cut sys r k q (dyadicCell M k q) u x - H_approx sys r k q u x‖ ≤ (δ_cut r) ^ a := by
  rw [← rep_avg_self_eq_H_approx sys hk hq u x]
  exact norm_S_cut_sub_rep_avg sys hk hq (Finset.Subset.refl _) ⟨u, huI⟩ huI x

private lemma exists_birth_node {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r p : ℕ} (hp : p ∈ activeLabels sys r) :
    ∃ k_p q_p : ℕ, k_p ≤ M ∧ q_p < 2 ^ k_p ∧ δ_cut r ≤ dens sys r k_p q_p p ∧
      ((dyadicCell M k_p q_p).card : ℝ) * dens sys r k_p q_p p =
        ∑ v ∈ (Finset.range (2 ^ M)).filter (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p),
          b v ∧
      (∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
        sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p) := by
  rcases Finset.mem_image.mp hp with ⟨v₀, hv₀_filt, hv₀_lbl⟩
  rcases Finset.mem_filter.mp hv₀_filt with ⟨hv₀_range, hv₀_bl⟩
  have hv₀_lt : v₀ < 2 ^ M := Finset.mem_range.mp hv₀_range
  set k_p := sys.birthLevel r v₀
  set q_p := v₀ / 2 ^ (M - k_p)
  have hqp_lt : q_p < 2 ^ k_p := by
    by_contra hge
    push_neg at hge
    have h1 : 2 ^ k_p * 2 ^ (M - k_p) ≤ q_p * 2 ^ (M - k_p) := Nat.mul_le_mul_right _ hge
    have h2 : 2 ^ k_p * 2 ^ (M - k_p) = 2 ^ M := by rw [← pow_add, Nat.add_sub_of_le hv₀_bl]
    have h3 : q_p * 2 ^ (M - k_p) ≤ v₀ := Nat.div_mul_le_self v₀ _
    omega
  have huniq : ∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
      sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p := by
    intro v hv_lt hv_bl hv_lbl
    have hun := sys.birth_node_unique r v v₀ hv_lt hv₀_lt hv_bl hv₀_bl (hv_lbl.trans hv₀_lbl.symm)
    refine ⟨hun.1, mem_dyadicCell_iff.mpr ?_⟩
    change v / 2 ^ (M - sys.birthLevel r v₀) = q_p
    rw [← hun.1]
    exact hun.2
  have hfilt_bw : (dyadicCell M k_p q_p).filter
      (fun w => sys.birthLevel r w ≤ k_p ∧ sys.label r w = p) =
      (dyadicCell M k_p q_p).filter
      (fun w => sys.birthLevel r w = k_p ∧ sys.label r w = sys.label r v₀) := by
    ext w
    simp only [Finset.mem_filter, hv₀_lbl]
    constructor
    · rintro ⟨hwI, hw_le, hw_lbl⟩
      have hw_lt : w < 2 ^ M := dyadicCell_lt_two_pow hv₀_bl hqp_lt hwI
      exact ⟨hwI, (huniq w hw_lt (le_trans hw_le hv₀_bl) hw_lbl).1, hw_lbl⟩
    · rintro ⟨hwI, hw_eq, hw_lbl⟩
      exact ⟨hwI, hw_eq.le, hw_lbl⟩
  have hfilt_all : (dyadicCell M k_p q_p).filter
      (fun w => sys.birthLevel r w ≤ k_p ∧ sys.label r w = p) =
      (Finset.range (2 ^ M)).filter
      (fun w => sys.birthLevel r w ≤ M ∧ sys.label r w = p) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hwI, hw_le, hw_lbl⟩
      exact ⟨dyadicCell_lt_two_pow hv₀_bl hqp_lt hwI, le_trans hw_le hv₀_bl, hw_lbl⟩
    · rintro ⟨hw_lt, hw_bl, hw_lbl⟩
      have hu := huniq w hw_lt hw_bl hw_lbl
      exact ⟨hu.2, hu.1.le, hw_lbl⟩
  have hcard_pos : (0 : ℝ) < ((dyadicCell M k_p q_p).card : ℝ) := dyadicCell_card_pos M k_p q_p
  have hcard_mul : ((dyadicCell M k_p q_p).card : ℝ) * dens sys r k_p q_p p =
      ∑ v ∈ (Finset.range (2 ^ M)).filter (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p),
        b v := by
    unfold dens
    rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul, hfilt_all]
  have hbw := sys.birth_weight r v₀ hv₀_lt hv₀_bl
  change δ_cut r * (2 ^ (M - k_p) : ℝ) ≤ _ at hbw
  rw [← hfilt_bw] at hbw
  have hdens_ge : δ_cut r ≤ dens sys r k_p q_p p := by
    unfold dens
    rw [dyadicCell_card]
    have hp2 : (0 : ℝ) < (2 ^ (M - k_p) : ℝ) := by positivity
    calc δ_cut r = ((2 ^ (M - k_p) : ℝ)⁻¹) * (δ_cut r * (2 ^ (M - k_p) : ℝ)) := by
          rw [mul_comm (δ_cut r), ← mul_assoc, inv_mul_cancel₀ hp2.ne', one_mul]
      _ ≤ (((2 ^ (M - k_p) : ℕ) : ℝ)⁻¹) *
          ∑ w ∈ (dyadicCell M k_p q_p).filter
            (fun w => sys.birthLevel r w ≤ k_p ∧ sys.label r w = p), b w := by
          push_cast
          exact mul_le_mul_of_nonneg_left hbw (by positivity)
  exact ⟨k_p, q_p, hv₀_bl, hqp_lt, hdens_ge, hcard_mul, huniq⟩

/-! #### Tree edge summation and structural recursion -/

private noncomputable def subTreeEdgeSum (sel : ℕ → ℕ → Bool) (f : ℕ × ℕ → ℕ × ℕ → ℝ) (M : ℕ) :
    ℕ → ℕ → ℕ × ℕ → ℝ
  | 0, q, anc => f anc (M, q)
  | rem + 1, q, anc =>
    let k := M - (rem + 1)
    if sel k q then
      f anc (k, q) +
        subTreeEdgeSum sel f M rem (2 * q) (k, q) +
        subTreeEdgeSum sel f M rem (2 * q + 1) (k, q)
    else
      subTreeEdgeSum sel f M rem (2 * q) anc +
      subTreeEdgeSum sel f M rem (2 * q + 1) anc

private noncomputable def treeEdgeSum (sel : ℕ → ℕ → Bool) (f : ℕ × ℕ → ℕ × ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | rem + 1 =>
    subTreeEdgeSum sel f (rem + 1) rem 0 (0, 0) +
    subTreeEdgeSum sel f (rem + 1) rem 1 (0, 0)

private lemma subTreeEdgeSum_add (sel : ℕ → ℕ → Bool) (f₁ f₂ : ℕ × ℕ → ℕ × ℕ → ℝ) (M : ℕ) :
    ∀ rem q anc,
      subTreeEdgeSum sel (fun a b => f₁ a b + f₂ a b) M rem q anc =
        subTreeEdgeSum sel f₁ M rem q anc + subTreeEdgeSum sel f₂ M rem q anc
  | 0, q, anc => rfl
  | rem + 1, q, anc => by
    dsimp only [subTreeEdgeSum]
    split_ifs
    · rw [subTreeEdgeSum_add sel f₁ f₂ M rem (2 * q),
          subTreeEdgeSum_add sel f₁ f₂ M rem (2 * q + 1)]
      ring
    · rw [subTreeEdgeSum_add sel f₁ f₂ M rem (2 * q),
          subTreeEdgeSum_add sel f₁ f₂ M rem (2 * q + 1)]
      ring

private lemma treeEdgeSum_add (sel : ℕ → ℕ → Bool) (f₁ f₂ : ℕ × ℕ → ℕ × ℕ → ℝ) (M : ℕ) :
    treeEdgeSum sel (fun a b => f₁ a b + f₂ a b) M =
      treeEdgeSum sel f₁ M + treeEdgeSum sel f₂ M := by
  cases M with
  | zero => simp [treeEdgeSum]
  | succ rem =>
    dsimp only [treeEdgeSum]
    rw [subTreeEdgeSum_add, subTreeEdgeSum_add]
    ring

private lemma subTreeEdgeSum_const_mul (sel : ℕ → ℕ → Bool) (c : ℝ) (f : ℕ × ℕ → ℕ × ℕ → ℝ)
    (M : ℕ) : ∀ rem q anc,
      subTreeEdgeSum sel (fun a b => c * f a b) M rem q anc =
        c * subTreeEdgeSum sel f M rem q anc
  | 0, q, anc => rfl
  | rem + 1, q, anc => by
    dsimp only [subTreeEdgeSum]
    split_ifs
    · rw [subTreeEdgeSum_const_mul sel c f M rem (2 * q),
          subTreeEdgeSum_const_mul sel c f M rem (2 * q + 1)]
      ring
    · rw [subTreeEdgeSum_const_mul sel c f M rem (2 * q),
          subTreeEdgeSum_const_mul sel c f M rem (2 * q + 1)]
      ring

private lemma treeEdgeSum_const_mul (sel : ℕ → ℕ → Bool) (c : ℝ) (f : ℕ × ℕ → ℕ × ℕ → ℝ) (M : ℕ) :
    treeEdgeSum sel (fun a b => c * f a b) M = c * treeEdgeSum sel f M := by
  cases M with
  | zero => simp [treeEdgeSum]
  | succ rem =>
    dsimp only [treeEdgeSum]
    rw [subTreeEdgeSum_const_mul, subTreeEdgeSum_const_mul]
    ring

private lemma treeEdgeSum_finset_sum {ι : Type*} (s : Finset ι) (sel : ℕ → ℕ → Bool)
    (g : ι → ℕ × ℕ → ℕ × ℕ → ℝ) (M : ℕ) :
    treeEdgeSum sel (fun a b => ∑ i ∈ s, g i a b) M =
      ∑ i ∈ s, treeEdgeSum sel (g i) M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    cases M <;> simp [treeEdgeSum]
    have h0 : ∀ M' rem q anc, subTreeEdgeSum sel (fun _ _ => (0 : ℝ)) M' rem q anc = 0 := by
      intro M' rem
      induction rem with
      | zero => intros; rfl
      | succ rem ih =>
        intros
        dsimp only [subTreeEdgeSum]
        split_ifs <;> simp [ih]
    simp [h0]
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [treeEdgeSum_add, ih]

private lemma subTreeEdgeSum_nonneg (sel : ℕ → ℕ → Bool) (f : ℕ × ℕ → ℕ × ℕ → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) (M : ℕ) :
    ∀ rem q anc, 0 ≤ subTreeEdgeSum sel f M rem q anc
  | 0, q, anc => hf anc (M, q)
  | rem + 1, q, anc => by
    dsimp only [subTreeEdgeSum]
    split_ifs
    · exact add_nonneg (add_nonneg (hf _ _)
        (subTreeEdgeSum_nonneg sel f hf M rem (2 * q) _))
        (subTreeEdgeSum_nonneg sel f hf M rem (2 * q + 1) _)
    · exact add_nonneg
        (subTreeEdgeSum_nonneg sel f hf M rem (2 * q) _)
        (subTreeEdgeSum_nonneg sel f hf M rem (2 * q + 1) _)

private lemma treeEdgeSum_nonneg (sel : ℕ → ℕ → Bool) (f : ℕ × ℕ → ℕ × ℕ → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) (M : ℕ) : 0 ≤ treeEdgeSum sel f M := by
  cases M with
  | zero => simp [treeEdgeSum]
  | succ rem =>
    exact add_nonneg (subTreeEdgeSum_nonneg sel f hf _ _ _ _)
      (subTreeEdgeSum_nonneg sel f hf _ _ _ _)

private lemma subTreeEdgeSum_mono (sel : ℕ → ℕ → Bool) (f₁ f₂ : ℕ × ℕ → ℕ × ℕ → ℝ) (M : ℕ)
    (hle : ∀ anc J, anc.1 < J.1 → J.1 ≤ M → anc.2 < 2 ^ anc.1 → J.2 < 2 ^ J.1 →
      dyadicCell M J.1 J.2 ⊆ dyadicCell M anc.1 anc.2 → f₁ anc J ≤ f₂ anc J) :
    ∀ rem q anc, rem < M → q < 2 ^ (M - rem) → anc.1 < M - rem → anc.2 < 2 ^ anc.1 →
      dyadicCell M (M - rem) q ⊆ dyadicCell M anc.1 anc.2 →
        subTreeEdgeSum sel f₁ M rem q anc ≤ subTreeEdgeSum sel f₂ M rem q anc
  | 0, q, anc, _, hq, hanc_k, hanc_q, hsub => by
    simp only [Nat.sub_zero] at hq hanc_k hsub
    exact hle anc (M, q) hanc_k le_rfl hanc_q hq hsub
  | rem + 1, q, anc, hrem, hq, hanc_k, hanc_q, hsub => by
    set k := M - (rem + 1)
    have hk_lt : k < M := by omega
    have hMrem : M - rem = k + 1 := by omega
    have h2q : 2 * q < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
    have h2q1 : 2 * q + 1 < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
    have hsplit := (dyadicCell_split (q := q) hk_lt).2
    have hsubL : dyadicCell M (M - rem) (2 * q) ⊆ dyadicCell M k q := by
      rw [hMrem, ← hsplit]; exact Finset.subset_union_left
    have hsubR : dyadicCell M (M - rem) (2 * q + 1) ⊆ dyadicCell M k q := by
      rw [hMrem, ← hsplit]; exact Finset.subset_union_right
    dsimp only [subTreeEdgeSum]
    split_ifs
    · have hf_edge : f₁ anc (k, q) ≤ f₂ anc (k, q) :=
        hle anc (k, q) hanc_k hk_lt.le hanc_q hq hsub
      have ihL := subTreeEdgeSum_mono sel f₁ f₂ M hle rem (2 * q) (k, q)
        (by omega) h2q (by omega) hq hsubL
      have ihR := subTreeEdgeSum_mono sel f₁ f₂ M hle rem (2 * q + 1) (k, q)
        (by omega) h2q1 (by omega) hq hsubR
      linarith
    · have ihL := subTreeEdgeSum_mono sel f₁ f₂ M hle rem (2 * q) anc
        (by omega) h2q (by omega) hanc_q (Finset.Subset.trans hsubL hsub)
      have ihR := subTreeEdgeSum_mono sel f₁ f₂ M hle rem (2 * q + 1) anc
        (by omega) h2q1 (by omega) hanc_q (Finset.Subset.trans hsubR hsub)
      linarith

private lemma treeEdgeSum_mono (sel : ℕ → ℕ → Bool) (f₁ f₂ : ℕ × ℕ → ℕ × ℕ → ℝ) (M : ℕ)
    (hle : ∀ anc J, anc.1 < J.1 → J.1 ≤ M → anc.2 < 2 ^ anc.1 → J.2 < 2 ^ J.1 →
      dyadicCell M J.1 J.2 ⊆ dyadicCell M anc.1 anc.2 → f₁ anc J ≤ f₂ anc J) :
    treeEdgeSum sel f₁ M ≤ treeEdgeSum sel f₂ M := by
  cases M with
  | zero => simp [treeEdgeSum]
  | succ rem =>
    dsimp only [treeEdgeSum]
    have hMrem : rem + 1 - rem = 1 := by omega
    have hsub0 : dyadicCell (rem + 1) (rem + 1 - rem) 0 ⊆ dyadicCell (rem + 1) 0 0 := by
      rw [hMrem]
      exact dyadicCell_subset_of_le (Nat.zero_le 1) (by omega)
    have hsub1 : dyadicCell (rem + 1) (rem + 1 - rem) 1 ⊆ dyadicCell (rem + 1) 0 0 := by
      rw [hMrem]
      exact dyadicCell_subset_of_le (Nat.zero_le 1) (by omega)
    have h0 := subTreeEdgeSum_mono sel f₁ f₂ (rem + 1) hle rem 0 (0, 0)
      (by omega) (by rw [hMrem]; norm_num) (by omega) (by norm_num) hsub0
    have h1 := subTreeEdgeSum_mono sel f₁ f₂ (rem + 1) hle rem 1 (0, 0)
      (by omega) (by rw [hMrem]; norm_num) (by omega) (by norm_num) hsub1
    linarith

/-! #### Telescoping of new and old coordinates in `(E)` -/

private noncomputable def newCoordWeight {M : ℕ} (b : ℕ → ℝ) (bl : ℕ → ℕ)
    (anc J : ℕ × ℕ) : ℝ :=
  ∑ v ∈ (dyadicCell M J.1 J.2).filter (fun v => anc.1 < bl v ∧ bl v ≤ J.1), b v

private lemma subTree_newCoord_telescope {M : ℕ} (sel : ℕ → ℕ → Bool) (b : ℕ → ℝ) (bl : ℕ → ℕ) :
    ∀ rem q anc, rem < M → anc.1 < M - rem →
      subTreeEdgeSum sel (newCoordWeight (M := M) b bl) M rem q anc =
        ∑ v ∈ (dyadicCell M (M - rem) q).filter (fun v => anc.1 < bl v ∧ bl v ≤ M), b v
  | 0, q, anc, _, _ => by
    simp [subTreeEdgeSum, newCoordWeight]
  | rem + 1, q, anc, hrem, hanc => by
    set k := M - (rem + 1)
    have hk_lt : k < M := by omega
    have hMrem : M - rem = k + 1 := by omega
    rcases dyadicCell_split (q := q) hk_lt with ⟨hdisj, hunion⟩
    have hsplit_sum : ∀ a₀ : ℕ,
        (∑ v ∈ (dyadicCell M (k + 1) (2 * q)).filter (fun v => a₀ < bl v ∧ bl v ≤ M), b v) +
        (∑ v ∈ (dyadicCell M (k + 1) (2 * q + 1)).filter (fun v => a₀ < bl v ∧ bl v ≤ M), b v) =
        ∑ v ∈ (dyadicCell M k q).filter (fun v => a₀ < bl v ∧ bl v ≤ M), b v := by
      intro a₀
      have hd : Disjoint
          ((dyadicCell M (k + 1) (2 * q)).filter (fun v => a₀ < bl v ∧ bl v ≤ M))
          ((dyadicCell M (k + 1) (2 * q + 1)).filter (fun v => a₀ < bl v ∧ bl v ≤ M)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
      rw [← Finset.sum_union hd]
      congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, ← or_and_right]
      rw [← Finset.mem_union, hunion]
    dsimp only [subTreeEdgeSum]
    split_ifs
    · rw [subTree_newCoord_telescope sel b bl rem (2 * q) (k, q) (by omega) (by omega),
          subTree_newCoord_telescope sel b bl rem (2 * q + 1) (k, q) (by omega) (by omega),
          hMrem, add_assoc, hsplit_sum k]
      unfold newCoordWeight
      dsimp only
      have hd2 : Disjoint
          ((dyadicCell M k q).filter (fun v => anc.1 < bl v ∧ bl v ≤ k))
          ((dyadicCell M k q).filter (fun v => k < bl v ∧ bl v ≤ M)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [Finset.mem_filter] at hv1 hv2
        omega
      rw [← Finset.sum_union hd2]
      congr 1
      ext v
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩)
        · exact ⟨hv, h1, le_trans h2 hk_lt.le⟩
        · exact ⟨hv, lt_trans hanc h1, h2⟩
      · rintro ⟨hv, h1, h2⟩
        rcases le_or_gt (bl v) k with hle | hgt
        · exact Or.inl ⟨hv, h1, hle⟩
        · exact Or.inr ⟨hv, hgt, h2⟩
    · rw [subTree_newCoord_telescope sel b bl rem (2 * q) anc (by omega) (by omega),
          subTree_newCoord_telescope sel b bl rem (2 * q + 1) anc (by omega) (by omega),
          hMrem, hsplit_sum anc.1]

private lemma tree_newCoord_bound {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (sel : ℕ → ℕ → Bool) (r : ℕ) :
    treeEdgeSum sel (newCoordWeight (M := M) b (sys.birthLevel r)) M ≤ (2 : ℝ) ^ M := by
  cases M with
  | zero =>
    simp [treeEdgeSum]
  | succ rem =>
    dsimp only [treeEdgeSum]
    rw [subTree_newCoord_telescope sel b (sys.birthLevel r) rem 0 (0, 0) (by omega) (by omega),
        subTree_newCoord_telescope sel b (sys.birthLevel r) rem 1 (0, 0) (by omega) (by omega)]
    have hMrem : rem + 1 - rem = 1 := by omega
    rw [hMrem]
    rcases dyadicCell_split (M := rem + 1) (k := 0) (q := 0) (by omega) with ⟨hdisj, hunion⟩
    simp only [mul_zero, zero_add] at hdisj hunion
    have hd : Disjoint
        ((dyadicCell (rem + 1) 1 0).filter
          (fun v => 0 < sys.birthLevel r v ∧ sys.birthLevel r v ≤ rem + 1))
        ((dyadicCell (rem + 1) 1 1).filter
          (fun v => 0 < sys.birthLevel r v ∧ sys.birthLevel r v ≤ rem + 1)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    rw [← Finset.sum_union hd]
    have hsub : (dyadicCell (rem + 1) 1 0).filter
          (fun v => 0 < sys.birthLevel r v ∧ sys.birthLevel r v ≤ rem + 1) ∪
        (dyadicCell (rem + 1) 1 1).filter
          (fun v => 0 < sys.birthLevel r v ∧ sys.birthLevel r v ≤ rem + 1) ⊆
        Finset.range (2 ^ (rem + 1)) := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · exact dyadicCell_subset_range (by omega) (by norm_num) (Finset.mem_filter.mp hv0).1
      · exact dyadicCell_subset_range (by omega) (by norm_num) (Finset.mem_filter.mp hv1).1
    calc ∑ v ∈ _, b v
        ≤ ∑ v ∈ Finset.range (2 ^ (rem + 1)), b v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => sys.hb_nonneg v)
      _ ≤ ∑ _v ∈ Finset.range (2 ^ (rem + 1)), (1 : ℝ) :=
          Finset.sum_le_sum (fun v _ => sys.hb_le_one v)
      _ = (2 : ℝ) ^ (rem + 1) := by simp

private noncomputable def oldCharge {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r p : ℕ) (anc J : ℕ × ℕ) : ℝ :=
  let x := dens sys r anc.1 anc.2 p
  let y := dens sys r J.1 J.2 p
  if 0 < x then
    ((dyadicCell M J.1 J.2).card : ℝ) * (y * Real.log y - y * Real.log x - y + x)
  else 0

private lemma oldCharge_nonneg {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r p : ℕ) (anc J : ℕ × ℕ) :
    0 ≤ oldCharge sys r p anc J := by
  unfold oldCharge
  dsimp only
  split_ifs with hx
  · exact mul_nonneg (by positivity) (kl_charge_nonneg hx (dens_nonneg sys r J.1 J.2 p))
  · exact le_rfl

private noncomputable def potentialT {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r p k q : ℕ) (x : ℝ) : ℝ :=
  (∑ w ∈ dyadicCell M k q, dens sys r M w p * Real.log (dens sys r M w p)) -
    ((dyadicCell M k q).card : ℝ) * (dens sys r k q p * Real.log x + dens sys r k q p - x)

private lemma dens_birth_props {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r p k_p q_p : ℕ}
    (huniq : ∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
      sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p) :
    (∀ k q, k ≤ M → q < 2 ^ k → k < k_p → dens sys r k q p = 0) ∧
    (∀ k q, k ≤ M → q < 2 ^ k → Disjoint (dyadicCell M k q) (dyadicCell M k_p q_p) →
      dens sys r k q p = 0) ∧
    (∀ k q, k_p ≤ k → k ≤ M → q < 2 ^ k →
      ((dyadicCell M k q).card : ℝ) * dens sys r k q p =
        ∑ v ∈ (dyadicCell M k q).filter (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p),
          b v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k q hk hq hlt
    unfold dens
    suffices hempty : (dyadicCell M k q).filter
        (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p) = ∅ by
      simp [hempty]
    ext v
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hvI hbl hlbl
    have hu := huniq v (dyadicCell_lt_two_pow hk hq hvI) (le_trans hbl hk) hlbl
    omega
  · intro k q hk hq hdisj
    unfold dens
    suffices hempty : (dyadicCell M k q).filter
        (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p) = ∅ by
      simp [hempty]
    ext v
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hvI hbl hlbl
    have hu := huniq v (dyadicCell_lt_two_pow hk hq hvI) (le_trans hbl hk) hlbl
    exact Finset.disjoint_left.mp hdisj hvI hu.2
  · intro k q hge hk hq
    unfold dens
    have hpos : (0 : ℝ) < ((dyadicCell M k q).card : ℝ) := dyadicCell_card_pos M k q
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hvI, hbl, hlbl⟩
      exact ⟨hvI, le_trans hbl hk, hlbl⟩
    · rintro ⟨hvI, hbl, hlbl⟩
      have hu := huniq v (dyadicCell_lt_two_pow hk hq hvI) hbl hlbl
      exact ⟨hvI, hu.1 ▸ hge, hlbl⟩

private lemma potentialT_split {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r p k_p q_p k q : ℕ}
    (huniq : ∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
      sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p)
    (hge : k_p ≤ k) (hk : k < M) (hq : q < 2 ^ k) (x : ℝ) :
    potentialT sys r p (k + 1) (2 * q) x + potentialT sys r p (k + 1) (2 * q + 1) x =
      potentialT sys r p k q x := by
  have hprops := (dens_birth_props sys huniq).2.2
  rcases dyadicCell_split (q := q) hk with ⟨hdisj, hunion⟩
  have h2q : 2 * q < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have h2q1 : 2 * q + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hleaf : (∑ w ∈ dyadicCell M (k + 1) (2 * q),
        dens sys r M w p * Real.log (dens sys r M w p)) +
      (∑ w ∈ dyadicCell M (k + 1) (2 * q + 1),
        dens sys r M w p * Real.log (dens sys r M w p)) =
      ∑ w ∈ dyadicCell M k q, dens sys r M w p * Real.log (dens sys r M w p) := by
    rw [← Finset.sum_union hdisj, hunion]
  have hcard : ((dyadicCell M (k + 1) (2 * q)).card : ℝ) +
      ((dyadicCell M (k + 1) (2 * q + 1)).card : ℝ) = ((dyadicCell M k q).card : ℝ) := by
    exact_mod_cast (Finset.card_union_of_disjoint hdisj).symm.trans (by rw [hunion])
  have hmass : ((dyadicCell M (k + 1) (2 * q)).card : ℝ) * dens sys r (k + 1) (2 * q) p +
      ((dyadicCell M (k + 1) (2 * q + 1)).card : ℝ) * dens sys r (k + 1) (2 * q + 1) p =
      ((dyadicCell M k q).card : ℝ) * dens sys r k q p := by
    rw [hprops (k + 1) (2 * q) (by omega) hk h2q,
        hprops (k + 1) (2 * q + 1) (by omega) hk h2q1,
        hprops k q hge hk.le hq]
    have hd : Disjoint
        ((dyadicCell M (k + 1) (2 * q)).filter
          (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p))
        ((dyadicCell M (k + 1) (2 * q + 1)).filter
          (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    rw [← Finset.sum_union hd]
    congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, ← or_and_right]
    rw [← Finset.mem_union, hunion]
  unfold potentialT
  have hlin :
      ((dyadicCell M (k + 1) (2 * q)).card : ℝ) *
        (dens sys r (k + 1) (2 * q) p * Real.log x + dens sys r (k + 1) (2 * q) p - x) +
      ((dyadicCell M (k + 1) (2 * q + 1)).card : ℝ) *
        (dens sys r (k + 1) (2 * q + 1) p * Real.log x + dens sys r (k + 1) (2 * q + 1) p - x) =
      (((dyadicCell M (k + 1) (2 * q)).card : ℝ) * dens sys r (k + 1) (2 * q) p +
       ((dyadicCell M (k + 1) (2 * q + 1)).card : ℝ) * dens sys r (k + 1) (2 * q + 1) p) *
        (Real.log x + 1) -
      (((dyadicCell M (k + 1) (2 * q)).card : ℝ) +
       ((dyadicCell M (k + 1) (2 * q + 1)).card : ℝ)) * x := by ring
  have hlin_k :
      ((dyadicCell M k q).card : ℝ) *
        (dens sys r k q p * Real.log x + dens sys r k q p - x) =
      (((dyadicCell M (k + 1) (2 * q)).card : ℝ) * dens sys r (k + 1) (2 * q) p +
       ((dyadicCell M (k + 1) (2 * q + 1)).card : ℝ) * dens sys r (k + 1) (2 * q + 1) p) *
        (Real.log x + 1) -
      (((dyadicCell M (k + 1) (2 * q)).card : ℝ) +
       ((dyadicCell M (k + 1) (2 * q + 1)).card : ℝ)) * x := by
    rw [hmass, hcard]; ring
  linarith [hleaf, hlin, hlin_k]

private lemma dens_zero_downward {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r p k_p q_p k₁ q₁ k₂ q₂ : ℕ}
    (huniq : ∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
      sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p)
    (hge : k_p ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ M) (hq₁ : q₁ < 2 ^ k₁) (hq₂ : q₂ < 2 ^ k₂)
    (hsub : dyadicCell M k₂ q₂ ⊆ dyadicCell M k₁ q₁) (hzero : dens sys r k₁ q₁ p = 0) :
    dens sys r k₂ q₂ p = 0 := by
  have hprops := (dens_birth_props sys huniq).2.2
  have h1 := hprops k₁ q₁ hge (le_trans hk12 hk2) hq₁
  rw [hzero, mul_zero] at h1
  have h2 := hprops k₂ q₂ (le_trans hge hk12) hk2 hq₂
  have hsub_filt : (dyadicCell M k₂ q₂).filter
      (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p) ⊆
      (dyadicCell M k₁ q₁).filter
      (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p) :=
    Finset.filter_subset_filter _ hsub
  have hle : ((dyadicCell M k₂ q₂).card : ℝ) * dens sys r k₂ q₂ p ≤ 0 := by
    rw [h2, h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_filt (fun v _ _ => sys.hb_nonneg v)
  have hnn : 0 ≤ dens sys r k₂ q₂ p := dens_nonneg sys r k₂ q₂ p
  have hpos : (0 : ℝ) < ((dyadicCell M k₂ q₂).card : ℝ) := dyadicCell_card_pos M k₂ q₂
  nlinarith

private lemma subTree_oldCharge_zero {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (sel : ℕ → ℕ → Bool) {r p k_p q_p : ℕ}
    (hk_p : k_p ≤ M)
    (huniq : ∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
      sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p) :
    ∀ rem q anc, rem < M → q < 2 ^ (M - rem) → anc.1 < M - rem → anc.2 < 2 ^ anc.1 →
      dyadicCell M (M - rem) q ⊆ dyadicCell M anc.1 anc.2 →
      ((k_p ≤ anc.1 ∧ dens sys r anc.1 anc.2 p = 0) ∨
        Disjoint (dyadicCell M (M - rem) q) (dyadicCell M k_p q_p)) →
      subTreeEdgeSum sel (oldCharge sys r p) M rem q anc = 0
  | 0, q, anc, hrem, hq, hanc_k, hanc_q, hsub, hcond => by
    have hprops := dens_birth_props sys huniq
    have hanc0 : dens sys r anc.1 anc.2 p = 0 := by
      rcases hcond with ⟨_, h0⟩ | hdisj
      · exact h0
      · rcases lt_or_ge anc.1 k_p with hlt | hge
        · exact hprops.1 anc.1 anc.2 (by omega) hanc_q hlt
        · refine hprops.2.1 anc.1 anc.2 (by omega) hanc_q ?_
          have hsub_anc := dyadicCell_subset_of_le hge (by omega : anc.1 ≤ M) (q₂ := anc.2)
          by_cases heq : anc.2 / 2 ^ (anc.1 - k_p) = q_p
          · rw [heq] at hsub_anc
            simp only [Nat.sub_zero] at hsub hdisj
            have hq_in : q ∈ dyadicCell M k_p q_p := hsub_anc (hsub (by simp [dyadicCell_leaf]))
            exact absurd hq_in (Finset.disjoint_left.mp hdisj (by simp [dyadicCell_leaf]))
          · exact Finset.disjoint_of_subset_left hsub_anc (dyadicCell_disjoint_of_ne heq)
    dsimp only [subTreeEdgeSum, oldCharge]
    rw [hanc0]
    simp
  | rem + 1, q, anc, hrem, hq, hanc_k, hanc_q, hsub, hcond => by
    set k := M - (rem + 1)
    have hk_lt : k < M := by omega
    have hMrem : M - rem = k + 1 := by omega
    have h2q : 2 * q < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
    have h2q1 : 2 * q + 1 < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
    have hsplit := (dyadicCell_split (q := q) hk_lt).2
    have hsubL : dyadicCell M (M - rem) (2 * q) ⊆ dyadicCell M k q := by
      rw [hMrem, ← hsplit]; exact Finset.subset_union_left
    have hsubR : dyadicCell M (M - rem) (2 * q + 1) ⊆ dyadicCell M k q := by
      rw [hMrem, ← hsplit]; exact Finset.subset_union_right
    have hprops := dens_birth_props sys huniq
    have hanc0 : dens sys r anc.1 anc.2 p = 0 := by
      rcases hcond with ⟨_, h0⟩ | hdisj
      · exact h0
      · rcases lt_or_ge anc.1 k_p with hlt | hge
        · exact hprops.1 anc.1 anc.2 (by omega) hanc_q hlt
        · refine hprops.2.1 anc.1 anc.2 (by omega) hanc_q ?_
          have hsub_anc := dyadicCell_subset_of_le hge (by omega : anc.1 ≤ M) (q₂ := anc.2)
          by_cases heq : anc.2 / 2 ^ (anc.1 - k_p) = q_p
          · rw [heq] at hsub_anc
            set u₀ := q * 2 ^ (M - k)
            have hu₀ : u₀ ∈ dyadicCell M k q := by
              simp only [dyadicCell, Finset.mem_Ico]
              have hs : 0 < 2 ^ (M - k) := Nat.pos_of_ne_zero (by positivity)
              have h1 : (q + 1) * 2 ^ (M - k) = q * 2 ^ (M - k) + 2 ^ (M - k) := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
            exact absurd (hsub_anc (hsub hu₀)) (Finset.disjoint_left.mp hdisj hu₀)
          · exact Finset.disjoint_of_subset_left hsub_anc (dyadicCell_disjoint_of_ne heq)
    dsimp only [subTreeEdgeSum]
    split_ifs
    · have hf0 : oldCharge sys r p anc (k, q) = 0 := by
        unfold oldCharge; dsimp only; rw [hanc0]; simp
      have hcondL : (k_p ≤ k ∧ dens sys r k q p = 0) ∨
          Disjoint (dyadicCell M (M - rem) (2 * q)) (dyadicCell M k_p q_p) := by
        rcases hcond with ⟨hge, h0⟩ | hdisj
        · exact Or.inl ⟨by omega,
            dens_zero_downward sys huniq hge hanc_k.le hk_lt.le hanc_q hq hsub h0⟩
        · exact Or.inr (Disjoint.mono_left hsubL hdisj)
      have hcondR : (k_p ≤ k ∧ dens sys r k q p = 0) ∨
          Disjoint (dyadicCell M (M - rem) (2 * q + 1)) (dyadicCell M k_p q_p) := by
        rcases hcond with ⟨hge, h0⟩ | hdisj
        · exact Or.inl ⟨by omega,
            dens_zero_downward sys huniq hge hanc_k.le hk_lt.le hanc_q hq hsub h0⟩
        · exact Or.inr (Disjoint.mono_left hsubR hdisj)
      rw [hf0,
          subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q) (k, q)
            (by omega) h2q (by omega) hq hsubL hcondL,
          subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q + 1) (k, q)
            (by omega) h2q1 (by omega) hq hsubR hcondR]
      ring
    · have hcondL : (k_p ≤ anc.1 ∧ dens sys r anc.1 anc.2 p = 0) ∨
          Disjoint (dyadicCell M (M - rem) (2 * q)) (dyadicCell M k_p q_p) := by
        rcases hcond with h1 | hdisj
        · exact Or.inl h1
        · exact Or.inr (Disjoint.mono_left hsubL hdisj)
      have hcondR : (k_p ≤ anc.1 ∧ dens sys r anc.1 anc.2 p = 0) ∨
          Disjoint (dyadicCell M (M - rem) (2 * q + 1)) (dyadicCell M k_p q_p) := by
        rcases hcond with h1 | hdisj
        · exact Or.inl h1
        · exact Or.inr (Disjoint.mono_left hsubR hdisj)
      rw [subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q) anc
            (by omega) h2q (by omega) hanc_q (Finset.Subset.trans hsubL hsub) hcondL,
          subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q + 1) anc
            (by omega) h2q1 (by omega) hanc_q (Finset.Subset.trans hsubR hsub) hcondR]
      ring

private lemma subTree_oldCharge_eq_potentialT {M : ℕ} {X : Type*} [MeasurableSpace X]
    {μX : Measure X} [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (sel : ℕ → ℕ → Bool) {r p k_p q_p : ℕ}
    (hk_p : k_p ≤ M)
    (huniq : ∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
      sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p) :
    ∀ rem q anc, rem < M → q < 2 ^ (M - rem) → anc.1 < M - rem → anc.2 < 2 ^ anc.1 →
      dyadicCell M (M - rem) q ⊆ dyadicCell M anc.1 anc.2 →
      k_p ≤ M - rem → 0 < dens sys r anc.1 anc.2 p →
      subTreeEdgeSum sel (oldCharge sys r p) M rem q anc =
        potentialT sys r p (M - rem) q (dens sys r anc.1 anc.2 p)
  | 0, q, anc, _, _, _, _, _, _, hdens_pos => by
    simp only [Nat.sub_zero]
    dsimp only [subTreeEdgeSum, oldCharge, potentialT]
    rw [if_pos hdens_pos, dyadicCell_leaf, Finset.sum_singleton, Finset.card_singleton]
    push_cast
    ring
  | rem + 1, q, anc, hrem, hq, hanc_k, hanc_q, hsub, hge, hdens_pos => by
    set k := M - (rem + 1)
    have hk_lt : k < M := by omega
    have hMrem : M - rem = k + 1 := by omega
    have h2q : 2 * q < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
    have h2q1 : 2 * q + 1 < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
    have hsplit := (dyadicCell_split (q := q) hk_lt).2
    have hsubL : dyadicCell M (M - rem) (2 * q) ⊆ dyadicCell M k q := by
      rw [hMrem, ← hsplit]; exact Finset.subset_union_left
    have hsubR : dyadicCell M (M - rem) (2 * q + 1) ⊆ dyadicCell M k q := by
      rw [hMrem, ← hsplit]; exact Finset.subset_union_right
    dsimp only [subTreeEdgeSum]
    split_ifs
    · rcases eq_or_lt_of_le (dens_nonneg sys r k q p) with hy0 | hy_pos
      · have hy : dens sys r k q p = 0 := hy0.symm
        rw [subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q) (k, q)
              (by omega) h2q (by omega) hq hsubL (Or.inl ⟨hge, hy⟩),
            subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q + 1) (k, q)
              (by omega) h2q1 (by omega) hq hsubR (Or.inl ⟨hge, hy⟩)]
        have hleaf0 : ∑ w ∈ dyadicCell M k q,
            dens sys r M w p * Real.log (dens sys r M w p) = 0 := by
          refine Finset.sum_eq_zero (fun w hw => ?_)
          have hw_lt : w < 2 ^ M := dyadicCell_lt_two_pow hk_lt.le hq hw
          have hw_sub : dyadicCell M M w ⊆ dyadicCell M k q := by
            rw [dyadicCell_leaf]; exact Finset.singleton_subset_iff.mpr hw
          have hdw := dens_zero_downward sys huniq hge hk_lt.le le_rfl hq hw_lt hw_sub hy
          rw [hdw, zero_mul]
        unfold oldCharge potentialT
        dsimp only
        rw [if_pos hdens_pos, hy, hleaf0]
        ring
      · rw [subTree_oldCharge_eq_potentialT sys sel hk_p huniq rem (2 * q) (k, q)
              (by omega) h2q (by omega) hq hsubL (by omega) hy_pos,
            subTree_oldCharge_eq_potentialT sys sel hk_p huniq rem (2 * q + 1) (k, q)
              (by omega) h2q1 (by omega) hq hsubR (by omega) hy_pos,
            hMrem, add_assoc, potentialT_split sys huniq hge hk_lt hq]
        unfold oldCharge potentialT
        dsimp only
        rw [if_pos hdens_pos]
        ring
    · rw [subTree_oldCharge_eq_potentialT sys sel hk_p huniq rem (2 * q) anc
            (by omega) h2q (by omega) hanc_q (Finset.Subset.trans hsubL hsub) (by omega) hdens_pos,
          subTree_oldCharge_eq_potentialT sys sel hk_p huniq rem (2 * q + 1) anc
            (by omega) h2q1 (by omega) hanc_q (Finset.Subset.trans hsubR hsub) (by omega) hdens_pos,
          hMrem, potentialT_split sys huniq hge hk_lt hq]

private lemma subTree_oldCharge_le_potentialT_below {M : ℕ} {X : Type*} [MeasurableSpace X]
    {μX : Measure X} [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (sel : ℕ → ℕ → Bool) {r p k_p q_p : ℕ}
    (hk_p : k_p ≤ M) {x_p : ℝ} (hxp : 0 < x_p)
    (huniq : ∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
      sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p) :
    ∀ rem q anc, rem < M → q < 2 ^ (M - rem) → anc.1 < M - rem → anc.2 < 2 ^ anc.1 →
      dyadicCell M (M - rem) q ⊆ dyadicCell M anc.1 anc.2 →
      k_p ≤ M - rem → dens sys r anc.1 anc.2 p = 0 →
      subTreeEdgeSum sel (oldCharge sys r p) M rem q anc ≤
        potentialT sys r p (M - rem) q x_p
  | 0, q, anc, _, _, _, _, _, _, hanc0 => by
    simp only [Nat.sub_zero]
    dsimp only [subTreeEdgeSum, oldCharge, potentialT]
    rw [hanc0, if_neg (lt_irrefl 0), dyadicCell_leaf, Finset.sum_singleton, Finset.card_singleton]
    push_cast
    have hnn := kl_charge_nonneg hxp (dens_nonneg sys r M q p)
    linarith
  | rem + 1, q, anc, hrem, hq, hanc_k, hanc_q, hsub, hge, hanc0 => by
    set k := M - (rem + 1)
    have hk_lt : k < M := by omega
    have hMrem : M - rem = k + 1 := by omega
    have h2q : 2 * q < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
    have h2q1 : 2 * q + 1 < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
    have hsplit := (dyadicCell_split (q := q) hk_lt).2
    have hsubL : dyadicCell M (M - rem) (2 * q) ⊆ dyadicCell M k q := by
      rw [hMrem, ← hsplit]; exact Finset.subset_union_left
    have hsubR : dyadicCell M (M - rem) (2 * q + 1) ⊆ dyadicCell M k q := by
      rw [hMrem, ← hsplit]; exact Finset.subset_union_right
    dsimp only [subTreeEdgeSum]
    split_ifs
    · have hf0 : oldCharge sys r p anc (k, q) = 0 := by
        unfold oldCharge; dsimp only; rw [hanc0]; simp
      rw [hf0, zero_add]
      rcases eq_or_lt_of_le (dens_nonneg sys r k q p) with hy0 | hy_pos
      · have hy : dens sys r k q p = 0 := hy0.symm
        rw [subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q) (k, q)
              (by omega) h2q (by omega) hq hsubL (Or.inl ⟨hge, hy⟩),
            subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q + 1) (k, q)
              (by omega) h2q1 (by omega) hq hsubR (Or.inl ⟨hge, hy⟩)]
        have hleaf0 : ∑ w ∈ dyadicCell M k q,
            dens sys r M w p * Real.log (dens sys r M w p) = 0 := by
          refine Finset.sum_eq_zero (fun w hw => ?_)
          have hw_lt : w < 2 ^ M := dyadicCell_lt_two_pow hk_lt.le hq hw
          have hw_sub : dyadicCell M M w ⊆ dyadicCell M k q := by
            rw [dyadicCell_leaf]; exact Finset.singleton_subset_iff.mpr hw
          have hdw := dens_zero_downward sys huniq hge hk_lt.le le_rfl hq hw_lt hw_sub hy
          rw [hdw, zero_mul]
        unfold potentialT
        rw [hy, hleaf0]
        have hpos : (0 : ℝ) < ((dyadicCell M k q).card : ℝ) := dyadicCell_card_pos M k q
        nlinarith
      · rw [subTree_oldCharge_eq_potentialT sys sel hk_p huniq rem (2 * q) (k, q)
              (by omega) h2q (by omega) hq hsubL (by omega) hy_pos,
            subTree_oldCharge_eq_potentialT sys sel hk_p huniq rem (2 * q + 1) (k, q)
              (by omega) h2q1 (by omega) hq hsubR (by omega) hy_pos,
            hMrem, potentialT_split sys huniq hge hk_lt hq]
        unfold potentialT
        have hkl := kl_charge_nonneg hxp hy_pos.le
        have hpos : (0 : ℝ) < ((dyadicCell M k q).card : ℝ) := dyadicCell_card_pos M k q
        have hmul : 0 ≤ ((dyadicCell M k q).card : ℝ) *
            (dens sys r k q p * Real.log (dens sys r k q p) -
             dens sys r k q p * Real.log x_p - dens sys r k q p + x_p) :=
          mul_nonneg hpos.le hkl
        linarith
    · have ihL := subTree_oldCharge_le_potentialT_below sys sel hk_p hxp huniq rem (2 * q) anc
        (by omega) h2q (by omega) hanc_q (Finset.Subset.trans hsubL hsub) (by omega) hanc0
      have ihR := subTree_oldCharge_le_potentialT_below sys sel hk_p hxp huniq rem (2 * q + 1) anc
        (by omega) h2q1 (by omega) hanc_q (Finset.Subset.trans hsubR hsub) (by omega) hanc0
      rw [← potentialT_split sys huniq hge hk_lt hq x_p, ← hMrem]
      linarith

private lemma subTree_oldCharge_le_potentialT_above {M : ℕ} {X : Type*} [MeasurableSpace X]
    {μX : Measure X} [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (sel : ℕ → ℕ → Bool) {r p k_p q_p : ℕ}
    (hk_p : k_p ≤ M) (hq_p : q_p < 2 ^ k_p) {x_p : ℝ} (hxp : 0 < x_p)
    (huniq : ∀ v < 2 ^ M, sys.birthLevel r v ≤ M → sys.label r v = p →
      sys.birthLevel r v = k_p ∧ v ∈ dyadicCell M k_p q_p) :
    ∀ rem q anc, rem < M → q < 2 ^ (M - rem) → anc.1 < M - rem → anc.2 < 2 ^ anc.1 →
      dyadicCell M (M - rem) q ⊆ dyadicCell M anc.1 anc.2 →
      M - rem ≤ k_p → dyadicCell M k_p q_p ⊆ dyadicCell M (M - rem) q →
      dens sys r anc.1 anc.2 p = 0 →
      subTreeEdgeSum sel (oldCharge sys r p) M rem q anc ≤
        potentialT sys r p k_p q_p x_p
  | 0, q, anc, hrem, hq, hanc_k, hanc_q, hsub, hle_kp, hkp_sub, hanc0 => by
    simp only [Nat.sub_zero] at hq hanc_k hsub hle_kp hkp_sub
    have hk_eq : k_p = M := le_antisymm hk_p hle_kp
    subst hk_eq
    have hq_eq : q_p = q := by
      rw [dyadicCell_leaf, dyadicCell_leaf, Finset.singleton_subset_iff, Finset.mem_singleton]
        at hkp_sub
      exact hkp_sub
    subst hq_eq
    simpa only [Nat.sub_zero] using
      subTree_oldCharge_le_potentialT_below sys sel le_rfl hxp huniq 0 q_p anc
        hrem hq hanc_k hanc_q hsub le_rfl hanc0
  | rem + 1, q, anc, hrem, hq, hanc_k, hanc_q, hsub, hle_kp, hkp_sub, hanc0 => by
    set k := M - (rem + 1)
    rcases eq_or_lt_of_le hle_kp with hk_eq | hk_lt_kp
    · have hq_eq : q_p = q := by
        rw [← hk_eq] at hkp_sub
        by_contra hne
        have hdisj := dyadicCell_disjoint_of_ne (M := M) (k := k) hne
        set u₀ := q_p * 2 ^ (M - k)
        have hu₀ : u₀ ∈ dyadicCell M k q_p := by
          simp only [dyadicCell, Finset.mem_Ico]
          have hs : 0 < 2 ^ (M - k) := Nat.pos_of_ne_zero (by positivity)
          have h1 : (q_p + 1) * 2 ^ (M - k) = q_p * 2 ^ (M - k) + 2 ^ (M - k) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        exact Finset.disjoint_left.mp hdisj hu₀ (hkp_sub hu₀)
      subst hk_eq hq_eq
      exact subTree_oldCharge_le_potentialT_below sys sel hk_p hxp huniq (rem + 1) q_p anc
        hrem hq hanc_k hanc_q hsub le_rfl hanc0
    · have hk_lt : k < M := lt_of_lt_of_le hk_lt_kp hk_p
      have hMrem : M - rem = k + 1 := by omega
      have h2q : 2 * q < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
      have h2q1 : 2 * q + 1 < 2 ^ (M - rem) := by rw [hMrem, pow_succ]; omega
      have hsplit := (dyadicCell_split (q := q) hk_lt).2
      have hsubL : dyadicCell M (M - rem) (2 * q) ⊆ dyadicCell M k q := by
        rw [hMrem, ← hsplit]; exact Finset.subset_union_left
      have hsubR : dyadicCell M (M - rem) (2 * q + 1) ⊆ dyadicCell M k q := by
        rw [hMrem, ← hsplit]; exact Finset.subset_union_right
      have hdens_k0 : dens sys r k q p = 0 :=
        (dens_birth_props sys huniq).1 k q hk_lt.le hq hk_lt_kp
      set q_child := q_p / 2 ^ (k_p - (k + 1))
      have hkp_in_child : dyadicCell M k_p q_p ⊆ dyadicCell M (k + 1) q_child :=
        dyadicCell_subset_of_le (by omega) hk_p
      have hq_child_div : q_child / 2 = q := by
        dsimp only [q_child]
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        have hexp : k_p - (k + 1) + 1 = k_p - k := by omega
        rw [hexp]
        set u₀ := q_p * 2 ^ (M - k_p)
        have hu₀ : u₀ ∈ dyadicCell M k_p q_p := by
          simp only [dyadicCell, Finset.mem_Ico]
          have hs : 0 < 2 ^ (M - k_p) := Nat.pos_of_ne_zero (by positivity)
          have h1 : (q_p + 1) * 2 ^ (M - k_p) = q_p * 2 ^ (M - k_p) + 2 ^ (M - k_p) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hu_div1 := mem_dyadicCell_iff.mp (hkp_sub hu₀)
        have hu_div2 := div_anc_of_mem_dyadicCell hk_lt_kp.le hk_p hu₀
        exact hu_div2.symm.trans hu_div1
      have hq_cases : q_child = 2 * q ∨ q_child = 2 * q + 1 := by
        have hdiv := Nat.div_add_mod q_child 2
        have hmod := Nat.mod_lt q_child (by decide : 0 < 2)
        omega
      let anc' := if sel k q then (k, q) else anc
      have hanc'_k : anc'.1 < M - rem := by
        dsimp only [anc']; split_ifs <;> omega
      have hanc'_q : anc'.2 < 2 ^ anc'.1 := by
        dsimp only [anc']; split_ifs; exact hq; exact hanc_q
      have hsubL' : dyadicCell M (M - rem) (2 * q) ⊆ dyadicCell M anc'.1 anc'.2 := by
        dsimp only [anc']; split_ifs
        · exact hsubL
        · exact Finset.Subset.trans hsubL hsub
      have hsubR' : dyadicCell M (M - rem) (2 * q + 1) ⊆ dyadicCell M anc'.1 anc'.2 := by
        dsimp only [anc']; split_ifs
        · exact hsubR
        · exact Finset.Subset.trans hsubR hsub
      have hanc'0 : dens sys r anc'.1 anc'.2 p = 0 := by
        dsimp only [anc']; split_ifs; exact hdens_k0; exact hanc0
      have hval : subTreeEdgeSum sel (oldCharge sys r p) M (rem + 1) q anc =
          subTreeEdgeSum sel (oldCharge sys r p) M rem (2 * q) anc' +
          subTreeEdgeSum sel (oldCharge sys r p) M rem (2 * q + 1) anc' := by
        dsimp only [subTreeEdgeSum, anc']
        split_ifs with hs
        · have hf0 : oldCharge sys r p anc (k, q) = 0 := by
            unfold oldCharge; dsimp only; rw [hanc0]; simp
          rw [hf0, zero_add]
        · rfl
      rw [hval]
      rcases hq_cases with hleft | hright
      · have hdisjR : Disjoint (dyadicCell M (M - rem) (2 * q + 1)) (dyadicCell M k_p q_p) := by
          rw [hMrem]
          refine Disjoint.mono_right hkp_in_child ?_
          rw [hleft]
          exact dyadicCell_disjoint_of_ne (by omega)
        rw [subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q + 1) anc'
              (by omega) h2q1 hanc'_k hanc'_q hsubR' (Or.inr hdisjR), add_zero]
        exact subTree_oldCharge_le_potentialT_above sys sel hk_p hq_p hxp huniq rem (2 * q) anc'
          (by omega) h2q hanc'_k hanc'_q hsubL' (by omega) (by rw [hMrem, ← hleft]; exact hkp_in_child)
          hanc'0
      · have hdisjL : Disjoint (dyadicCell M (M - rem) (2 * q)) (dyadicCell M k_p q_p) := by
          rw [hMrem]
          refine Disjoint.mono_right hkp_in_child ?_
          rw [hright]
          exact dyadicCell_disjoint_of_ne (by omega)
        rw [subTree_oldCharge_zero sys sel hk_p huniq rem (2 * q) anc'
              (by omega) h2q hanc'_k hanc'_q hsubL' (Or.inr hdisjL), zero_add]
        exact subTree_oldCharge_le_potentialT_above sys sel hk_p hq_p hxp huniq rem (2 * q + 1) anc'
          (by omega) h2q1 hanc'_k hanc'_q hsubR' (by omega)
          (by rw [hMrem, ← hright]; exact hkp_in_child) hanc'0

private lemma tree_oldCharge_bound_single {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (sel : ℕ → ℕ → Bool) {r p : ℕ}
    (hp : p ∈ activeLabels sys r) :
    treeEdgeSum sel (oldCharge sys r p) M ≤
      (∑ v ∈ (Finset.range (2 ^ M)).filter (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p),
        b v) * Real.log (1 / δ_cut r) := by
  rcases exists_birth_node sys hp with ⟨k_p, q_p, hk_p, hq_p, hdens_ge, hcard_mul, huniq⟩
  set x_p := dens sys r k_p q_p p
  have hxp_pos : 0 < x_p := lt_of_lt_of_le (δ_cut_pos r) hdens_ge
  have hpot_le : potentialT sys r p k_p q_p x_p ≤
      ((dyadicCell M k_p q_p).card : ℝ) * x_p * Real.log (1 / δ_cut r) := by
    unfold potentialT
    change (∑ w ∈ dyadicCell M k_p q_p, dens sys r M w p * Real.log (dens sys r M w p)) -
      ((dyadicCell M k_p q_p).card : ℝ) * (x_p * Real.log x_p + x_p - x_p) ≤ _
    have hleaf_np : ∑ w ∈ dyadicCell M k_p q_p,
        dens sys r M w p * Real.log (dens sys r M w p) ≤ 0 :=
      Finset.sum_nonpos (fun w _ => mul_log_nonpos (dens_nonneg sys r M w p) (dens_le_one sys r M w p))
    have hlog_inv : -Real.log x_p ≤ Real.log (1 / δ_cut r) := by
      have h1 : Real.log (1 / x_p) ≤ Real.log (1 / δ_cut r) := by
        apply Real.log_le_log (one_div_pos.mpr hxp_pos)
        exact one_div_le_one_div_of_le (δ_cut_pos r) hdens_ge
      rw [one_div, Real.log_inv] at h1
      exact h1
    have hcard_nn : (0 : ℝ) ≤ ((dyadicCell M k_p q_p).card : ℝ) * x_p :=
      mul_nonneg (by positivity) hxp_pos.le
    have hmul : ((dyadicCell M k_p q_p).card : ℝ) * x_p * (-Real.log x_p) ≤
        ((dyadicCell M k_p q_p).card : ℝ) * x_p * Real.log (1 / δ_cut r) :=
      mul_le_mul_of_nonneg_left hlog_inv hcard_nn
    linarith
  rw [← hcard_mul]
  cases M with
  | zero =>
    simp only [treeEdgeSum]
    exact mul_nonneg (mul_nonneg (by positivity) hxp_pos.le) (log_one_div_δ_cut_pos r).le
  | succ rem =>
    refine le_trans ?_ hpot_le
    dsimp only [treeEdgeSum]
    have hMrem : rem + 1 - rem = 1 := by omega
    have hsub0 : dyadicCell (rem + 1) (rem + 1 - rem) 0 ⊆ dyadicCell (rem + 1) 0 0 := by
      rw [hMrem]; exact dyadicCell_subset_of_le (Nat.zero_le 1) (by omega)
    have hsub1 : dyadicCell (rem + 1) (rem + 1 - rem) 1 ⊆ dyadicCell (rem + 1) 0 0 := by
      rw [hMrem]; exact dyadicCell_subset_of_le (Nat.zero_le 1) (by omega)
    rcases eq_or_lt_of_le (Nat.zero_le k_p) with hkp0 | hkp_pos
    · have hk0 : k_p = 0 := hkp0.symm
      subst hk0
      have hq0 : q_p = 0 := by simp at hq_p; exact hq_p
      subst hq0
      rw [subTree_oldCharge_eq_potentialT sys sel hk_p huniq rem 0 (0, 0)
            (by omega) (by rw [hMrem]; norm_num) (by omega) (by norm_num) hsub0 (by omega) hxp_pos,
          subTree_oldCharge_eq_potentialT sys sel hk_p huniq rem 1 (0, 0)
            (by omega) (by rw [hMrem]; norm_num) (by omega) (by norm_num) hsub1 (by omega) hxp_pos,
          hMrem]
      have hsp := potentialT_split sys huniq (le_refl 0) (by omega : 0 < rem + 1) (by norm_num : 0 < 2 ^ 0) x_p
      simp only [mul_zero, zero_add] at hsp
      linarith
    · have hdens0 : dens sys r 0 0 p = 0 :=
        (dens_birth_props sys huniq).1 0 0 (Nat.zero_le _) (by norm_num) hkp_pos
      set q_child := q_p / 2 ^ (k_p - 1)
      have hkp_in : dyadicCell (rem + 1) k_p q_p ⊆ dyadicCell (rem + 1) 1 q_child :=
        dyadicCell_subset_of_le hkp_pos hk_p
      have hqc_lt : q_child < 2 := by
        dsimp only [q_child]
        by_contra hge
        push_neg at hge
        have h1 : 2 * 2 ^ (k_p - 1) ≤ q_child * 2 ^ (k_p - 1) := Nat.mul_le_mul_right _ hge
        have h2 : 2 * 2 ^ (k_p - 1) = 2 ^ k_p := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hkp_pos]
        have h3 : q_child * 2 ^ (k_p - 1) ≤ q_p := Nat.div_mul_le_self q_p _
        omega
      have hqc_cases : q_child = 0 ∨ q_child = 1 :=
        (Nat.lt_succ_iff.mp hqc_lt).eq_or_lt.elim Or.inr (fun h => Or.inl (Nat.lt_one_iff.mp h))
      rcases hqc_cases with h0 | h1
      · have hdisj1 : Disjoint (dyadicCell (rem + 1) (rem + 1 - rem) 1)
            (dyadicCell (rem + 1) k_p q_p) := by
          rw [hMrem]
          refine Disjoint.mono_right hkp_in ?_
          rw [h0]; exact dyadicCell_disjoint_of_ne (by decide)
        rw [subTree_oldCharge_zero sys sel hk_p huniq rem 1 (0, 0)
              (by omega) (by rw [hMrem]; norm_num) (by omega) (by norm_num) hsub1 (Or.inr hdisj1),
            add_zero]
        exact subTree_oldCharge_le_potentialT_above sys sel hk_p hq_p hxp_pos huniq rem 0 (0, 0)
          (by omega) (by rw [hMrem]; norm_num) (by omega) (by norm_num) hsub0 (by omega)
          (by rw [hMrem, ← h0]; exact hkp_in) hdens0
      · have hdisj0 : Disjoint (dyadicCell (rem + 1) (rem + 1 - rem) 0)
            (dyadicCell (rem + 1) k_p q_p) := by
          rw [hMrem]
          refine Disjoint.mono_right hkp_in ?_
          rw [h1]; exact dyadicCell_disjoint_of_ne (by decide)
        rw [subTree_oldCharge_zero sys sel hk_p huniq rem 0 (0, 0)
              (by omega) (by rw [hMrem]; norm_num) (by omega) (by norm_num) hsub0 (Or.inr hdisj0),
            zero_add]
        exact subTree_oldCharge_le_potentialT_above sys sel hk_p hq_p hxp_pos huniq rem 1 (0, 0)
          (by omega) (by rw [hMrem]; norm_num) (by omega) (by norm_num) hsub1 (by omega)
          (by simpa [hMrem, h1] using hkp_in) hdens0

private noncomputable def edgeWeight {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) (anc J : ℕ × ℕ) : ℝ :=
  ((dyadicCell M J.1 J.2).card : ℝ) * (l1Dist sys r anc J) ^ 2

private lemma edgeWeight_nonneg {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) (anc J : ℕ × ℕ) :
    0 ≤ edgeWeight sys r anc J :=
  mul_nonneg (by positivity) (sq_nonneg _)

private lemma edgeWeight_pointwise_bound {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) (anc J : ℕ × ℕ)
    (hanc_lt : anc.1 < J.1) (hJ_le : J.1 ≤ M) (hanc_q : anc.2 < 2 ^ anc.1)
    (hJ_q : J.2 < 2 ^ J.1) (hsub : dyadicCell M J.1 J.2 ⊆ dyadicCell M anc.1 anc.2) :
    edgeWeight sys r anc J ≤
      8 * (∑ p ∈ activeLabels sys r, oldCharge sys r p anc J) +
      2 * newCoordWeight (M := M) b (sys.birthLevel r) anc J := by
  set O := (activeLabels sys r).filter (fun p => 0 < dens sys r anc.1 anc.2 p)
  set N_set := (activeLabels sys r).filter (fun p => ¬ (0 < dens sys r anc.1 anc.2 p))
  have hl1_split : l1Dist sys r anc J =
      (∑ p ∈ O, |dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p|) +
      (∑ p ∈ N_set, |dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p|) := by
    unfold l1Dist
    exact (Finset.sum_filter_add_sum_filter_not (activeLabels sys r)
      (fun p => 0 < dens sys r anc.1 anc.2 p) _).symm
  set S_old := ∑ p ∈ O, |dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p|
  set S_new := ∑ p ∈ N_set, |dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p|
  have hsq_split : (l1Dist sys r anc J) ^ 2 ≤ 2 * S_old ^ 2 + 2 * S_new ^ 2 := by
    rw [hl1_split]
    nlinarith [sq_nonneg (S_old - S_new)]
  have hS_old_bound : ((dyadicCell M J.1 J.2).card : ℝ) * S_old ^ 2 ≤
      4 * ∑ p ∈ activeLabels sys r, oldCharge sys r p anc J := by
    have hcs : S_old ^ 2 ≤
        (∑ p ∈ O, (dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p) ^ 2 /
          (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p)) *
        (∑ p ∈ O, (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p)) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul O
        (fun p hp => by
          have hx : 0 < dens sys r anc.1 anc.2 p := (Finset.mem_filter.mp hp).2
          have hy : 0 ≤ dens sys r J.1 J.2 p := dens_nonneg sys r J.1 J.2 p
          exact div_nonneg (sq_nonneg _) (by linarith))
        (fun p hp => by
          have hx : 0 < dens sys r anc.1 anc.2 p := (Finset.mem_filter.mp hp).2
          have hy : 0 ≤ dens sys r J.1 J.2 p := dens_nonneg sys r J.1 J.2 p
          linarith)
        (fun p hp => ?_)
      have hx : 0 < dens sys r anc.1 anc.2 p := (Finset.mem_filter.mp hp).2
      have hy : 0 ≤ dens sys r J.1 J.2 p := dens_nonneg sys r J.1 J.2 p
      have hpos : 0 < dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p := by linarith
      rw [sq_abs, div_mul_cancel₀ _ hpos.ne']
    have hsum_xy : ∑ p ∈ O, (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p) ≤ 2 := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ p ∈ O, dens sys r anc.1 anc.2 p ≤ 1 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => dens_nonneg sys r anc.1 anc.2 p))
          (sum_dens_le_one sys (le_trans hanc_lt.le hJ_le) hanc_q)
      have h2 : ∑ p ∈ O, dens sys r J.1 J.2 p ≤ 1 :=
        le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => dens_nonneg sys r J.1 J.2 p))
          (sum_dens_le_one sys hJ_le hJ_q)
      linarith
    have hdiv_nn : 0 ≤ ∑ p ∈ O, (dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p) ^ 2 /
        (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p) := by
      refine Finset.sum_nonneg (fun p hp => ?_)
      have hx : 0 < dens sys r anc.1 anc.2 p := (Finset.mem_filter.mp hp).2
      have hy : 0 ≤ dens sys r J.1 J.2 p := dens_nonneg sys r J.1 J.2 p
      exact div_nonneg (sq_nonneg _) (by linarith)
    have hcs2 : S_old ^ 2 ≤ 2 * ∑ p ∈ O, (dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p) ^ 2 /
        (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p) := by
      nlinarith
    have hkl_sum : ((dyadicCell M J.1 J.2).card : ℝ) *
        (2 * ∑ p ∈ O, (dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p) ^ 2 /
          (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p)) ≤
        4 * ∑ p ∈ O, oldCharge sys r p anc J := by
      have hrew : ((dyadicCell M J.1 J.2).card : ℝ) *
          (2 * ∑ p ∈ O, (dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p) ^ 2 /
            (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p)) =
          4 * ∑ p ∈ O, ((dyadicCell M J.1 J.2).card : ℝ) *
            ((dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p) ^ 2 /
              (2 * (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p))) := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [div_mul_eq_div_div]
        ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p hp => ?_)) (by norm_num)
      have hx : 0 < dens sys r anc.1 anc.2 p := (Finset.mem_filter.mp hp).2
      have hy : 0 ≤ dens sys r J.1 J.2 p := dens_nonneg sys r J.1 J.2 p
      unfold oldCharge
      dsimp only
      rw [if_pos hx]
      exact mul_le_mul_of_nonneg_left (kl_charge_lower_bound hx hy) (by positivity)
    have hO_sub : ∑ p ∈ O, oldCharge sys r p anc J ≤
        ∑ p ∈ activeLabels sys r, oldCharge sys r p anc J :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun p _ _ => oldCharge_nonneg sys r p anc J)
    have hcard_pos : (0 : ℝ) < ((dyadicCell M J.1 J.2).card : ℝ) := dyadicCell_card_pos M J.1 J.2
    have hmul_cs : ((dyadicCell M J.1 J.2).card : ℝ) * S_old ^ 2 ≤
        ((dyadicCell M J.1 J.2).card : ℝ) *
          (2 * ∑ p ∈ O, (dens sys r J.1 J.2 p - dens sys r anc.1 anc.2 p) ^ 2 /
            (dens sys r anc.1 anc.2 p + dens sys r J.1 J.2 p)) :=
      mul_le_mul_of_nonneg_left hcs2 hcard_pos.le
    linarith
  have hS_new_eq : S_new = ∑ p ∈ N_set, dens sys r J.1 J.2 p := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hnot : ¬ (0 < dens sys r anc.1 anc.2 p) := (Finset.mem_filter.mp hp).2
    have hx0 : dens sys r anc.1 anc.2 p = 0 :=
      le_antisymm (not_lt.mp hnot) (dens_nonneg sys r anc.1 anc.2 p)
    rw [hx0, sub_zero, abs_of_nonneg (dens_nonneg sys r J.1 J.2 p)]
  have hS_new_nn : 0 ≤ S_new := by
    rw [hS_new_eq]; exact Finset.sum_nonneg (fun p _ => dens_nonneg sys r J.1 J.2 p)
  have hS_new_le1 : S_new ≤ 1 := by
    rw [hS_new_eq]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p _ _ => dens_nonneg sys r J.1 J.2 p)) (sum_dens_le_one sys hJ_le hJ_q)
  have hS_new_sq : S_new ^ 2 ≤ S_new := by nlinarith
  have hS_new_mass : ((dyadicCell M J.1 J.2).card : ℝ) * S_new ≤
      newCoordWeight (M := M) b (sys.birthLevel r) anc J := by
    rw [hS_new_eq, Finset.mul_sum]
    have hcardJ : (0 : ℝ) < ((dyadicCell M J.1 J.2).card : ℝ) := dyadicCell_card_pos M J.1 J.2
    have hcardA : (0 : ℝ) < ((dyadicCell M anc.1 anc.2).card : ℝ) :=
      dyadicCell_card_pos M anc.1 anc.2
    have hcancel : ∑ p ∈ N_set, ((dyadicCell M J.1 J.2).card : ℝ) * dens sys r J.1 J.2 p =
        ∑ p ∈ N_set, ∑ v ∈ (dyadicCell M J.1 J.2).filter
          (fun v => sys.birthLevel r v ≤ J.1 ∧ sys.label r v = p), b v := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      unfold dens
      rw [← mul_assoc, mul_inv_cancel₀ hcardJ.ne', one_mul]
    rw [hcancel]
    have hzero_old : ∀ p ∈ N_set,
        ∑ v ∈ (dyadicCell M J.1 J.2).filter
          (fun v => sys.birthLevel r v ≤ J.1 ∧ sys.label r v = p), b v =
        ∑ v ∈ (dyadicCell M J.1 J.2).filter
          (fun v => (anc.1 < sys.birthLevel r v ∧ sys.birthLevel r v ≤ J.1) ∧
            sys.label r v = p), b v := by
      intro p hp
      have hnot : ¬ (0 < dens sys r anc.1 anc.2 p) := (Finset.mem_filter.mp hp).2
      have hx0 : dens sys r anc.1 anc.2 p = 0 :=
        le_antisymm (not_lt.mp hnot) (dens_nonneg sys r anc.1 anc.2 p)
      have hsumA0 : ∑ w ∈ (dyadicCell M anc.1 anc.2).filter
          (fun w => sys.birthLevel r w ≤ anc.1 ∧ sys.label r w = p), b w = 0 := by
        unfold dens at hx0
        have hmul0 := congrArg (((dyadicCell M anc.1 anc.2).card : ℝ) * ·) hx0
        rwa [← mul_assoc, mul_inv_cancel₀ hcardA.ne', one_mul, mul_zero] at hmul0
      symm
      refine Finset.sum_subset (fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv'.1, hv'.2.1.2, hv'.2.2⟩) (fun v hv hnot_in => ?_)
      have hv' := Finset.mem_filter.mp hv
      have hle_anc : sys.birthLevel r v ≤ anc.1 := by
        by_contra hgt
        push_neg at hgt
        exact hnot_in (Finset.mem_filter.mpr ⟨hv'.1, ⟨hgt, hv'.2.1⟩, hv'.2.2⟩)
      have hv_inA : v ∈ (dyadicCell M anc.1 anc.2).filter
          (fun w => sys.birthLevel r w ≤ anc.1 ∧ sys.label r w = p) :=
        Finset.mem_filter.mpr ⟨hsub hv'.1, hle_anc, hv'.2.2⟩
      have hbv_le : b v ≤ 0 := by
        rw [← hsumA0]
        exact Finset.single_le_sum (fun w _ => sys.hb_nonneg w) hv_inA
      exact le_antisymm hbv_le (sys.hb_nonneg v)
    rw [Finset.sum_congr rfl hzero_old]
    set F_new := (dyadicCell M J.1 J.2).filter
      (fun v => anc.1 < sys.birthLevel r v ∧ sys.birthLevel r v ≤ J.1)
    have hrew : ∑ p ∈ N_set, ∑ v ∈ (dyadicCell M J.1 J.2).filter
        (fun v => (anc.1 < sys.birthLevel r v ∧ sys.birthLevel r v ≤ J.1) ∧
          sys.label r v = p), b v =
        ∑ p ∈ N_set, ∑ v ∈ F_new.filter (fun v => sys.label r v = p), b v := by
      refine Finset.sum_congr rfl (fun p _ => ?_)
      congr 1; ext v; simp only [F_new, Finset.mem_filter, and_assoc]
    rw [hrew]
    calc ∑ p ∈ N_set, ∑ v ∈ F_new.filter (fun v => sys.label r v = p), b v
        ≤ ∑ p ∈ activeLabels sys r, ∑ v ∈ F_new.filter (fun v => sys.label r v = p), b v :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p _ _ => Finset.sum_nonneg (fun v _ => sys.hb_nonneg v))
      _ = ∑ v ∈ F_new, b v :=
          Finset.sum_fiberwise_of_maps_to (fun v hv => by
            have hv' := Finset.mem_filter.mp hv
            exact label_mem_activeLabels sys hJ_le hJ_q hv'.1 hv'.2.2) b
      _ = newCoordWeight (M := M) b (sys.birthLevel r) anc J := rfl
  unfold edgeWeight
  have hcard_pos : (0 : ℝ) < ((dyadicCell M J.1 J.2).card : ℝ) := dyadicCell_card_pos M J.1 J.2
  have h1 : ((dyadicCell M J.1 J.2).card : ℝ) * (l1Dist sys r anc J) ^ 2 ≤
      2 * (((dyadicCell M J.1 J.2).card : ℝ) * S_old ^ 2) +
      2 * (((dyadicCell M J.1 J.2).card : ℝ) * S_new ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hsq_split hcard_pos.le
    linarith
  have h2 : ((dyadicCell M J.1 J.2).card : ℝ) * S_new ^ 2 ≤
      ((dyadicCell M J.1 J.2).card : ℝ) * S_new :=
    mul_le_mul_of_nonneg_left hS_new_sq hcard_pos.le
  linarith

/-- Step 1 (`(E)`): Entropy estimate on any selected tree containing root and leaves. -/
private lemma entropy_estimate_E {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (sel : ℕ → ℕ → Bool) (r : ℕ) :
    treeEdgeSum sel (edgeWeight sys r) M ≤
      8 * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r)) := by
  have hmono := treeEdgeSum_mono sel (edgeWeight sys r)
    (fun anc J => 8 * (∑ p ∈ activeLabels sys r, oldCharge sys r p anc J) +
      2 * newCoordWeight (M := M) b (sys.birthLevel r) anc J) M
    (fun anc J h1 h2 h3 h4 h5 => edgeWeight_pointwise_bound sys r anc J h1 h2 h3 h4 h5)
  rw [treeEdgeSum_add, treeEdgeSum_const_mul, treeEdgeSum_const_mul,
      treeEdgeSum_finset_sum] at hmono
  have hnew := tree_newCoord_bound sys sel r
  have hold : ∑ p ∈ activeLabels sys r, treeEdgeSum sel (oldCharge sys r p) M ≤
      (2 : ℝ) ^ M * Real.log (1 / δ_cut r) := by
    calc ∑ p ∈ activeLabels sys r, treeEdgeSum sel (oldCharge sys r p) M
        ≤ ∑ p ∈ activeLabels sys r,
            (∑ v ∈ (Finset.range (2 ^ M)).filter
              (fun v => sys.birthLevel r v ≤ M ∧ sys.label r v = p), b v) *
              Real.log (1 / δ_cut r) :=
          Finset.sum_le_sum (fun p hp => tree_oldCharge_bound_single sys sel hp)
      _ = (∑ p ∈ activeLabels sys r,
            ∑ v ∈ ((Finset.range (2 ^ M)).filter (fun v => sys.birthLevel r v ≤ M)).filter
              (fun v => sys.label r v = p), b v) * Real.log (1 / δ_cut r) := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun p _ => ?_)
          congr 1; ext v; simp only [Finset.mem_filter, and_assoc]
      _ = (∑ v ∈ (Finset.range (2 ^ M)).filter (fun v => sys.birthLevel r v ≤ M), b v) *
            Real.log (1 / δ_cut r) := by
          unfold activeLabels
          rw [Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem _ hv) b]
      _ ≤ (2 : ℝ) ^ M * Real.log (1 / δ_cut r) := by
          refine mul_le_mul_of_nonneg_right ?_ (log_one_div_δ_cut_pos r).le
          calc ∑ v ∈ (Finset.range (2 ^ M)).filter (fun v => sys.birthLevel r v ≤ M), b v
              ≤ ∑ v ∈ Finset.range (2 ^ M), b v :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun v _ _ => sys.hb_nonneg v)
            _ ≤ ∑ _v ∈ Finset.range (2 ^ M), (1 : ℝ) :=
                Finset.sum_le_sum (fun v _ => sys.hb_le_one v)
            _ = (2 : ℝ) ^ M := by simp
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hlog_pos : 0 < Real.log (1 / δ_cut r) := log_one_div_δ_cut_pos r
  linarith

/-! ### 4. Step 2: Exceptional Nodes `(F)` and Admissible Approximation `(G)` -/

private noncomputable def stepH (η : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / η) / Real.log 2) + 1

private lemma one_le_stepH (η : ℝ) : 1 ≤ stepH η := by
  unfold stepH; omega

private lemma two_inv_pow_stepH_le {η : ℝ} (hη : 0 < η) :
    ((2 : ℝ)⁻¹) ^ (stepH η) ≤ η := by
  have hlog2 : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_half
  have h1 : Real.log (1 / η) / Real.log 2 ≤ (stepH η : ℝ) := by
    unfold stepH
    push_cast
    linarith [Nat.le_ceil (Real.log (1 / η) / Real.log 2)]
  have h2 : Real.log (1 / η) ≤ Real.log ((2 : ℝ) ^ (stepH η)) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog2).mp h1
  have h3 : 1 / η ≤ (2 : ℝ) ^ (stepH η) :=
    (Real.log_le_log_iff (one_div_pos.mpr hη) (by positivity)).mp h2
  rw [inv_pow]
  calc ((2 : ℝ) ^ (stepH η))⁻¹ ≤ (1 / η)⁻¹ :=
        (inv_le_inv₀ (by positivity) (one_div_pos.mpr hη)).mpr h3
    _ = η := by rw [one_div, inv_inv]

private lemma stepH_le_four_div {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (stepH η : ℝ) ≤ 4 * (1 / η) := by
  have h1_le : 1 ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
  have hlog_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg h1_le
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) hlog2_gt
  have hz_nn : 0 ≤ Real.log (1 / η) / Real.log 2 := div_nonneg hlog_nn hlog2_pos.le
  have hceil : (Nat.ceil (Real.log (1 / η) / Real.log 2) : ℝ) <
      Real.log (1 / η) / Real.log 2 + 1 := Nat.ceil_lt_add_one hz_nn
  have hdiv : Real.log (1 / η) / Real.log 2 ≤ 2 * (1 / η) := by
    rw [div_le_iff₀ hlog2_pos]
    have hlog_self : Real.log (1 / η) ≤ 1 / η := Real.log_le_self (by positivity)
    nlinarith
  unfold stepH
  push_cast
  linarith

private noncomputable def descVar {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r h k q : ℕ) : ℝ :=
  let k' := min M (k + h)
  (((2 ^ (k' - k) : ℕ) : ℝ)⁻¹) *
    ∑ q' ∈ Finset.Ico (q * 2 ^ (k' - k)) ((q + 1) * 2 ^ (k' - k)),
      l1Dist sys r (k, q) (k', q')

private def isExceptionalProp {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) (η : ℝ) (k q : ℕ) : Prop :=
  η < descVar sys r (stepH η) k q

private lemma not_isExceptional_leaf {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) {η : ℝ} (hη : 0 < η) (q : ℕ) :
    ¬ isExceptionalProp sys r η M q := by
  unfold isExceptionalProp descVar
  have hmin : min M (M + stepH η) = M := Nat.min_eq_left (Nat.le_add_right _ _)
  simp only [hmin, Nat.sub_self, pow_zero, mul_one]
  have hIco : Finset.Ico q (q + 1) = {q} := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hIco, Finset.sum_singleton, l1Dist_self]
  linarith

private def selMod (h M d₀ k _q : ℕ) : Bool :=
  decide (k = 0 ∨ k = M ∨ k % h = d₀)

private noncomputable def nodeRem (sel : ℕ → ℕ → Bool) (f : ℕ × ℕ → ℕ × ℕ → ℝ) (M k₀ q₀ : ℕ) :
    ℝ :=
  subTreeEdgeSum sel f M (M - (k₀ + 1)) (2 * q₀) (k₀, q₀) +
  subTreeEdgeSum sel f M (M - (k₀ + 1)) (2 * q₀ + 1) (k₀, q₀)

private lemma nodeRem_nonneg (sel : ℕ → ℕ → Bool) (f : ℕ × ℕ → ℕ × ℕ → ℝ)
    (hf : ∀ a b, 0 ≤ f a b) (M k₀ q₀ : ℕ) : 0 ≤ nodeRem sel f M k₀ q₀ :=
  add_nonneg (subTreeEdgeSum_nonneg sel f hf _ _ _ _) (subTreeEdgeSum_nonneg sel f hf _ _ _ _)

private lemma subTree_unroll_step (sel : ℕ → ℕ → Bool) (f : ℕ × ℕ → ℕ × ℕ → ℝ) (M : ℕ) :
    ∀ (s k₁ : ℕ), 1 ≤ k₁ → k₁ + s ≤ M →
      (∀ k q, k₁ ≤ k → k < k₁ + s → sel k q = false) →
      (k₁ + s < M → ∀ q, sel (k₁ + s) q = true) →
      ∀ q anc,
        subTreeEdgeSum sel f M (M - k₁) q anc =
          ∑ q' ∈ Finset.Ico (q * 2 ^ s) ((q + 1) * 2 ^ s),
            (f anc (k₁ + s, q') + if k₁ + s < M then nodeRem sel f M (k₁ + s) q' else 0)
  | 0, k₁, hk₁, hkM, _, hend, q, anc => by
    simp only [Nat.add_zero, pow_zero, mul_one]
    have hIco : Finset.Ico q (q + 1) = {q} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco, Finset.sum_singleton]
    rcases eq_or_lt_of_le hkM with rfl | hk_lt
    · simp [subTreeEdgeSum]
    · have hsub : M - k₁ = (M - (k₁ + 1)) + 1 := by omega
      have hMk : M - ((M - (k₁ + 1)) + 1) = k₁ := by omega
      rw [hsub]
      dsimp only [subTreeEdgeSum]
      rw [hMk, if_pos (by simpa only [Nat.add_zero] using hend hk_lt q),
        if_pos (by simpa only [Nat.add_zero] using hk_lt)]
      unfold nodeRem
      ring
  | s + 1, k₁, hk₁, hkM, hmid, hend, q, anc => by
    have hk_lt : k₁ < M := by omega
    have hsub : M - k₁ = (M - (k₁ + 1)) + 1 := by omega
    have hMk : M - ((M - (k₁ + 1)) + 1) = k₁ := by omega
    rw [hsub]
    dsimp only [subTreeEdgeSum]
    have hfalse : ¬ (sel (M - (M - (k₁ + 1) + 1)) q = true) := by
      rw [hMk, hmid k₁ q le_rfl (by omega)]
      decide
    rw [if_neg hfalse]
    have h1 := subTree_unroll_step sel f M s (k₁ + 1) (by omega) (by omega)
      (fun k q' h1 h2 => hmid k q' (by omega) (by omega))
      (fun hlt q' => by
        have heq : k₁ + 1 + s = k₁ + (s + 1) := by omega
        rw [heq] at hlt ⊢; exact hend hlt q') (2 * q) anc
    have h2 := subTree_unroll_step sel f M s (k₁ + 1) (by omega) (by omega)
      (fun k q' h1 h2 => hmid k q' (by omega) (by omega))
      (fun hlt q' => by
        have heq : k₁ + 1 + s = k₁ + (s + 1) := by omega
        rw [heq] at hlt ⊢; exact hend hlt q') (2 * q + 1) anc
    have heq_ks : k₁ + 1 + s = k₁ + (s + 1) := by omega
    rw [h1, h2, heq_ks]
    rcases Ico_two_pow_succ q s with ⟨hdisj, hunion⟩
    rw [← Finset.sum_union hdisj, hunion]

private lemma nodeRem_selMod_step {h M d₀ : ℕ} (hh : 1 ≤ h) (f : ℕ × ℕ → ℕ × ℕ → ℝ)
    {k₀ q₀ : ℕ} (hk₀ : k₀ < M) (hmod : k₀ % h = d₀) :
    let k' := min M (k₀ + h)
    nodeRem (selMod h M d₀) f M k₀ q₀ =
      ∑ q' ∈ Finset.Ico (q₀ * 2 ^ (k' - k₀)) ((q₀ + 1) * 2 ^ (k' - k₀)),
        (f (k₀, q₀) (k', q') + if k' < M then nodeRem (selMod h M d₀) f M k' q' else 0) := by
  intro k'
  set s := k' - (k₀ + 1)
  have hk'_ge : k₀ + 1 ≤ k' := by
    dsimp only [k']
    omega
  have hks : (k₀ + 1) + s = k' := by omega
  have hmid : ∀ k q, k₀ + 1 ≤ k → k < (k₀ + 1) + s → selMod h M d₀ k q = false := by
    intro k q hk1 hk2
    rw [hks] at hk2
    have hk_lt_M : k < M := lt_of_lt_of_le hk2 (Nat.min_le_left _ _)
    have hk_lt_kh : k < k₀ + h := lt_of_lt_of_le hk2 (Nat.min_le_right _ _)
    unfold selMod
    rw [decide_eq_false_iff_not]
    rintro (hk0 | hkM | hkmod)
    · omega
    · omega
    · have hdiv_k₀ := Nat.div_add_mod' k₀ h
      have hdiv_k := Nat.div_add_mod' k h
      rw [hmod] at hdiv_k₀
      rw [hkmod] at hdiv_k
      have hle_div : k₀ / h < k / h := by
        by_contra hge
        have hle' : k / h ≤ k₀ / h := Nat.le_of_not_lt hge
        have hmul' : (k / h) * h ≤ (k₀ / h) * h := Nat.mul_le_mul_right h hle'
        omega
      have hmul : (k₀ / h + 1) * h ≤ (k / h) * h := Nat.mul_le_mul_right h hle_div
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have hend : (k₀ + 1) + s < M → ∀ q, selMod h M d₀ ((k₀ + 1) + s) q = true := by
    rw [hks]
    intro hlt q
    have hk'_eq : k' = k₀ + h := by
      dsimp only [k'] at hlt ⊢
      omega
    unfold selMod
    rw [decide_eq_true_eq]
    refine Or.inr (Or.inr ?_)
    rw [hk'_eq, Nat.add_mod_right, hmod]
  unfold nodeRem
  rw [subTree_unroll_step (selMod h M d₀) f M s (k₀ + 1) (by omega)
        (by rw [hks]; exact Nat.min_le_left _ _) hmid hend (2 * q₀) (k₀, q₀),
      subTree_unroll_step (selMod h M d₀) f M s (k₀ + 1) (by omega)
        (by rw [hks]; exact Nat.min_le_left _ _) hmid hend (2 * q₀ + 1) (k₀, q₀),
      hks]
  rcases Ico_two_pow_succ q₀ s with ⟨hdisj, hunion⟩
  have hs1 : s + 1 = k' - k₀ := by omega
  rw [← Finset.sum_union hdisj, hunion, hs1]
  rfl

private lemma selMod_residue_sum_le {h M d₀ : ℕ} (hh : 1 ≤ h) (hd₀ : d₀ < h)
    (f : ℕ × ℕ → ℕ × ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ∑ k ∈ (Finset.range M).filter (fun k => k % h = d₀),
      ∑ q ∈ Finset.range (2 ^ k),
        ∑ q' ∈ Finset.Ico (q * 2 ^ (min M (k + h) - k)) ((q + 1) * 2 ^ (min M (k + h) - k)),
          f (k, q) (min M (k + h), q') ≤
      treeEdgeSum (selMod h M d₀) f M := by
  rcases le_or_gt M d₀ with hMd | hdM
  · have hempty : (Finset.range M).filter (fun k => k % h = d₀) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro hkM
      have hmod : k % h = k := Nat.mod_eq_of_lt (by omega)
      omega
    rw [hempty, Finset.sum_empty]
    exact treeEdgeSum_nonneg _ f hf M
  · set G : ℕ → ℝ := fun k =>
      ∑ q ∈ Finset.range (2 ^ k),
        ∑ q' ∈ Finset.Ico (q * 2 ^ (min M (k + h) - k)) ((q + 1) * 2 ^ (min M (k + h) - k)),
          f (k, q) (min M (k + h), q')
    set R_sum : ℕ → ℝ := fun k =>
      ∑ q ∈ Finset.range (2 ^ k), nodeRem (selMod h M d₀) f M k q
    have hR_le_tree : R_sum d₀ ≤ treeEdgeSum (selMod h M d₀) f M := by
      cases M with
      | zero => omega
      | succ rem_M =>
        have htree : treeEdgeSum (selMod h (rem_M + 1) d₀) f (rem_M + 1) =
            nodeRem (selMod h (rem_M + 1) d₀) f (rem_M + 1) 0 0 := by
          simp [treeEdgeSum, nodeRem]
        rw [htree]
        rcases eq_or_lt_of_le (Nat.zero_le d₀) with hd0 | hd_pos
        · subst hd0
          simp [R_sum]
        · set s := d₀ - 1
          have h1s : 1 + s = d₀ := by omega
          have hmid : ∀ k q, 1 ≤ k → k < 1 + s → selMod h (rem_M + 1) d₀ k q = false := by
            intro k q hk1 hk2
            rw [h1s] at hk2
            unfold selMod
            rw [decide_eq_false_iff_not]
            have hkm : k % h = k := Nat.mod_eq_of_lt (by omega)
            omega
          have hend : 1 + s < rem_M + 1 → ∀ q, selMod h (rem_M + 1) d₀ (1 + s) q = true := by
            rw [h1s]
            intro _ q
            unfold selMod
            rw [decide_eq_true_eq]
            exact Or.inr (Or.inr (Nat.mod_eq_of_lt hd₀))
          unfold nodeRem
          simp only [Nat.zero_add, mul_zero, zero_add]
          have hu0 := subTree_unroll_step (selMod h (rem_M + 1) d₀) f (rem_M + 1) s 1 le_rfl
            (by omega) hmid hend 0 (0, 0)
          have hu1 := subTree_unroll_step (selMod h (rem_M + 1) d₀) f (rem_M + 1) s 1 le_rfl
            (by omega) hmid hend 1 (0, 0)
          simp only [zero_mul, one_mul, zero_add] at hu0 hu1
          rw [hu0, hu1, h1s]
          rcases Ico_two_pow_succ 0 s with ⟨hdisj, hunion⟩
          simp only [zero_mul, mul_zero, zero_add, one_mul] at hdisj hunion
          have hs1 : s + 1 = d₀ := by omega
          rw [← Finset.sum_union hdisj, hunion, hs1]
          have hIco_range : Finset.Ico 0 (2 ^ d₀) = Finset.range (2 ^ d₀) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_range, Nat.zero_le, true_and]
          rw [hIco_range]
          simp only [if_pos hdM, Finset.sum_add_distrib]
          have hnn : 0 ≤ ∑ q' ∈ Finset.range (2 ^ d₀), f (0, 0) (d₀, q') :=
            Finset.sum_nonneg (fun _ _ => hf _ _)
          dsimp only [R_sum]
          unfold nodeRem
          linarith
    have hR_step : ∀ k, k < M → k % h = d₀ →
        R_sum k = G k + (if min M (k + h) < M then R_sum (min M (k + h)) else 0) := by
      intro k hkM hmod
      dsimp only [R_sum, G]
      have hcongr : ∑ q ∈ Finset.range (2 ^ k), nodeRem (selMod h M d₀) f M k q =
          ∑ q ∈ Finset.range (2 ^ k),
            ∑ q' ∈ Finset.Ico (q * 2 ^ (min M (k + h) - k)) ((q + 1) * 2 ^ (min M (k + h) - k)),
              (f (k, q) (min M (k + h), q') +
                if min M (k + h) < M then nodeRem (selMod h M d₀) f M (min M (k + h)) q' else 0) :=
        Finset.sum_congr rfl (fun q _ => nodeRem_selMod_step hh f hkM hmod)
      rw [hcongr]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      have hk_le : k ≤ min M (k + h) := le_min hkM.le (Nat.le_add_right _ _)
      rcases range_two_pow_biUnion_desc hk_le with ⟨hpd, hbiu⟩
      split_ifs with hlt
      · rw [← Finset.sum_biUnion hpd, hbiu]
      · simp
    set J_max := (M - 1 - d₀) / h
    have hfilt_eq : (Finset.range M).filter (fun k => k % h = d₀) =
        (Finset.range (J_max + 1)).image (fun j => j * h + d₀) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hkM, hmod⟩
        refine ⟨k / h, ?_, ?_⟩
        · have hdiv := Nat.div_add_mod' k h
          rw [hmod] at hdiv
          have hle1 : (k / h) * h ≤ M - 1 - d₀ := by omega
          have hle2 : ((k / h) * h) / h ≤ (M - 1 - d₀) / h := Nat.div_le_div_right hle1
          rw [Nat.mul_div_cancel _ (by omega : 0 < h)] at hle2
          omega
        · have hdiv := Nat.div_add_mod' k h
          omega
      · rintro ⟨j, hj, rfl⟩
        have hj_le : j ≤ J_max := by omega
        have hmul1 : j * h ≤ J_max * h := Nat.mul_le_mul_right h hj_le
        have hmul2 : J_max * h ≤ M - 1 - d₀ := Nat.div_mul_le_self _ _
        refine ⟨by omega, ?_⟩
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd₀]
    have hinj : Set.InjOn (fun j => j * h + d₀) (Finset.range (J_max + 1)) := by
      intro j₁ _ j₂ _ heq
      dsimp only at heq
      have h1 : j₁ * h = j₂ * h := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < h) h1
    change ∑ k ∈ (Finset.range M).filter (fun k => k % h = d₀), G k ≤ _
    rw [hfilt_eq, Finset.sum_image hinj]
    have htele : ∀ n ≤ J_max,
        (∑ j ∈ Finset.range n, G (j * h + d₀)) + R_sum (n * h + d₀) = R_sum d₀ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro hn
        have hn_lt : (n + 1) * h + d₀ < M := by
          have hm1 : (n + 1) * h ≤ J_max * h := Nat.mul_le_mul_right h hn
          have hm2 : J_max * h ≤ M - 1 - d₀ := Nat.div_mul_le_self _ _
          omega
        have hn_lt0 : n * h + d₀ < M := by
          have hm : n * h ≤ (n + 1) * h := Nat.mul_le_mul_right h (by omega)
          omega
        have hmod_n : (n * h + d₀) % h = d₀ := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd₀]
        have hmin_eq : min M (n * h + d₀ + h) = (n + 1) * h + d₀ := by
          have heq : n * h + d₀ + h = (n + 1) * h + d₀ := by ring
          rw [heq]
          exact Nat.min_eq_right hn_lt.le
        have hstep := hR_step (n * h + d₀) hn_lt0 hmod_n
        rw [hmin_eq, if_pos hn_lt] at hstep
        rw [Finset.sum_range_succ, ← ih (by omega), hstep]
        ring
    have hJ_lt : J_max * h + d₀ < M := by
      have hm2 : J_max * h ≤ M - 1 - d₀ := Nat.div_mul_le_self _ _
      omega
    have hmod_J : (J_max * h + d₀) % h = d₀ := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd₀]
    have hlast : G (J_max * h + d₀) ≤ R_sum (J_max * h + d₀) := by
      rw [hR_step (J_max * h + d₀) hJ_lt hmod_J]
      split_ifs
      · have hnn : 0 ≤ R_sum (min M (J_max * h + d₀ + h)) :=
          Finset.sum_nonneg (fun _ _ => nodeRem_nonneg _ f hf _ _ _)
        linarith
      · linarith
    rw [Finset.sum_range_succ]
    linarith [htele J_max le_rfl]

/-- Step 2 (`(F)`): Total length of exceptional dyadic nodes. -/
private lemma exceptional_bound_F {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) {η : ℝ} (hη : 0 < η) :
    by classical exact
      η ^ 2 * (∑ k ∈ Finset.range M,
        ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r η k q),
          ((dyadicCell M k q).card : ℝ)) ≤
      8 * (stepH η : ℝ) * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r)) := by
  classical
  set h := stepH η
  have hh : 1 ≤ h := one_le_stepH η
  set W : ℕ → ℝ := fun k =>
    ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r η k q),
      ((dyadicCell M k q).card : ℝ)
  have hpoint : ∀ k < M, ∀ q ∈ (Finset.range (2 ^ k)).filter
      (fun q => isExceptionalProp sys r η k q),
      η ^ 2 * ((dyadicCell M k q).card : ℝ) ≤
        ∑ q' ∈ Finset.Ico (q * 2 ^ (min M (k + h) - k)) ((q + 1) * 2 ^ (min M (k + h) - k)),
          edgeWeight sys r (k, q) (min M (k + h), q') := by
    intro k hkM q hq_filt
    have h_exc : η < descVar sys r h k q := (Finset.mem_filter.mp hq_filt).2
    set k' := min M (k + h)
    have hkk' : k ≤ k' := le_min hkM.le (Nat.le_add_right _ _)
    have hk'M : k' ≤ M := Nat.min_le_left _ _
    set D := Finset.Ico (q * 2 ^ (k' - k)) ((q + 1) * 2 ^ (k' - k))
    have hD_card : D.card = 2 ^ (k' - k) := by
      simp only [D, Nat.card_Ico]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    have hD_pos : (0 : ℝ) < (2 ^ (k' - k) : ℝ) := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ))
      (fun q' => l1Dist sys r (k, q) (k', q'))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hD_card,
      Nat.cast_pow, Nat.cast_ofNat] at hcs
    have hsq_eta : η ^ 2 ≤ (descVar sys r h k q) ^ 2 := by
      nlinarith
    have hdesc_eq : (descVar sys r h k q) ^ 2 =
        ((2 ^ (k' - k) : ℝ) ^ 2)⁻¹ * (∑ q' ∈ D, l1Dist sys r (k, q) (k', q')) ^ 2 := by
      unfold descVar
      dsimp only
      push_cast
      rw [mul_pow, inv_pow]
    have hcard_rel : ((dyadicCell M k q).card : ℝ) * ((2 ^ (k' - k) : ℝ) ^ 2)⁻¹ *
        (2 ^ (k' - k) : ℝ) = (2 ^ (M - k') : ℝ) := by
      rw [dyadicCell_card]
      have hexp : M - k = (M - k') + (k' - k) := by omega
      rw [hexp, pow_add]
      push_cast
      have hne : (2 : ℝ) ^ (k' - k) ≠ 0 := hD_pos.ne'
      calc ((2 : ℝ) ^ (M - k') * (2 : ℝ) ^ (k' - k)) * (((2 : ℝ) ^ (k' - k)) ^ 2)⁻¹ *
            (2 : ℝ) ^ (k' - k)
          = (2 : ℝ) ^ (M - k') * (((2 : ℝ) ^ (k' - k)) ^ 2 * (((2 : ℝ) ^ (k' - k)) ^ 2)⁻¹) := by
            ring
        _ = (2 : ℝ) ^ (M - k') := by
            rw [mul_inv_cancel₀ (pow_ne_zero 2 hne), mul_one]
    calc η ^ 2 * ((dyadicCell M k q).card : ℝ)
        ≤ (descVar sys r h k q) ^ 2 * ((dyadicCell M k q).card : ℝ) :=
          mul_le_mul_of_nonneg_right hsq_eta (by positivity)
      _ = (((dyadicCell M k q).card : ℝ) * ((2 ^ (k' - k) : ℝ) ^ 2)⁻¹) *
            (∑ q' ∈ D, l1Dist sys r (k, q) (k', q')) ^ 2 := by
          rw [hdesc_eq]; ring
      _ ≤ (((dyadicCell M k q).card : ℝ) * ((2 ^ (k' - k) : ℝ) ^ 2)⁻¹) *
            ((2 ^ (k' - k) : ℝ) * ∑ q' ∈ D, (l1Dist sys r (k, q) (k', q')) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (2 ^ (M - k') : ℝ) * ∑ q' ∈ D, (l1Dist sys r (k, q) (k', q')) ^ 2 := by
          rw [← mul_assoc, mul_assoc (((dyadicCell M k q).card : ℝ) * _), ← mul_assoc, hcard_rel]
      _ = ∑ q' ∈ D, edgeWeight sys r (k, q) (k', q') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun q' _ => ?_)
          unfold edgeWeight
          rw [dyadicCell_card]
          push_cast; rfl
  have hfib : ∑ k ∈ Finset.range M, W k =
      ∑ d₀ ∈ Finset.range h, ∑ k ∈ (Finset.range M).filter (fun k => k % h = d₀), W k :=
    (Finset.sum_fiberwise_of_maps_to
      (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k (by omega : 0 < h))) W).symm
  rw [hfib, Finset.mul_sum]
  calc ∑ d₀ ∈ Finset.range h, η ^ 2 * ∑ k ∈ (Finset.range M).filter (fun k => k % h = d₀), W k
      ≤ ∑ d₀ ∈ Finset.range h, treeEdgeSum (selMod h M d₀) (edgeWeight sys r) M := by
        refine Finset.sum_le_sum (fun d₀ hd₀ => ?_)
        rw [Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum (fun k hk => ?_))
          (selMod_residue_sum_le hh (Finset.mem_range.mp hd₀) (edgeWeight sys r)
            (edgeWeight_nonneg sys r))
        have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        dsimp only [W]
        rw [Finset.mul_sum]
        calc ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r η k q),
              η ^ 2 * ((dyadicCell M k q).card : ℝ)
            ≤ ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r η k q),
                ∑ q' ∈ Finset.Ico (q * 2 ^ (min M (k + h) - k))
                  ((q + 1) * 2 ^ (min M (k + h) - k)),
                  edgeWeight sys r (k, q) (min M (k + h), q') :=
              Finset.sum_le_sum (fun q hq => hpoint k hkM q hq)
          _ ≤ ∑ q ∈ Finset.range (2 ^ k),
                ∑ q' ∈ Finset.Ico (q * 2 ^ (min M (k + h) - k))
                  ((q + 1) * 2 ^ (min M (k + h) - k)),
                  edgeWeight sys r (k, q) (min M (k + h), q') :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun q _ _ => Finset.sum_nonneg (fun _ _ => edgeWeight_nonneg sys r _ _))
    _ ≤ ∑ _d₀ ∈ Finset.range h, (8 * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r))) :=
        Finset.sum_le_sum (fun d₀ _ => entropy_estimate_E sys (selMod h M d₀) r)
    _ = 8 * (h : ℝ) * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Step 2 (`(G)`): Admissible interval approximation on non-exceptional dyadic nodes. -/
private lemma admissible_approx_G {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r k q : ℕ} {η : ℝ} {B : Finset ℕ} {u : ℕ}
    (hk : k ≤ M) (hq : q < 2 ^ k) (hη : 0 < η) (hnexc : ¬ isExceptionalProp sys r η k q)
    (huI : u ∈ dyadicCell M k q) (hadm : IsAdmissible (dyadicCell M k q) B) (x : X) :
    ‖S_cut sys r k q B u x - H_approx sys r k q u x‖ ≤ (δ_cut r) ^ a + 80 * η := by
  have hBne : B.Nonempty := hadm.nonempty
  rcases hadm with ⟨a₁, b₁, hab, hB_eq, hBI, hcard_le16⟩
  have hstep1 := norm_S_cut_sub_rep_avg (r := r) sys hk hq hBI hBne huI x
  set repAvg : ℂ := ((B.card : ℂ)⁻¹) * ∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k),
    (b v : ℂ) * sys.rep r (sys.label r v) u x
  suffices hstep2 : ‖repAvg - H_approx sys r k q u x‖ ≤ 80 * η by
    calc ‖S_cut sys r k q B u x - H_approx sys r k q u x‖
        = ‖(S_cut sys r k q B u x - repAvg) + (repAvg - H_approx sys r k q u x)‖ := by ring_nf
      _ ≤ ‖S_cut sys r k q B u x - repAvg‖ + ‖repAvg - H_approx sys r k q u x‖ :=
          norm_add_le _ _
      _ ≤ (δ_cut r) ^ a + 80 * η := add_le_add hstep1 hstep2
  set h := stepH η
  have hdesc_le : descVar sys r h k q ≤ η := not_lt.mp hnexc
  set k' := min M (k + h)
  have hkk' : k ≤ k' := le_min hk (Nat.le_add_right _ _)
  have hk'M : k' ≤ M := Nat.min_le_left _ _
  set D := Finset.Ico (q * 2 ^ (k' - k)) ((q + 1) * 2 ^ (k' - k))
  rcases dyadicCell_biUnion_desc (M := M) (q := q) hkk' hk'M with ⟨hpd_D, hbiu_D⟩
  have hpd_B : (D : Set ℕ).PairwiseDisjoint (fun q' => B ∩ dyadicCell M k' q') := by
    intro q₁ hq₁ q₂ hq₂ hne
    exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (hpd_D hq₁ hq₂ hne)
  have hbiu_B : D.biUnion (fun q' => B ∩ dyadicCell M k' q') = B := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · rintro ⟨_, _, hvB, _⟩; exact hvB
    · intro hvB
      have hvI : v ∈ D.biUnion (dyadicCell M k') := by rw [hbiu_D]; exact hBI hvB
      rcases Finset.mem_biUnion.mp hvI with ⟨q', hq'D, hvq'⟩
      exact ⟨q', hq'D, hvB, hvq'⟩
  have hB_card_sum : (B.card : ℂ) = ∑ q' ∈ D, (((B ∩ dyadicCell M k' q').card : ℕ) : ℂ) := by
    have hc : B.card = ∑ q' ∈ D, (B ∩ dyadicCell M k' q').card := by
      conv_lhs => rw [← hbiu_B]
      exact Finset.card_biUnion hpd_B
    exact_mod_cast hc
  have hrep_sum : ∑ v ∈ B.filter (fun v => sys.birthLevel r v ≤ k),
      (b v : ℂ) * sys.rep r (sys.label r v) u x =
      ∑ q' ∈ D, ∑ v ∈ (B ∩ dyadicCell M k' q').filter (fun v => sys.birthLevel r v ≤ k),
        (b v : ℂ) * sys.rep r (sys.label r v) u x := by
    have hpd_f : (D : Set ℕ).PairwiseDisjoint
        (fun q' => (B ∩ dyadicCell M k' q').filter (fun v => sys.birthLevel r v ≤ k)) := by
      intro q₁ hq₁ q₂ hq₂ hne
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (hpd_B hq₁ hq₂ hne)
    rw [← Finset.sum_biUnion hpd_f]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hvB, hbl⟩
      rw [← hbiu_B, Finset.mem_biUnion] at hvB
      rcases hvB with ⟨q', hq'D, hv'⟩
      exact ⟨q', hq'D, hv', hbl⟩
    · rintro ⟨q', hq'D, hv', hbl⟩
      refine ⟨?_, hbl⟩
      rw [← hbiu_B, Finset.mem_biUnion]
      exact ⟨q', hq'D, hv'⟩
  set cellDiff : ℕ → ℂ := fun q' =>
    (∑ v ∈ (B ∩ dyadicCell M k' q').filter (fun v => sys.birthLevel r v ≤ k),
      (b v : ℂ) * sys.rep r (sys.label r v) u x) -
    (((B ∩ dyadicCell M k' q').card : ℂ) * H_approx sys r k q u x)
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hBne)
  have hdiff_eq : repAvg - H_approx sys r k q u x =
      ((B.card : ℂ)⁻¹) * ∑ q' ∈ D, cellDiff q' := by
    dsimp only [repAvg, cellDiff]
    have hBne_c : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos hBne).ne'
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hB_card_sum, ← hrep_sum, mul_sub,
        ← mul_assoc, inv_mul_cancel₀ hBne_c, one_mul]
  have hfull_bound : ∀ q' ∈ D, dyadicCell M k' q' ⊆ B →
      ‖cellDiff q'‖ ≤ ((dyadicCell M k' q').card : ℝ) * l1Dist sys r (k, q) (k', q') := by
    intro q' hq'D hJsub
    have hq'_lt : q' < 2 ^ k' := by
      have hmem : q' ∈ Finset.range (2 ^ k') := by
        rw [← (range_two_pow_biUnion_desc hkk').2, Finset.mem_biUnion]
        exact ⟨q, Finset.mem_range.mpr hq, hq'D⟩
      exact Finset.mem_range.mp hmem
    have hinter : B ∩ dyadicCell M k' q' = dyadicCell M k' q' :=
      Finset.inter_eq_right.mpr hJsub
    dsimp only [cellDiff]
    rw [hinter]
    set J := dyadicCell M k' q'
    have hfib_J : ∑ v ∈ J.filter (fun v => sys.birthLevel r v ≤ k),
        (b v : ℂ) * sys.rep r (sys.label r v) u x =
        ∑ p ∈ activeLabels sys r,
          (∑ v ∈ J.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), (b v : ℂ)) *
            sys.rep r p u x := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := activeLabels sys r) (g := sys.label r)
        (fun v hv => by
          have hv' := Finset.mem_filter.mp hv
          exact label_mem_activeLabels sys hk'M hq'_lt hv'.1 (le_trans hv'.2 hkk'))
        (fun v => (b v : ℂ) * sys.rep r (sys.label r v) u x)]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_mul]
      have hf_eq : (J.filter (fun v => sys.birthLevel r v ≤ k)).filter
          (fun v => sys.label r v = p) =
          J.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p) := by
        ext v; simp only [Finset.mem_filter, and_assoc]
      rw [hf_eq]
      refine Finset.sum_congr rfl (fun v hv => ?_)
      rw [(Finset.mem_filter.mp hv).2.2]
    rw [hfib_J]
    unfold H_approx
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ p ∈ activeLabels sys r,
            ((∑ v ∈ J.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), (b v : ℂ)) *
              sys.rep r p u x -
             (J.card : ℂ) * ((dens sys r k q p : ℂ) * sys.rep r p u x))‖
        ≤ ∑ p ∈ activeLabels sys r,
            ‖(∑ v ∈ J.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), (b v : ℂ)) *
              sys.rep r p u x -
             (J.card : ℂ) * ((dens sys r k q p : ℂ) * sys.rep r p u x)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ activeLabels sys r,
            (J.card : ℝ) * |dens sys r k' q' p - dens sys r k q p| := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          rcases exists_birth_node sys hp with ⟨k_p, q_p, hk_p, _, _, _, huniq⟩
          have hprops := dens_birth_props sys huniq
          have hcoeff :
              (∑ v ∈ J.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v) -
              (J.card : ℝ) * dens sys r k q p =
              if k_p ≤ k then (J.card : ℝ) * (dens sys r k' q' p - dens sys r k q p) else 0 := by
            split_ifs with hkp_le
            · have hJ_mass : (J.card : ℝ) * dens sys r k' q' p =
                  ∑ v ∈ J.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v := by
                rw [hprops.2.2 k' q' (le_trans hkp_le hkk') hk'M hq'_lt]
                congr 1; ext v; simp only [Finset.mem_filter]
                constructor
                · rintro ⟨hvJ, hblM, hlbl⟩
                  have hu := huniq v (dyadicCell_lt_two_pow hk'M hq'_lt hvJ) hblM hlbl
                  exact ⟨hvJ, hu.1 ▸ hkp_le, hlbl⟩
                · rintro ⟨hvJ, hblk, hlbl⟩
                  exact ⟨hvJ, le_trans hblk hk, hlbl⟩
              linarith
            · push_neg at hkp_le
              have h0_dens : dens sys r k q p = 0 := hprops.1 k q hk hq hkp_le
              have h0_sum : ∑ v ∈ J.filter
                  (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v = 0 := by
                refine Finset.sum_eq_zero (fun v hv => ?_)
                have hv' := Finset.mem_filter.mp hv
                have hu := huniq v (dyadicCell_lt_two_pow hk'M hq'_lt hv'.1)
                  (le_trans hv'.2.1 hk) hv'.2.2
                omega
              rw [h0_dens, h0_sum, mul_zero, sub_zero]
          have hcast :
              (∑ v ∈ J.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), (b v : ℂ)) *
                sys.rep r p u x -
              (J.card : ℂ) * ((dens sys r k q p : ℂ) * sys.rep r p u x) =
              ((((∑ v ∈ J.filter (fun v => sys.birthLevel r v ≤ k ∧ sys.label r v = p), b v) -
                (J.card : ℝ) * dens sys r k q p) : ℝ) : ℂ) * sys.rep r p u x := by
            push_cast; ring
          rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcoeff]
          split_ifs
          · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (J.card : ℝ))]
            calc (J.card : ℝ) * |dens sys r k' q' p - dens sys r k q p| * ‖sys.rep r p u x‖
                ≤ (J.card : ℝ) * |dens sys r k' q' p - dens sys r k q p| * 1 :=
                  mul_le_mul_of_nonneg_left (sys.hrep_bound r p u x) (by positivity)
              _ = (J.card : ℝ) * |dens sys r k' q' p - dens sys r k q p| := mul_one _
          · simp only [abs_zero, zero_mul]
            positivity
      _ = (J.card : ℝ) * l1Dist sys r (k, q) (k', q') := by
          rw [← Finset.mul_sum]; rfl
  have hbdry_each : ∀ q' ∈ D, ‖cellDiff q'‖ ≤ 2 * ((dyadicCell M k' q').card : ℝ) := by
    intro q' _
    dsimp only [cellDiff]
    have h1 : ‖∑ v ∈ (B ∩ dyadicCell M k' q').filter (fun v => sys.birthLevel r v ≤ k),
        (b v : ℂ) * sys.rep r (sys.label r v) u x‖ ≤ ((dyadicCell M k' q').card : ℝ) := by
      calc ‖∑ v ∈ (B ∩ dyadicCell M k' q').filter (fun v => sys.birthLevel r v ≤ k),
              (b v : ℂ) * sys.rep r (sys.label r v) u x‖
          ≤ ∑ v ∈ (B ∩ dyadicCell M k' q').filter (fun v => sys.birthLevel r v ≤ k),
              ‖(b v : ℂ) * sys.rep r (sys.label r v) u x‖ := norm_sum_le _ _
        _ ≤ ∑ _v ∈ (B ∩ dyadicCell M k' q').filter (fun v => sys.birthLevel r v ≤ k), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun v _ => ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sys.hb_nonneg v)]
            calc b v * ‖sys.rep r (sys.label r v) u x‖
                ≤ 1 * 1 := mul_le_mul (sys.hb_le_one v) (sys.hrep_bound _ _ _ _)
                  (norm_nonneg _) zero_le_one
              _ = 1 := mul_one 1
        _ = (((B ∩ dyadicCell M k' q').filter
              (fun v => sys.birthLevel r v ≤ k)).card : ℝ) := by simp
        _ ≤ ((dyadicCell M k' q').card : ℝ) :=
            Nat.cast_le.mpr (le_trans (Finset.card_filter_le _ _)
              (Finset.card_le_card Finset.inter_subset_right))
    have h2 : ‖((B ∩ dyadicCell M k' q').card : ℂ) * H_approx sys r k q u x‖ ≤
        ((dyadicCell M k' q').card : ℝ) := by
      rw [norm_mul, Complex.norm_natCast]
      calc ((B ∩ dyadicCell M k' q').card : ℝ) * ‖H_approx sys r k q u x‖
          ≤ ((dyadicCell M k' q').card : ℝ) * 1 :=
            mul_le_mul (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
              (norm_H_approx_le_one sys hk hq u x) (norm_nonneg _) (by positivity)
        _ = ((dyadicCell M k' q').card : ℝ) := mul_one _
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 2 * ((dyadicCell M k' q').card : ℝ) := by linarith
  set D_full := D.filter (fun q' => dyadicCell M k' q' ⊆ B)
  set D_rem := D.filter (fun q' => ¬ (dyadicCell M k' q' ⊆ B))
  set D_bdry := D_rem.filter (fun q' => (B ∩ dyadicCell M k' q').Nonempty)
  set D_empty := D_rem.filter (fun q' => ¬ (B ∩ dyadicCell M k' q').Nonempty)
  have hsum_D : ∑ q' ∈ D, ‖cellDiff q'‖ =
      (∑ q' ∈ D_full, ‖cellDiff q'‖) + (∑ q' ∈ D_bdry, ‖cellDiff q'‖) := by
    rw [← Finset.sum_filter_add_sum_filter_not D (fun q' => dyadicCell M k' q' ⊆ B)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not D_rem (fun q' => (B ∩ dyadicCell M k' q').Nonempty)]
    have hem0 : ∑ q' ∈ D_empty, ‖cellDiff q'‖ = 0 := by
      refine Finset.sum_eq_zero (fun q' hq' => ?_)
      have hne : ¬ (B ∩ dyadicCell M k' q').Nonempty := (Finset.mem_filter.mp hq').2
      have heq_em : B ∩ dyadicCell M k' q' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      dsimp only [cellDiff]
      simp [heq_em]
    rw [hem0, add_zero]
  have hsum_full : ∑ q' ∈ D_full, ‖cellDiff q'‖ ≤ ((dyadicCell M k q).card : ℝ) * η := by
    calc ∑ q' ∈ D_full, ‖cellDiff q'‖
        ≤ ∑ q' ∈ D_full, ((dyadicCell M k' q').card : ℝ) * l1Dist sys r (k, q) (k', q') :=
          Finset.sum_le_sum (fun q' hq' =>
            hfull_bound q' (Finset.mem_filter.mp hq').1 (Finset.mem_filter.mp hq').2)
      _ ≤ ∑ q' ∈ D, ((dyadicCell M k' q').card : ℝ) * l1Dist sys r (k, q) (k', q') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun q' _ _ => mul_nonneg (by positivity) (l1Dist_nonneg sys r _ _))
      _ = ((dyadicCell M k q).card : ℝ) * descVar sys r h k q := by
          unfold descVar
          dsimp only
          simp_rw [dyadicCell_card]
          rw [← Finset.mul_sum]
          have hexp : M - k = (M - k') + (k' - k) := by omega
          rw [hexp, pow_add]
          push_cast
          have hne : (2 : ℝ) ^ (k' - k) ≠ 0 := by positivity
          calc (2 : ℝ) ^ (M - k') * ∑ q' ∈ D, l1Dist sys r (k, q) (k', q')
              = ((2 : ℝ) ^ (M - k') * (2 : ℝ) ^ (k' - k)) *
                  (((2 : ℝ) ^ (k' - k))⁻¹ * ∑ q' ∈ D, l1Dist sys r (k, q) (k', q')) := by
                rw [mul_assoc ((2 : ℝ) ^ (M - k')), ← mul_assoc ((2 : ℝ) ^ (k' - k)),
                    mul_inv_cancel₀ hne, one_mul]
            _ = _ := rfl
      _ ≤ ((dyadicCell M k q).card : ℝ) * η :=
          mul_le_mul_of_nonneg_left hdesc_le (by positivity)
  have hsum_bdry : ∑ q' ∈ D_bdry, ‖cellDiff q'‖ ≤ 4 * η * ((dyadicCell M k q).card : ℝ) := by
    rcases le_or_gt M (k + h) with hM_le | hkh_lt
    · have hk'_eq : k' = M := Nat.min_eq_left hM_le
      have hbdry_em : D_bdry = ∅ := by
        ext q'
        simp only [D_bdry, D_rem, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨_, hnot_sub⟩ hne
        rw [hk'_eq, dyadicCell_leaf] at hnot_sub hne
        rcases hne with ⟨w, hw⟩
        rcases Finset.mem_inter.mp hw with ⟨hwB, hwq⟩
        rw [Finset.mem_singleton.mp hwq] at hwB
        exact hnot_sub (Finset.singleton_subset_iff.mpr hwB)
      rw [hbdry_em, Finset.sum_empty]
      positivity
    · have hk'_eq : k' = k + h := Nat.min_eq_right hkh_lt.le
      set s := 2 ^ (M - k')
      have hs_pos : 0 < s := Nat.pos_of_ne_zero (by positivity)
      have hsub_pair : D_bdry ⊆ ({a₁ / s, b₁ / s} : Finset ℕ) := by
        intro q' hq'
        rcases Finset.mem_filter.mp hq' with ⟨hq'_rem, ⟨v₀, hv₀⟩⟩
        have hnot_sub : ¬ (dyadicCell M k' q' ⊆ B) := (Finset.mem_filter.mp hq'_rem).2
        rcases Finset.mem_inter.mp hv₀ with ⟨hv₀B, hv₀J⟩
        rw [hB_eq, Finset.mem_Icc] at hv₀B
        have hv₀_div : v₀ / s = q' := mem_dyadicCell_iff.mp hv₀J
        have ha_le : a₁ / s ≤ q' := hv₀_div ▸ Nat.div_le_div_right hv₀B.1
        have hq_le : q' ≤ b₁ / s := hv₀_div ▸ Nat.div_le_div_right hv₀B.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hne_both
        push_neg at hne_both
        have ha_lt : a₁ / s + 1 ≤ q' := by omega
        have hq_lt : q' + 1 ≤ b₁ / s := by omega
        have hm1 : (a₁ / s + 1) * s ≤ q' * s := Nat.mul_le_mul_right s ha_lt
        have hm2 : (q' + 1) * s ≤ (b₁ / s) * s := Nat.mul_le_mul_right s hq_lt
        have hda := Nat.div_add_mod' a₁ s
        have hma := Nat.mod_lt a₁ hs_pos
        have hdb := Nat.div_mul_le_self b₁ s
        have h1 : (a₁ / s + 1) * s = (a₁ / s) * s + s := by rw [Nat.add_mul, Nat.one_mul]
        refine hnot_sub (fun w hw => ?_)
        rw [hB_eq, Finset.mem_Icc]
        simp only [dyadicCell, Finset.mem_Ico] at hw
        change q' * s ≤ w ∧ w < (q' + 1) * s at hw
        omega
      have hcard_bdry : D_bdry.card ≤ 2 :=
        le_trans (Finset.card_le_card hsub_pair) Finset.card_le_two
      have hJ_card_le : (s : ℝ) ≤ η * ((dyadicCell M k q).card : ℝ) := by
        rw [dyadicCell_card]
        have hexp : M - k = (M - k') + h := by omega
        rw [hexp, pow_add]
        push_cast
        have hh_le : ((2 : ℝ)⁻¹) ^ h ≤ η := two_inv_pow_stepH_le hη
        have h2h : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
        dsimp only [s]
        push_cast
        calc (2 : ℝ) ^ (M - k')
            = (((2 : ℝ)⁻¹) ^ h) * ((2 : ℝ) ^ (M - k') * (2 : ℝ) ^ h) := by
              rw [inv_pow]
              have hne : (2 : ℝ) ^ h ≠ 0 := h2h.ne'
              calc (2 : ℝ) ^ (M - k') = (2 : ℝ) ^ (M - k') * ((2 : ℝ) ^ h * ((2 : ℝ) ^ h)⁻¹) := by
                    rw [mul_inv_cancel₀ hne, mul_one]
                _ = ((2 : ℝ) ^ h)⁻¹ * ((2 : ℝ) ^ (M - k') * (2 : ℝ) ^ h) := by ring
          _ ≤ η * ((2 : ℝ) ^ (M - k') * (2 : ℝ) ^ h) :=
              mul_le_mul_of_nonneg_right hh_le (by positivity)
      calc ∑ q' ∈ D_bdry, ‖cellDiff q'‖
          ≤ ∑ _q' ∈ D_bdry, (2 * (s : ℝ)) := by
            refine Finset.sum_le_sum (fun q' hq' => ?_)
            have hq'D : q' ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).1
            have hb := hbdry_each q' hq'D
            rwa [dyadicCell_card] at hb
        _ = (D_bdry.card : ℝ) * (2 * (s : ℝ)) := by simp
        _ ≤ 2 * (2 * (η * ((dyadicCell M k q).card : ℝ))) := by
            have hc2 : (D_bdry.card : ℝ) ≤ 2 := by exact_mod_cast hcard_bdry
            nlinarith [show (0 : ℝ) ≤ s by positivity, show (0 : ℝ) ≤ D_bdry.card by positivity]
        _ = 4 * η * ((dyadicCell M k q).card : ℝ) := by ring
  rw [hdiff_eq, norm_mul]
  have hinv : ‖(B.card : ℂ)⁻¹‖ = (B.card : ℝ)⁻¹ := by
    have hcast : (B.card : ℂ)⁻¹ = (((B.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hinv]
  have hI_le16 : ((dyadicCell M k q).card : ℝ) ≤ 16 * (B.card : ℝ) := by exact_mod_cast hcard_le16
  have htot : ‖∑ q' ∈ D, cellDiff q'‖ ≤ 5 * η * ((dyadicCell M k q).card : ℝ) := by
    calc ‖∑ q' ∈ D, cellDiff q'‖
        ≤ ∑ q' ∈ D, ‖cellDiff q'‖ := norm_sum_le _ _
      _ = (∑ q' ∈ D_full, ‖cellDiff q'‖) + (∑ q' ∈ D_bdry, ‖cellDiff q'‖) := hsum_D
      _ ≤ 5 * η * ((dyadicCell M k q).card : ℝ) := by linarith
  calc (B.card : ℝ)⁻¹ * ‖∑ q' ∈ D, cellDiff q'‖
      ≤ (B.card : ℝ)⁻¹ * (5 * η * ((dyadicCell M k q).card : ℝ)) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ ≤ (B.card : ℝ)⁻¹ * (5 * η * (16 * (B.card : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_le16 (by positivity))
          (by positivity)
    _ = 80 * η * ((B.card : ℝ)⁻¹ * (B.card : ℝ)) := by ring
    _ = 80 * η := by rw [inv_mul_cancel₀ hBpos.ne', mul_one]

/-! ### 5. Stopping Nodes, Mesh, Indicator Probabilities, `(H)`, and `(J)` -/

private def stopAt (cond : ℕ × ℕ → ℕ × ℕ → Bool) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | k + 1, q =>
    let anc := stopAt cond k (q / 2)
    if cond anc (k + 1, q) then (k + 1, q) else anc

private def isNonRootStop (cond : ℕ × ℕ → ℕ × ℕ → Bool) (k q : ℕ) : Bool :=
  match k with
  | 0 => false
  | k' + 1 => cond (stopAt cond k' (q / 2)) (k' + 1, q)

private def selStop (cond : ℕ × ℕ → ℕ × ℕ → Bool) (M k q : ℕ) : Bool :=
  decide (k = 0 ∨ k = M) || isNonRootStop cond k q

private lemma stopAt_fst_le (cond : ℕ × ℕ → ℕ × ℕ → Bool) :
    ∀ k q, (stopAt cond k q).1 ≤ k
  | 0, _ => le_rfl
  | k + 1, q => by
    dsimp only [stopAt]
    split_ifs
    · exact le_rfl
    · exact le_trans (stopAt_fst_le cond k (q / 2)) (Nat.le_succ k)

private lemma stopAt_snd_eq (cond : ℕ × ℕ → ℕ × ℕ → Bool) :
    ∀ k q, q < 2 ^ k → (stopAt cond k q).2 = q / 2 ^ (k - (stopAt cond k q).1)
  | 0, q, hq => by
    have hq0 : q = 0 := by omega
    subst hq0; simp [stopAt]
  | k + 1, q, hq => by
    dsimp only [stopAt]
    split_ifs
    · simp
    · have hq2 : q / 2 < 2 ^ k := by rw [pow_succ] at hq; omega
      have ih := stopAt_snd_eq cond k (q / 2) hq2
      have hle := stopAt_fst_le cond k (q / 2)
      rw [ih, Nat.div_div_eq_div_mul]
      have hexp : 2 * 2 ^ (k - (stopAt cond k (q / 2)).1) =
          2 ^ ((k + 1) - (stopAt cond k (q / 2)).1) := by
        rw [← pow_succ']
        congr 1
        omega
      rw [hexp]

private lemma stopAt_props (cond : ℕ × ℕ → ℕ × ℕ → Bool) {M k q : ℕ}
    (hk : k ≤ M) (hq : q < 2 ^ k) :
    let s := stopAt cond k q
    s.1 ≤ k ∧ s.2 < 2 ^ s.1 ∧ dyadicCell M k q ⊆ dyadicCell M s.1 s.2 ∧
    (s = (0, 0) ∨ (1 ≤ s.1 ∧ isNonRootStop cond s.1 s.2 = true)) := by
  intro s
  have h1 : s.1 ≤ k := stopAt_fst_le cond k q
  have h2_eq : s.2 = q / 2 ^ (k - s.1) := stopAt_snd_eq cond k q hq
  have h2 : s.2 < 2 ^ s.1 := by
    rw [h2_eq]
    by_contra hge
    push_neg at hge
    have hm1 : 2 ^ s.1 * 2 ^ (k - s.1) ≤ (q / 2 ^ (k - s.1)) * 2 ^ (k - s.1) :=
      Nat.mul_le_mul_right _ hge
    have hm2 : 2 ^ s.1 * 2 ^ (k - s.1) = 2 ^ k := by rw [← pow_add, Nat.add_sub_of_le h1]
    have hm3 : (q / 2 ^ (k - s.1)) * 2 ^ (k - s.1) ≤ q := Nat.div_mul_le_self q _
    omega
  have h3 : dyadicCell M k q ⊆ dyadicCell M s.1 s.2 := by
    rw [h2_eq]
    exact dyadicCell_subset_of_le h1 hk
  have h4_aux : ∀ k' q', stopAt cond k' q' = (0, 0) ∨
      (1 ≤ (stopAt cond k' q').1 ∧ isNonRootStop cond (stopAt cond k' q').1 (stopAt cond k' q').2 = true) := by
    intro k'
    induction k' with
    | zero => intro _; exact Or.inl rfl
    | succ k' ih =>
      intro q'
      dsimp only [stopAt]
      split_ifs with hc
      · exact Or.inr ⟨by omega, hc⟩
      · exact ih (q' / 2)
  have h4 : s = (0, 0) ∨ (1 ≤ s.1 ∧ isNonRootStop cond s.1 s.2 = true) := h4_aux k q
  exact ⟨h1, h2, h3, h4⟩

private lemma stopAt_not_cond (cond : ℕ × ℕ → ℕ × ℕ → Bool)
    (hrefl : ∀ n, cond n n = false) :
    ∀ k q, (k = 0 → q = 0) → cond (stopAt cond k q) (k, q) = false
  | 0, q, h0 => by
    rw [h0 rfl]; exact hrefl (0, 0)
  | k + 1, q, _ => by
    dsimp only [stopAt]
    split_ifs with hc
    · exact hrefl (k + 1, q)
    · exact Bool.eq_false_iff.mpr hc

private lemma nonRootStop_sum_le_treeEdgeSum (cond : ℕ × ℕ → ℕ × ℕ → Bool)
    (f : ℕ × ℕ → ℕ × ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M,
      ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop cond k q = true),
        f (stopAt cond (k - 1) (q / 2)) (k, q) ≤
      treeEdgeSum (selStop cond M) f M := by
  cases M with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by
      ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    simp [hempty, treeEdgeSum]
  | succ rem_M =>
    set M' := rem_M + 1
    have hsub_ind : ∀ (rem : ℕ), rem < M' → ∀ q,
        ∑ k ∈ Finset.Icc (M' - rem) M',
          ∑ q' ∈ (Finset.Ico (q * 2 ^ (k - (M' - rem))) ((q + 1) * 2 ^ (k - (M' - rem)))).filter
            (fun q' => isNonRootStop cond k q' = true),
            f (stopAt cond (k - 1) (q' / 2)) (k, q') ≤
        subTreeEdgeSum (selStop cond M') f M' rem q
          (stopAt cond (M' - rem - 1) (q / 2)) := by
      intro rem
      induction rem with
      | zero =>
        intro _ q
        simp only [Nat.sub_zero]
        have hIcc : Finset.Icc M' M' = {M'} := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        have hIco : Finset.Ico (q * 1) ((q + 1) * 1) = {q} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hIcc, Finset.sum_singleton, Nat.sub_self, pow_zero, hIco]
        dsimp only [subTreeEdgeSum]
        by_cases hs : isNonRootStop cond M' q = true
        · have hf_eq : ({q} : Finset ℕ).filter (fun q' => isNonRootStop cond M' q' = true) = {q} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hs⟩⟩
          rw [hf_eq, Finset.sum_singleton]
        · have hf_em : ({q} : Finset ℕ).filter (fun q' => isNonRootStop cond M' q' = true) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, h⟩; exact hs h
          rw [hf_em, Finset.sum_empty]
          exact hf _ _
      | succ rem ih =>
        intro hrem q
        set k₀ := M' - (rem + 1)
        have hk₀_pos : 1 ≤ k₀ := by omega
        have hk₀_lt : k₀ < M' := by omega
        have hMrem : M' - rem = k₀ + 1 := by omega
        have hIcc_split : Finset.Icc k₀ M' = {k₀} ∪ Finset.Icc (k₀ + 1) M' := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
        have hIcc_disj : Disjoint ({k₀} : Finset ℕ) (Finset.Icc (k₀ + 1) M') := by
          rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
        rw [hIcc_split, Finset.sum_union hIcc_disj,
            Finset.sum_singleton]
        have hIco0 : Finset.Ico (q * 2 ^ (k₀ - k₀)) ((q + 1) * 2 ^ (k₀ - k₀)) = {q} := by
          simp only [Nat.sub_self, pow_zero, mul_one]
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hIco0]
        have hchild_sum :
            ∑ k ∈ Finset.Icc (k₀ + 1) M',
              ∑ q' ∈ (Finset.Ico (q * 2 ^ (k - k₀)) ((q + 1) * 2 ^ (k - k₀))).filter
                (fun q' => isNonRootStop cond k q' = true),
                f (stopAt cond (k - 1) (q' / 2)) (k, q') =
            (∑ k ∈ Finset.Icc (M' - rem) M',
              ∑ q' ∈ (Finset.Ico (2 * q * 2 ^ (k - (M' - rem)))
                ((2 * q + 1) * 2 ^ (k - (M' - rem)))).filter
                (fun q' => isNonRootStop cond k q' = true),
                f (stopAt cond (k - 1) (q' / 2)) (k, q')) +
            (∑ k ∈ Finset.Icc (M' - rem) M',
              ∑ q' ∈ (Finset.Ico ((2 * q + 1) * 2 ^ (k - (M' - rem)))
                ((2 * q + 1 + 1) * 2 ^ (k - (M' - rem)))).filter
                (fun q' => isNonRootStop cond k q' = true),
                f (stopAt cond (k - 1) (q' / 2)) (k, q')) := by
          rw [hMrem, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hle : k₀ + 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rcases Ico_two_pow_succ q (k - (k₀ + 1)) with ⟨hd, hu⟩
          have hs1 : k - (k₀ + 1) + 1 = k - k₀ := by omega
          rw [hs1] at hu
          have hdf : Disjoint
              ((Finset.Ico (2 * q * 2 ^ (k - (k₀ + 1))) ((2 * q + 1) * 2 ^ (k - (k₀ + 1)))).filter
                (fun q' => isNonRootStop cond k q' = true))
              ((Finset.Ico ((2 * q + 1) * 2 ^ (k - (k₀ + 1)))
                ((2 * q + 1 + 1) * 2 ^ (k - (k₀ + 1)))).filter
                (fun q' => isNonRootStop cond k q' = true)) :=
            Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
          rw [← Finset.sum_union hdf]
          congr 1
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, ← or_and_right]
          rw [← Finset.mem_union, hu]
        rw [hchild_sum]
        have hsel_eq : selStop cond M' k₀ q = isNonRootStop cond k₀ q := by
          unfold selStop
          have hd : decide (k₀ = 0 ∨ k₀ = M') = false := by
            rw [decide_eq_false_iff_not]; omega
          rw [hd, Bool.false_or]
        have hstop_eq : stopAt cond k₀ q =
            if isNonRootStop cond k₀ q then (k₀, q)
            else stopAt cond (k₀ - 1) (q / 2) := by
          have hk₀_succ : k₀ = (k₀ - 1) + 1 := by omega
          conv_lhs => rw [hk₀_succ]
          dsimp only [stopAt]
          unfold isNonRootStop
          cases hkc : k₀ with
          | zero => omega
          | succ k' =>
            simp only [Nat.add_sub_cancel]
        have hdivL : (2 * q) / 2 = q := by omega
        have hdivR : (2 * q + 1) / 2 = q := by omega
        have hkrem1 : M' - rem - 1 = k₀ := by omega
        have ihL := ih (by omega) (2 * q)
        have ihR := ih (by omega) (2 * q + 1)
        rw [hkrem1, hdivL] at ihL
        rw [hkrem1, hdivR] at ihR
        dsimp only [subTreeEdgeSum]
        change _ ≤ if selStop cond M' k₀ q then _ else _
        rw [hsel_eq]
        split_ifs with hs
        · rw [hstop_eq, if_pos hs] at ihL ihR
          have hf_eq : ({q} : Finset ℕ).filter (fun q' => isNonRootStop cond k₀ q' = true) = {q} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hs⟩⟩
          rw [hf_eq, Finset.sum_singleton]
          linarith
        · rw [hstop_eq, if_neg hs] at ihL ihR
          have hf_em : ({q} : Finset ℕ).filter (fun q' => isNonRootStop cond k₀ q' = true) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, h⟩; exact hs h
          rw [hf_em, Finset.sum_empty]
          linarith
    have h0 := hsub_ind rem_M (by omega) 0
    have h1 := hsub_ind rem_M (by omega) 1
    have hMrem : M' - rem_M = 1 := by omega
    rw [hMrem] at h0 h1
    simp only [Nat.sub_self, Nat.zero_div, Nat.div_eq_of_lt (by decide : 1 < 2), stopAt] at h0 h1
    dsimp only [treeEdgeSum]
    change _ ≤ subTreeEdgeSum (selStop cond M') f M' rem_M 0 (0, 0) +
      subTreeEdgeSum (selStop cond M') f M' rem_M 1 (0, 0)
    have htot :
        ∑ k ∈ Finset.Icc 1 M',
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop cond k q = true),
            f (stopAt cond (k - 1) (q / 2)) (k, q) =
        (∑ k ∈ Finset.Icc 1 M',
          ∑ q' ∈ (Finset.Ico (0 * 2 ^ (k - 1)) ((0 + 1) * 2 ^ (k - 1))).filter
            (fun q' => isNonRootStop cond k q' = true),
            f (stopAt cond (k - 1) (q' / 2)) (k, q')) +
        (∑ k ∈ Finset.Icc 1 M',
          ∑ q' ∈ (Finset.Ico (1 * 2 ^ (k - 1)) ((1 + 1) * 2 ^ (k - 1))).filter
            (fun q' => isNonRootStop cond k q' = true),
            f (stopAt cond (k - 1) (q' / 2)) (k, q')) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rcases Ico_two_pow_succ 0 (k - 1) with ⟨hd, hu⟩
      simp only [zero_mul, mul_zero, zero_add, one_mul] at hd hu
      have hs1 : k - 1 + 1 = k := by omega
      rw [hs1] at hu
      have hdf : Disjoint
          ((Finset.Ico 0 (2 ^ (k - 1))).filter (fun q' => isNonRootStop cond k q' = true))
          ((Finset.Ico (2 ^ (k - 1)) ((1 + 1) * 2 ^ (k - 1))).filter
            (fun q' => isNonRootStop cond k q' = true)) :=
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
      simp only [zero_mul, zero_add, one_mul]
      rw [← Finset.sum_union hdf]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, ← or_and_right]
      rw [← Finset.mem_union, hu]
      simp only [Finset.mem_Ico, Finset.mem_range, Nat.zero_le, true_and]
    linarith

private def pathStopDepth (cond : ℕ × ℕ → ℕ × ℕ → Bool) (M u k : ℕ) : ℕ :=
  (stopAt cond k (u / 2 ^ (M - k))).1

private lemma pathStopDepth_mono (cond : ℕ × ℕ → ℕ × ℕ → Bool) (M u : ℕ) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ M → pathStopDepth cond M u k₁ ≤ pathStopDepth cond M u k₂ := by
  have hstep : ∀ k < M, pathStopDepth cond M u k ≤ pathStopDepth cond M u (k + 1) := by
    intro k hk
    unfold pathStopDepth
    have hdiv : (u / 2 ^ (M - (k + 1))) / 2 = u / 2 ^ (M - k) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
      have hexp : M - (k + 1) + 1 = M - k := by omega
      rw [hexp]
    dsimp only [stopAt]
    rw [hdiv]
    split_ifs
    · exact le_trans (stopAt_fst_le cond k (u / 2 ^ (M - k))) (Nat.le_succ k)
    · exact le_rfl
  intro k₁ k₂ hk12 hk2M
  induction hk12 with
  | refl => exact le_rfl
  | @step m hkm ih =>
    exact le_trans (ih (by omega)) (hstep m (by omega))

/-! #### Mesh of subintervals on exceptional nodes -/

private noncomputable def meshStep (I : Finset ℕ) (η : ℝ) : ℕ :=
  max 1 (Nat.floor (η * (I.card : ℝ) / 64))

private noncomputable def meshGrid (M k q : ℕ) (η : ℝ) : Finset ℕ :=
  let I := dyadicCell M k q
  let g := meshStep I η
  let L₀ := q * 2 ^ (M - k)
  (Finset.range (I.card / g + 1)).image (fun j => L₀ + j * g)

private noncomputable def meshIntervals (M k q : ℕ) (η : ℝ) : Finset (Finset ℕ) :=
  let I := dyadicCell M k q
  let G := meshGrid M k q η
  ((G ×ˢ G).image (fun p => Finset.Icc p.1 p.2)).filter
    (fun B => B.Nonempty ∧ B ⊆ I ∧ I.card ≤ 32 * B.card)

private lemma meshIntervals_card_le (M k q : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ((meshIntervals M k q η).card : ℝ) ≤ 17000 * (1 / η) ^ 2 := by
  set I := dyadicCell M k q
  set g := meshStep I η
  set G := meshGrid M k q η
  have hg_pos : 1 ≤ g := le_max_left 1 _
  have hg_rpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have h1_eta : 2 ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
  have hG_card : (G.card : ℝ) ≤ 130 * (1 / η) := by
    have hc1 : G.card ≤ I.card / g + 1 :=
      le_trans Finset.card_image_le (by rw [Finset.card_range])
    have hc2 : ((I.card / g : ℕ) : ℝ) ≤ (I.card : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hg_rpos]
      exact_mod_cast Nat.div_mul_le_self I.card g
    have hdiv_le : (I.card : ℝ) / (g : ℝ) ≤ 128 * (1 / η) := by
      rcases lt_or_ge (η * (I.card : ℝ) / 64) 1 with hsmall | hlarge
      · have hI_lt : (I.card : ℝ) < 64 * (1 / η) := by
          have h1 : η * (I.card : ℝ) < 64 := by
            have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 64)).mp hsmall
            linarith
          rw [mul_one_div, lt_div_iff₀' hη0]
          exact h1
        have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
        calc (I.card : ℝ) / (g : ℝ) ≤ (I.card : ℝ) / 1 := by
              rw [div_le_div_iff₀ hg_rpos zero_lt_one]; nlinarith [show (0 : ℝ) ≤ I.card by positivity]
          _ ≤ 64 * (1 / η) := by linarith
          _ ≤ 128 * (1 / η) := by linarith
      · set fn := Nat.floor (η * (I.card : ℝ) / 64)
        have hlt_add1 : η * (I.card : ℝ) / 64 < (fn : ℝ) + 1 :=
          Nat.lt_floor_add_one (η * (I.card : ℝ) / 64)
        have hfn_pos : 1 ≤ fn := by
          by_contra h0
          have hfn0 : fn = 0 := by omega
          rw [hfn0, Nat.cast_zero, zero_add] at hlt_add1
          linarith
        have hg_eq : g = fn := max_eq_right hfn_pos
        have hle_2g : η * (I.card : ℝ) / 64 ≤ 2 * (g : ℝ) := by
          rw [hg_eq]
          have hfn1 : (1 : ℝ) ≤ (fn : ℝ) := by exact_mod_cast hfn_pos
          linarith
        rw [div_le_iff₀ hg_rpos]
        have hm : η * (I.card : ℝ) ≤ 128 * (g : ℝ) := by linarith
        calc (I.card : ℝ) = (1 / η) * (η * (I.card : ℝ)) := by
              rw [← mul_assoc, one_div_mul_cancel hη0.ne', one_mul]
          _ ≤ (1 / η) * (128 * (g : ℝ)) := mul_le_mul_of_nonneg_left hm (by positivity)
          _ = 128 * (1 / η) * (g : ℝ) := by ring
    have hc1_r : (G.card : ℝ) ≤ ((I.card / g : ℕ) : ℝ) + 1 := by exact_mod_cast hc1
    linarith
  have hM_card : (meshIntervals M k q η).card ≤ G.card * G.card := by
    unfold meshIntervals
    calc (((G ×ˢ G).image (fun p => Finset.Icc p.1 p.2)).filter _).card
        ≤ ((G ×ˢ G).image (fun p => Finset.Icc p.1 p.2)).card := Finset.card_filter_le _ _
      _ ≤ (G ×ˢ G).card := Finset.card_image_le
      _ = G.card * G.card := Finset.card_product G G
  calc ((meshIntervals M k q η).card : ℝ)
      ≤ (G.card : ℝ) * (G.card : ℝ) := by exact_mod_cast hM_card
    _ ≤ (130 * (1 / η)) * (130 * (1 / η)) :=
        mul_le_mul hG_card hG_card (by positivity) (by positivity)
    _ ≤ 17000 * (1 / η) ^ 2 := by nlinarith [sq_nonneg (1 / η)]

private lemma meshIntervals_approx {M k q : ℕ} {η : ℝ} {B : Finset ℕ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hadm : IsAdmissible (dyadicCell M k q) B) :
    ∃ B' ∈ meshIntervals M k q η,
      ∀ {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX]
        {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
        (sys : DyadicGroupingSystem M μX b φ C a) (r u : ℕ) (x : X),
        ‖S_cut sys r k q B u x - S_cut sys r k q B' u x‖ ≤ η := by
  set I := dyadicCell M k q
  set g := meshStep I η
  set L₀ := q * 2 ^ (M - k)
  set N_I := 2 ^ (M - k)
  have hI_card : I.card = N_I := dyadicCell_card M k q
  rcases hadm with ⟨a₁, b₁, hab, rfl, hBI, hcard16⟩
  have ha₁_mem : a₁ ∈ I := hBI (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
  have hb₁_mem : b₁ ∈ I := hBI (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
  simp only [I, dyadicCell, Finset.mem_Ico] at ha₁_mem hb₁_mem
  have hR_eq : (q + 1) * 2 ^ (M - k) = L₀ + N_I := by
    dsimp only [L₀, N_I]; rw [Nat.add_mul, Nat.one_mul]
  rw [hR_eq] at ha₁_mem hb₁_mem
  have hg_pos : 1 ≤ g := le_max_left 1 _
  suffices hex : ∃ B' ∈ meshIntervals M k q η,
      B'.Nonempty ∧ B' ⊆ Finset.Icc a₁ b₁ ∧
      2 * ((((Finset.Icc a₁ b₁).card : ℝ) - (B'.card : ℝ)) / ((Finset.Icc a₁ b₁).card : ℝ)) ≤ η by
    rcases hex with ⟨B', hB'_mem, hB'_ne, hB'_sub, hB'_diff⟩
    refine ⟨B', hB'_mem, ?_⟩
    intro X _ μX _ b φ C a sys r u x
    let f : ℕ → ℂ := fun v => if sys.birthLevel r v ≤ k then (b v : ℂ) * φ v u x else 0
    have hf : ∀ v, ‖f v‖ ≤ 1 := by
      intro v; dsimp only [f]
      split_ifs
      · exact norm_b_mul_φ_le_one sys v u x
      · simp
    have hS_eq : ∀ A : Finset ℕ, S_cut sys r k q A u x = ((A.card : ℂ)⁻¹) * ∑ v ∈ A, f v := by
      intro A
      unfold S_cut
      rw [Finset.sum_filter]
    rw [hS_eq, hS_eq]
    exact le_trans (norm_avg_sub_of_subset f hf hB'_sub hB'_ne) hB'_diff
  rcases eq_or_lt_of_le hg_pos with hg1 | hg_gt1
  · have hg_eq1 : g = 1 := hg1.symm
    refine ⟨Finset.Icc a₁ b₁, ?_, ⟨a₁, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩, Finset.Subset.refl _, ?_⟩
    · unfold meshIntervals
      refine Finset.mem_filter.mpr ⟨?_, ⟨a₁, Finset.mem_Icc.mpr ⟨le_rfl, hab⟩⟩, hBI,
        le_trans hcard16 (by omega)⟩
      refine Finset.mem_image.mpr ⟨(a₁, b₁), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · unfold meshGrid
        refine Finset.mem_image.mpr ⟨a₁ - L₀, ?_, ?_⟩
        · simp only [Finset.mem_range]
          change a₁ - L₀ < I.card / g + 1
          rw [hI_card, hg_eq1, Nat.div_one]
          omega
        · change L₀ + (a₁ - L₀) * g = a₁
          rw [hg_eq1, mul_one]; omega
      · unfold meshGrid
        refine Finset.mem_image.mpr ⟨b₁ - L₀, ?_, ?_⟩
        · simp only [Finset.mem_range]
          change b₁ - L₀ < I.card / g + 1
          rw [hI_card, hg_eq1, Nat.div_one]
          omega
        · change L₀ + (b₁ - L₀) * g = b₁
          rw [hg_eq1, mul_one]; omega
    · simp only [sub_self, zero_div, mul_zero]
      exact hη0.le
  · have hg_floor : g = Nat.floor (η * (I.card : ℝ) / 64) := by
      dsimp only [g, meshStep] at hg_gt1 ⊢
      have hnot : ¬ (Nat.floor (η * (I.card : ℝ) / 64) ≤ 1) := by
        intro hle
        rw [max_eq_left hle] at hg_gt1
        omega
      exact max_eq_right (by omega)
    have hg_le : (g : ℝ) ≤ η * (N_I : ℝ) / 64 := by
      rw [hg_floor, ← hI_card]
      exact Nat.floor_le (by positivity)
    have hB_card : (Finset.Icc a₁ b₁).card = b₁ + 1 - a₁ := Nat.card_Icc _ _
    have hB_ge_8g : 8 * g ≤ (Finset.Icc a₁ b₁).card := by
      have hr : (8 * (g : ℝ)) ≤ ((Finset.Icc a₁ b₁).card : ℝ) := by
        have h16 : (N_I : ℝ) ≤ 16 * ((Finset.Icc a₁ b₁).card : ℝ) := by
          rw [← hI_card]; exact_mod_cast hcard16
        have hg_128 : (g : ℝ) ≤ (N_I : ℝ) / 128 := by nlinarith [show (0 : ℝ) ≤ N_I by positivity]
        linarith
      exact_mod_cast hr
    set d₁ := a₁ - L₀
    set j₁ := (d₁ + g - 1) / g
    set a' := L₀ + j₁ * g
    set d₂ := b₁ - L₀
    set j₂ := d₂ / g
    set b' := L₀ + j₂ * g
    have hd₁_bounds : d₁ ≤ j₁ * g ∧ j₁ * g ≤ d₁ + g - 1 := by
      have hdiv := Nat.div_add_mod' (d₁ + g - 1) g
      have hmod := Nat.mod_lt (d₁ + g - 1) (by omega : 0 < g)
      change d₁ ≤ (d₁ + g - 1) / g * g ∧ (d₁ + g - 1) / g * g ≤ d₁ + g - 1
      omega
    have hd₂_bounds : j₂ * g ≤ d₂ ∧ d₂ ≤ j₂ * g + g - 1 := by
      have hdiv := Nat.div_add_mod' d₂ g
      have hmod := Nat.mod_lt d₂ (by omega : 0 < g)
      change (d₂ / g) * g ≤ d₂ ∧ d₂ ≤ (d₂ / g) * g + g - 1
      omega
    have ha'_bounds : a₁ ≤ a' ∧ a' ≤ a₁ + g - 1 := by omega
    have hb'_bounds : b' ≤ b₁ ∧ b₁ ≤ b' + g - 1 := by omega
    have ha'b' : a' ≤ b' := by omega
    set B' := Finset.Icc a' b'
    have hB'_card : B'.card = b' + 1 - a' := Nat.card_Icc _ _
    have hB'_sub : B' ⊆ Finset.Icc a₁ b₁ := by
      intro w hw
      simp only [B', Finset.mem_Icc] at hw ⊢
      omega
    have hdiff_le : (Finset.Icc a₁ b₁).card - B'.card ≤ 2 * g := by omega
    have h32 : I.card ≤ 32 * B'.card := by
      have hcard_le_B : B'.card ≤ (Finset.Icc a₁ b₁).card := Finset.card_le_card hB'_sub
      have hdiff_r : ((Finset.Icc a₁ b₁).card : ℝ) - (B'.card : ℝ) ≤ 2 * (g : ℝ) := by
        rw [← Nat.cast_sub hcard_le_B]
        exact_mod_cast hdiff_le
      have h16 : (N_I : ℝ) ≤ 16 * ((Finset.Icc a₁ b₁).card : ℝ) := by
        rw [← hI_card]; exact_mod_cast hcard16
      have hg_128 : (g : ℝ) ≤ (N_I : ℝ) / 128 := by nlinarith [show (0 : ℝ) ≤ N_I by positivity]
      have h32_r : (I.card : ℝ) ≤ 32 * (B'.card : ℝ) := by
        rw [hI_card]; linarith
      exact_mod_cast h32_r
    have hj₁_le_j₂ : j₁ ≤ j₂ := by
      by_contra hgt
      push_neg at hgt
      have hm : (j₂ + 1) * g ≤ j₁ * g := Nat.mul_le_mul_right g hgt
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    have hj₂_lt : j₂ < I.card / g + 1 := by
      rw [hI_card]
      have hd2_lt : d₂ ≤ N_I := by omega
      have hdiv_le : d₂ / g ≤ N_I / g := Nat.div_le_div_right hd2_lt
      omega
    have hB'_mem : B' ∈ meshIntervals M k q η := by
      unfold meshIntervals
      refine Finset.mem_filter.mpr ⟨?_, ⟨a', Finset.mem_Icc.mpr ⟨le_rfl, ha'b'⟩⟩,
        Finset.Subset.trans hB'_sub hBI, h32⟩
      refine Finset.mem_image.mpr ⟨(a', b'), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · unfold meshGrid
        exact Finset.mem_image.mpr ⟨j₁, Finset.mem_range.mpr (lt_of_le_of_lt hj₁_le_j₂ hj₂_lt), rfl⟩
      · unfold meshGrid
        exact Finset.mem_image.mpr ⟨j₂, Finset.mem_range.mpr hj₂_lt, rfl⟩
    refine ⟨B', hB'_mem, ⟨a', Finset.mem_Icc.mpr ⟨le_rfl, ha'b'⟩⟩, hB'_sub, ?_⟩
    have hcard_le_B : B'.card ≤ (Finset.Icc a₁ b₁).card := Finset.card_le_card hB'_sub
    have hdiff_r : ((Finset.Icc a₁ b₁).card : ℝ) - (B'.card : ℝ) ≤ 2 * (g : ℝ) := by
      rw [← Nat.cast_sub hcard_le_B]
      exact_mod_cast hdiff_le
    have hB_pos : (0 : ℝ) < ((Finset.Icc a₁ b₁).card : ℝ) := by
      have hpos_nat : 0 < (Finset.Icc a₁ b₁).card := by rw [hB_card]; omega
      exact_mod_cast hpos_nat
    have h16 : (N_I : ℝ) ≤ 16 * ((Finset.Icc a₁ b₁).card : ℝ) := by
      rw [← hI_card]; exact_mod_cast hcard16
    have hNI_pos : (0 : ℝ) < (N_I : ℝ) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hB_pos, mul_comm (2 : ℝ)]
    calc (((Finset.Icc a₁ b₁).card : ℝ) - (B'.card : ℝ)) * 2
        ≤ (2 * (g : ℝ)) * 2 := mul_le_mul_of_nonneg_right hdiff_r (by norm_num)
      _ ≤ 4 * (η * (N_I : ℝ) / 64) := by linarith
      _ = η * ((N_I : ℝ) / 16) := by ring
      _ ≤ η * ((Finset.Icc a₁ b₁).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hη0.le
          linarith

/-! #### Indicator probabilities and residual mean-square bound -/

private noncomputable def prob {X : Type*} [MeasurableSpace X] (μX : Measure X) (s : Set X) : ℝ :=
  ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μX

private lemma integrable_indicator_one {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {s : Set X} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ => (1 : ℝ))) μX := by
  refine Integrable.of_mem_Icc 0 1 (measurable_const.indicator hs).aemeasurable
    (Eventually.of_forall (fun x => ?_))
  by_cases hx : x ∈ s <;> simp [hx]

private lemma prob_nonneg {X : Type*} [MeasurableSpace X] (μX : Measure X) (s : Set X) :
    0 ≤ prob μX s := by
  unfold prob
  refine integral_nonneg (fun x => ?_)
  by_cases hx : x ∈ s <;> simp [hx]

private lemma prob_empty {X : Type*} [MeasurableSpace X] (μX : Measure X) :
    prob μX ∅ = 0 := by
  simp [prob]

private lemma prob_union_le {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {s₁ s₂ : Set X} (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) :
    prob μX (s₁ ∪ s₂) ≤ prob μX s₁ + prob μX s₂ := by
  unfold prob
  rw [← integral_add (integrable_indicator_one hs₁) (integrable_indicator_one hs₂)]
  refine integral_mono (integrable_indicator_one (hs₁.union hs₂))
    ((integrable_indicator_one hs₁).add (integrable_indicator_one hs₂)) (fun x => ?_)
  by_cases h1 : x ∈ s₁ <;> by_cases h2 : x ∈ s₂ <;> simp [h1, h2]

private lemma prob_biUnion_le {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {ι : Type*} [DecidableEq ι] (F : Finset ι) (s : ι → Set X)
    (hs : ∀ i ∈ F, MeasurableSet (s i)) :
    prob μX (⋃ i ∈ F, s i) ≤ ∑ i ∈ F, prob μX (s i) := by
  unfold prob
  rw [← integral_finsetSum F (fun i hi => integrable_indicator_one (hs i hi))]
  have hmeas_U : MeasurableSet (⋃ i ∈ F, s i) := Finset.measurableSet_biUnion F hs
  have hint_sum : Integrable (fun x => ∑ i ∈ F, (s i).indicator (fun _ => (1 : ℝ)) x) μX := by
    refine Integrable.of_mem_Icc 0 (F.card : ℝ)
      (Finset.measurable_sum F (fun i hi => measurable_const.indicator (hs i hi))).aemeasurable
      (Eventually.of_forall (fun x => ⟨Finset.sum_nonneg (fun i _ => by
        by_cases hx : x ∈ s i <;> simp [hx]), ?_⟩))
    calc ∑ i ∈ F, (s i).indicator (fun _ => (1 : ℝ)) x
        ≤ ∑ _i ∈ F, (1 : ℝ) := Finset.sum_le_sum (fun i _ => by
          by_cases hx : x ∈ s i <;> simp [hx])
      _ = (F.card : ℝ) := by simp
  refine integral_mono (integrable_indicator_one hmeas_U) hint_sum (fun x => ?_)
  by_cases hx : x ∈ ⋃ i ∈ F, s i
  · simp only [Set.indicator_of_mem hx]
    rcases Set.mem_iUnion₂.mp hx with ⟨i₀, hi₀F, hxi₀⟩
    calc (1 : ℝ) = (s i₀).indicator (fun _ => (1 : ℝ)) x := by simp [hxi₀]
      _ ≤ ∑ i ∈ F, (s i).indicator (fun _ => (1 : ℝ)) x :=
          Finset.single_le_sum (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x) hi₀F
  · simp only [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)

private lemma mul_prob_lt_le_integral {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {g : X → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g μX)
    (hg_nn : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 ≤ c) :
    c * prob μX {x | c < g x} ≤ ∫ x, g x ∂μX := by
  set s : Set X := {x | c < g x}
  have hs : MeasurableSet s := measurableSet_lt measurable_const hg_meas
  unfold prob
  rw [← integral_const_mul]
  have hint_c : Integrable (fun x => c * s.indicator (fun _ => (1 : ℝ)) x) μX := by
    refine Integrable.of_mem_Icc 0 c
      (measurable_const.mul (measurable_const.indicator hs)).aemeasurable
      (Eventually.of_forall (fun x => ?_))
    by_cases hx : x ∈ s <;> simp [hx, hc]
  refine integral_mono hint_c hg_int (fun x => ?_)
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx, mul_one]
    exact ( hx : c < g x ).le
  · simp only [Set.indicator_of_notMem hx, mul_zero]
    exact hg_nn x

private lemma measurable_S_cut_diff_sq {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k q : ℕ) (B : Finset ℕ) (u : ℕ) :
    Measurable (fun x => ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ^ 2) := by
  have hmS : ∀ r', Measurable (fun x => S_cut sys r' k q B u x) := by
    intro r'
    unfold S_cut
    exact measurable_const.mul (Finset.measurable_sum _ (fun v _ =>
      measurable_const.mul (sys.hφ_meas v u)))
  exact (((hmS r).sub (hmS (r + 1))).norm).pow_const 2

private lemma integrable_S_cut_diff_sq {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r k q : ℕ) (B : Finset ℕ) (u : ℕ) :
    Integrable (fun x => ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ^ 2) μX := by
  refine Integrable.of_mem_Icc 0 4 (measurable_S_cut_diff_sq sys r k q B u).aemeasurable
    (Eventually.of_forall (fun x => ⟨sq_nonneg _, ?_⟩))
  have h1 := norm_S_cut_le_one sys r k q B u x
  have h2 := norm_S_cut_le_one sys (r + 1) k q B u x
  have htr := norm_sub_le (S_cut sys r k q B u x) (S_cut sys (r + 1) k q B u x)
  have hnn := norm_nonneg (S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x)
  nlinarith

private lemma residual_diff_sq_bound {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) {k q : ℕ} {B : Finset ℕ}
    (hk : k ≤ M) (hq : q < 2 ^ k) (hBI : B ⊆ dyadicCell M k q)
    (hcard32 : (dyadicCell M k q).card ≤ 32 * B.card) :
    ∑ u ∈ dyadicCell M k q,
      ∫ x, ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ^ 2 ∂μX ≤
      4096 * C * ((dyadicCell M k q).card : ℝ) * (δ_cut r) ^ a := by
  set I := dyadicCell M k q
  have hI_pos_nat : 0 < I.card := by rw [dyadicCell_card]; exact Nat.pos_of_ne_zero (by positivity)
  have hB_pos_nat : 0 < B.card := by omega
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_pos_nat
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB_pos_nat
  have h32_r : (I.card : ℝ) ≤ 32 * (B.card : ℝ) := by exact_mod_cast hcard32
  set resNormSq : ℕ → ℕ → X → ℝ := fun r' u x =>
    ‖((I.card : ℂ)⁻¹) * ∑ v ∈ B.filter (fun v => k < sys.birthLevel r' v),
      (b v : ℂ) * φ v u x‖ ^ 2
  have hint_res : ∀ r' u, Integrable (resNormSq r' u) μX := by
    intro r' u
    have hmeas : Measurable (resNormSq r' u) :=
      ((measurable_const.mul (Finset.measurable_sum _ (fun v _ =>
        measurable_const.mul (sys.hφ_meas v u)))).norm).pow_const 2
    refine Integrable.of_mem_Icc 0 1 hmeas.aemeasurable
      (Eventually.of_forall (fun x => ⟨sq_nonneg _, ?_⟩))
    have hinv : ‖(I.card : ℂ)⁻¹‖ = (I.card : ℝ)⁻¹ := by
      have hc : (I.card : ℂ)⁻¹ = (((I.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hn : ‖((I.card : ℂ)⁻¹) * ∑ v ∈ B.filter (fun v => k < sys.birthLevel r' v),
        (b v : ℂ) * φ v u x‖ ≤ 1 := by
      rw [norm_mul, hinv]
      have hs : ‖∑ v ∈ B.filter (fun v => k < sys.birthLevel r' v), (b v : ℂ) * φ v u x‖ ≤
          (I.card : ℝ) := by
        calc ‖∑ v ∈ B.filter (fun v => k < sys.birthLevel r' v), (b v : ℂ) * φ v u x‖
            ≤ ∑ v ∈ B.filter (fun v => k < sys.birthLevel r' v), ‖(b v : ℂ) * φ v u x‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _v ∈ B.filter (fun v => k < sys.birthLevel r' v), (1 : ℝ) :=
              Finset.sum_le_sum (fun v _ => norm_b_mul_φ_le_one sys v u x)
          _ = ((B.filter (fun v => k < sys.birthLevel r' v)).card : ℝ) := by simp
          _ ≤ (I.card : ℝ) :=
              Nat.cast_le.mpr (le_trans (Finset.card_filter_le _ _) (Finset.card_le_card hBI))
      calc (I.card : ℝ)⁻¹ * _ ≤ (I.card : ℝ)⁻¹ * (I.card : ℝ) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = 1 := inv_mul_cancel₀ hI_pos.ne'
    have hnn := norm_nonneg (((I.card : ℂ)⁻¹) * ∑ v ∈ B.filter (fun v => k < sys.birthLevel r' v),
        (b v : ℂ) * φ v u x)
    nlinarith
  have hpoint : ∀ u x,
      ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ^ 2 ≤
        2048 * resNormSq r u x + 2048 * resNormSq (r + 1) u x := by
    intro u x
    have hres_eq : ∀ r', intervalAvg b φ B u x - S_cut sys r' k q B u x =
        ((B.card : ℂ)⁻¹) * ∑ v ∈ B.filter (fun v => k < sys.birthLevel r' v),
          (b v : ℂ) * φ v u x := by
      intro r'
      unfold intervalAvg S_cut
      rw [← mul_sub]
      congr 1
      have hsplit := Finset.sum_filter_add_sum_filter_not B
        (fun v => sys.birthLevel r' v ≤ k) (fun v => (b v : ℂ) * φ v u x)
      have hfilt : B.filter (fun v => ¬ sys.birthLevel r' v ≤ k) =
          B.filter (fun v => k < sys.birthLevel r' v) := by
        ext v; simp only [Finset.mem_filter, not_le]
      rw [hfilt] at hsplit
      rw [← hsplit, add_sub_cancel_left]
    have hres_le : ∀ r', ‖intervalAvg b φ B u x - S_cut sys r' k q B u x‖ ^ 2 ≤
        1024 * resNormSq r' u x := by
      intro r'
      rw [hres_eq r']
      set S_sum := ∑ v ∈ B.filter (fun v => k < sys.birthLevel r' v), (b v : ℂ) * φ v u x
      have hinvB : ‖(B.card : ℂ)⁻¹‖ = (B.card : ℝ)⁻¹ := by
        have hc : (B.card : ℂ)⁻¹ = (((B.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinvI : ‖(I.card : ℂ)⁻¹‖ = (I.card : ℝ)⁻¹ := by
        have hc : (I.card : ℂ)⁻¹ = (((I.card : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hinv_le : (B.card : ℝ)⁻¹ ≤ 32 * (I.card : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hB_pos hI_pos]
        linarith
      have hn_le : ‖(B.card : ℂ)⁻¹ * S_sum‖ ≤ 32 * ‖(I.card : ℂ)⁻¹ * S_sum‖ := by
        rw [norm_mul, norm_mul, hinvB, hinvI, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg S_sum)
      dsimp only [resNormSq]
      have hnn := norm_nonneg ((B.card : ℂ)⁻¹ * S_sum)
      nlinarith
    have hid : S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x =
        (intervalAvg b φ B u x - S_cut sys (r + 1) k q B u x) -
        (intervalAvg b φ B u x - S_cut sys r k q B u x) := by ring
    rw [hid]
    set z₁ := intervalAvg b φ B u x - S_cut sys (r + 1) k q B u x
    set z₂ := intervalAvg b φ B u x - S_cut sys r k q B u x
    have htr : ‖z₁ - z₂‖ ≤ ‖z₁‖ + ‖z₂‖ := norm_sub_le z₁ z₂
    have hsq : ‖z₁ - z₂‖ ^ 2 ≤ 2 * ‖z₁‖ ^ 2 + 2 * ‖z₂‖ ^ 2 := by
      nlinarith [norm_nonneg (z₁ - z₂), sq_nonneg (‖z₁‖ - ‖z₂‖)]
    linarith [hres_le r, hres_le (r + 1)]
  have hres_sys : ∀ r', ∑ u ∈ I, ∫ x, resNormSq r' u x ∂μX ≤
      (I.card : ℝ) * (C * (δ_cut r') ^ a) := by
    intro r'
    have hrb := sys.residual_bound r' k q hk hq B hBI
    change (I.card : ℝ)⁻¹ * ∑ u ∈ I, ∫ x, resNormSq r' u x ∂μX ≤ C * (δ_cut r') ^ a at hrb
    have hm := mul_le_mul_of_nonneg_left hrb hI_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hI_pos.ne', one_mul] at hm
  calc ∑ u ∈ I, ∫ x, ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ^ 2 ∂μX
      ≤ ∑ u ∈ I, (2048 * ∫ x, resNormSq r u x ∂μX + 2048 * ∫ x, resNormSq (r + 1) u x ∂μX) := by
        refine Finset.sum_le_sum (fun u _ => ?_)
        have hi := integral_mono (integrable_S_cut_diff_sq sys r k q B u)
          (((hint_res r u).const_mul 2048).add ((hint_res (r + 1) u).const_mul 2048))
          (fun x => hpoint u x)
        have hadd_int : ∫ x, (2048 * resNormSq r u x + 2048 * resNormSq (r + 1) u x) ∂μX =
            2048 * ∫ x, resNormSq r u x ∂μX + 2048 * ∫ x, resNormSq (r + 1) u x ∂μX := by
          rw [integral_add ((hint_res r u).const_mul 2048) ((hint_res (r + 1) u).const_mul 2048),
              integral_const_mul, integral_const_mul]
        exact hi.trans_eq hadd_int
    _ = 2048 * (∑ u ∈ I, ∫ x, resNormSq r u x ∂μX) +
        2048 * (∑ u ∈ I, ∫ x, resNormSq (r + 1) u x ∂μX) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2048 * ((I.card : ℝ) * (C * (δ_cut r) ^ a)) +
        2048 * ((I.card : ℝ) * (C * (δ_cut (r + 1)) ^ a)) := by
        linarith [hres_sys r, hres_sys (r + 1)]
    _ ≤ 4096 * C * (I.card : ℝ) * (δ_cut r) ^ a := by
        have hδ_le : (δ_cut (r + 1)) ^ a ≤ (δ_cut r) ^ a := by
          apply Real.rpow_le_rpow (δ_cut_pos _).le _ sys.ha.le
          have h1 : δ_cut (r + 1) = (2 : ℝ)⁻¹ * δ_cut r := by unfold δ_cut; rw [pow_succ']
          linarith [δ_cut_pos r]
        have hC_pos := sys.hC
        have hterm : (I.card : ℝ) * (C * (δ_cut (r + 1)) ^ a) ≤ (I.card : ℝ) * (C * (δ_cut r) ^ a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_le hC_pos.le) hI_pos.le
        linarith

private noncomputable def constH (C a : ℝ) : ℝ :=
  max 200 (7000000000 * C * (1 + 12 / a))

/-- Step 3 (`(H)`): Adjacent dyadic cutoff comparison on all admissible subintervals. -/
private lemma dyadic_comparison_H {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) :
    let b_exp := a / 12
    ∃ Bad : ℕ → Set X,
      (∀ u < 2 ^ M, MeasurableSet (Bad u)) ∧
      (∀ u < 2 ^ M, ∀ x, x ∉ Bad u →
        ∀ k ≤ M, ∀ q < 2 ^ k, u ∈ dyadicCell M k q →
          ∀ B, IsAdmissible (dyadicCell M k q) B →
            ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ≤
              constH C a * (δ_cut r) ^ b_exp) ∧
      ((2 ^ M : ℝ)⁻¹) * (∑ u ∈ Finset.range (2 ^ M), prob μX (Bad u)) ≤
        constH C a * (δ_cut r) ^ b_exp := by
  classical
  intro b_exp
  have hb_pos : 0 < b_exp := by dsimp only [b_exp]; linarith [sys.ha]
  set δ := δ_cut r
  have hδ_pos : 0 < δ := δ_cut_pos r
  set η := δ ^ b_exp
  have hη_pos : 0 < η := Real.rpow_pos_of_pos hδ_pos b_exp
  have hCH_ge200 : 200 ≤ constH C a := le_max_left _ _
  rcases lt_or_ge (1 / 2 : ℝ) η with hη_big | hη_le_half
  · refine ⟨fun _ => ∅, fun _ _ => MeasurableSet.empty, ?_, ?_⟩
    · intro u _ x _ k _ q _ _ B _
      have h1 := norm_S_cut_le_one sys r k q B u x
      have h2 := norm_S_cut_le_one sys (r + 1) k q B u x
      have htr := norm_sub_le (S_cut sys r k q B u x) (S_cut sys (r + 1) k q B u x)
      nlinarith
    · simp only [prob_empty, Finset.sum_const_zero, mul_zero]
      exact mul_nonneg (by linarith) hη_pos.le
  · have hη_le1 : η ≤ 1 := by linarith
    have hδa_eq : δ ^ a = η ^ (12 : ℕ) := by
      have ha_eq : a = b_exp * (12 : ℝ) := by dsimp only [b_exp]; ring
      rw [ha_eq, Real.rpow_mul hδ_pos.le]
      exact Real.rpow_natCast η 12
    have hη12_le_η : η ^ (12 : ℕ) ≤ η := by
      have h11 : η ^ (11 : ℕ) ≤ 1 := pow_le_one₀ hη_pos.le hη_le1
      have hp : η ^ (12 : ℕ) = η ^ (11 : ℕ) * η := by ring
      rw [hp]; nlinarith
    have hδ1a_le : (δ_cut (r + 1)) ^ a ≤ δ ^ a := by
      apply Real.rpow_le_rpow (δ_cut_pos _).le _ sys.ha.le
      have h1 : δ_cut (r + 1) = (2 : ℝ)⁻¹ * δ := by dsimp only [δ, δ_cut]; rw [pow_succ']
      linarith [hδ_pos]
    let condBoth : ℕ × ℕ → ℕ × ℕ → Bool := fun anc J =>
      decide (η < l1Dist sys r anc J ∨ η < l1Dist sys (r + 1) anc J)
    have hreflBoth : ∀ n, condBoth n n = false := by
      intro n
      dsimp only [condBoth]
      rw [decide_eq_false_iff_not, l1Dist_self, l1Dist_self]
      push_neg
      exact ⟨hη_pos.le, hη_pos.le⟩
    let pairEv : ℕ → ℕ → Finset ℕ → ℕ → Set X := fun k q B u =>
      {x : X | η ^ 2 < ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ^ 2}
    have hpair_meas : ∀ k q B u, MeasurableSet (pairEv k q B u) :=
      fun k q B u => measurableSet_lt measurable_const (measurable_S_cut_diff_sq sys r k q B u)
    have hpair_iff : ∀ k q B u x, x ∉ pairEv k q B u ↔
        ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ≤ η := by
      intro k q B u x
      simp only [pairEv, Set.mem_setOf_eq, not_lt]
      have hnn := norm_nonneg (S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x)
      constructor
      · intro hsq; nlinarith
      · intro hle; nlinarith
    have hpair_sum_prob : ∀ k ≤ M, ∀ q < 2 ^ k, ∀ B ⊆ dyadicCell M k q,
        (dyadicCell M k q).card ≤ 32 * B.card →
        ∑ u ∈ Finset.range (2 ^ M),
          (if u ∈ dyadicCell M k q then prob μX (pairEv k q B u) else 0) ≤
        4096 * C * ((dyadicCell M k q).card : ℝ) * δ ^ a * (1 / η) ^ 2 := by
      intro k hk q hq B hBI hcard32
      rw [← Finset.sum_filter, filter_range_mem_dyadicCell hk hq]
      have hmarkov : ∀ u ∈ dyadicCell M k q,
          η ^ 2 * prob μX (pairEv k q B u) ≤
            ∫ x, ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ^ 2 ∂μX :=
        fun u _ => mul_prob_lt_le_integral (measurable_S_cut_diff_sq sys r k q B u)
          (integrable_S_cut_diff_sq sys r k q B u) (fun _ => sq_nonneg _) (sq_nonneg η)
      have hsum_m : η ^ 2 * ∑ u ∈ dyadicCell M k q, prob μX (pairEv k q B u) ≤
          4096 * C * ((dyadicCell M k q).card : ℝ) * δ ^ a := by
        rw [Finset.mul_sum]
        exact le_trans (Finset.sum_le_sum hmarkov)
          (residual_diff_sq_bound sys r hk hq hBI hcard32)
      have hmul := mul_le_mul_of_nonneg_right hsum_m (sq_nonneg (1 / η))
      have hcancel : η ^ 2 * (∑ u ∈ dyadicCell M k q, prob μX (pairEv k q B u)) * (1 / η) ^ 2 =
          ∑ u ∈ dyadicCell M k q, prob μX (pairEv k q B u) := by
        have h1 : η * (1 / η) = 1 := mul_one_div_cancel hη_pos.ne'
        calc η ^ 2 * (∑ u ∈ dyadicCell M k q, prob μX (pairEv k q B u)) * (1 / η) ^ 2
            = (η * (1 / η)) ^ 2 * ∑ u ∈ dyadicCell M k q, prob μX (pairEv k q B u) := by ring
          _ = ∑ u ∈ dyadicCell M k q, prob μX (pairEv k q B u) := by rw [h1]; ring
      rwa [hcancel] at hmul
    let RootBad : ℕ → Set X := fun u => pairEv 0 0 (dyadicCell M 0 0) u
    let NonRootStopSet : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 M).biUnion (fun k =>
        ((Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true)).image
          (fun q => (k, q)))
    let StopBad : ℕ → Set X := fun u =>
      ⋃ p ∈ NonRootStopSet.filter (fun p => u ∈ dyadicCell M p.1 p.2),
        pairEv p.1 p.2 (dyadicCell M p.1 p.2) u
    let ExcSet : ℕ → Finset (ℕ × ℕ) := fun r' =>
      (Finset.range M).biUnion (fun k =>
        ((Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r' η k q)).image
          (fun q => (k, q)))
    let ExcBad : ℕ → ℕ → Set X := fun r' u =>
      ⋃ p ∈ (ExcSet r').filter (fun p => u ∈ dyadicCell M p.1 p.2),
        ⋃ B ∈ meshIntervals M p.1 p.2 η, pairEv p.1 p.2 B u
    let Bad : ℕ → Set X := fun u => RootBad u ∪ StopBad u ∪ ExcBad r u ∪ ExcBad (r + 1) u
    have hBad_meas : ∀ u < 2 ^ M, MeasurableSet (Bad u) := by
      intro u _
      refine (((hpair_meas _ _ _ _).union ?_).union ?_).union ?_
      · exact Finset.measurableSet_biUnion _ (fun p _ => hpair_meas _ _ _ _)
      · exact Finset.measurableSet_biUnion _ (fun p _ =>
          Finset.measurableSet_biUnion _ (fun B _ => hpair_meas _ _ _ _))
      · exact Finset.measurableSet_biUnion _ (fun p _ =>
          Finset.measurableSet_biUnion _ (fun B _ => hpair_meas _ _ _ _))
    have hBad_pointwise : ∀ u < 2 ^ M, ∀ x, x ∉ Bad u →
        ∀ k ≤ M, ∀ q < 2 ^ k, u ∈ dyadicCell M k q →
          ∀ B, IsAdmissible (dyadicCell M k q) B →
            ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ≤ constH C a * η := by
      intro u hu x hx_not k hk q hq huI B hadm
      simp only [Bad, Set.mem_union, not_or] at hx_not
      rcases hx_not with ⟨⟨⟨hnot_root, hnot_stop⟩, hnot_excr⟩, hnot_excr1⟩
      by_cases hexc_either : isExceptionalProp sys r η k q ∨ isExceptionalProp sys (r + 1) η k q
      · rcases meshIntervals_approx hη_pos hη_le_half hadm with ⟨B', hB'_mem, hB'_app⟩
        have hnot_pair : x ∉ pairEv k q B' u := by
          rcases hexc_either with hex0 | hex1
          · have hk_lt_M : k < M :=
              lt_of_le_of_ne hk (fun h => not_isExceptional_leaf sys r hη_pos q (h ▸ hex0))
            have hp_mem : (k, q) ∈ (ExcSet r).filter (fun p => u ∈ dyadicCell M p.1 p.2) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_M,
                Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hex0⟩,
                  rfl⟩⟩, huI⟩
            intro hx_in
            exact hnot_excr (Set.mem_iUnion₂.mpr ⟨(k, q), hp_mem,
              Set.mem_iUnion₂.mpr ⟨B', hB'_mem, hx_in⟩⟩)
          · have hk_lt_M : k < M :=
              lt_of_le_of_ne hk (fun h => not_isExceptional_leaf sys (r + 1) hη_pos q (h ▸ hex1))
            have hp_mem : (k, q) ∈ (ExcSet (r + 1)).filter (fun p => u ∈ dyadicCell M p.1 p.2) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_M,
                Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hex1⟩,
                  rfl⟩⟩, huI⟩
            intro hx_in
            exact hnot_excr1 (Set.mem_iUnion₂.mpr ⟨(k, q), hp_mem,
              Set.mem_iUnion₂.mpr ⟨B', hB'_mem, hx_in⟩⟩)
        have hmid : ‖S_cut sys r k q B' u x - S_cut sys (r + 1) k q B' u x‖ ≤ η :=
          (hpair_iff k q B' u x).mp hnot_pair
        have ha1 := hB'_app sys r u x
        have ha2 := hB'_app sys (r + 1) u x
        have htr : ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ≤
            ‖S_cut sys r k q B u x - S_cut sys r k q B' u x‖ +
            ‖S_cut sys r k q B' u x - S_cut sys (r + 1) k q B' u x‖ +
            ‖S_cut sys (r + 1) k q B u x - S_cut sys (r + 1) k q B' u x‖ := by
          have hid : S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x =
              (S_cut sys r k q B u x - S_cut sys r k q B' u x) +
              (S_cut sys r k q B' u x - S_cut sys (r + 1) k q B' u x) -
              (S_cut sys (r + 1) k q B u x - S_cut sys (r + 1) k q B' u x) := by ring
          rw [hid]
          exact le_trans (norm_sub_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
        nlinarith
      · push_neg at hexc_either
        rcases hexc_either with ⟨hnexc_r, hnexc_r1⟩
        set s := stopAt condBoth k q
        rcases stopAt_props condBoth hk hq with ⟨hs_le_k, hs_q_lt, hs_sub, hs_stop⟩
        have hs_le_M : s.1 ≤ M := le_trans hs_le_k hk
        have hu_in_s : u ∈ dyadicCell M s.1 s.2 := hs_sub huI
        have hnot_cond := stopAt_not_cond condBoth hreflBoth k q
          (fun hk0 => by subst hk0; simp at hq; exact hq)
        dsimp only [condBoth] at hnot_cond
        rw [decide_eq_false_iff_not] at hnot_cond
        push_neg at hnot_cond
        rcases hnot_cond with ⟨hl1_r, hl1_r1⟩
        have hnot_stop_pair : x ∉ pairEv s.1 s.2 (dyadicCell M s.1 s.2) u := by
          rcases hs_stop with hs_root | ⟨hs_ge1, hs_nr⟩
          · have hs1 : s.1 = 0 := congrArg Prod.fst hs_root
            have hs2 : s.2 = 0 := congrArg Prod.snd hs_root
            rw [hs1, hs2]; exact hnot_root
          · have hp_mem : s ∈ NonRootStopSet.filter (fun p => u ∈ dyadicCell M p.1 p.2) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s.1,
                Finset.mem_Icc.mpr ⟨hs_ge1, hs_le_M⟩,
                Finset.mem_image.mpr ⟨s.2,
                  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs_q_lt, hs_nr⟩,
                  Prod.eta s⟩⟩, hu_in_s⟩
            intro hx_in
            exact hnot_stop (Set.mem_iUnion₂.mpr ⟨s, hp_mem, hx_in⟩)
        have h4 : ‖S_cut sys r s.1 s.2 (dyadicCell M s.1 s.2) u x -
            S_cut sys (r + 1) s.1 s.2 (dyadicCell M s.1 s.2) u x‖ ≤ η :=
          (hpair_iff _ _ _ _ _).mp hnot_stop_pair
        have h1 := admissible_approx_G sys hk hq hη_pos hnexc_r huI hadm x
        have h2 := le_trans (norm_H_approx_sub_le sys r s.1 s.2 k q u x) hl1_r
        have h3 := norm_S_cut_self_sub_H_approx sys hs_le_M hs_q_lt hu_in_s x (r := r)
        have h5 := norm_S_cut_self_sub_H_approx sys hs_le_M hs_q_lt hu_in_s x (r := r + 1)
        have h6 := le_trans (norm_H_approx_sub_le sys (r + 1) s.1 s.2 k q u x) hl1_r1
        have h7 := admissible_approx_G sys hk hq hη_pos hnexc_r1 huI hadm x
        have htr : ‖S_cut sys r k q B u x - S_cut sys (r + 1) k q B u x‖ ≤
            ‖S_cut sys r k q B u x - H_approx sys r k q u x‖ +
            ‖H_approx sys r k q u x - H_approx sys r s.1 s.2 u x‖ +
            ‖S_cut sys r s.1 s.2 (dyadicCell M s.1 s.2) u x - H_approx sys r s.1 s.2 u x‖ +
            ‖S_cut sys r s.1 s.2 (dyadicCell M s.1 s.2) u x -
              S_cut sys (r + 1) s.1 s.2 (dyadicCell M s.1 s.2) u x‖ +
            ‖S_cut sys (r + 1) s.1 s.2 (dyadicCell M s.1 s.2) u x -
              H_approx sys (r + 1) s.1 s.2 u x‖ +
            ‖H_approx sys (r + 1) k q u x - H_approx sys (r + 1) s.1 s.2 u x‖ +
            ‖S_cut sys (r + 1) k q B u x - H_approx sys (r + 1) k q u x‖ := by
          set A1 := S_cut sys r k q B u x
          set A2 := H_approx sys r k q u x
          set A3 := H_approx sys r s.1 s.2 u x
          set A4 := S_cut sys r s.1 s.2 (dyadicCell M s.1 s.2) u x
          set A5 := S_cut sys (r + 1) s.1 s.2 (dyadicCell M s.1 s.2) u x
          set A6 := H_approx sys (r + 1) s.1 s.2 u x
          set A7 := H_approx sys (r + 1) k q u x
          set A8 := S_cut sys (r + 1) k q B u x
          have hid : A1 - A8 = (A1 - A2) + (A2 - A3) - (A4 - A3) + (A4 - A5) +
              (A5 - A6) - (A7 - A6) - (A8 - A7) := by ring
          rw [hid]
          have t1 := norm_sub_le ((A1 - A2) + (A2 - A3) - (A4 - A3) + (A4 - A5) +
              (A5 - A6) - (A7 - A6)) (A8 - A7)
          have t2 := norm_sub_le ((A1 - A2) + (A2 - A3) - (A4 - A3) + (A4 - A5) +
              (A5 - A6)) (A7 - A6)
          have t3 := norm_add_le ((A1 - A2) + (A2 - A3) - (A4 - A3) + (A4 - A5)) (A5 - A6)
          have t4 := norm_add_le ((A1 - A2) + (A2 - A3) - (A4 - A3)) (A4 - A5)
          have t5 := norm_sub_le ((A1 - A2) + (A2 - A3)) (A4 - A3)
          have t6 := norm_add_le (A1 - A2) (A2 - A3)
          linarith
        have hδa_le_η : (δ_cut r) ^ a ≤ η := by
          change δ ^ a ≤ η; rw [hδa_eq]; exact hη12_le_η
        have hδ1a_le_η : (δ_cut (r + 1)) ^ a ≤ η := le_trans hδ1a_le hδa_le_η
        nlinarith
    -- Now bound average probability of Bad u
    have hRoot_prob : ∑ u ∈ Finset.range (2 ^ M), prob μX (RootBad u) ≤
        4096 * C * (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 2 := by
      have hp0 := hpair_sum_prob 0 (Nat.zero_le M) 0 (by norm_num) (dyadicCell M 0 0)
        (Finset.Subset.refl _) (by omega)
      have hcell0 : dyadicCell M 0 0 = Finset.range (2 ^ M) := by
        ext u; simp [dyadicCell]
      rw [hcell0] at hp0
      have hsimp : ∑ u ∈ Finset.range (2 ^ M),
          (if u ∈ Finset.range (2 ^ M) then prob μX (pairEv 0 0 (Finset.range (2 ^ M)) u) else 0) =
          ∑ u ∈ Finset.range (2 ^ M), prob μX (RootBad u) :=
        Finset.sum_congr rfl (fun u hu => by rw [if_pos hu, ← hcell0])
      rw [hsimp, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat] at hp0
      exact hp0
    have hStop_len : ∑ k ∈ Finset.Icc 1 M,
        ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
          ((dyadicCell M k q).card : ℝ) ≤
        24 * (1 / η) ^ 2 * (1 + Real.log (1 / δ)) * (2 : ℝ) ^ M := by
      have hpt : ∀ k ∈ Finset.Icc 1 M,
          ∀ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
          η ^ 2 * ((dyadicCell M k q).card : ℝ) ≤
            edgeWeight sys r (stopAt condBoth (k - 1) (q / 2)) (k, q) +
            edgeWeight sys (r + 1) (stopAt condBoth (k - 1) (q / 2)) (k, q) := by
        intro k hk q hq_f
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hnr : isNonRootStop condBoth k q = true := (Finset.mem_filter.mp hq_f).2
        have hcond_eq : condBoth (stopAt condBoth (k - 1) (q / 2)) (k, q) = true := by
          cases hkc : k with
          | zero => omega
          | succ k' =>
            rw [hkc] at hnr
            simpa [isNonRootStop] using hnr
        dsimp only [condBoth] at hcond_eq
        rw [decide_eq_true_eq] at hcond_eq
        unfold edgeWeight
        rcases hcond_eq with h1 | h2
        · have hsq : η ^ 2 ≤ (l1Dist sys r (stopAt condBoth (k - 1) (q / 2)) (k, q)) ^ 2 := by
            nlinarith
          have hnn : 0 ≤ (l1Dist sys (r + 1) (stopAt condBoth (k - 1) (q / 2)) (k, q)) ^ 2 :=
            sq_nonneg _
          have hc_nn : (0 : ℝ) ≤ ((dyadicCell M k q).card : ℝ) := by positivity
          nlinarith
        · have hsq : η ^ 2 ≤ (l1Dist sys (r + 1) (stopAt condBoth (k - 1) (q / 2)) (k, q)) ^ 2 := by
            nlinarith
          have hnn : 0 ≤ (l1Dist sys r (stopAt condBoth (k - 1) (q / 2)) (k, q)) ^ 2 :=
            sq_nonneg _
          have hc_nn : (0 : ℝ) ≤ ((dyadicCell M k q).card : ℝ) := by positivity
          nlinarith
      have hsum_ew : η ^ 2 * ∑ k ∈ Finset.Icc 1 M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
            ((dyadicCell M k q).card : ℝ) ≤
          treeEdgeSum (selStop condBoth M) (edgeWeight sys r) M +
          treeEdgeSum (selStop condBoth M) (edgeWeight sys (r + 1)) M := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.Icc 1 M, η ^ 2 *
              ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
                ((dyadicCell M k q).card : ℝ)
            ≤ ∑ k ∈ Finset.Icc 1 M,
                ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
                  (edgeWeight sys r (stopAt condBoth (k - 1) (q / 2)) (k, q) +
                   edgeWeight sys (r + 1) (stopAt condBoth (k - 1) (q / 2)) (k, q)) := by
              refine Finset.sum_le_sum (fun k hk => ?_)
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum (fun q hq => hpt k hk q hq)
          _ ≤ treeEdgeSum (selStop condBoth M)
                (fun a b => edgeWeight sys r a b + edgeWeight sys (r + 1) a b) M :=
              nonRootStop_sum_le_treeEdgeSum condBoth _
                (fun a b => add_nonneg (edgeWeight_nonneg sys r a b)
                  (edgeWeight_nonneg sys (r + 1) a b)) M
          _ = treeEdgeSum (selStop condBoth M) (edgeWeight sys r) M +
              treeEdgeSum (selStop condBoth M) (edgeWeight sys (r + 1)) M :=
              treeEdgeSum_add _ _ _ M
      have hE0 := entropy_estimate_E sys (selStop condBoth M) r
      have hE1 := entropy_estimate_E sys (selStop condBoth M) (r + 1)
      have hsucc := log_one_div_δ_cut_succ_le r
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      have hsum_24 : η ^ 2 * ∑ k ∈ Finset.Icc 1 M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
            ((dyadicCell M k q).card : ℝ) ≤
          24 * (1 + Real.log (1 / δ)) * (2 : ℝ) ^ M := by
        dsimp only [δ]; nlinarith
      have hmul := mul_le_mul_of_nonneg_left hsum_24 (sq_nonneg (1 / η))
      have hc : (1 / η) ^ 2 * (η ^ 2 * ∑ k ∈ Finset.Icc 1 M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
            ((dyadicCell M k q).card : ℝ)) =
          ∑ k ∈ Finset.Icc 1 M,
            ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
              ((dyadicCell M k q).card : ℝ) := by
        have h1 : (1 / η) * η = 1 := one_div_mul_cancel hη_pos.ne'
        rw [← mul_assoc, ← mul_pow, h1, one_pow, one_mul]
      rw [hc] at hmul
      linarith
    have hStop_prob : ∑ u ∈ Finset.range (2 ^ M), prob μX (StopBad u) ≤
        98304 * C * (1 + Real.log (1 / δ)) * (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 4 := by
      have hub : ∀ u ∈ Finset.range (2 ^ M), prob μX (StopBad u) ≤
          ∑ p ∈ NonRootStopSet,
            if u ∈ dyadicCell M p.1 p.2 then prob μX (pairEv p.1 p.2 (dyadicCell M p.1 p.2) u)
            else 0 := by
        intro u _
        calc prob μX (StopBad u)
            ≤ ∑ p ∈ NonRootStopSet.filter (fun p => u ∈ dyadicCell M p.1 p.2),
                prob μX (pairEv p.1 p.2 (dyadicCell M p.1 p.2) u) :=
              prob_biUnion_le _ _ (fun p _ => hpair_meas _ _ _ _)
          _ = ∑ p ∈ NonRootStopSet,
                if u ∈ dyadicCell M p.1 p.2 then
                  prob μX (pairEv p.1 p.2 (dyadicCell M p.1 p.2) u) else 0 := by
              rw [Finset.sum_filter]
      calc ∑ u ∈ Finset.range (2 ^ M), prob μX (StopBad u)
          ≤ ∑ u ∈ Finset.range (2 ^ M), ∑ p ∈ NonRootStopSet,
              if u ∈ dyadicCell M p.1 p.2 then
                prob μX (pairEv p.1 p.2 (dyadicCell M p.1 p.2) u) else 0 :=
            Finset.sum_le_sum hub
        _ = ∑ p ∈ NonRootStopSet, ∑ u ∈ Finset.range (2 ^ M),
              if u ∈ dyadicCell M p.1 p.2 then
                prob μX (pairEv p.1 p.2 (dyadicCell M p.1 p.2) u) else 0 := Finset.sum_comm
        _ ≤ ∑ p ∈ NonRootStopSet,
              (4096 * C * ((dyadicCell M p.1 p.2).card : ℝ) * δ ^ a * (1 / η) ^ 2) := by
            refine Finset.sum_le_sum (fun p hp => ?_)
            rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hp_im⟩
            rcases Finset.mem_image.mp hp_im with ⟨q, hq_f, rfl⟩
            exact hpair_sum_prob k (Finset.mem_Icc.mp hk).2 q
              (Finset.mem_range.mp (Finset.mem_filter.mp hq_f).1) (dyadicCell M k q)
              (Finset.Subset.refl _) (by omega)
        _ = (4096 * C * δ ^ a * (1 / η) ^ 2) *
              (∑ k ∈ Finset.Icc 1 M,
                ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop condBoth k q = true),
                  ((dyadicCell M k q).card : ℝ)) := by
            dsimp only [NonRootStopSet]
            have hpd : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint
                (fun k => ((Finset.range (2 ^ k)).filter
                  (fun q => isNonRootStop condBoth k q = true)).image (fun q => (k, q))) := by
              intro k₁ _ k₂ _ hne
              show Disjoint _ _
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
              exact hne (Prod.mk.inj heq).1.symm
            rw [Finset.sum_biUnion hpd]
            simp_rw [Finset.sum_image (fun q₁ _ q₂ _ h => (Prod.mk.inj h).2)]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun q _ => by ring)
        _ ≤ (4096 * C * δ ^ a * (1 / η) ^ 2) *
              (24 * (1 / η) ^ 2 * (1 + Real.log (1 / δ)) * (2 : ℝ) ^ M) :=
            mul_le_mul_of_nonneg_left hStop_len (by
              have hC := sys.hC; positivity)
        _ = 98304 * C * (1 + Real.log (1 / δ)) * (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 4 := by ring
    have hExc_prob : ∀ r',
        ∑ u ∈ Finset.range (2 ^ M), prob μX (ExcBad r' u) ≤
          557056000 * C * (stepH η : ℝ) * (1 + Real.log (1 / δ_cut r')) *
            (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 6 := by
      intro r'
      have hub : ∀ u ∈ Finset.range (2 ^ M), prob μX (ExcBad r' u) ≤
          ∑ p ∈ ExcSet r', ∑ B ∈ meshIntervals M p.1 p.2 η,
            if u ∈ dyadicCell M p.1 p.2 then prob μX (pairEv p.1 p.2 B u) else 0 := by
        intro u _
        calc prob μX (ExcBad r' u)
            ≤ ∑ p ∈ (ExcSet r').filter (fun p => u ∈ dyadicCell M p.1 p.2),
                prob μX (⋃ B ∈ meshIntervals M p.1 p.2 η, pairEv p.1 p.2 B u) :=
              prob_biUnion_le _ _ (fun p _ =>
                Finset.measurableSet_biUnion _ (fun B _ => hpair_meas _ _ _ _))
          _ ≤ ∑ p ∈ (ExcSet r').filter (fun p => u ∈ dyadicCell M p.1 p.2),
                ∑ B ∈ meshIntervals M p.1 p.2 η, prob μX (pairEv p.1 p.2 B u) :=
              Finset.sum_le_sum (fun p _ =>
                prob_biUnion_le _ _ (fun B _ => hpair_meas _ _ _ _))
          _ = ∑ p ∈ ExcSet r',
                if u ∈ dyadicCell M p.1 p.2 then
                  ∑ B ∈ meshIntervals M p.1 p.2 η, prob μX (pairEv p.1 p.2 B u) else 0 := by
              rw [Finset.sum_filter]
          _ = ∑ p ∈ ExcSet r', ∑ B ∈ meshIntervals M p.1 p.2 η,
                if u ∈ dyadicCell M p.1 p.2 then prob μX (pairEv p.1 p.2 B u) else 0 := by
              refine Finset.sum_congr rfl (fun p _ => ?_)
              split_ifs <;> simp
      have hF := exceptional_bound_F sys r' hη_pos
      have hF_div : ∑ k ∈ Finset.range M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r' η k q),
            ((dyadicCell M k q).card : ℝ) ≤
          8 * (stepH η : ℝ) * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r')) * (1 / η) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hF (sq_nonneg (1 / η))
        have hc : η ^ 2 * (∑ k ∈ Finset.range M,
            ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r' η k q),
              ((dyadicCell M k q).card : ℝ)) * (1 / η) ^ 2 =
            ∑ k ∈ Finset.range M,
              ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r' η k q),
                ((dyadicCell M k q).card : ℝ) := by
          have h1 : η * (1 / η) = 1 := mul_one_div_cancel hη_pos.ne'
          rw [mul_right_comm, ← mul_pow, h1, one_pow, one_mul]
        rwa [hc] at hm
      calc ∑ u ∈ Finset.range (2 ^ M), prob μX (ExcBad r' u)
          ≤ ∑ u ∈ Finset.range (2 ^ M), ∑ p ∈ ExcSet r', ∑ B ∈ meshIntervals M p.1 p.2 η,
              if u ∈ dyadicCell M p.1 p.2 then prob μX (pairEv p.1 p.2 B u) else 0 :=
            Finset.sum_le_sum hub
        _ = ∑ p ∈ ExcSet r', ∑ B ∈ meshIntervals M p.1 p.2 η, ∑ u ∈ Finset.range (2 ^ M),
              if u ∈ dyadicCell M p.1 p.2 then prob μX (pairEv p.1 p.2 B u) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
        _ ≤ ∑ p ∈ ExcSet r', ∑ _B ∈ meshIntervals M p.1 p.2 η,
              (4096 * C * ((dyadicCell M p.1 p.2).card : ℝ) * δ ^ a * (1 / η) ^ 2) := by
            refine Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun B hB => ?_))
            rcases Finset.mem_biUnion.mp hp with ⟨k, hk, hp_im⟩
            rcases Finset.mem_image.mp hp_im with ⟨q, hq_f, rfl⟩
            have hB_f := (Finset.mem_filter.mp hB).2
            exact hpair_sum_prob k (Finset.mem_range.mp hk).le q
              (Finset.mem_range.mp (Finset.mem_filter.mp hq_f).1) B hB_f.2.1 hB_f.2.2
        _ ≤ ∑ p ∈ ExcSet r',
              (17000 * (1 / η) ^ 2) *
                (4096 * C * ((dyadicCell M p.1 p.2).card : ℝ) * δ ^ a * (1 / η) ^ 2) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            simp only [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right (meshIntervals_card_le M p.1 p.2 hη_pos hη_le_half)
              (by have hC := sys.hC; positivity)
        _ = (17000 * 4096 * C * δ ^ a * (1 / η) ^ 4) *
              (∑ k ∈ Finset.range M,
                ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r' η k q),
                  ((dyadicCell M k q).card : ℝ)) := by
            dsimp only [ExcSet]
            have hpd : (Finset.range M : Set ℕ).PairwiseDisjoint
                (fun k => ((Finset.range (2 ^ k)).filter
                  (fun q => isExceptionalProp sys r' η k q)).image (fun q => (k, q))) := by
              intro k₁ _ k₂ _ hne
              show Disjoint _ _
              rw [Finset.disjoint_left]
              intro p hp1 hp2
              rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
              exact hne (Prod.mk.inj heq).1.symm
            rw [Finset.sum_biUnion hpd]
            simp_rw [Finset.sum_image (fun q₁ _ q₂ _ h => (Prod.mk.inj h).2)]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun q _ => by ring)
        _ ≤ (17000 * 4096 * C * δ ^ a * (1 / η) ^ 4) *
              (8 * (stepH η : ℝ) * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r')) * (1 / η) ^ 2) :=
            mul_le_mul_of_nonneg_left hF_div (by have hC := sys.hC; positivity)
        _ = 557056000 * C * (stepH η : ℝ) * (1 + Real.log (1 / δ_cut r')) *
              (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 6 := by ring
    refine ⟨Bad, hBad_meas, hBad_pointwise, ?_⟩
    have hBad_u : ∀ u ∈ Finset.range (2 ^ M),
        prob μX (Bad u) ≤
          prob μX (RootBad u) + prob μX (StopBad u) +
          prob μX (ExcBad r u) + prob μX (ExcBad (r + 1) u) := by
      intro u _
      have m1 : MeasurableSet (RootBad u) := hpair_meas _ _ _ _
      have m2 : MeasurableSet (StopBad u) :=
        Finset.measurableSet_biUnion _ (fun p _ => hpair_meas _ _ _ _)
      have m3 : MeasurableSet (ExcBad r u) :=
        Finset.measurableSet_biUnion _ (fun p _ =>
          Finset.measurableSet_biUnion _ (fun B _ => hpair_meas _ _ _ _))
      have m4 : MeasurableSet (ExcBad (r + 1) u) :=
        Finset.measurableSet_biUnion _ (fun p _ =>
          Finset.measurableSet_biUnion _ (fun B _ => hpair_meas _ _ _ _))
      have u1 := prob_union_le (μX := μX) ((m1.union m2).union m3) m4
      have u2 := prob_union_le (μX := μX) (m1.union m2) m3
      have u3 := prob_union_le (μX := μX) m1 m2
      dsimp only [Bad]
      linarith
    have hpowM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have h1_eta : 1 ≤ 1 / η := by rw [le_div_iff₀ hη_pos]; linarith
    have hlog_δ : 1 + Real.log (1 / δ) ≤ (1 + 12 / a) * (1 / η) := by
      have h1_div_η : 1 / η = (1 / δ) ^ b_exp := by
        dsimp only [η]
        rw [one_div, one_div, ← Real.inv_rpow hδ_pos.le]
      have hlog_eq : Real.log (1 / η) = b_exp * Real.log (1 / δ) := by
        rw [h1_div_η, Real.log_rpow (one_div_pos.mpr hδ_pos)]
      have hlog_δ_eq : Real.log (1 / δ) = (12 / a) * Real.log (1 / η) := by
        have ha_ne : a ≠ 0 := sys.ha.ne'
        dsimp only [b_exp] at hlog_eq
        rw [hlog_eq]
        field_simp
      have hlog_le : Real.log (1 / η) ≤ 1 / η := Real.log_le_self (by positivity)
      rw [hlog_δ_eq]
      have h12a : 0 < 12 / a := div_pos (by norm_num) sys.ha
      nlinarith
    have hh_le : (stepH η : ℝ) ≤ 4 * (1 / η) := stepH_le_four_div hη_pos hη_le1
    have hsucc := log_one_div_δ_cut_succ_le r
    have hη_cancel : ∀ (j k_exp : ℕ), k_exp ≤ j → j ≤ 11 →
        η ^ (12 : ℕ) * (1 / η) ^ k_exp ≤ η := by
      intro j k_exp hkj hj12
      have h1 : η ^ (12 : ℕ) * (1 / η) ^ k_exp = η ^ (12 - k_exp) := by
        have hexp : (12 : ℕ) = (12 - k_exp) + k_exp := by omega
        conv_lhs => rw [hexp, pow_add, mul_assoc, ← mul_pow, mul_one_div_cancel hη_pos.ne',
          one_pow, mul_one]
      rw [h1]
      rcases eq_or_lt_of_le (show 1 ≤ 12 - k_exp by omega) with heq1 | hgt1
      · rw [← heq1, pow_one]
      · have hexp2 : 12 - k_exp = (12 - k_exp - 1) + 1 := by omega
        rw [hexp2, pow_succ]
        have hle1 : η ^ (12 - k_exp - 1) ≤ 1 := pow_le_one₀ hη_pos.le hη_le1
        nlinarith
    have hRoot_avg : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (RootBad u) ≤
        4096 * C * (1 + 12 / a) * η := by
      have hm := mul_le_mul_of_nonneg_left hRoot_prob (inv_nonneg.mpr hpowM.le)
      have hc : ((2 ^ M : ℝ)⁻¹) * (4096 * C * (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 2) =
          4096 * C * (η ^ (12 : ℕ) * (1 / η) ^ 2) := by
        rw [hδa_eq]
        calc ((2 : ℝ) ^ M)⁻¹ * (4096 * C * (2 : ℝ) ^ M * η ^ 12 * (1 / η) ^ 2)
            = (((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M) * (4096 * C * (η ^ 12 * (1 / η) ^ 2)) := by ring
          _ = 4096 * C * (η ^ 12 * (1 / η) ^ 2) := by
              rw [inv_mul_cancel₀ hpowM.ne', one_mul]
      rw [hc] at hm
      have hηb := hη_cancel 2 2 le_rfl (by omega)
      have h12a : 1 ≤ 1 + 12 / a := by
        have : 0 < 12 / a := div_pos (by norm_num) sys.ha; linarith
      have hC := sys.hC
      calc ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (RootBad u)
          ≤ 4096 * C * (η ^ 12 * (1 / η) ^ 2) := hm
        _ ≤ 4096 * C * η := mul_le_mul_of_nonneg_left hηb (by positivity)
        _ = (4096 * C * η) * 1 := (mul_one _).symm
        _ ≤ (4096 * C * η) * (1 + 12 / a) := mul_le_mul_of_nonneg_left h12a (by positivity)
        _ = 4096 * C * (1 + 12 / a) * η := by ring
    have hStop_avg : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (StopBad u) ≤
        98304 * C * (1 + 12 / a) * η := by
      have hm := mul_le_mul_of_nonneg_left hStop_prob (inv_nonneg.mpr hpowM.le)
      have hc : ((2 ^ M : ℝ)⁻¹) *
          (98304 * C * (1 + Real.log (1 / δ)) * (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 4) =
          98304 * C * (1 + Real.log (1 / δ)) * δ ^ a * (1 / η) ^ 4 := by
        calc ((2 : ℝ) ^ M)⁻¹ * (98304 * C * (1 + Real.log (1 / δ)) * (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 4)
            = (((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M) *
                (98304 * C * (1 + Real.log (1 / δ)) * δ ^ a * (1 / η) ^ 4) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hpowM.ne', one_mul]
      rw [hc, hδa_eq] at hm
      have h1 : (1 + Real.log (1 / δ)) * η ^ 12 * (1 / η) ^ 4 ≤
          (1 + 12 / a) * (η ^ 12 * (1 / η) ^ 5) := by
        calc (1 + Real.log (1 / δ)) * η ^ 12 * (1 / η) ^ 4
            ≤ ((1 + 12 / a) * (1 / η)) * η ^ 12 * (1 / η) ^ 4 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hlog_δ (by positivity)) (by positivity)
          _ = (1 + 12 / a) * (η ^ 12 * (1 / η) ^ 5) := by ring
      have hηb := hη_cancel 5 5 le_rfl (by omega)
      have h12a : 0 < 1 + 12 / a := by positivity [sys.ha]
      have hC := sys.hC
      calc ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (StopBad u)
          ≤ 98304 * C * ((1 + Real.log (1 / δ)) * η ^ 12 * (1 / η) ^ 4) := by linarith
        _ ≤ 98304 * C * ((1 + 12 / a) * (η ^ 12 * (1 / η) ^ 5)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 98304 * C * ((1 + 12 / a) * η) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηb h12a.le) (by positivity)
        _ = 98304 * C * (1 + 12 / a) * η := by ring
    have hExcr_avg : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (ExcBad r u) ≤
        2228224000 * C * (1 + 12 / a) * η := by
      have hm := mul_le_mul_of_nonneg_left (hExc_prob r) (inv_nonneg.mpr hpowM.le)
      have hc : ((2 ^ M : ℝ)⁻¹) *
          (557056000 * C * (stepH η : ℝ) * (1 + Real.log (1 / δ_cut r)) *
            (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 6) =
          557056000 * C * ((stepH η : ℝ) * (1 + Real.log (1 / δ)) * δ ^ a * (1 / η) ^ 6) := by
        dsimp only [δ]
        calc ((2 : ℝ) ^ M)⁻¹ * (557056000 * C * (stepH η : ℝ) * (1 + Real.log (1 / δ_cut r)) *
              (2 : ℝ) ^ M * (δ_cut r) ^ a * (1 / η) ^ 6)
            = (((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M) *
                (557056000 * C * ((stepH η : ℝ) * (1 + Real.log (1 / δ_cut r)) *
                  (δ_cut r) ^ a * (1 / η) ^ 6)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hpowM.ne', one_mul]
      rw [hc, hδa_eq] at hm
      have hprod : (stepH η : ℝ) * (1 + Real.log (1 / δ)) ≤ 4 * (1 + 12 / a) * (1 / η) ^ 2 := by
        calc (stepH η : ℝ) * (1 + Real.log (1 / δ))
            ≤ (4 * (1 / η)) * ((1 + 12 / a) * (1 / η)) :=
              mul_le_mul hh_le hlog_δ (by linarith [log_one_div_δ_cut_pos r]) (by positivity)
          _ = 4 * (1 + 12 / a) * (1 / η) ^ 2 := by ring
      have h1 : (stepH η : ℝ) * (1 + Real.log (1 / δ)) * η ^ 12 * (1 / η) ^ 6 ≤
          4 * (1 + 12 / a) * (η ^ 12 * (1 / η) ^ 8) := by
        calc (stepH η : ℝ) * (1 + Real.log (1 / δ)) * η ^ 12 * (1 / η) ^ 6
            ≤ (4 * (1 + 12 / a) * (1 / η) ^ 2) * η ^ 12 * (1 / η) ^ 6 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hprod (by positivity)) (by positivity)
          _ = 4 * (1 + 12 / a) * (η ^ 12 * (1 / η) ^ 8) := by ring
      have hηb := hη_cancel 8 8 le_rfl (by omega)
      have h12a : 0 < 1 + 12 / a := by positivity [sys.ha]
      have hC := sys.hC
      calc ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (ExcBad r u)
          ≤ 557056000 * C * ((stepH η : ℝ) * (1 + Real.log (1 / δ)) * η ^ 12 * (1 / η) ^ 6) := by
            linarith
        _ ≤ 557056000 * C * (4 * (1 + 12 / a) * (η ^ 12 * (1 / η) ^ 8)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 557056000 * C * (4 * (1 + 12 / a) * η) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηb (by positivity)) (by positivity)
        _ = 2228224000 * C * (1 + 12 / a) * η := by ring
    have hExcr1_avg : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (ExcBad (r + 1) u) ≤
        4456448000 * C * (1 + 12 / a) * η := by
      have hm := mul_le_mul_of_nonneg_left (hExc_prob (r + 1)) (inv_nonneg.mpr hpowM.le)
      have hc : ((2 ^ M : ℝ)⁻¹) *
          (557056000 * C * (stepH η : ℝ) * (1 + Real.log (1 / δ_cut (r + 1))) *
            (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 6) =
          557056000 * C * ((stepH η : ℝ) * (1 + Real.log (1 / δ_cut (r + 1))) *
            δ ^ a * (1 / η) ^ 6) := by
        calc ((2 : ℝ) ^ M)⁻¹ * (557056000 * C * (stepH η : ℝ) *
              (1 + Real.log (1 / δ_cut (r + 1))) * (2 : ℝ) ^ M * δ ^ a * (1 / η) ^ 6)
            = (((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M) *
                (557056000 * C * ((stepH η : ℝ) * (1 + Real.log (1 / δ_cut (r + 1))) *
                  δ ^ a * (1 / η) ^ 6)) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hpowM.ne', one_mul]
      rw [hc, hδa_eq] at hm
      have hlog1 : 1 + Real.log (1 / δ_cut (r + 1)) ≤ 2 * (1 + 12 / a) * (1 / η) := by
        dsimp only [δ] at hlog_δ
        linarith
      have hprod : (stepH η : ℝ) * (1 + Real.log (1 / δ_cut (r + 1))) ≤
          8 * (1 + 12 / a) * (1 / η) ^ 2 := by
        calc (stepH η : ℝ) * (1 + Real.log (1 / δ_cut (r + 1)))
            ≤ (4 * (1 / η)) * (2 * (1 + 12 / a) * (1 / η)) :=
              mul_le_mul hh_le hlog1 (by linarith [log_one_div_δ_cut_pos (r + 1)]) (by positivity)
          _ = 8 * (1 + 12 / a) * (1 / η) ^ 2 := by ring
      have h1 : (stepH η : ℝ) * (1 + Real.log (1 / δ_cut (r + 1))) * η ^ 12 * (1 / η) ^ 6 ≤
          8 * (1 + 12 / a) * (η ^ 12 * (1 / η) ^ 8) := by
        calc (stepH η : ℝ) * (1 + Real.log (1 / δ_cut (r + 1))) * η ^ 12 * (1 / η) ^ 6
            ≤ (8 * (1 + 12 / a) * (1 / η) ^ 2) * η ^ 12 * (1 / η) ^ 6 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hprod (by positivity)) (by positivity)
          _ = 8 * (1 + 12 / a) * (η ^ 12 * (1 / η) ^ 8) := by ring
      have hηb := hη_cancel 8 8 le_rfl (by omega)
      have h12a : 0 < 1 + 12 / a := by positivity [sys.ha]
      have hC := sys.hC
      calc ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (ExcBad (r + 1) u)
          ≤ 557056000 * C * ((stepH η : ℝ) * (1 + Real.log (1 / δ_cut (r + 1))) * η ^ 12 * (1 / η) ^ 6) := by
            linarith
        _ ≤ 557056000 * C * (8 * (1 + 12 / a) * (η ^ 12 * (1 / η) ^ 8)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 557056000 * C * (8 * (1 + 12 / a) * η) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηb (by positivity)) (by positivity)
        _ = 4456448000 * C * (1 + 12 / a) * η := by ring
    have hsum_split : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (Bad u) ≤
        ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (RootBad u) +
        ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (StopBad u) +
        ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (ExcBad r u) +
        ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (ExcBad (r + 1) u) := by
      have hs := Finset.sum_le_sum hBad_u
      have hm := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hpowM.le)
      simp only [Finset.sum_add_distrib, mul_add] at hm
      exact hm
    have hCH_ge : 7000000000 * C * (1 + 12 / a) ≤ constH C a := le_max_right _ _
    have h12a : 0 < 1 + 12 / a := by positivity [sys.ha]
    have hC := sys.hC
    have hsum_tot : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (Bad u) ≤
        (4096 + 98304 + 2228224000 + 4456448000) * (C * (1 + 12 / a) * η) := by
      linarith
    have hcoeff : (4096 + 98304 + 2228224000 + 4456448000 : ℝ) ≤ 7000000000 := by norm_num
    calc ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (Bad u)
        ≤ 7000000000 * (C * (1 + 12 / a) * η) :=
          hsum_tot.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))
      _ = (7000000000 * C * (1 + 12 / a)) * η := by ring
      _ ≤ constH C a * η := mul_le_mul_of_nonneg_right hCH_ge hη_pos.le

private noncomputable def constJ (C a : ℝ) : ℝ :=
  constH C a / (1 - ((2 : ℝ)⁻¹) ^ (a / 12))

private lemma constJ_ge_constH {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    constH C a ≤ constJ C a := by
  unfold constJ
  set q := ((2 : ℝ)⁻¹) ^ (a / 12)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have hCH_pos : 0 < constH C a := lt_of_lt_of_le (by norm_num) (le_max_left 200 _)
  rw [le_div_iff₀ h1q]
  nlinarith

/-- Step 3 (`(J)`): Full interval average vs dyadic cutoff `r` comparison. -/
private lemma full_comparison_J {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X}
    [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) (r : ℕ) :
    let b_exp := a / 12
    ∃ BadJ : ℕ → Set X,
      (∀ u < 2 ^ M, MeasurableSet (BadJ u)) ∧
      (∀ u < 2 ^ M, ∀ x, x ∉ BadJ u →
        ∀ k ≤ M, ∀ q < 2 ^ k, u ∈ dyadicCell M k q →
          ∀ B, IsAdmissible (dyadicCell M k q) B →
            ‖intervalAvg b φ B u x - S_cut sys r k q B u x‖ ≤
              constJ C a * (δ_cut r) ^ b_exp) ∧
      ((2 ^ M : ℝ)⁻¹) * (∑ u ∈ Finset.range (2 ^ M), prob μX (BadJ u)) ≤
        constJ C a * (δ_cut r) ^ b_exp := by
  classical
  intro b_exp
  rcases sys.root_exhaust with ⟨r₀, hr₀⟩
  set R := max r r₀
  have hrR : r ≤ R := le_max_left r r₀
  have hr₀R : r₀ ≤ R := le_max_right r r₀
  choose BadH hBadH_meas hBadH_pt hBadH_prob using fun j => dyadic_comparison_H sys j
  set q_geom := ((2 : ℝ)⁻¹) ^ b_exp
  have hq_pos : 0 < q_geom := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt1 : q_geom < 1 := Real.rpow_lt_one (by norm_num) (by norm_num)
    (by dsimp only [b_exp]; linarith [sys.ha])
  have hδ_geom : ∀ j, r ≤ j → (δ_cut j) ^ b_exp = (δ_cut r) ^ b_exp * q_geom ^ (j - r) := by
    intro j hrj
    unfold δ_cut
    have hexp : j + 1 = (r + 1) + (j - r) := by omega
    rw [hexp, pow_add, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (((2 : ℝ)⁻¹) ^ b_exp), ← Real.rpow_mul (by norm_num),
        mul_comm b_exp, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsum_geom : ∑ j ∈ Finset.Ico r R, constH C a * (δ_cut j) ^ b_exp ≤
      constJ C a * (δ_cut r) ^ b_exp := by
    have hcongr : ∑ j ∈ Finset.Ico r R, constH C a * (δ_cut j) ^ b_exp =
        (constH C a * (δ_cut r) ^ b_exp) * ∑ j ∈ Finset.Ico r R, q_geom ^ (j - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [hδ_geom j (Finset.mem_Ico.mp hj).1]
      ring
    rw [hcongr]
    have hg := geom_sum_Ico_le hq_pos.le hq_lt1 r R
    have hCH_nn : 0 ≤ constH C a * (δ_cut r) ^ b_exp :=
      mul_nonneg (le_trans (by norm_num) (le_max_left 200 _))
        (Real.rpow_nonneg (δ_cut_pos r).le _)
    calc (constH C a * (δ_cut r) ^ b_exp) * ∑ j ∈ Finset.Ico r R, q_geom ^ (j - r)
        ≤ (constH C a * (δ_cut r) ^ b_exp) * (1 / (1 - q_geom)) :=
          mul_le_mul_of_nonneg_left hg hCH_nn
      _ = constJ C a * (δ_cut r) ^ b_exp := by
          unfold constJ
          dsimp only [q_geom, b_exp]
          ring
  let BadJ : ℕ → Set X := fun u => ⋃ j ∈ Finset.Ico r R, BadH j u
  refine ⟨BadJ, ?_, ?_, ?_⟩
  · intro u hu
    exact Finset.measurableSet_biUnion _ (fun j _ => hBadH_meas j u hu)
  · intro u hu x hx_not k hk q hq huI B hadm
    have hR_eq : S_cut sys R k q B u x = intervalAvg b φ B u x := by
      unfold S_cut intervalAvg
      congr 1
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun v hvB hnot_in => ?_)
      rcases hadm with ⟨_, _, _, _, hB_sub, _⟩
      have hv_lt : v < 2 ^ M := dyadicCell_lt_two_pow hk hq (hB_sub hvB)
      rcases eq_or_lt_of_le (sys.hb_nonneg v) with hbv0 | hbv_pos
      · simp [← hbv0]
      · have hbl0 := hr₀ R hr₀R v hv_lt hbv_pos
        exact absurd (Finset.mem_filter.mpr ⟨hvB, by omega⟩) hnot_in
    rw [← hR_eq]
    have htele_norm : ∀ m_top, r ≤ m_top →
        (∀ j ∈ Finset.Ico r m_top, x ∉ BadH j u) →
        ‖S_cut sys m_top k q B u x - S_cut sys r k q B u x‖ ≤
          ∑ j ∈ Finset.Ico r m_top, constH C a * (δ_cut j) ^ b_exp := by
      intro m_top
      induction m_top with
      | zero =>
        intro hr0 _
        have hr_eq : r = 0 := by omega
        subst hr_eq
        simp
      | succ m ih =>
        intro hrm hnot
        rcases eq_or_lt_of_le hrm with h_eq | h_lt
        · rw [← h_eq]
          simp
        · have hm_ge : r ≤ m := by omega
          have hunion : Finset.Ico r (m + 1) = Finset.Ico r m ∪ {m} := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
          have hdisj : Disjoint (Finset.Ico r m) {m} := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_Ico, Finset.mem_singleton] at hj1 hj2
            omega
          have hnot_m : x ∉ BadH m u :=
            hnot m (by rw [hunion]; exact Finset.mem_union_right _ (Finset.mem_singleton_self m))
          have hstep := hBadH_pt m u hu x hnot_m k hk q hq huI B hadm
          have ih_val := ih hm_ge (fun j hj => hnot j (by rw [hunion]; exact Finset.mem_union_left _ hj))
          rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
          calc ‖S_cut sys (m + 1) k q B u x - S_cut sys r k q B u x‖
              = ‖(S_cut sys m k q B u x - S_cut sys r k q B u x) -
                  (S_cut sys m k q B u x - S_cut sys (m + 1) k q B u x)‖ := by ring_nf
            _ ≤ ‖S_cut sys m k q B u x - S_cut sys r k q B u x‖ +
                ‖S_cut sys m k q B u x - S_cut sys (m + 1) k q B u x‖ := norm_sub_le _ _
            _ ≤ (∑ j ∈ Finset.Ico r m, constH C a * (δ_cut j) ^ b_exp) +
                constH C a * (δ_cut m) ^ b_exp := add_le_add ih_val hstep
    refine le_trans (htele_norm R hrR (fun j hj hx_in =>
      hx_not (Set.mem_iUnion₂.mpr ⟨j, hj, hx_in⟩))) hsum_geom
  · have hub : ∀ u ∈ Finset.range (2 ^ M),
        prob μX (BadJ u) ≤ ∑ j ∈ Finset.Ico r R, prob μX (BadH j u) :=
      fun u hu => prob_biUnion_le _ _ (fun j _ => hBadH_meas j u (Finset.mem_range.mp hu))
    calc ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (BadJ u)
        ≤ ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), ∑ j ∈ Finset.Ico r R, prob μX (BadH j u) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hub) (by positivity)
      _ = ∑ j ∈ Finset.Ico r R, ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (BadH j u) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.Ico r R, constH C a * (δ_cut j) ^ b_exp :=
          Finset.sum_le_sum (fun j _ => hBadH_prob j)
      _ ≤ constJ C a * (δ_cut r) ^ b_exp := hsum_geom

/-! ### 6. Step 4: Covered Jump Counting & Proof of `lem_2_grouping` -/

private lemma double_count_path_nodes (M : ℕ) (K : Finset ℕ) (hK : ∀ k ∈ K, k ≤ M)
    (P : ℕ → ℕ → Prop) [∀ k, DecidablePred (P k)] :
    ∑ u ∈ Finset.range (2 ^ M),
      ((K.filter (fun k => P k (u / 2 ^ (M - k)))).card : ℝ) =
    ∑ k ∈ K, ∑ q ∈ (Finset.range (2 ^ k)).filter (P k), ((dyadicCell M k q).card : ℝ) := by
  have hu_card : ∀ u ∈ Finset.range (2 ^ M),
      ((K.filter (fun k => P k (u / 2 ^ (M - k)))).card : ℝ) =
      ∑ k ∈ K, ∑ q ∈ (Finset.range (2 ^ k)).filter (P k),
        if u ∈ dyadicCell M k q then (1 : ℝ) else 0 := by
    intro u hu_r
    have hu : u < 2 ^ M := Finset.mem_range.mp hu_r
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkM : k ≤ M := hK k hk
    set q₀ := u / 2 ^ (M - k)
    have hq₀_lt : q₀ < 2 ^ k := by
      by_contra hge
      push_neg at hge
      have h1 : 2 ^ k * 2 ^ (M - k) ≤ q₀ * 2 ^ (M - k) := Nat.mul_le_mul_right _ hge
      have h2 : 2 ^ k * 2 ^ (M - k) = 2 ^ M := by rw [← pow_add, Nat.add_sub_of_le hkM]
      have h3 : q₀ * 2 ^ (M - k) ≤ u := Nat.div_mul_le_self u _
      omega
    by_cases hP : P k q₀
    · rw [if_pos hP]
      have hq₀_mem : q₀ ∈ (Finset.range (2 ^ k)).filter (P k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq₀_lt, hP⟩
      rw [← Finset.add_sum_erase _ _ hq₀_mem, if_pos (mem_dyadicCell_self M k u)]
      have hrest : ∑ q ∈ ((Finset.range (2 ^ k)).filter (P k)).erase q₀,
          (if u ∈ dyadicCell M k q then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun q hq => ?_)
        have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
        rw [if_neg (fun hm => hne (mem_dyadicCell_iff.mp hm).symm)]
      rw [hrest, add_zero]
    · rw [if_neg hP]
      symm
      refine Finset.sum_eq_zero (fun q hq => ?_)
      have hPq : P k q := (Finset.mem_filter.mp hq).2
      rw [if_neg (fun hm => hP (by have hqeq : q = q₀ := (mem_dyadicCell_iff.mp hm).symm; rwa [← hqeq]))]
  rw [Finset.sum_congr rfl hu_card, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hq_lt : q < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
  rw [← Finset.sum_filter, filter_range_mem_dyadicCell (hK k hk) hq_lt]
  simp

private lemma coveredJumpCount_good_pointwise {M : ℕ} {X : Type*} [MeasurableSpace X]
    {μX : Measure X} [IsProbabilityMeasure μX] {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ} {C a : ℝ}
    (sys : DyadicGroupingSystem M μX b φ C a) {r m : ℕ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hδa_le : (δ_cut r) ^ a ≤ lam / 16)
    {u : ℕ} (hu : u < 2 ^ M) {x : X}
    (hgood : ∀ k ≤ M, ∀ q < 2 ^ k, u ∈ dyadicCell M k q →
      ∀ B, IsAdmissible (dyadicCell M k q) B →
        ‖intervalAvg b φ B u x - S_cut sys r k q B u x‖ ≤ lam / 16)
    (JL : JumpList (forwardAvg b φ u · x) lam m) :
    by classical exact
      let η := lam / 1600
      let cond1 : ℕ × ℕ → ℕ × ℕ → Bool := fun anc J => decide (η < l1Dist sys r anc J)
      (coveredJumpCount M u JL : ℝ) ≤
        (((Finset.Icc 1 M).filter
          (fun k => isNonRootStop cond1 k (u / 2 ^ (M - k)) = true)).card : ℝ) +
        (4 / lam) * (((Finset.range M).filter
          (fun k => isExceptionalProp sys r η k (u / 2 ^ (M - k)))).card : ℝ) := by
  classical
  set η := lam / 1600
  have hη0 : 0 < η := by dsimp only [η]; positivity
  let cond1 : ℕ × ℕ → ℕ × ℕ → Bool := fun anc J => decide (η < l1Dist sys r anc J)
  have hrefl1 : ∀ n, cond1 n n = false := by
    intro n; dsimp only [cond1]; rw [decide_eq_false_iff_not, l1Dist_self]; linarith
  set Cov := Finset.univ.filter (fun i : Fin JL.len => IsCovered M u (JL.N i) ∧ IsCovered M u (JL.N' i))
  have hcov_card : coveredJumpCount M u JL = Cov.card := by
    unfold coveredJumpCount
    congr
  let kOf : ℕ → ℕ := fun N => M - Nat.clog 2 (8 * N)
  have hkOf_anti : ∀ {N₁ N₂ : ℕ}, N₁ ≤ N₂ → kOf N₂ ≤ kOf N₁ := by
    intro N₁ N₂ hle
    dsimp only [kOf]
    have hc : Nat.clog 2 (8 * N₁) ≤ Nat.clog 2 (8 * N₂) :=
      Nat.clog_mono_right 2 (by omega)
    omega
  set CovA := Cov.filter (fun i =>
    ¬ isExceptionalProp sys r η (kOf (JL.N i)) (u / 2 ^ (M - kOf (JL.N i))) ∧
    ¬ isExceptionalProp sys r η (kOf (JL.N' i)) (u / 2 ^ (M - kOf (JL.N' i))))
  set CovB := Cov.filter (fun i =>
    ¬ (¬ isExceptionalProp sys r η (kOf (JL.N i)) (u / 2 ^ (M - kOf (JL.N i))) ∧
       ¬ isExceptionalProp sys r η (kOf (JL.N' i)) (u / 2 ^ (M - kOf (JL.N' i)))))
  have hCov_split : Cov.card = CovA.card + CovB.card := by
    have hs := Finset.sum_filter_add_sum_filter_not Cov
      (fun i => ¬ isExceptionalProp sys r η (kOf (JL.N i)) (u / 2 ^ (M - kOf (JL.N i))) ∧
                ¬ isExceptionalProp sys r η (kOf (JL.N' i)) (u / 2 ^ (M - kOf (JL.N' i))))
      (fun _ => (1 : ℕ))
    simpa only [Finset.card_eq_sum_ones] using hs.symm
  -- Case A bound
  set StopK := (Finset.Icc 1 M).filter (fun k => isNonRootStop cond1 k (u / 2 ^ (M - k)) = true)
  have hCovA_le : CovA.card ≤ StopK.card := by
    have h_approx_stop : ∀ N, IsCovered M u N →
        ¬ isExceptionalProp sys r η (kOf N) (u / 2 ^ (M - kOf N)) →
        let s := stopAt cond1 (kOf N) (u / 2 ^ (M - kOf N))
        ‖forwardAvg b φ u N x - H_approx sys r s.1 s.2 u x‖ ≤ lam / 4 := by
      intro N hcovN hnexcN s
      rcases isCovered_props hu hcovN with ⟨hdM, hkM, hq_lt, huI, hadm⟩
      set k := kOf N
      set q := u / 2 ^ (M - k)
      have ht1 : ‖forwardAvg b φ u N x - S_cut sys r k q (Finset.Icc (u + 1) (u + N)) u x‖ ≤
          lam / 16 := hgood k hkM q hq_lt huI _ hadm
      have ht2 : ‖S_cut sys r k q (Finset.Icc (u + 1) (u + N)) u x - H_approx sys r k q u x‖ ≤
          (δ_cut r) ^ a + 80 * η :=
        admissible_approx_G sys hkM hq_lt hη0 hnexcN huI hadm x
      have hnot_c := stopAt_not_cond cond1 hrefl1 k q
        (fun hk0 => by
          have hk0' : M - Nat.clog 2 (8 * N) = 0 := hk0
          have hq0 : q < 1 := by simpa [hk0'] using hq_lt
          exact Nat.lt_one_iff.mp hq0)
      dsimp only [cond1] at hnot_c
      rw [decide_eq_false_iff_not] at hnot_c
      push_neg at hnot_c
      have ht3 : ‖H_approx sys r k q u x - H_approx sys r s.1 s.2 u x‖ ≤ η :=
        le_trans (norm_H_approx_sub_le sys r s.1 s.2 k q u x) hnot_c
      have htr : ‖forwardAvg b φ u N x - H_approx sys r s.1 s.2 u x‖ ≤
          ‖forwardAvg b φ u N x - S_cut sys r k q (Finset.Icc (u + 1) (u + N)) u x‖ +
          ‖S_cut sys r k q (Finset.Icc (u + 1) (u + N)) u x - H_approx sys r k q u x‖ +
          ‖H_approx sys r k q u x - H_approx sys r s.1 s.2 u x‖ := by
        have hid : forwardAvg b φ u N x - H_approx sys r s.1 s.2 u x =
            (forwardAvg b φ u N x - S_cut sys r k q (Finset.Icc (u + 1) (u + N)) u x) +
            (S_cut sys r k q (Finset.Icc (u + 1) (u + N)) u x - H_approx sys r k q u x) +
            (H_approx sys r k q u x - H_approx sys r s.1 s.2 u x) := by ring
        rw [hid]
        exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      dsimp only [η] at ht2 ht3
      linarith
    have h_strict_drop : ∀ i ∈ CovA,
        pathStopDepth cond1 M u (kOf (JL.N' i)) < pathStopDepth cond1 M u (kOf (JL.N i)) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_cov, hnexc1, hnexc2⟩
      rcases (Finset.mem_filter.mp hi_cov).2 with ⟨hcov1, hcov2⟩
      have hk1_M : kOf (JL.N i) ≤ M := Nat.sub_le M _
      have hk2_M : kOf (JL.N' i) ≤ M := Nat.sub_le M _
      have hk_ord : kOf (JL.N' i) ≤ kOf (JL.N i) := hkOf_anti (JL.bounds i).2.le
      have hmono := pathStopDepth_mono cond1 M u hk_ord hk1_M
      refine lt_of_le_of_ne hmono (fun heq_depth => ?_)
      set s₁ := stopAt cond1 (kOf (JL.N i)) (u / 2 ^ (M - kOf (JL.N i)))
      set s₂ := stopAt cond1 (kOf (JL.N' i)) (u / 2 ^ (M - kOf (JL.N' i)))
      have hs_snd : ∀ k ≤ M,
          (stopAt cond1 k (u / 2 ^ (M - k))).2 =
            u / 2 ^ (M - (stopAt cond1 k (u / 2 ^ (M - k))).1) := by
        intro k hk
        have hq_lt' : u / 2 ^ (M - k) < 2 ^ k := by
          by_contra hge
          push_neg at hge
          have h1 : 2 ^ k * 2 ^ (M - k) ≤ (u / 2 ^ (M - k)) * 2 ^ (M - k) :=
            Nat.mul_le_mul_right _ hge
          have h2 : 2 ^ k * 2 ^ (M - k) = 2 ^ M := by rw [← pow_add, Nat.add_sub_of_le hk]
          have h3 : (u / 2 ^ (M - k)) * 2 ^ (M - k) ≤ u := Nat.div_mul_le_self u _
          omega
        rw [stopAt_snd_eq cond1 k _ hq_lt', Nat.div_div_eq_div_mul, ← pow_add]
        have hle := stopAt_fst_le cond1 k (u / 2 ^ (M - k))
        have hexp : (M - k) + (k - (stopAt cond1 k (u / 2 ^ (M - k))).1) =
            M - (stopAt cond1 k (u / 2 ^ (M - k))).1 := by omega
        rw [hexp]
      have hs_eq : s₂ = s₁ := by
        apply Prod.ext
        · exact heq_depth
        · rw [hs_snd _ hk2_M, hs_snd _ hk1_M]
          have hs12 : s₂.1 = s₁.1 := heq_depth
          change u / 2 ^ (M - s₂.1) = u / 2 ^ (M - s₁.1)
          rw [hs12]
      have ha1 := h_approx_stop (JL.N i) hcov1 hnexc1
      have ha2 := h_approx_stop (JL.N' i) hcov2 hnexc2
      change ‖forwardAvg b φ u (JL.N i) x - H_approx sys r s₁.1 s₁.2 u x‖ ≤ lam / 4 at ha1
      change ‖forwardAvg b φ u (JL.N' i) x - H_approx sys r s₂.1 s₂.2 u x‖ ≤ lam / 4 at ha2
      rw [hs_eq] at ha2
      have hlarge := JL.large i
      have htr : ‖forwardAvg b φ u (JL.N' i) x - forwardAvg b φ u (JL.N i) x‖ ≤
          ‖forwardAvg b φ u (JL.N' i) x - H_approx sys r s₁.1 s₁.2 u x‖ +
          ‖forwardAvg b φ u (JL.N i) x - H_approx sys r s₁.1 s₁.2 u x‖ := by
        have hid : forwardAvg b φ u (JL.N' i) x - forwardAvg b φ u (JL.N i) x =
            (forwardAvg b φ u (JL.N' i) x - H_approx sys r s₁.1 s₁.2 u x) -
            (forwardAvg b φ u (JL.N i) x - H_approx sys r s₁.1 s₁.2 u x) := by ring
        rw [hid]; exact norm_sub_le _ _
      linarith
    let fA : Fin JL.len → ℕ := fun i => pathStopDepth cond1 M u (kOf (JL.N i))
    refine Finset.card_le_card_of_injOn fA (fun i hi => ?_) (fun i hi j hj heq => ?_)
    · have hdrop := h_strict_drop i hi
      have hge1 : 1 ≤ fA i := by dsimp only [fA]; omega
      rcases Finset.mem_filter.mp hi with ⟨hi_cov, -⟩
      rcases isCovered_props hu (Finset.mem_filter.mp hi_cov).2.1 with ⟨_, hkM, hq_lt, _, _⟩
      rcases stopAt_props cond1 hkM hq_lt with ⟨hs_le, _, _, hs_or⟩
      have hle_M : fA i ≤ M := le_trans hs_le hkM
      rcases hs_or with hs0 | ⟨_, hnr⟩
      · have hf0 : fA i = 0 := congrArg Prod.fst hs0
        omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge1, hle_M⟩, ?_⟩
        have hs_snd : (stopAt cond1 (kOf (JL.N i)) (u / 2 ^ (M - kOf (JL.N i)))).2 =
            u / 2 ^ (M - fA i) := by
          rw [stopAt_snd_eq cond1 (kOf (JL.N i)) _ hq_lt, Nat.div_div_eq_div_mul, ← pow_add]
          have hexp : (M - kOf (JL.N i)) +
              (kOf (JL.N i) - (stopAt cond1 (kOf (JL.N i)) (u / 2 ^ (M - kOf (JL.N i)))).1) =
              M - (stopAt cond1 (kOf (JL.N i)) (u / 2 ^ (M - kOf (JL.N i)))).1 := by
            have hle1 := stopAt_fst_le cond1 (kOf (JL.N i)) (u / 2 ^ (M - kOf (JL.N i)))
            have hle2 : kOf (JL.N i) ≤ M := hkM
            omega
          rw [hexp]
          rfl
        rwa [hs_snd] at hnr
    · by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · have hord_N : JL.N' i ≤ JL.N j := JL.ordered i j hij
        have hk_ord : kOf (JL.N j) ≤ kOf (JL.N' i) := hkOf_anti hord_N
        have hmono := pathStopDepth_mono cond1 M u hk_ord (Nat.sub_le M _)
        have hdrop := h_strict_drop i hi
        dsimp only [fA] at heq
        omega
      · have hord_N : JL.N' j ≤ JL.N i := JL.ordered j i hji
        have hk_ord : kOf (JL.N i) ≤ kOf (JL.N' j) := hkOf_anti hord_N
        have hmono := pathStopDepth_mono cond1 M u hk_ord (Nat.sub_le M _)
        have hdrop := h_strict_drop j hj
        dsimp only [fA] at heq
        omega
  -- Case B bound
  set ExcK := (Finset.range M).filter
    (fun k => isExceptionalProp sys r η k (u / 2 ^ (M - k)))
  have hCovB_sub : CovB ⊆ ExcK.biUnion
      (fun k => Cov.filter (fun i => kOf (JL.N i) = k ∨ kOf (JL.N' i) = k)) := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_cov, hnot_both⟩
    rw [not_and_or, not_not, not_not] at hnot_both
    refine Finset.mem_biUnion.mpr ?_
    rcases hnot_both with hex1 | hex2
    · have hk_le : kOf (JL.N i) ≤ M := Nat.sub_le M _
      have hk_lt : kOf (JL.N i) < M :=
        lt_of_le_of_ne hk_le (fun h => not_isExceptional_leaf sys r hη0 _ (h ▸ hex1))
      exact ⟨kOf (JL.N i), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hex1⟩,
        Finset.mem_filter.mpr ⟨hi_cov, Or.inl rfl⟩⟩
    · have hk_le : kOf (JL.N' i) ≤ M := Nat.sub_le M _
      have hk_lt : kOf (JL.N' i) < M :=
        lt_of_le_of_ne hk_le (fun h => not_isExceptional_leaf sys r hη0 _ (h ▸ hex2))
      exact ⟨kOf (JL.N' i), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hex2⟩,
        Finset.mem_filter.mpr ⟨hi_cov, Or.inr rfl⟩⟩
  have hPerExc : ∀ k ∈ ExcK,
      ((Cov.filter (fun i => kOf (JL.N i) = k ∨ kOf (JL.N' i) = k)).card : ℝ) ≤ 4 / lam := by
    intro k hk_exc
    have hk_lt_M : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk_exc).1
    set Sk := Cov.filter (fun i => kOf (JL.N i) = k ∨ kOf (JL.N' i) = k)
    set Sk_enter := Cov.filter (fun i => kOf (JL.N i) ≠ k ∧ kOf (JL.N' i) = k)
    set Sk_leave := Cov.filter (fun i => kOf (JL.N i) = k ∧ kOf (JL.N' i) ≠ k)
    set Sk_both := Cov.filter (fun i => kOf (JL.N i) = k ∧ kOf (JL.N' i) = k)
    have hSk_sub : Sk ⊆ Sk_enter ∪ Sk_leave ∪ Sk_both := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_cov, hor⟩
      simp only [Finset.mem_union]
      by_cases h1 : kOf (JL.N i) = k <;> by_cases h2 : kOf (JL.N' i) = k
      · exact Or.inr (Finset.mem_filter.mpr ⟨hi_cov, h1, h2⟩)
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hi_cov, h1, h2⟩))
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hi_cov, h1, h2⟩))
      · exfalso; rcases hor with h | h <;> contradiction
    have henter_le1 : Sk_enter.card ≤ 1 := by
      by_contra hgt1
      push_neg at hgt1
      rcases Finset.one_lt_card.mp hgt1 with ⟨i, hi, j, hj, hij_ne⟩
      wlog hij : i < j generalizing i j
      · exact this j hj i hi hij_ne.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
      have hi_p := (Finset.mem_filter.mp hi).2
      have hj_p := (Finset.mem_filter.mp hj).2
      have h1 : kOf (JL.N' j) ≤ kOf (JL.N j) := hkOf_anti (JL.bounds j).2.le
      have h2 : kOf (JL.N j) ≤ kOf (JL.N' i) := hkOf_anti (JL.ordered i j hij)
      omega
    have hleave_le1 : Sk_leave.card ≤ 1 := by
      by_contra hgt1
      push_neg at hgt1
      rcases Finset.one_lt_card.mp hgt1 with ⟨i, hi, j, hj, hij_ne⟩
      wlog hij : i < j generalizing i j
      · exact this j hj i hi hij_ne.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
      have hi_p := (Finset.mem_filter.mp hi).2
      have hj_p := (Finset.mem_filter.mp hj).2
      have h1 : kOf (JL.N j) ≤ kOf (JL.N' i) := hkOf_anti (JL.ordered i j hij)
      have h2 : kOf (JL.N' i) ≤ kOf (JL.N i) := hkOf_anti (JL.bounds i).2.le
      omega
    set L_len := 2 ^ (M - k)
    have hL_pos : (0 : ℝ) < (L_len : ℝ) := by positivity
    have hboth_bounds : ∀ i ∈ Sk_both,
        (L_len : ℝ) / 16 ≤ (JL.N i : ℝ) ∧
        (JL.N i : ℝ) ≤ (JL.N' i : ℝ) ∧
        (JL.N' i : ℝ) ≤ (L_len : ℝ) / 8 ∧
        lam * (L_len : ℝ) / 32 ≤ (JL.N' i : ℝ) - (JL.N i : ℝ) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hi_cov, hki, hk'i⟩
      rcases (Finset.mem_filter.mp hi_cov).2 with ⟨hcov1, hcov2⟩
      rcases isCovered_props hu hcov1 with ⟨hd1, _, _, _, _⟩
      rcases isCovered_props hu hcov2 with ⟨hd2, _, _, _, _⟩
      have hd1_eq : Nat.clog 2 (8 * JL.N i) = M - k := by
        dsimp only [kOf] at hki; omega
      have hd2_eq : Nat.clog 2 (8 * JL.N' i) = M - k := by
        dsimp only [kOf] at hk'i; omega
      have hL1 : leastPow2Ge8 (JL.N i) = L_len := by
        unfold leastPow2Ge8; rw [hd1_eq]
      have hL2 : leastPow2Ge8 (JL.N' i) = L_len := by
        unfold leastPow2Ge8; rw [hd2_eq]
      have hb1 := leastPow2Ge8_bounds hcov1.1
      have hb2 := leastPow2Ge8_bounds hcov2.1
      rw [hL1] at hb1
      rw [hL2] at hb2
      have hNi_ge : (L_len : ℝ) / 16 ≤ (JL.N i : ℝ) := by
        have hr : (L_len : ℝ) ≤ 16 * (JL.N i : ℝ) := by exact_mod_cast hb1.2.le
        linarith
      have hN'i_le : (JL.N' i : ℝ) ≤ (L_len : ℝ) / 8 := by
        have hr : 8 * (JL.N' i : ℝ) ≤ (L_len : ℝ) := by exact_mod_cast hb2.1
        linarith
      have hNi_le_N'i : (JL.N i : ℝ) ≤ (JL.N' i : ℝ) := by
        exact_mod_cast (JL.bounds i).2.le
      refine ⟨hNi_ge, hNi_le_N'i, hN'i_le, ?_⟩
      set B₁ := Finset.Icc (u + 1) (u + JL.N i)
      set B₂ := Finset.Icc (u + 1) (u + JL.N' i)
      have hsubB : B₁ ⊆ B₂ := by
        intro w hw
        simp only [B₁, B₂, Finset.mem_Icc] at hw ⊢
        have hlt := (JL.bounds i).2
        omega
      have hB₁_ne : B₁.Nonempty := ⟨u + 1, Finset.mem_Icc.mpr ⟨le_rfl, by
        have h1 := (JL.bounds i).1; omega⟩⟩
      have hB₁_card : B₁.card = JL.N i := by
        simp only [B₁, Nat.card_Icc]; omega
      have hB₂_card : B₂.card = JL.N' i := by
        simp only [B₂, Nat.card_Icc]; omega
      have havg_diff := norm_avg_sub_of_subset (fun v => (b v : ℂ) * φ v u x)
        (fun v => norm_b_mul_φ_le_one sys v u x) hsubB hB₁_ne
      change ‖forwardAvg b φ u (JL.N' i) x - forwardAvg b φ u (JL.N i) x‖ ≤ _ at havg_diff
      rw [hB₁_card, hB₂_card] at havg_diff
      have hlarge := JL.large i
      have hlt_diff : lam < 2 * (((JL.N' i : ℝ) - (JL.N i : ℝ)) / (JL.N' i : ℝ)) :=
        lt_of_lt_of_le hlarge havg_diff
      have hN'i_pos : (0 : ℝ) < (JL.N' i : ℝ) := by linarith
      rw [mul_div_assoc', lt_div_iff₀ hN'i_pos] at hlt_diff
      nlinarith
    have hsum_ord := sum_sub_le_of_ordered (fun i => (JL.N i : ℝ)) (fun i => (JL.N' i : ℝ))
      (fun i j hij => by exact_mod_cast JL.ordered i j hij)
      JL.len Sk_both (fun i _ => i.2) ((L_len : ℝ) / 16) ((L_len : ℝ) / 8) (by linarith)
      (fun i hi => ⟨(hboth_bounds i hi).1, (hboth_bounds i hi).2.1, (hboth_bounds i hi).2.2.1⟩)
    have hboth_card : (Sk_both.card : ℝ) ≤ 2 / lam := by
      have hsum_low : (Sk_both.card : ℝ) * (lam * (L_len : ℝ) / 32) ≤
          ∑ i ∈ Sk_both, ((JL.N' i : ℝ) - (JL.N i : ℝ)) := by
        calc (Sk_both.card : ℝ) * (lam * (L_len : ℝ) / 32)
            = ∑ _i ∈ Sk_both, (lam * (L_len : ℝ) / 32) := by simp
          _ ≤ ∑ i ∈ Sk_both, ((JL.N' i : ℝ) - (JL.N i : ℝ)) :=
              Finset.sum_le_sum (fun i hi => (hboth_bounds i hi).2.2.2)
      have hcomb : (Sk_both.card : ℝ) * (lam * (L_len : ℝ) / 32) ≤ (L_len : ℝ) / 16 := by
        linarith
      rw [le_div_iff₀ hlam0]
      have hm : ((Sk_both.card : ℝ) * lam) * ((L_len : ℝ) / 32) ≤ 2 * ((L_len : ℝ) / 32) := by
        linarith
      exact le_of_mul_le_mul_right hm (by positivity)
    have hSk_card_nat : Sk.card ≤ Sk_enter.card + Sk_leave.card + Sk_both.card :=
      le_trans (Finset.card_le_card hSk_sub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hSk_r : (Sk.card : ℝ) ≤ 1 + 1 + 2 / lam := by
      have h1 : (Sk_enter.card : ℝ) ≤ 1 := by exact_mod_cast henter_le1
      have h2 : (Sk_leave.card : ℝ) ≤ 1 := by exact_mod_cast hleave_le1
      have h3 : (Sk.card : ℝ) ≤ (Sk_enter.card : ℝ) + (Sk_leave.card : ℝ) + (Sk_both.card : ℝ) := by
        exact_mod_cast hSk_card_nat
      linarith
    have h1_lt : 1 < 1 / lam := by rw [lt_div_iff₀ hlam0]; linarith
    have h2_lam : 2 ≤ 2 / lam := by rw [div_eq_mul_one_div]; linarith
    have h4_eq : 4 / lam = 2 / lam + 2 / lam := by ring
    linarith
  have hCovB_le : (CovB.card : ℝ) ≤ (4 / lam) * (ExcK.card : ℝ) := by
    have hc1 : CovB.card ≤ ∑ k ∈ ExcK,
        (Cov.filter (fun i => kOf (JL.N i) = k ∨ kOf (JL.N' i) = k)).card :=
      le_trans (Finset.card_le_card hCovB_sub) Finset.card_biUnion_le
    calc (CovB.card : ℝ)
        ≤ ∑ k ∈ ExcK, ((Cov.filter (fun i => kOf (JL.N i) = k ∨ kOf (JL.N' i) = k)).card : ℝ) := by
          exact_mod_cast hc1
      _ ≤ ∑ _k ∈ ExcK, (4 / lam) := Finset.sum_le_sum hPerExc
      _ = (4 / lam) * (ExcK.card : ℝ) := by simp [mul_comm]
  rw [hcov_card, hCov_split, Nat.cast_add]
  have hA_r : (CovA.card : ℝ) ≤ (StopK.card : ℝ) := by exact_mod_cast hCovA_le
  linarith

/-- Lemma 2 (`lem:grouping`): Given a `DyadicGroupingSystem` on `[0, 2^M - 1]` with auxiliary
probability space `(X, μX)` and parameters `C > 0, a > 0`, there exists `C' > 0` depending
only on `C, a` such that for any `m ≥ 1`, `0 < lam < 1`, and measurable choice of jump lists
of length at most `m` at each `(u, x)`, the expected number of covered jumps is at most
`C' * lam ^ (-C') * (1 + Real.log m)`. -/
theorem lem_2_grouping (C a : ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ {M : ℕ} {X : Type*} [MeasurableSpace X] {μX : Measure X} [IsProbabilityMeasure μX]
        {b : ℕ → ℝ} {φ : ℕ → ℕ → X → ℂ}
        (_sys : DyadicGroupingSystem M μX b φ C a)
        {m : ℕ} (_hm : 1 ≤ m) {lam : ℝ} (_hlam0 : 0 < lam) (_hlam1 : lam < 1)
        (L : (u : ℕ) → (x : X) → JumpList (forwardAvg b φ u · x) lam m)
        (_hL_meas : ∀ u < 2 ^ M, Measurable (fun x => (coveredJumpCount M u (L u x) : ℝ))),
        ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M),
          ∫ x, (coveredJumpCount M u (L u x) : ℝ) ∂μX
          ≤ C' * lam ^ (-C') * (1 + Real.log (m : ℝ)) := by
  classical
  set b_exp := a / 12
  have hb_pos : 0 < b_exp := by dsimp only [b_exp]; linarith
  have hb_le_a : b_exp ≤ a := by dsimp only [b_exp]; linarith
  set C_J := constJ C a
  have hCJ_ge200 : 200 ≤ C_J := le_trans (le_max_left 200 _) (constJ_ge_constH hC ha)
  have hCJ_pos : 0 < C_J := lt_of_lt_of_le (by norm_num) hCJ_ge200
  set A₀ := 3 + (Real.log (16 * C_J) + 1) / b_exp
  have hlog16CJ : 0 < Real.log (16 * C_J) := Real.log_pos (by linarith)
  have hA₀_pos : 0 < A₀ := by positivity
  set K₀ := 1 + 8 * 2560000 * A₀ + 32 * 6400 * 2560000 * A₀
  have hK₀_pos : 0 < K₀ := by positivity
  set C' := max 5 K₀
  refine ⟨C', lt_of_lt_of_le (by norm_num) (le_max_left 5 K₀), ?_⟩
  intro M X _ μX _ b φ sys m hm lam hlam0 hlam1 L hL_meas
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm_r
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_r
  have h1_lam : 1 ≤ 1 / lam := by rw [le_div_iff₀ hlam0]; linarith
  set target := min (lam / 16) (1 / (m : ℝ))
  have htarget_pos : 0 < target := lt_min (by positivity) (by positivity)
  have htarget_le : target ≤ 1 / 16 := le_trans (min_le_left _ _) (by linarith)
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_half
  set r := Nat.ceil (Real.log (C_J / target) / (b_exp * Real.log 2))
  have hCJ_δb : C_J * (δ_cut r) ^ b_exp ≤ target := by
    have h1 : Real.log (C_J / target) / (b_exp * Real.log 2) ≤ ((r : ℝ) + 1) := by
      have hc := Nat.le_ceil (Real.log (C_J / target) / (b_exp * Real.log 2))
      linarith
    have h2 : Real.log (C_J / target) ≤ Real.log (((2 : ℝ) ^ (r + 1)) ^ b_exp) := by
      rw [Real.log_rpow (by positivity), Real.log_pow]
      have hbl2 : 0 < b_exp * Real.log 2 := mul_pos hb_pos hlog2_pos
      have hm1 := (div_le_iff₀ hbl2).mp h1
      push_cast
      linarith
    have h3 : C_J / target ≤ ((2 : ℝ) ^ (r + 1)) ^ b_exp :=
      (Real.log_le_log_iff (div_pos hCJ_pos htarget_pos) (by positivity)).mp h2
    have h4 : ((2 : ℝ) ^ (r + 1)) ^ b_exp = 1 / (δ_cut r) ^ b_exp := by
      rw [← one_div_δ_cut, one_div, Real.inv_rpow (δ_cut_pos r).le, one_div]
    rw [h4] at h3
    have hδb_pos : 0 < (δ_cut r) ^ b_exp := Real.rpow_pos_of_pos (δ_cut_pos r) b_exp
    rw [div_le_div_iff₀ htarget_pos hδb_pos] at h3
    linarith
  have hCJ_lam16 : C_J * (δ_cut r) ^ b_exp ≤ lam / 16 :=
    le_trans hCJ_δb (min_le_left _ _)
  have hCJ_inv_m : C_J * (δ_cut r) ^ b_exp ≤ 1 / (m : ℝ) :=
    le_trans hCJ_δb (min_le_right _ _)
  have hδa_le : (δ_cut r) ^ a ≤ lam / 16 := by
    have h1 : (δ_cut r) ^ a ≤ (δ_cut r) ^ b_exp :=
      Real.rpow_le_rpow_of_exponent_ge (δ_cut_pos r) (le_trans (δ_cut_le_half r) (by norm_num))
        hb_le_a
    have hδb_nn : 0 ≤ (δ_cut r) ^ b_exp := Real.rpow_nonneg (δ_cut_pos r).le b_exp
    nlinarith
  have hlog_δr_bound : 1 + Real.log (1 / δ_cut r) ≤
      A₀ * (1 / lam) * (1 + Real.log (m : ℝ)) := by
    have h1_lt_CJt : 1 ≤ C_J / target := by
      rw [le_div_iff₀ htarget_pos]; linarith
    have hz_nn : 0 ≤ Real.log (C_J / target) / (b_exp * Real.log 2) :=
      div_nonneg (Real.log_nonneg h1_lt_CJt) (mul_pos hb_pos hlog2_pos).le
    have hr_lt : (r : ℝ) < Real.log (C_J / target) / (b_exp * Real.log 2) + 1 :=
      Nat.ceil_lt_add_one hz_nn
    have hlog_eq : Real.log (1 / δ_cut r) = ((r : ℝ) + 1) * Real.log 2 := by
      rw [one_div_δ_cut, Real.log_pow]
      push_cast; rfl
    have hmul_l2 : ((r : ℝ) + 1) * Real.log 2 ≤
        Real.log (C_J / target) / b_exp + 2 * Real.log 2 := by
      have hm := mul_le_mul_of_nonneg_right hr_lt.le hlog2_pos.le
      have hc : (Real.log (C_J / target) / (b_exp * Real.log 2) + 1 + 1) * Real.log 2 =
          Real.log (C_J / target) / b_exp + 2 * Real.log 2 := by
        have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'
        have hbne : b_exp ≠ 0 := hb_pos.ne'
        field_simp
        ring
      linarith
    have htarget_ge : lam / (16 * (m : ℝ)) ≤ target := by
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      · rw [div_le_div_iff₀ (by positivity) hm_pos]
        nlinarith
    have hCJt_le : C_J / target ≤ (16 * C_J) * (1 / lam) * (m : ℝ) := by
      have hpos1 : 0 < lam / (16 * (m : ℝ)) := by positivity
      calc C_J / target ≤ C_J / (lam / (16 * (m : ℝ))) := by
            rw [div_le_div_iff₀ htarget_pos hpos1]
            exact mul_le_mul_of_nonneg_left htarget_ge hCJ_pos.le
        _ = (16 * C_J) * (1 / lam) * (m : ℝ) := by
            have hl_ne : lam ≠ 0 := hlam0.ne'
            have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
            field_simp
    have hlog_CJt : Real.log (C_J / target) ≤
        Real.log (16 * C_J) + (1 / lam) + Real.log (m : ℝ) := by
      have hle1 := Real.log_le_log (div_pos hCJ_pos htarget_pos) hCJt_le
      rw [Real.log_mul (by positivity) hm_pos.ne',
          Real.log_mul (by positivity) (by positivity)] at hle1
      linarith [Real.log_le_self (show (0 : ℝ) ≤ 1 / lam by positivity)]
    have hdiv_b : Real.log (C_J / target) / b_exp ≤
        Real.log (16 * C_J) / b_exp + (1 / b_exp) * (1 / lam) + (1 / b_exp) * Real.log (m : ℝ) := by
      calc Real.log (C_J / target) / b_exp
          ≤ (Real.log (16 * C_J) + (1 / lam) + Real.log (m : ℝ)) / b_exp :=
            (div_le_div_iff_of_pos_right hb_pos).mpr hlog_CJt
        _ = Real.log (16 * C_J) / b_exp + (1 / b_exp) * (1 / lam) +
            (1 / b_exp) * Real.log (m : ℝ) := by ring
    have hl2_1 : Real.log 2 ≤ 1 := log_two_le_one
    have hbase : 1 + Real.log (1 / δ_cut r) ≤
        (3 + Real.log (16 * C_J) / b_exp) + (1 / b_exp) * (1 / lam) +
        (1 / b_exp) * Real.log (m : ℝ) := by
      linarith
    have hA₀_eq : A₀ = (3 + Real.log (16 * C_J) / b_exp) + 1 / b_exp := by
      dsimp only [A₀]; ring
    have h3_pos : 0 < 3 + Real.log (16 * C_J) / b_exp := by positivity
    have h1b_pos : 0 < 1 / b_exp := by positivity
    rw [hA₀_eq]
    have h1 : (3 + Real.log (16 * C_J) / b_exp) ≤
        (3 + Real.log (16 * C_J) / b_exp) * (1 / lam) * (1 + Real.log (m : ℝ)) := by
      have h12 : 1 ≤ (1 / lam) * (1 + Real.log (m : ℝ)) := by nlinarith
      nlinarith
    have h2 : (1 / b_exp) * (1 / lam) + (1 / b_exp) * Real.log (m : ℝ) ≤
        (1 / b_exp) * (1 / lam) * (1 + Real.log (m : ℝ)) := by
      have hlm : (1 / lam) + Real.log (m : ℝ) ≤ (1 / lam) * (1 + Real.log (m : ℝ)) := by nlinarith
      calc (1 / b_exp) * (1 / lam) + (1 / b_exp) * Real.log (m : ℝ)
          = (1 / b_exp) * ((1 / lam) + Real.log (m : ℝ)) := by ring
        _ ≤ (1 / b_exp) * ((1 / lam) * (1 + Real.log (m : ℝ))) :=
            mul_le_mul_of_nonneg_left hlm h1b_pos.le
        _ = (1 / b_exp) * (1 / lam) * (1 + Real.log (m : ℝ)) := by ring
    linarith
  -- Apply (J) at cutoff r
  rcases full_comparison_J sys r with ⟨BadJ, hBadJ_meas, hBadJ_pt, hBadJ_prob⟩
  set η := lam / 1600
  have hη0 : 0 < η := by dsimp only [η]; positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith
  have h1_eta : 1 / η = 1600 * (1 / lam) := by
    dsimp only [η]; ring
  let cond1 : ℕ × ℕ → ℕ × ℕ → Bool := fun anc J => decide (η < l1Dist sys r anc J)
  set stopCnt : ℕ → ℝ := fun u =>
    (((Finset.Icc 1 M).filter
      (fun k => isNonRootStop cond1 k (u / 2 ^ (M - k)) = true)).card : ℝ)
  set excCnt : ℕ → ℝ := fun u =>
    (((Finset.range M).filter
      (fun k => isExceptionalProp sys r η k (u / 2 ^ (M - k)))).card : ℝ)
  have hpt_all : ∀ u < 2 ^ M, ∀ x,
      (coveredJumpCount M u (L u x) : ℝ) ≤
        (stopCnt u + (4 / lam) * excCnt u) +
        (m : ℝ) * (BadJ u).indicator (fun _ => (1 : ℝ)) x := by
    intro u hu x
    have hnn_c : 0 ≤ stopCnt u + (4 / lam) * excCnt u := by
      dsimp only [stopCnt, excCnt]; positivity
    by_cases hx : x ∈ BadJ u
    · simp only [Set.indicator_of_mem hx, mul_one]
      have hle_len : coveredJumpCount M u (L u x) ≤ m := by
        unfold coveredJumpCount
        exact le_trans (le_trans (Finset.card_filter_le _ _) (by simp)) (L u x).len_le
      have hle_m : (coveredJumpCount M u (L u x) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle_len
      linarith
    · simp only [Set.indicator_of_notMem hx, mul_zero, add_zero]
      exact coveredJumpCount_good_pointwise sys hlam0 hlam1 hδa_le hu
        (fun k hk q hq huI B hadm =>
          le_trans (hBadJ_pt u hu x hx k hk q hq huI B hadm) hCJ_lam16)
        (L u x)
  have hint_u : ∀ u < 2 ^ M,
      ∫ x, (coveredJumpCount M u (L u x) : ℝ) ∂μX ≤
        (stopCnt u + (4 / lam) * excCnt u) + (m : ℝ) * prob μX (BadJ u) := by
    intro u hu
    have hint_lhs : Integrable (fun x => (coveredJumpCount M u (L u x) : ℝ)) μX := by
      refine Integrable.of_mem_Icc 0 (m : ℝ) (hL_meas u hu).aemeasurable
        (Eventually.of_forall (fun x => ⟨Nat.cast_nonneg _, ?_⟩))
      have hle_len : coveredJumpCount M u (L u x) ≤ m := by
        unfold coveredJumpCount
        exact le_trans (le_trans (Finset.card_filter_le _ _) (by simp)) (L u x).len_le
      exact_mod_cast hle_len
    have hint_ind : Integrable (fun x => (m : ℝ) * (BadJ u).indicator (fun _ => (1 : ℝ)) x) μX :=
      (integrable_indicator_one (hBadJ_meas u hu)).const_mul (m : ℝ)
    have hint_rhs : Integrable (fun x =>
        (stopCnt u + (4 / lam) * excCnt u) +
        (m : ℝ) * (BadJ u).indicator (fun _ => (1 : ℝ)) x) μX :=
      (integrable_const _).add hint_ind
    calc ∫ x, (coveredJumpCount M u (L u x) : ℝ) ∂μX
        ≤ ∫ x, ((stopCnt u + (4 / lam) * excCnt u) +
            (m : ℝ) * (BadJ u).indicator (fun _ => (1 : ℝ)) x) ∂μX :=
          integral_mono hint_lhs hint_rhs (hpt_all u hu)
      _ = (∫ _, (stopCnt u + (4 / lam) * excCnt u) ∂μX) +
          (∫ x, (m : ℝ) * (BadJ u).indicator (fun _ => (1 : ℝ)) x ∂μX) :=
          integral_add (integrable_const _) hint_ind
      _ = (stopCnt u + (4 / lam) * excCnt u) + (m : ℝ) * prob μX (BadJ u) := by
          rw [integral_eq_const (Eventually.of_forall (fun _ => rfl)), integral_const_mul]
          rfl
  have hpowM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  -- Bound the 3 averaged sums over u
  have havg_stop : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), stopCnt u ≤
      8 * 2560000 * A₀ * (1 / lam) ^ 3 * (1 + Real.log (m : ℝ)) := by
    dsimp only [stopCnt]
    rw [double_count_path_nodes M (Finset.Icc 1 M) (fun k hk => (Finset.mem_Icc.mp hk).2)
      (fun k q => isNonRootStop cond1 k q = true)]
    have hpt : ∀ k ∈ Finset.Icc 1 M,
        ∀ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop cond1 k q = true),
        η ^ 2 * ((dyadicCell M k q).card : ℝ) ≤
          edgeWeight sys r (stopAt cond1 (k - 1) (q / 2)) (k, q) := by
      intro k hk q hq_f
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hnr : isNonRootStop cond1 k q = true := (Finset.mem_filter.mp hq_f).2
      have hcond_eq : cond1 (stopAt cond1 (k - 1) (q / 2)) (k, q) = true := by
        cases hkc : k with
        | zero => omega
        | succ k' => rw [hkc] at hnr; simpa [isNonRootStop] using hnr
      dsimp only [cond1] at hcond_eq
      rw [decide_eq_true_eq] at hcond_eq
      unfold edgeWeight
      have hsq : η ^ 2 ≤ (l1Dist sys r (stopAt cond1 (k - 1) (q / 2)) (k, q)) ^ 2 := by
        nlinarith
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hsq (dyadicCell_card_pos M k q).le
    have hsum_ew : η ^ 2 * ∑ k ∈ Finset.Icc 1 M,
        ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop cond1 k q = true),
          ((dyadicCell M k q).card : ℝ) ≤
        8 * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r)) := by
      rw [Finset.mul_sum]
      refine le_trans ?_ (entropy_estimate_E sys (selStop cond1 M) r)
      refine le_trans (Finset.sum_le_sum (fun k hk => ?_))
        (nonRootStop_sum_le_treeEdgeSum cond1 (edgeWeight sys r) (edgeWeight_nonneg sys r) M)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun q hq => hpt k hk q hq)
    have hm := mul_le_mul_of_nonneg_left hsum_ew
      (mul_nonneg (inv_nonneg.mpr hpowM.le) (sq_nonneg (1 / η)))
    have hc1 : ((2 ^ M : ℝ)⁻¹ * (1 / η) ^ 2) *
        (η ^ 2 * ∑ k ∈ Finset.Icc 1 M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop cond1 k q = true),
            ((dyadicCell M k q).card : ℝ)) =
        ((2 ^ M : ℝ)⁻¹) * ∑ k ∈ Finset.Icc 1 M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isNonRootStop cond1 k q = true),
            ((dyadicCell M k q).card : ℝ) := by
      have h1 : (1 / η) * η = 1 := one_div_mul_cancel hη0.ne'
      rw [mul_assoc, ← mul_assoc ((1 / η) ^ 2), ← mul_pow, h1, one_pow, one_mul]
    have hc2 : ((2 ^ M : ℝ)⁻¹ * (1 / η) ^ 2) * (8 * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r))) =
        8 * (1 / η) ^ 2 * (1 + Real.log (1 / δ_cut r)) := by
      calc (((2 : ℝ) ^ M)⁻¹ * (1 / η) ^ 2) * (8 * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r)))
          = (((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M) * (8 * (1 / η) ^ 2 * (1 + Real.log (1 / δ_cut r))) := by
            ring
        _ = 8 * (1 / η) ^ 2 * (1 + Real.log (1 / δ_cut r)) := by rw [inv_mul_cancel₀ hpowM.ne', one_mul]
    rw [hc1, hc2] at hm
    calc ((2 ^ M : ℝ)⁻¹) * _
        ≤ 8 * (1 / η) ^ 2 * (1 + Real.log (1 / δ_cut r)) := hm
      _ ≤ 8 * (1 / η) ^ 2 * (A₀ * (1 / lam) * (1 + Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_δr_bound (by positivity)
      _ = 8 * 2560000 * A₀ * (1 / lam) ^ 3 * (1 + Real.log (m : ℝ)) := by
          rw [h1_eta]; ring
  have havg_exc : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), (4 / lam) * excCnt u ≤
      32 * 6400 * 2560000 * A₀ * (1 / lam) ^ 5 * (1 + Real.log (m : ℝ)) := by
    rw [← Finset.mul_sum]
    dsimp only [excCnt]
    rw [double_count_path_nodes M (Finset.range M) (fun k hk => (Finset.mem_range.mp hk).le)
      (fun k q => isExceptionalProp sys r η k q)]
    have hF := exceptional_bound_F sys r hη0
    have hm := mul_le_mul_of_nonneg_left hF
      (mul_nonneg (inv_nonneg.mpr hpowM.le) (sq_nonneg (1 / η)))
    have hc1 : ((2 ^ M : ℝ)⁻¹ * (1 / η) ^ 2) *
        (η ^ 2 * ∑ k ∈ Finset.range M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r η k q),
            ((dyadicCell M k q).card : ℝ)) =
        ((2 ^ M : ℝ)⁻¹) * ∑ k ∈ Finset.range M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r η k q),
            ((dyadicCell M k q).card : ℝ) := by
      have h1 : (1 / η) * η = 1 := one_div_mul_cancel hη0.ne'
      rw [mul_assoc, ← mul_assoc ((1 / η) ^ 2), ← mul_pow, h1, one_pow, one_mul]
    have hc2 : ((2 ^ M : ℝ)⁻¹ * (1 / η) ^ 2) *
        (8 * (stepH η : ℝ) * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r))) =
        8 * (stepH η : ℝ) * (1 / η) ^ 2 * (1 + Real.log (1 / δ_cut r)) := by
      calc (((2 : ℝ) ^ M)⁻¹ * (1 / η) ^ 2) *
            (8 * (stepH η : ℝ) * (2 : ℝ) ^ M * (1 + Real.log (1 / δ_cut r)))
          = (((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ M) *
              (8 * (stepH η : ℝ) * (1 / η) ^ 2 * (1 + Real.log (1 / δ_cut r))) := by ring
        _ = 8 * (stepH η : ℝ) * (1 / η) ^ 2 * (1 + Real.log (1 / δ_cut r)) := by
              rw [inv_mul_cancel₀ hpowM.ne', one_mul]
    rw [hc1, hc2] at hm
    have hh_le : (stepH η : ℝ) ≤ 6400 * (1 / lam) := by
      calc (stepH η : ℝ) ≤ 4 * (1 / η) := stepH_le_four_div hη0 hη1
        _ = 6400 * (1 / lam) := by rw [h1_eta]; ring
    calc ((2 ^ M : ℝ)⁻¹) * ((4 / lam) * ∑ k ∈ Finset.range M,
          ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r η k q),
            ((dyadicCell M k q).card : ℝ))
        = (4 * (1 / lam)) * (((2 ^ M : ℝ)⁻¹) * ∑ k ∈ Finset.range M,
            ∑ q ∈ (Finset.range (2 ^ k)).filter (fun q => isExceptionalProp sys r η k q),
              ((dyadicCell M k q).card : ℝ)) := by ring
      _ ≤ (4 * (1 / lam)) * (8 * (stepH η : ℝ) * (1 / η) ^ 2 * (1 + Real.log (1 / δ_cut r))) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ (4 * (1 / lam)) *
            (8 * (6400 * (1 / lam)) * (1 / η) ^ 2 * (A₀ * (1 / lam) * (1 + Real.log (m : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul ?_ hlog_δr_bound (by linarith [log_one_div_δ_cut_pos r]) (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le (by norm_num))
            (by positivity)
      _ = 32 * 6400 * 2560000 * A₀ * (1 / lam) ^ 5 * (1 + Real.log (m : ℝ)) := by
          rw [h1_eta]; ring
  have havg_bad : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), (m : ℝ) * prob μX (BadJ u) ≤ 1 := by
    rw [← Finset.mul_sum]
    calc ((2 ^ M : ℝ)⁻¹) * ((m : ℝ) * ∑ u ∈ Finset.range (2 ^ M), prob μX (BadJ u))
        = (m : ℝ) * (((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M), prob μX (BadJ u)) := by ring
      _ ≤ (m : ℝ) * (C_J * (δ_cut r) ^ b_exp) :=
          mul_le_mul_of_nonneg_left hBadJ_prob hm_pos.le
      _ ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hCJ_inv_m hm_pos.le
      _ = 1 := mul_one_div_cancel hm_pos.ne'
  have hpow3_le_5 : (1 / lam) ^ 3 ≤ (1 / lam) ^ 5 :=
    pow_le_pow_right₀ h1_lam (by omega)
  have h1_le_5 : (1 : ℝ) ≤ (1 / lam) ^ 5 * (1 + Real.log (m : ℝ)) := by
    have hp5 : (1 : ℝ) ≤ (1 / lam) ^ 5 := one_le_pow₀ h1_lam
    nlinarith
  have htotal_K₀ : ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M),
      ∫ x, (coveredJumpCount M u (L u x) : ℝ) ∂μX ≤
      K₀ * (1 / lam) ^ 5 * (1 + Real.log (m : ℝ)) := by
    have hsum_u : ∑ u ∈ Finset.range (2 ^ M), ∫ x, (coveredJumpCount M u (L u x) : ℝ) ∂μX ≤
        (∑ u ∈ Finset.range (2 ^ M), stopCnt u) +
        (∑ u ∈ Finset.range (2 ^ M), (4 / lam) * excCnt u) +
        (∑ u ∈ Finset.range (2 ^ M), (m : ℝ) * prob μX (BadJ u)) := by
      have hs := Finset.sum_le_sum (fun u hu => hint_u u (Finset.mem_range.mp hu))
      simp only [Finset.sum_add_distrib] at hs
      exact hs
    have hm := mul_le_mul_of_nonneg_left hsum_u (inv_nonneg.mpr hpowM.le)
    rw [mul_add, mul_add] at hm
    have hstop5 : 8 * 2560000 * A₀ * (1 / lam) ^ 3 * (1 + Real.log (m : ℝ)) ≤
        8 * 2560000 * A₀ * (1 / lam) ^ 5 * (1 + Real.log (m : ℝ)) := by
      have h1 : 8 * 2560000 * A₀ * (1 / lam) ^ 3 ≤ 8 * 2560000 * A₀ * (1 / lam) ^ 5 :=
        mul_le_mul_of_nonneg_left hpow3_le_5 (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    dsimp only [K₀]
    linarith
  have h5_rpow : (1 / lam) ^ 5 ≤ lam ^ (-C') := by
    rw [← Real.rpow_natCast (1 / lam) 5]
    push_cast
    calc (1 / lam) ^ (5 : ℝ) ≤ (1 / lam) ^ C' :=
          Real.rpow_le_rpow_of_exponent_le h1_lam (le_max_left 5 K₀)
      _ = lam⁻¹ ^ C' := by rw [one_div]
      _ = lam ^ (-C') := (Real.rpow_neg_eq_inv_rpow lam C').symm
  have hK₀_le_C' : K₀ ≤ C' := le_max_right 5 K₀
  have h1log_nn : 0 ≤ 1 + Real.log (m : ℝ) := by linarith
  calc ((2 ^ M : ℝ)⁻¹) * ∑ u ∈ Finset.range (2 ^ M),
        ∫ x, (coveredJumpCount M u (L u x) : ℝ) ∂μX
      ≤ K₀ * (1 / lam) ^ 5 * (1 + Real.log (m : ℝ)) := htotal_K₀
    _ ≤ C' * lam ^ (-C') * (1 + Real.log (m : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ h1log_nn
        exact mul_le_mul hK₀_le_C' h5_rpow (by positivity)
          (lt_of_lt_of_le (by norm_num) (le_max_left 5 K₀)).le

end AbelianAffine
