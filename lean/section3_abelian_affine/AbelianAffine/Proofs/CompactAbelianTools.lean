-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Classical Harmonic Analysis, Ergodic, and Profinite Tools on Compact Abelian Groups

Proves the self-contained analytic foundations for Section 3:
* Haar orthogonality of continuous characters (`integral_character_eq_ite`).
* Countability of `PontryaginDual (Multiplicative G)` for compact metrizable `G`.
* Haar invariance of continuous group automorphisms and `AffineSkewProduct.toFun`.
* Stone–Weierstrass density of finite character sums in `C(G, ℂ)` and `L¹(G, mG)` given
  `CharacterSeparation G`.
* One-slot Birkhoff `L¹` tail-diameter stability for `multipleErgodicAvg`.
* First-return induced transformation `V y = R^{h(y)} y` preserving `ν.restrict D`.
* Profinite integers `ZHat` as a compact metrizable abelian group with Haar probability
  measure and `L²` cylinder approximation modulo factorials `l!`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Classical

namespace AbelianAffine

private lemma continuous_finset_sum' {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_finset_sum' {ι α β : Type*} [MeasurableSpace α]
    [AddCommMonoid β] [MeasurableSpace β] [MeasurableAdd₂ β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using measurable_const
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_of_bound' {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    Integrable f μ :=
  Integrable.mono' (integrable_const C) hf hC

private lemma integrable_indicator_of_measurable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : α → E} {s : Set α}
    (hf_int : Integrable f μ) (hf_m : Measurable f) (hs : MeasurableSet s) :
    Integrable (s.indicator f) μ := by
  refine Integrable.mono hf_int (hf_m.indicator hs).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx]

private lemma integrable_finset_sum' {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_const (0 : E) : Integrable (fun _ : α => (0 : E)) μ)
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-! ### 1. Haar orthogonality of continuous characters -/

/-- Haar orthogonality of continuous characters on a compact abelian group with Haar
probability measure `mG`. -/
theorem integral_character_eq_ite {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (χ : PontryaginDual (Multiplicative G)) :
    (∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂mG) = if χ = 1 then 1 else 0 := by
  split_ifs with hχ
  · subst hχ
    simp [integral_const, Measure.real]
  · have hex : ∃ g : G, χ (Multiplicative.ofAdd g) ≠ 1 := by
      by_contra hall
      push_neg at hall
      exact hχ (DFunLike.ext χ 1 fun y => by simpa using hall (Multiplicative.toAdd y))
    obtain ⟨g, hg⟩ := hex
    have hcont : Continuous (fun x : G => (χ (Multiplicative.ofAdd x) : ℂ)) :=
      continuous_subtype_val.comp χ.continuous
    have hmp : MeasurePreserving (g + ·) mG mG := measurePreserving_add_left mG g
    have hmap : Measure.map (g + ·) mG = mG := hmp.map_eq
    have heq : (∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂mG) =
        ∫ x : G, (χ (Multiplicative.ofAdd (g + x)) : ℂ) ∂mG := by
      have h1 := integral_map (μ := mG) (φ := (g + ·))
        (f := fun x : G => (χ (Multiplicative.ofAdd x) : ℂ))
        hmp.measurable.aemeasurable
        (by rw [hmap]; exact hcont.aestronglyMeasurable)
      rw [hmap] at h1
      exact h1
    have hfac : (∫ x : G, (χ (Multiplicative.ofAdd (g + x)) : ℂ) ∂mG) =
        (χ (Multiplicative.ofAdd g) : ℂ) * ∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂mG := by
      have hfun : (fun x : G => (χ (Multiplicative.ofAdd (g + x)) : ℂ)) =
          fun x : G => (χ (Multiplicative.ofAdd g) : ℂ) * (χ (Multiplicative.ofAdd x) : ℂ) := by
        ext x
        rw [ofAdd_add, map_mul]
        simp
      rw [hfun, integral_const_mul]
    have hmul : ((χ (Multiplicative.ofAdd g) : ℂ) - 1) *
        (∫ x : G, (χ (Multiplicative.ofAdd x) : ℂ) ∂mG) = 0 := by
      rw [sub_mul, one_mul, ← hfac, ← heq, sub_self]
    have hne : (χ (Multiplicative.ofAdd g) : ℂ) - 1 ≠ 0 := by
      intro h0
      apply hg
      apply Subtype.ext
      exact sub_eq_zero.mp h0
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-! ### 2. Countability of Pontryagin dual -/

private lemma exists_pow_two_sub_one_ge_half {z : ℂ} (hne : z ≠ 1) :
    ∃ k : ℕ, (1 / 2 : ℝ) ≤ ‖z ^ (2 ^ k) - 1‖ := by
  by_contra hall
  push_neg at hall
  have hgrow : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖z - 1‖ ≤ ‖z ^ (2 ^ k) - 1‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : ‖z ^ (2 ^ k) - 1‖ < 1 / 2 := hall k
      have hplus : (3 / 2 : ℝ) ≤ ‖z ^ (2 ^ k) + 1‖ := by
        have htri : (2 : ℝ) ≤ ‖z ^ (2 ^ k) + 1‖ + ‖z ^ (2 ^ k) - 1‖ := by
          have h2 : (2 : ℂ) = (z ^ (2 ^ k) + 1) - (z ^ (2 ^ k) - 1) := by ring
          calc (2 : ℝ) = ‖(2 : ℂ)‖ := by simp
            _ = ‖(z ^ (2 ^ k) + 1) - (z ^ (2 ^ k) - 1)‖ := by rw [h2]
            _ ≤ ‖z ^ (2 ^ k) + 1‖ + ‖z ^ (2 ^ k) - 1‖ := norm_sub_le _ _
        linarith
      have hsq : z ^ (2 ^ (k + 1)) - 1 = (z ^ (2 ^ k) + 1) * (z ^ (2 ^ k) - 1) := by
        rw [pow_succ, pow_mul]
        ring
      calc (3 / 2 : ℝ) ^ (k + 1) * ‖z - 1‖
          = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ k * ‖z - 1‖) := by ring
        _ ≤ (3 / 2 : ℝ) * ‖z ^ (2 ^ k) - 1‖ :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ ‖z ^ (2 ^ k) + 1‖ * ‖z ^ (2 ^ k) - 1‖ :=
            mul_le_mul_of_nonneg_right hplus (norm_nonneg _)
        _ = ‖(z ^ (2 ^ k) + 1) * (z ^ (2 ^ k) - 1)‖ := (norm_mul _ _).symm
        _ = ‖z ^ (2 ^ (k + 1)) - 1‖ := by rw [hsq]
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hten : Tendsto (fun k : ℕ => (3 / 2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hten ((1 / 2) / ‖z - 1‖))
  have hk' : (1 / 2 : ℝ) / ‖z - 1‖ ≤ (3 / 2 : ℝ) ^ k := hk k le_rfl
  have hle : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ k * ‖z - 1‖ := (div_le_iff₀ hpos).mp hk'
  linarith [hgrow k, hall k]

private lemma exists_circle_net :
    ∃ F : Finset ℂ, ∀ z : ℂ, ‖z‖ = 1 → ∃ c ∈ F, ‖z - c‖ < 1 / 5 := by
  let grid : Finset (ℤ × ℤ) := Finset.Icc (-12 : ℤ) 12 ×ˢ Finset.Icc (-12 : ℤ) 12
  refine ⟨grid.image (fun p => ((p.1 : ℝ) / 12 : ℂ) + ((p.2 : ℝ) / 12 : ℂ) * Complex.I), ?_⟩
  intro z hz
  let a : ℤ := ⌊12 * z.re⌋
  let b : ℤ := ⌊12 * z.im⌋
  have hre_bounds : -1 ≤ z.re ∧ z.re ≤ 1 := abs_le.mp (by rw [← hz]; exact Complex.abs_re_le_norm z)
  have him_bounds : -1 ≤ z.im ∧ z.im ≤ 1 := abs_le.mp (by rw [← hz]; exact Complex.abs_im_le_norm z)
  have ha_mem : a ∈ Finset.Icc (-12 : ℤ) 12 := by
    rw [Finset.mem_Icc]
    refine ⟨Int.le_floor.mpr (by push_cast; linarith), ?_⟩
    exact Int.floor_le_iff.mpr (by push_cast; linarith)
  have hb_mem : b ∈ Finset.Icc (-12 : ℤ) 12 := by
    rw [Finset.mem_Icc]
    refine ⟨Int.le_floor.mpr (by push_cast; linarith), ?_⟩
    exact Int.floor_le_iff.mpr (by push_cast; linarith)
  refine ⟨((a : ℝ) / 12 : ℂ) + ((b : ℝ) / 12 : ℂ) * Complex.I,
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha_mem, hb_mem⟩, rfl⟩, ?_⟩
  have ha_err : |z.re - (a : ℝ) / 12| ≤ 1 / 12 := by
    have h1 : (a : ℝ) ≤ 12 * z.re := Int.floor_le _
    have h2 : 12 * z.re < (a : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith
  have hb_err : |z.im - (b : ℝ) / 12| ≤ 1 / 12 := by
    have h1 : (b : ℝ) ≤ 12 * z.im := Int.floor_le _
    have h2 : 12 * z.im < (b : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith
  have hdecomp : z - (((a : ℝ) / 12 : ℂ) + ((b : ℝ) / 12 : ℂ) * Complex.I) =
      ((z.re - (a : ℝ) / 12 : ℝ) : ℂ) + ((z.im - (b : ℝ) / 12 : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast
    ring
  rw [hdecomp]
  calc ‖((z.re - (a : ℝ) / 12 : ℝ) : ℂ) + ((z.im - (b : ℝ) / 12 : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((z.re - (a : ℝ) / 12 : ℝ) : ℂ)‖ + ‖((z.im - (b : ℝ) / 12 : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = |z.re - (a : ℝ) / 12| + |z.im - (b : ℝ) / 12| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 / 12 + 1 / 12 := add_le_add ha_err hb_err
    _ < 1 / 5 := by norm_num

private lemma circle_coe_pow (u : Circle) (n : ℕ) : ((u ^ n : Circle) : ℂ) = (u : ℂ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    simp [ih]

/-- A compact metrizable abelian group has countable Pontryagin dual. -/
theorem countable_pontryaginDual {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G] :
    Countable (PontryaginDual (Multiplicative G)) := by
  obtain ⟨F, hF⟩ := exists_circle_net
  obtain ⟨B, hB_count, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis G
  haveI : Countable B := hB_count.to_subtype
  have hcover : ∀ χ : PontryaginDual (Multiplicative G),
      ∃ S : Finset (B × F),
        (∀ x : G, ∃ p ∈ S, x ∈ p.1.1) ∧
        (∀ p ∈ S, ∀ y ∈ p.1.1, ‖(χ (Multiplicative.ofAdd y) : ℂ) - p.2.1‖ < 1 / 5) := by
    intro χ
    let U : B × F → Set G := fun p =>
      if ∀ y ∈ p.1.1, ‖(χ (Multiplicative.ofAdd y) : ℂ) - p.2.1‖ < 1 / 5 then p.1.1 else ∅
    have hUo : ∀ p, IsOpen (U p) := by
      intro p
      dsimp only [U]
      split_ifs
      · exact hB_basis.isOpen p.1.2
      · exact isOpen_empty
    have hcov : Set.univ ⊆ ⋃ p, U p := by
      intro x _
      have hx1 : ‖(χ (Multiplicative.ofAdd x) : ℂ)‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (χ (Multiplicative.ofAdd x)).2
      obtain ⟨c, hcF, hxc⟩ := hF _ hx1
      have hW_open : IsOpen {y : G | ‖(χ (Multiplicative.ofAdd y) : ℂ) - c‖ < 1 / 5} :=
        isOpen_lt (((continuous_subtype_val.comp χ.continuous).sub continuous_const).norm)
          continuous_const
      obtain ⟨V, hVB, hxV, hVW⟩ := hB_basis.exists_subset_of_mem_open hxc hW_open
      refine Set.mem_iUnion.mpr ⟨(⟨V, hVB⟩, ⟨c, hcF⟩), ?_⟩
      dsimp only [U]
      split_ifs with h
      · exact hxV
      · exact False.elim (h fun y hy => hVW hy)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo hcov
    let S := t.filter (fun p => ∀ y ∈ p.1.1, ‖(χ (Multiplicative.ofAdd y) : ℂ) - p.2.1‖ < 1 / 5)
    refine ⟨S, ?_, ?_⟩
    · intro x
      have hx : x ∈ ⋃ p ∈ t, U p := ht (Set.mem_univ x)
      rcases Set.mem_iUnion₂.mp hx with ⟨p, hpt, hxp⟩
      dsimp only [U] at hxp
      split_ifs at hxp with hp
      · exact ⟨p, Finset.mem_filter.mpr ⟨hpt, hp⟩, hxp⟩
      · exact False.elim hxp
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
  let Φ : PontryaginDual (Multiplicative G) → Finset (B × F) :=
    fun χ => Classical.choose (hcover χ)
  have hΦ_inj : Function.Injective Φ := by
    intro χ₁ χ₂ hEq
    by_contra hne
    have hex : ∃ g : G, χ₁ (Multiplicative.ofAdd g) ≠ χ₂ (Multiplicative.ofAdd g) := by
      by_contra hall
      push_neg at hall
      exact hne (DFunLike.ext χ₁ χ₂ fun y => by simpa using hall (Multiplicative.toAdd y))
    obtain ⟨g, hg⟩ := hex
    let a : ℂ := (χ₁ (Multiplicative.ofAdd g) : ℂ)
    let b : ℂ := (χ₂ (Multiplicative.ofAdd g) : ℂ)
    have ha1 : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp (χ₁ (Multiplicative.ofAdd g)).2
    have hb1 : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp (χ₂ (Multiplicative.ofAdd g)).2
    have hb0 : b ≠ 0 := norm_pos_iff.mp (by linarith)
    let z : ℂ := a * b⁻¹
    have hz_ne : z ≠ 1 := by
      intro h1
      apply hg
      apply Subtype.ext
      have hab : a = b := by
        calc a = a * b⁻¹ * b := by rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]
          _ = 1 * b := by change z * b = 1 * b; rw [h1]
          _ = b := one_mul b
      exact hab
    obtain ⟨k, hk⟩ := exists_pow_two_sub_one_ge_half hz_ne
    let x : G := (2 ^ k) • g
    have hχ₁x : (χ₁ (Multiplicative.ofAdd x) : ℂ) = a ^ (2 ^ k) := by
      dsimp only [x, a]
      rw [ofAdd_nsmul, map_pow, circle_coe_pow]
    have hχ₂x : (χ₂ (Multiplicative.ofAdd x) : ℂ) = b ^ (2 ^ k) := by
      dsimp only [x, b]
      rw [ofAdd_nsmul, map_pow, circle_coe_pow]
    have hdist_ge : (1 / 2 : ℝ) ≤
        ‖(χ₁ (Multiplicative.ofAdd x) : ℂ) - (χ₂ (Multiplicative.ofAdd x) : ℂ)‖ := by
      rw [hχ₁x, hχ₂x]
      have hfac : a ^ (2 ^ k) - b ^ (2 ^ k) = b ^ (2 ^ k) * (z ^ (2 ^ k) - 1) := by
        dsimp only [z]
        rw [mul_sub, mul_one, mul_pow, inv_pow, mul_comm (a ^ (2 ^ k)), ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hb0), one_mul]
      rw [hfac, norm_mul, norm_pow, hb1, one_pow, one_mul]
      exact hk
    have hspec₁ := Classical.choose_spec (hcover χ₁)
    have hspec₂ := Classical.choose_spec (hcover χ₂)
    obtain ⟨p, hp₁, hxp⟩ := hspec₁.1 x
    have hp₂ : p ∈ Φ χ₂ := by rwa [← hEq]
    have h1 := hspec₁.2 p hp₁ x hxp
    have h2 := hspec₂.2 p hp₂ x hxp
    have hdist_lt : ‖(χ₁ (Multiplicative.ofAdd x) : ℂ) - (χ₂ (Multiplicative.ofAdd x) : ℂ)‖ <
        2 / 5 := by
      have hsub : (χ₁ (Multiplicative.ofAdd x) : ℂ) - (χ₂ (Multiplicative.ofAdd x) : ℂ) =
          ((χ₁ (Multiplicative.ofAdd x) : ℂ) - p.2.1) -
            ((χ₂ (Multiplicative.ofAdd x) : ℂ) - p.2.1) := by ring
      rw [hsub]
      calc ‖((χ₁ (Multiplicative.ofAdd x) : ℂ) - p.2.1) -
              ((χ₂ (Multiplicative.ofAdd x) : ℂ) - p.2.1)‖
          ≤ ‖(χ₁ (Multiplicative.ofAdd x) : ℂ) - p.2.1‖ +
            ‖(χ₂ (Multiplicative.ofAdd x) : ℂ) - p.2.1‖ := norm_sub_le _ _
        _ < 1 / 5 + 1 / 5 := add_lt_add h1 h2
        _ = 2 / 5 := by norm_num
    linarith
  exact hΦ_inj.countable

/-! ### 3. Haar invariance of continuous automorphisms and affine skew products -/

private lemma haar_prob_eq_addHaarMeasure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ' : Measure G) [Measure.IsAddLeftInvariant μ'] [IsProbabilityMeasure μ'] :
    let K₀ : TopologicalSpace.PositiveCompacts G :=
      ⟨⟨Set.univ, isCompact_univ⟩, ⟨0, by simp⟩⟩
    μ' = Measure.addHaarMeasure K₀ := by
  intro K₀
  let ν : Measure G := Measure.addHaarMeasure K₀
  haveI : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self (K₀ := K₀)⟩
  have hsmul : ∀ s : Set G, μ' s = Measure.addHaarScalarFactor μ' ν • ν s := fun s =>
    Measure.measure_isAddInvariant_eq_smul_of_isCompact_closure μ' ν isClosed_closure.isCompact
  have hc_univ : Measure.addHaarScalarFactor μ' ν • (1 : ℝ≥0∞) = 1 := by
    have h := (hsmul Set.univ).symm
    rwa [measure_univ, measure_univ] at h
  have hc_one : Measure.addHaarScalarFactor μ' ν = 1 := by
    have h1 : (Measure.addHaarScalarFactor μ' ν : ℝ≥0∞) = 1 := by
      rw [ENNReal.smul_def] at hc_univ
      simpa using hc_univ
    exact ENNReal.coe_injective (h1.trans ENNReal.coe_one.symm)
  refine Measure.ext fun s _ => ?_
  rw [hsmul s, hc_one, one_smul]

private lemma haar_map_aut_eq_self {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (A : G ≃ₜ+ G) :
    Measure.map A mG = mG := by
  haveI hmap_haar : Measure.IsAddHaarMeasure (Measure.map A.toAddEquiv.toAddMonoidHom mG) :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure mG A.toAddEquiv.toAddMonoidHom
      A.continuous A.surjective
  haveI hmap_inv : Measure.IsAddLeftInvariant (Measure.map A mG) := hmap_haar.toIsAddLeftInvariant
  have hA_meas : Measurable (A : G → G) := A.continuous.measurable
  haveI hmap_prob : IsProbabilityMeasure (Measure.map A mG) :=
    ⟨by rw [Measure.map_apply hA_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact (haar_prob_eq_addHaarMeasure (Measure.map A mG)).trans
    (haar_prob_eq_addHaarMeasure mG).symm

/-- Every continuous group automorphism of a compact abelian group preserves its normalized
Haar probability measure. -/
theorem measurePreserving_aut_haar {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (A : G ≃ₜ+ G) :
    MeasurePreserving A mG mG :=
  ⟨A.continuous.measurable, haar_map_aut_eq_self mG A⟩

/-- Every `AffineSkewProduct` preserves the product measure `ν.prod mG`. -/
theorem measurePreserving_affineSkew {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {R : Z ≃ᵐ Z} (hR : MeasurePreserving R ν ν)
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {mG : Measure G} [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (S : AffineSkewProduct R G) :
    MeasurePreserving S.toFun (ν.prod mG) (ν.prod mG) := by
  have hS_meas : Measurable S.toFun :=
    (R.measurable.comp measurable_fst).prodMk
      ((S.measurable_trans.comp measurable_fst).add S.measurable_aut_apply)
  refine ⟨hS_meas, ?_⟩
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hS_meas hE, Measure.prod_apply (hS_meas hE), Measure.prod_apply hE]
  have hfiber : ∀ z : Z, mG (Prod.mk z ⁻¹' (S.toFun ⁻¹' E)) = mG (Prod.mk (R z) ⁻¹' E) := by
    intro z
    let φ : G → G := fun x => S.trans z + S.aut z x
    have hφ : MeasurePreserving φ mG mG :=
      (measurePreserving_add_left mG (S.trans z)).comp (measurePreserving_aut_haar mG (S.aut z))
    have hpre : Prod.mk z ⁻¹' (S.toFun ⁻¹' E) = φ ⁻¹' (Prod.mk (R z) ⁻¹' E) := rfl
    have hEz : MeasurableSet (Prod.mk (R z) ⁻¹' E) :=
      hE.preimage (measurable_const.prodMk measurable_id)
    rw [hpre, ← Measure.map_apply hφ.measurable hEz, hφ.map_eq]
  simp_rw [hfiber]
  have hF : Measurable (fun w : Z => mG (Prod.mk w ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  calc ∫⁻ z, mG (Prod.mk (R z) ⁻¹' E) ∂ν
      = ∫⁻ w, mG (Prod.mk w ⁻¹' E) ∂(Measure.map R ν) := (lintegral_map hF R.measurable).symm
    _ = ∫⁻ w, mG (Prod.mk w ⁻¹' E) ∂ν := by rw [hR.map_eq]

/-! ### 4. Stone–Weierstrass and L¹ character tensor approximation -/

private lemma circle_coe_inv_eq_star (u : Circle) : ((u⁻¹ : Circle) : ℂ) = star (u : ℂ) := by
  have hu1 : (u : ℂ) * ((u⁻¹ : Circle) : ℂ) = 1 := by
    simpa using congrArg Subtype.val (mul_inv_cancel u)
  have hu2 : (u : ℂ) * star (u : ℂ) = 1 := by
    have hn : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  have hne : (u : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hu1
    exact zero_ne_one hu1
  exact mul_left_cancel₀ hne (hu1.trans hu2.symm)

private lemma exists_char_uniform_approx {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    (hSep : CharacterSeparation G) (φ : C(G, ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (χ : Fin n → PontryaginDual (Multiplicative G)),
      ∀ x : G, ‖φ x - ∑ i : Fin n, c i * (χ i (Multiplicative.ofAdd x) : ℂ)‖ < δ := by
  let charCont : PontryaginDual (Multiplicative G) → C(G, ℂ) := fun χ =>
    ⟨fun x => (χ (Multiplicative.ofAdd x) : ℂ), continuous_subtype_val.comp χ.continuous⟩
  let carrier : Set C(G, ℂ) :=
    {ψ : C(G, ℂ) | ∃ (n : ℕ) (c : Fin n → ℂ) (χ : Fin n → PontryaginDual (Multiplicative G)),
      ∀ x : G, ψ x = ∑ i : Fin n, c i * (χ i (Multiplicative.ofAdd x) : ℂ)}
  let A : StarSubalgebra ℂ C(G, ℂ) :=
    { carrier := carrier
      mul_mem' := by
        rintro f₁ f₂ ⟨n₁, c₁, χ₁, hf₁⟩ ⟨n₂, c₂, χ₂, hf₂⟩
        refine ⟨n₁ * n₂,
          fun k => c₁ (finProdFinEquiv.symm k).1 * c₂ (finProdFinEquiv.symm k).2,
          fun k => χ₁ (finProdFinEquiv.symm k).1 * χ₂ (finProdFinEquiv.symm k).2, ?_⟩
        intro x
        change f₁ x * f₂ x = _
        have hprod : (∑ i : Fin n₁, ∑ j : Fin n₂,
            c₁ i * (χ₁ i (Multiplicative.ofAdd x) : ℂ) *
              (c₂ j * (χ₂ j (Multiplicative.ofAdd x) : ℂ))) =
            ∑ p : Fin n₁ × Fin n₂,
              c₁ p.1 * (χ₁ p.1 (Multiplicative.ofAdd x) : ℂ) *
                (c₂ p.2 * (χ₂ p.2 (Multiplicative.ofAdd x) : ℂ)) :=
          (Fintype.sum_prod_type' _).symm
        rw [hf₁ x, hf₂ x, Finset.sum_mul_sum, hprod]
        refine Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_
        simp only [Equiv.symm_apply_apply]
        have hmul : (((χ₁ p.1 * χ₂ p.2) (Multiplicative.ofAdd x) : Circle) : ℂ) =
            (χ₁ p.1 (Multiplicative.ofAdd x) : ℂ) * (χ₂ p.2 (Multiplicative.ofAdd x) : ℂ) := rfl
        rw [hmul]
        ring
      one_mem' := by
        refine ⟨1, fun _ => 1, fun _ => 1, fun x => by simp⟩
      add_mem' := by
        rintro f₁ f₂ ⟨n₁, c₁, χ₁, hf₁⟩ ⟨n₂, c₂, χ₂, hf₂⟩
        refine ⟨n₁ + n₂, Fin.addCases c₁ c₂, Fin.addCases χ₁ χ₂, ?_⟩
        intro x
        change f₁ x + f₂ x = _
        rw [Fin.sum_univ_add, hf₁ x, hf₂ x]
        simp [Fin.addCases_left, Fin.addCases_right]
      zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun x => by simp⟩
      algebraMap_mem' := fun r =>
        ⟨1, fun _ => r, fun _ => 1, fun x => by simp⟩
      star_mem' := by
        rintro f ⟨n, c, χ, hf⟩
        refine ⟨n, fun i => star (c i), fun i => (χ i)⁻¹, ?_⟩
        intro x
        change star (f x) = _
        rw [hf x, star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul']
        congr 1
        exact (circle_coe_inv_eq_star (χ i (Multiplicative.ofAdd x))).symm }
  have htop : A.topologicalClosure = ⊤ := by
    refine ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A ?_
    intro x y hxy
    obtain ⟨χ, hχ⟩ := hSep (x - y) (sub_ne_zero.mpr hxy)
    have hmem : charCont χ ∈ A := ⟨1, fun _ => 1, fun _ => χ, fun z => by simp [charCont]⟩
    refine ⟨charCont χ, ⟨charCont χ, hmem, rfl⟩, ?_⟩
    intro heq
    apply hχ
    have hce : χ (Multiplicative.ofAdd x) = χ (Multiplicative.ofAdd y) := Subtype.ext heq
    have hsub : x - y = x + (-y) := sub_eq_add_neg x y
    rw [hsub, ofAdd_add, ofAdd_neg, map_mul, map_inv, hce, mul_inv_cancel]
  have hmem : φ ∈ closure (A : Set C(G, ℂ)) := by
    have : φ ∈ A.topologicalClosure := by rw [htop]; trivial
    exact this
  obtain ⟨ψ, hψA, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  obtain ⟨n, c, χ, hψ⟩ := hψA
  refine ⟨n, c, χ, fun x => ?_⟩
  rw [← hψ x]
  calc ‖φ x - ψ x‖ = ‖(φ - ψ) x‖ := rfl
    _ ≤ ‖φ - ψ‖ := ContinuousMap.norm_coe_le_norm (φ - ψ) x
    _ = dist φ ψ := (dist_eq_norm φ ψ).symm
    _ < δ := hdist

private lemma exists_urysohn_from_charSep {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    (hSep : CharacterSeparation G) {K F : Set G} (hK : IsClosed K) (hF : IsClosed F)
    (hdisj : Disjoint K F) :
    ∃ w : C(G, ℝ), (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ x ∈ K, w x = 1) ∧ (∀ x ∈ F, w x = 0) := by
  by_cases hKe : K = ∅
  · subst hKe
    exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ h => False.elim h, fun _ _ => rfl⟩
  by_cases hFe : F = ∅
  · subst hFe
    exact ⟨1, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl, fun _ h => False.elim h⟩
  have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
  have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr hFe
  have hux : ∀ x ∈ K, ∃ (u : C(G, ℝ)) (c : ℝ),
      0 < c ∧ (∀ z, 0 ≤ u z) ∧ u x = 0 ∧ ∀ y ∈ F, c ≤ u y := by
    intro x hx
    have hcov : F ⊆ ⋃ (χ : PontryaginDual (Multiplicative G)),
        {y : G | 0 < ‖(χ (Multiplicative.ofAdd y) : ℂ) - (χ (Multiplicative.ofAdd x) : ℂ)‖} := by
      intro y hy
      have hxy : y - x ≠ 0 := sub_ne_zero.mpr (fun h => Set.disjoint_left.mp hdisj hx (h ▸ hy))
      obtain ⟨χ, hχ⟩ := hSep (y - x) hxy
      refine Set.mem_iUnion.mpr ⟨χ, ?_⟩
      change 0 < ‖(χ (Multiplicative.ofAdd y) : ℂ) - (χ (Multiplicative.ofAdd x) : ℂ)‖
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => hχ ?_)
      have hce : χ (Multiplicative.ofAdd y) = χ (Multiplicative.ofAdd x) := Subtype.ext heq
      rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, hce, mul_inv_cancel]
    have hopen : ∀ χ : PontryaginDual (Multiplicative G),
        IsOpen {y : G | 0 < ‖(χ (Multiplicative.ofAdd y) : ℂ) - (χ (Multiplicative.ofAdd x) : ℂ)‖} :=
      fun χ => isOpen_lt continuous_const
        (((continuous_subtype_val.comp χ.continuous).sub continuous_const).norm)
    obtain ⟨t, ht⟩ := hF.isCompact.elim_finite_subcover _ hopen hcov
    let u : C(G, ℝ) :=
      ⟨fun z => ∑ χ ∈ t, ‖(χ (Multiplicative.ofAdd z) : ℂ) - (χ (Multiplicative.ofAdd x) : ℂ)‖,
        continuous_finset_sum' t _ fun χ _ =>
          ((continuous_subtype_val.comp χ.continuous).sub continuous_const).norm⟩
    have hu_nn : ∀ z, 0 ≤ u z := fun z => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hu_x : u x = 0 := by
      change ∑ χ ∈ t, ‖(χ (Multiplicative.ofAdd x) : ℂ) - (χ (Multiplicative.ofAdd x) : ℂ)‖ = 0
      simp
    have hu_pos : ∀ y ∈ F, 0 < u y := by
      intro y hy
      rcases Set.mem_iUnion₂.mp (ht hy) with ⟨χ, hχt, hχy⟩
      exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨χ, hχt, hχy⟩
    obtain ⟨y₀, hy₀F, hy₀min⟩ := hF.isCompact.exists_isMinOn hFne u.continuous.continuousOn
    exact ⟨u, u y₀, hu_pos y₀ hy₀F, hu_nn, hu_x, fun y hy => hy₀min hy⟩
  let V : K → Set G := fun x =>
    {z : G | (Classical.choose (hux x.1 x.2)) z <
      Classical.choose (Classical.choose_spec (hux x.1 x.2)) / 2}
  have hVo : ∀ x : K, IsOpen (V x) := fun x =>
    isOpen_lt (Classical.choose (hux x.1 x.2)).continuous continuous_const
  have hKcov : K ⊆ ⋃ x : K, V x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have hsp := Classical.choose_spec (Classical.choose_spec (hux x hx))
    have h0 : (Classical.choose (hux x hx)) x = 0 := hsp.2.2.1
    change (Classical.choose (hux x hx)) x < _
    linarith [hsp.1]
  obtain ⟨s, hs⟩ := hK.isCompact.elim_finite_subcover V hVo hKcov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    rcases Set.mem_iUnion₂.mp (hs hx₀) with ⟨p, hps, _⟩
    exact ⟨p, hps⟩
  let f_i : K → C(G, ℝ) := fun p =>
    let u := Classical.choose (hux p.1 p.2)
    let c := Classical.choose (Classical.choose_spec (hux p.1 p.2))
    ⟨fun z => u z / c, u.continuous.div_const c⟩
  have hv_cont_aux : ∀ (u : Finset K) (hu : u.Nonempty),
      Continuous (fun z : G => u.inf' hu (fun p => f_i p z)) := by
    intro u
    induction u using Finset.induction_on with
    | empty => intro hu; exact False.elim (Finset.not_nonempty_empty hu)
    | insert a t ha ih =>
      intro hu
      by_cases ht : t.Nonempty
      · have heq : (fun z : G => (insert a t).inf' hu (fun p => f_i p z)) =
            fun z => min (f_i a z) (t.inf' ht (fun p => f_i p z)) := by
          ext z
          exact Finset.inf'_insert ht (fun p => f_i p z)
        rw [heq]
        exact (f_i a).continuous.min (ih ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        simpa using (f_i a).continuous
  have hv_cont : Continuous (fun z : G => s.inf' hs_ne (fun p => f_i p z)) :=
    hv_cont_aux s hs_ne
  let v : C(G, ℝ) := ⟨fun z => s.inf' hs_ne (fun p => f_i p z), hv_cont⟩
  let w : C(G, ℝ) :=
    ⟨fun z => min (max (2 * (1 - v z)) 0) 1,
      ((continuous_const.mul (continuous_const.sub v.continuous)).max continuous_const).min
        continuous_const⟩
  refine ⟨w, ?_, ?_, ?_⟩
  · intro z
    exact ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  · intro z hz
    rcases Set.mem_iUnion₂.mp (hs hz) with ⟨p, hps, hzp⟩
    have hsp := Classical.choose_spec (Classical.choose_spec (hux p.1 p.2))
    have hcpos : 0 < Classical.choose (Classical.choose_spec (hux p.1 p.2)) := hsp.1
    have hzp' : (Classical.choose (hux p.1 p.2)) z <
        Classical.choose (Classical.choose_spec (hux p.1 p.2)) / 2 := hzp
    have hfp : f_i p z < 1 / 2 := by
      change (Classical.choose (hux p.1 p.2)) z / _ < 1 / 2
      exact (div_lt_iff₀ hcpos).mpr (by linarith)
    have hvle : v z ≤ 1 / 2 := (Finset.inf'_le (fun q => f_i q z) hps).trans hfp.le
    change min (max (2 * (1 - v z)) 0) 1 = 1
    have h1 : 1 ≤ 2 * (1 - v z) := by linarith
    rw [max_eq_left (by linarith), min_eq_right h1]
  · intro y hy
    have hvge : 1 ≤ v y := by
      refine Finset.le_inf' hs_ne _ fun p _ => ?_
      have hsp := Classical.choose_spec (Classical.choose_spec (hux p.1 p.2))
      change 1 ≤ (Classical.choose (hux p.1 p.2)) y / _
      exact (le_div_iff₀ hsp.1).mpr (by linarith [hsp.2.2.2 y hy])
    change min (max (2 * (1 - v y)) 0) 1 = 0
    have h0 : 2 * (1 - v y) ≤ 0 := by linarith
    rw [max_eq_right h0, min_eq_left zero_le_one]

private lemma exists_closed_open_approx {G : Type*} [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [mG_ms : MeasurableSpace G] [hBorel : BorelSpace G]
    (mG : Measure G) [IsProbabilityMeasure mG]
    {B : Set G} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K U : Set G, IsClosed K ∧ IsOpen U ∧ K ⊆ B ∧ B ⊆ U ∧ mG (U \ K) < ENNReal.ofReal δ := by
  let D : Set (Set G) :=
    {E : Set G | ∀ ε : ℝ, 0 < ε →
      ∃ K U : Set G, IsClosed K ∧ IsOpen U ∧ K ⊆ E ∧ E ⊆ U ∧ mG (U \ K) < ENNReal.ofReal ε}
  have hD_open : ∀ U : Set G, IsOpen U → U ∈ D := by
    intro U hU ε hε
    by_cases hUe : U = ∅
    · subst hUe
      exact ⟨∅, ∅, isClosed_empty, isOpen_empty, subset_rfl, subset_rfl,
        by simpa using ENNReal.ofReal_pos.mpr hε⟩
    obtain ⟨B₀, hB₀_count, _, hB₀_basis⟩ := TopologicalSpace.exists_countable_basis G
    let S : Set (Set G) := {V : Set G | V ∈ B₀ ∧ closure V ⊆ U}
    have hS_count : S.Countable := hB₀_count.mono fun _ h => h.1
    have hS_union : ∀ x ∈ U, ∃ V ∈ S, x ∈ V := by
      intro x hx
      obtain ⟨t, ⟨ht_nhds, ht_closed⟩, htU⟩ := (closed_nhds_basis x).mem_iff.mp (hU.mem_nhds hx)
      obtain ⟨W, hWt, hW_open, hxW⟩ := mem_nhds_iff.mp ht_nhds
      obtain ⟨V, hVB, hxV, hVW⟩ := hB₀_basis.exists_subset_of_mem_open hxW hW_open
      exact ⟨V, ⟨hVB, (closure_minimal (hVW.trans hWt) ht_closed).trans htU⟩, hxV⟩
    have hS_ne : S.Nonempty := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hUe
      obtain ⟨V, hVS, _⟩ := hS_union x hx
      exact ⟨V, hVS⟩
    obtain ⟨seq, hseq⟩ := hS_count.exists_eq_range hS_ne
    let K : ℕ → Set G := fun n => ⋃ j ∈ Finset.range n, closure (seq j)
    have hK_closed : ∀ n, IsClosed (K n) := fun n =>
      isClosed_biUnion_finset fun _ _ => isClosed_closure
    have hK_sub : ∀ n, K n ⊆ U := fun n => by
      refine Set.iUnion₂_subset fun j _ => ?_
      have hj : seq j ∈ S := hseq.symm ▸ Set.mem_range_self j
      exact hj.2
    have hK_iUnion : ⋃ n : ℕ, K n = U := by
      refine Set.Subset.antisymm (Set.iUnion_subset hK_sub) fun x hx => ?_
      obtain ⟨V, hVS, hxV⟩ := hS_union x hx
      rw [hseq] at hVS
      rcases hVS with ⟨j, rfl⟩
      refine Set.mem_iUnion.mpr ⟨j + 1, Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_self j), ?_⟩⟩
      exact subset_closure hxV
    have hanti : Antitone (fun n => U \ K n) := by
      intro m n hmn x hx
      refine ⟨hx.1, fun hxKn => hx.2 ?_⟩
      rcases Set.mem_iUnion₂.mp hxKn with ⟨j, hj, hxj⟩
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hmn), hxj⟩
    have hinter : ⋂ n : ℕ, (U \ K n) = ∅ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_diff, Set.mem_empty_iff_false, iff_false, not_forall]
      by_cases hx : x ∈ U
      · rw [← hK_iUnion] at hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
        exact ⟨n, fun h => h.2 hxn⟩
      · exact ⟨0, fun h => hx h.1⟩
    have hten := tendsto_measure_iInter_atTop
      (fun n => (hU.measurableSet.diff (hK_closed n).measurableSet).nullMeasurableSet)
      hanti ⟨0, measure_ne_top mG _⟩
    rw [hinter, measure_empty] at hten
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
      (hten.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
    exact ⟨K n, U, hK_closed n, hU, hK_sub n, subset_rfl, hn n le_rfl⟩
  let mD : MeasurableSpace G :=
    { MeasurableSet' := fun E => E ∈ D
      measurableSet_empty := hD_open ∅ isOpen_empty
      measurableSet_compl := by
        intro E hE ε hε
        obtain ⟨K, U, hK, hU, hKE, hEU, hm⟩ := hE ε hε
        refine ⟨Uᶜ, Kᶜ, hU.isClosed_compl, hK.isOpen_compl,
          Set.compl_subset_compl.mpr hEU, Set.compl_subset_compl.mpr hKE, ?_⟩
        have hdiff : Kᶜ \ Uᶜ = U \ K := by ext x; simp [and_comm]
        rwa [hdiff]
      measurableSet_iUnion := by
        intro f hf ε hε
        have hε_pos : ∀ n : ℕ, (0 : ℝ) < ε / 2 ^ (n + 2) := fun n => by positivity
        let K_n : ℕ → Set G := fun n => Classical.choose (hf n (ε / 2 ^ (n + 2)) (hε_pos n))
        let U_n : ℕ → Set G := fun n =>
          Classical.choose (Classical.choose_spec (hf n (ε / 2 ^ (n + 2)) (hε_pos n)))
        have hspec : ∀ n, IsClosed (K_n n) ∧ IsOpen (U_n n) ∧ K_n n ⊆ f n ∧ f n ⊆ U_n n ∧
            mG (U_n n \ K_n n) < ENNReal.ofReal (ε / 2 ^ (n + 2)) :=
          fun n => Classical.choose_spec (Classical.choose_spec (hf n (ε / 2 ^ (n + 2)) (hε_pos n)))
        let U := ⋃ n : ℕ, U_n n
        let K_all := ⋃ n : ℕ, K_n n
        let K_fin : ℕ → Set G := fun N => ⋃ n ∈ Finset.range N, K_n n
        have hU_open : IsOpen U := isOpen_iUnion fun n => (hspec n).2.1
        have hKf_closed : ∀ N, IsClosed (K_fin N) := fun N =>
          isClosed_biUnion_finset fun n _ => (hspec n).1
        have hKf_sub : ∀ N, K_fin N ⊆ ⋃ n, f n := fun N =>
          Set.iUnion₂_subset fun n _ => (hspec n).2.2.1.trans (Set.subset_iUnion f n)
        have hf_sub_U : (⋃ n, f n) ⊆ U := Set.iUnion_mono fun n => (hspec n).2.2.2.1
        have hbound1 : mG (U \ K_all) ≤ ENNReal.ofReal (ε / 2) := by
          have hsub : U \ K_all ⊆ ⋃ n, (U_n n \ K_n n) := by
            intro x ⟨hxU, hxK⟩
            rcases Set.mem_iUnion.mp hxU with ⟨n, hxn⟩
            exact Set.mem_iUnion.mpr ⟨n, hxn, fun h => hxK (Set.mem_iUnion.mpr ⟨n, h⟩)⟩
          calc mG (U \ K_all)
              ≤ mG (⋃ n, (U_n n \ K_n n)) := measure_mono hsub
            _ ≤ ∑' n, mG (U_n n \ K_n n) := measure_iUnion_le _
            _ ≤ ∑' n, ENNReal.ofReal (ε / 2 ^ (n + 2)) :=
                ENNReal.tsum_le_tsum fun n => (hspec n).2.2.2.2.le
            _ = ENNReal.ofReal (∑' n : ℕ, ε / 2 ^ (n + 2)) := by
                rw [ENNReal.ofReal_tsum_of_nonneg (fun n => (hε_pos n).le)]
                have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) :=
                  summable_geometric_of_lt_one (by norm_num) (by norm_num)
                have heq : (fun n : ℕ => ε / 2 ^ (n + 2)) = fun n => (ε / 4) * (1 / 2 : ℝ) ^ n := by
                  ext n
                  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
                  rw [div_pow, one_pow, pow_add]
                  field_simp
                  ring
                rw [heq]
                exact hgeom.mul_left (ε / 4)
            _ = ENNReal.ofReal (ε / 2) := by
                congr 1
                have heq : (fun n : ℕ => ε / 2 ^ (n + 2)) = fun n => (ε / 4) * (1 / 2 : ℝ) ^ n := by
                  ext n
                  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
                  rw [div_pow, one_pow, pow_add]
                  field_simp
                  ring
                rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
                ring
        have hanti : Antitone (fun N => K_all \ K_fin N) := by
          intro m n hmn x hx
          refine ⟨hx.1, fun hxKn => hx.2 ?_⟩
          rcases Set.mem_iUnion₂.mp hxKn with ⟨j, hj, hxj⟩
          exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hmn), hxj⟩
        have hinter : ⋂ N : ℕ, (K_all \ K_fin N) = ∅ := by
          ext x
          simp only [Set.mem_iInter, Set.mem_diff, Set.mem_empty_iff_false, iff_false, not_forall]
          by_cases hx : x ∈ K_all
          · rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
            exact ⟨n + 1, fun h => h.2 (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hxn⟩)⟩
          · exact ⟨0, fun h => hx h.1⟩
        have hKall_meas : MeasurableSet K_all := MeasurableSet.iUnion fun n => (hspec n).1.measurableSet
        have hten := tendsto_measure_iInter_atTop
          (fun N => (hKall_meas.diff (hKf_closed N).measurableSet).nullMeasurableSet)
          hanti ⟨0, measure_ne_top mG _⟩
        rw [hinter, measure_empty] at hten
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          (hten.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε))))
        refine ⟨K_fin N, U, hKf_closed N, hU_open, hKf_sub N, hf_sub_U, ?_⟩
        have hsub : U \ K_fin N ⊆ (U \ K_all) ∪ (K_all \ K_fin N) := by
          intro x ⟨hxU, hxKf⟩
          by_cases hxK : x ∈ K_all
          · exact Or.inr ⟨hxK, hxKf⟩
          · exact Or.inl ⟨hxU, hxK⟩
        calc mG (U \ K_fin N)
            ≤ mG ((U \ K_all) ∪ (K_all \ K_fin N)) := measure_mono hsub
          _ ≤ mG (U \ K_all) + mG (K_all \ K_fin N) := measure_union_le _ _
          _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
              ENNReal.add_lt_add_of_le_of_lt (measure_ne_top mG _) hbound1 (hN N le_rfl)
          _ = ENNReal.ofReal ε := by
              rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves] }
  have hle : mG_ms ≤ mD := by
    rw [hBorel.measurable_eq]
    exact MeasurableSpace.generateFrom_le hD_open
  exact hle B hB δ hδ

private lemma exists_char_L1_approx_indicator {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    {B : Set G} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (χ : Fin n → PontryaginDual (Multiplicative G)),
      (∫ x : G, ‖B.indicator (1 : G → ℂ) x -
        ∑ i : Fin n, c i * (χ i (Multiplicative.ofAdd x) : ℂ)‖ ∂mG) < δ := by
  obtain ⟨K, U, hK, hU, hKB, hBU, hUK⟩ := exists_closed_open_approx mG hB (half_pos hδ)
  obtain ⟨w, hw01, hwK, hwU⟩ := exists_urysohn_from_charSep hSep hK hU.isClosed_compl
    (Set.disjoint_compl_right_iff_subset.mpr (hKB.trans hBU))
  let φ : C(G, ℂ) := ⟨fun x => (w x : ℂ), Complex.continuous_ofReal.comp w.continuous⟩
  obtain ⟨n, c, χ, happrox⟩ := exists_char_uniform_approx hSep φ (half_pos hδ)
  refine ⟨n, c, χ, ?_⟩
  let T : G → ℂ := fun x => ∑ i : Fin n, c i * (χ i (Multiplicative.ofAdd x) : ℂ)
  have hT_cont : Continuous T := continuous_finset_sum' Finset.univ _ fun i _ =>
    continuous_const.mul (continuous_subtype_val.comp (χ i).continuous)
  have h1_bound : ∀ x : G, ‖B.indicator (1 : G → ℂ) x - φ x‖ ≤ (U \ K).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hxK : x ∈ K
    · have hxB : x ∈ B := hKB hxK
      have hxUK : x ∉ U \ K := fun h => h.2 hxK
      simp [hxB, hxUK, φ, hwK x hxK]
    · by_cases hxU : x ∈ U
      · have hxUK : x ∈ U \ K := ⟨hxU, hxK⟩
        rw [Set.indicator_of_mem hxUK]
        by_cases hxB : x ∈ B
        · rw [Set.indicator_of_mem hxB]
          change ‖(1 : ℂ) - (w x : ℂ)‖ ≤ 1
          rw [show (1 : ℂ) - (w x : ℂ) = ((1 - w x : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hw01 x).2])]
          linarith [(hw01 x).1]
        · rw [Set.indicator_of_notMem hxB]
          change ‖(0 : ℂ) - (w x : ℂ)‖ ≤ 1
          rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hw01 x).1]
          exact (hw01 x).2
      · have hxB : x ∉ B := fun h => hxU (hBU h)
        have hxUK : x ∉ U \ K := fun h => hxU h.1
        simp [hxB, hxUK, φ, hwU x hxU]
  have htot_bound : ∀ x : G, ‖B.indicator (1 : G → ℂ) x - T x‖ ≤
      (U \ K).indicator (fun _ => (1 : ℝ)) x + ‖φ x - T x‖ := by
    intro x
    calc ‖B.indicator (1 : G → ℂ) x - T x‖
        = ‖(B.indicator (1 : G → ℂ) x - φ x) + (φ x - T x)‖ := by ring_nf
      _ ≤ ‖B.indicator (1 : G → ℂ) x - φ x‖ + ‖φ x - T x‖ := norm_add_le _ _
      _ ≤ (U \ K).indicator (fun _ => (1 : ℝ)) x + ‖φ x - T x‖ := add_le_add (h1_bound x) le_rfl
  have hUK_meas : MeasurableSet (U \ K) := hU.measurableSet.diff hK.measurableSet
  have hint_lhs : Integrable (fun x : G => ‖B.indicator (1 : G → ℂ) x - T x‖) mG := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x : G, ‖φ x - T x‖ ≤ M := ⟨δ / 2, fun x => (happrox x).le⟩
    refine integrable_of_bound'
      ((((measurable_const.indicator hB).sub hT_cont.measurable).norm).aestronglyMeasurable)
      (1 + M) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h01 : (U \ K).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ U \ K <;> simp [hx]
    linarith [htot_bound x, hM x]
  have hint_ind : Integrable ((U \ K).indicator (fun _ => (1 : ℝ))) mG :=
    integrable_indicator_of_measurable (integrable_const (1 : ℝ)) measurable_const hUK_meas
  have hint_diff : Integrable (fun x : G => ‖φ x - T x‖) mG :=
    integrable_of_bound' ((φ.continuous.sub hT_cont).norm.aestronglyMeasurable) (δ / 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact (happrox x).le)
  have hI1 : ∫ x : G, (U \ K).indicator (fun _ => (1 : ℝ)) x ∂mG < δ / 2 := by
    rw [integral_indicator_const (1 : ℝ) hUK_meas, smul_eq_mul, mul_one, Measure.real]
    have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top mG _) ENNReal.ofReal_ne_top).mpr hUK
    rwa [ENNReal.toReal_ofReal (half_pos hδ).le] at hlt
  have hI2 : ∫ x : G, ‖φ x - T x‖ ∂mG ≤ δ / 2 := by
    calc ∫ x : G, ‖φ x - T x‖ ∂mG
        ≤ ∫ _ : G, (δ / 2 : ℝ) ∂mG :=
          integral_mono hint_diff (integrable_const _) fun x => (happrox x).le
      _ = δ / 2 := by simp [integral_const, Measure.real]
  calc ∫ x : G, ‖B.indicator (1 : G → ℂ) x - T x‖ ∂mG
      ≤ ∫ x : G, ((U \ K).indicator (fun _ => (1 : ℝ)) x + ‖φ x - T x‖) ∂mG :=
        integral_mono hint_lhs (hint_ind.add hint_diff) htot_bound
    _ = (∫ x : G, (U \ K).indicator (fun _ => (1 : ℝ)) x ∂mG) +
        ∫ x : G, ‖φ x - T x‖ ∂mG := integral_add hint_ind hint_diff
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hI1 hI2
    _ = δ := add_halves δ

private lemma prod_measurableSpace_eq_generateFrom_rect {α β : Type*}
    [mα : MeasurableSpace α] [mβ : MeasurableSpace β] :
    (Prod.instMeasurableSpace : MeasurableSpace (α × β)) =
      MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}) := by
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · intro s hs
      rcases hs with ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨A, hA, Set.univ, MeasurableSet.univ, by ext ⟨a, b⟩; simp⟩
    · intro s hs
      rcases hs with ⟨B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, MeasurableSet.univ, B, hB, by ext ⟨a, b⟩; simp⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hA.prod hB

private def IsCharTensor {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G] (h : Z × G → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Z → ℂ) (χ : Fin n → PontryaginDual (Multiplicative G)),
    (∀ i, Measurable (a i)) ∧
    (∀ i, ∃ M : ℝ, ∀ z, ‖a i z‖ ≤ M) ∧
    ∀ p, h p = ∑ i : Fin n, a i p.1 * (χ i (Multiplicative.ofAdd p.2) : ℂ)

private lemma isCharTensor_zero {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G] :
    IsCharTensor (0 : Z × G → ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => by simp⟩

private lemma isCharTensor_const {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G] (c : ℂ) :
    IsCharTensor (fun _ : Z × G => c) :=
  ⟨1, fun _ _ => c, fun _ => 1, fun _ => measurable_const,
    fun _ => ⟨‖c‖, fun _ => le_rfl⟩, fun _ => by simp⟩

private lemma isCharTensor_smul {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G] (c : ℂ) {h : Z × G → ℂ} (hh : IsCharTensor h) :
    IsCharTensor (fun p => c * h p) := by
  rcases hh with ⟨n, a, χ, ha_m, ha_b, hh_eq⟩
  refine ⟨n, fun i z => c * a i z, χ, fun i => measurable_const.mul (ha_m i), ?_, ?_⟩
  · intro i
    obtain ⟨M, hM⟩ := ha_b i
    refine ⟨‖c‖ * max M 0, fun z => ?_⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM z).trans (le_max_left _ _)) (norm_nonneg c)
  · intro p
    refine (congrArg (c * ·) (hh_eq p)).trans ?_
    refine (Finset.mul_sum _ _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (mul_assoc c (a i p.1) _).symm

private lemma isCharTensor_add {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G] {h₁ h₂ : Z × G → ℂ}
    (hh₁ : IsCharTensor h₁) (hh₂ : IsCharTensor h₂) :
    IsCharTensor (fun p => h₁ p + h₂ p) := by
  rcases hh₁ with ⟨n₁, a₁, χ₁, hm₁, hb₁, heq₁⟩
  rcases hh₂ with ⟨n₂, a₂, χ₂, hm₂, hb₂, heq₂⟩
  refine ⟨n₁ + n₂, Fin.addCases a₁ a₂, Fin.addCases χ₁ χ₂, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.addCases_left] using hm₁ j
    · simpa [Fin.addCases_right] using hm₂ j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [Fin.addCases_left] using hb₁ j
    · simpa [Fin.addCases_right] using hb₂ j
  · intro p
    refine (congrArg₂ (· + ·) (heq₁ p) (heq₂ p)).trans ?_
    symm
    refine (Fin.sum_univ_add (fun i : Fin (n₁ + n₂) =>
      Fin.addCases (motive := fun _ => Z → ℂ) a₁ a₂ i p.1 *
        (Fin.addCases (motive := fun _ => PontryaginDual (Multiplicative G)) χ₁ χ₂ i
          (Multiplicative.ofAdd p.2) : ℂ))).trans ?_
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.addCases_left]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.addCases_right]

private lemma isCharTensor_sub {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G] {h₁ h₂ : Z × G → ℂ}
    (hh₁ : IsCharTensor h₁) (hh₂ : IsCharTensor h₂) :
    IsCharTensor (fun p => h₁ p - h₂ p) := by
  have heq : (fun p => h₁ p - h₂ p) = fun p => h₁ p + (-1 : ℂ) * h₂ p := by ext p; ring
  rw [heq]
  exact isCharTensor_add hh₁ (isCharTensor_smul (-1) hh₂)

private lemma isCharTensor_sum {ι Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G] (s : Finset ι) (F : ι → Z × G → ℂ)
    (hF : ∀ i ∈ s, IsCharTensor (F i)) :
    IsCharTensor (fun p => ∑ i ∈ s, F i p) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => by simp⟩
  | insert a s ha ih =>
    have heq : (fun p => ∑ i ∈ insert a s, F i p) = fun p => F a p + ∑ i ∈ s, F i p := by
      ext p; exact Finset.sum_insert ha
    rw [heq]
    exact isCharTensor_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private lemma isCharTensor_measurable {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    {h : Z × G → ℂ} (hh : IsCharTensor h) : Measurable h := by
  rcases hh with ⟨n, a, χ, hm, _, heq⟩
  have hfun : h = fun p => ∑ i : Fin n, a i p.1 * (χ i (Multiplicative.ofAdd p.2) : ℂ) :=
    funext heq
  rw [hfun]
  exact measurable_finset_sum' Finset.univ _ fun i _ =>
    ((hm i).comp measurable_fst).mul
      ((continuous_subtype_val.comp (χ i).continuous).measurable.comp measurable_snd)

private lemma isCharTensor_bounded {Z G : Type*} [MeasurableSpace Z]
    [AddCommGroup G] [TopologicalSpace G]
    {h : Z × G → ℂ} (hh : IsCharTensor h) : ∃ M : ℝ, ∀ p, ‖h p‖ ≤ M := by
  rcases hh with ⟨n, a, χ, _, hb, heq⟩
  refine ⟨∑ i : Fin n, max (Classical.choose (hb i)) 0, fun p => ?_⟩
  rw [heq p]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, mem_sphere_zero_iff_norm.mp (χ i (Multiplicative.ofAdd p.2)).2, mul_one]
  exact (Classical.choose_spec (hb i) p.1).trans (le_max_left _ _)

private lemma step_approx_nonneg {α : Type*} (u : α → ℝ) {B : ℝ} (hB : 0 < B)
    (hu0 : ∀ x, 0 ≤ u x) (huB : ∀ x, u x ≤ B) {K : ℕ} (hK : 0 < K) (x : α) :
    let step : ℝ := B / (K : ℝ)
    let s : α → ℝ := fun y => step * ∑ k : Fin K,
      ({z : α | ((k.1 : ℝ) + 1) * step ≤ u z}).indicator (fun _ => (1 : ℝ)) y
    0 ≤ u x - s x ∧ u x - s x ≤ step := by
  intro step s
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstep_pos : 0 < step := div_pos hB hKpos
  let j : ℕ := ⌊u x / step⌋₊
  have hj_le : (j : ℝ) ≤ u x / step := Nat.floor_le (div_nonneg (hu0 x) hstep_pos.le)
  have hj_lt : u x / step < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_le_K : j ≤ K := by
    have hdiv : u x / step ≤ (K : ℝ) := by
      rw [div_le_iff₀ hstep_pos]
      have : (K : ℝ) * step = B := mul_div_cancel₀ B hKpos.ne'
      linarith [huB x]
    exact Nat.cast_le.mp (hj_le.trans hdiv)
  have hiff : ∀ k : Fin K, (((k.1 : ℝ) + 1) * step ≤ u x) ↔ k.1 < j := by
    intro k
    constructor
    · intro hle
      have hdiv : ((k.1 + 1 : ℕ) : ℝ) ≤ u x / step := by
        rw [le_div_iff₀ hstep_pos]
        simpa [Nat.cast_add, Nat.cast_one] using hle
      have hk1 : k.1 + 1 ≤ j := Nat.le_floor hdiv
      omega
    · intro hlt
      have hk1 : ((k.1 : ℝ) + 1) ≤ (j : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hlt)
      calc ((k.1 : ℝ) + 1) * step ≤ (j : ℝ) * step :=
            mul_le_mul_of_nonneg_right hk1 hstep_pos.le
        _ ≤ u x := (le_div_iff₀ hstep_pos).mp hj_le
  have hcard : (Finset.univ.filter (fun k : Fin K => k.1 < j)).card = j := by
    have hbij : (Finset.univ.filter (fun k : Fin K => k.1 < j)).card = (Finset.range j).card := by
      refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ h
        exact Fin.ext h
      · intro m hm
        have hm' : m < j := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_of_lt_of_le hm' hj_le_K⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
    simpa using hbij
  have hsum : (∑ k : Fin K,
      ({z : α | ((k.1 : ℝ) + 1) * step ≤ u z}).indicator (fun _ => (1 : ℝ)) x) = (j : ℝ) := by
    have hite : ∀ k : Fin K,
        ({z : α | ((k.1 : ℝ) + 1) * step ≤ u z}).indicator (fun _ => (1 : ℝ)) x =
          if k.1 < j then (1 : ℝ) else 0 := by
      intro k
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
      congr 1
      exact propext (hiff k)
    simp_rw [hite, Finset.sum_boole, hcard]
  have hsx : s x = (j : ℝ) * step := by
    change step * _ = (j : ℝ) * step
    rw [hsum, mul_comm]
  have h1 : (j : ℝ) * step ≤ u x := (le_div_iff₀ hstep_pos).mp hj_le
  have h2 : u x < ((j : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp hj_lt
  rw [hsx]
  constructor <;> linarith

/-- Given `CharacterSeparation G`, any bounded measurable function `f : Z × G → ℂ` can be
approximated arbitrarily closely in `L¹(ν × mG)` by a finite sum of products of bounded
measurable base functions and continuous characters on `G`. -/
theorem exists_char_tensor_L1_approx {Z : Type*} [MeasurableSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {mG : Measure G} [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    (f : Z × G → ℂ) (hf_m : Measurable f) (hf_b : ∃ M : ℝ, ∀ p, ‖f p‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → Z → ℂ) (χ : Fin n → PontryaginDual (Multiplicative G)),
      (∀ i, Measurable (a i)) ∧
      (∀ i, ∃ M : ℝ, ∀ z, ‖a i z‖ ≤ M) ∧
      (∫ p : Z × G,
        ‖f p - ∑ i : Fin n, a i p.1 * (χ i (Multiplicative.ofAdd p.2) : ℂ)‖ ∂(ν.prod mG)) < ε := by
  let μ : Measure (Z × G) := ν.prod mG
  have hset_approx : ∀ E : Set (Z × G), MeasurableSet E → ∀ δ : ℝ, 0 < δ →
      ∃ h : Z × G → ℂ, IsCharTensor h ∧
        (∫ p : Z × G, ‖E.indicator (1 : Z × G → ℂ) p - h p‖ ∂μ) < δ := by
    let C : Set (Set (Z × G)) :=
      Set.image2 (· ×ˢ ·) {s : Set Z | MeasurableSet s} {t : Set G | MeasurableSet t}
    have hPi : IsPiSystem C := by
      rintro _ ⟨A₁, hA₁, B₁, hB₁, rfl⟩ _ ⟨A₂, hA₂, B₂, hB₂, rfl⟩ _
      exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, B₁ ∩ B₂, hB₁.inter hB₂, (Set.prod_inter_prod).symm⟩
    intro E hE
    refine MeasurableSpace.induction_on_inter
      prod_measurableSpace_eq_generateFrom_rect hPi ?_ ?_ ?_ ?_ E hE
    · intro δ hδ
      refine ⟨0, isCharTensor_zero, ?_⟩
      simpa using hδ
    · rintro _ ⟨A, hA, B, hB, rfl⟩ δ hδ
      obtain ⟨n, c, χ, hB_approx⟩ := exists_char_L1_approx_indicator mG hSep hB hδ
      let h : Z × G → ℂ := fun p =>
        ∑ i : Fin n, A.indicator (fun _ => c i) p.1 * (χ i (Multiplicative.ofAdd p.2) : ℂ)
      have hh : IsCharTensor h :=
        ⟨n, fun i => A.indicator (fun _ => c i), χ,
          fun i => measurable_const.indicator hA,
          fun i => ⟨‖c i‖, fun z => by by_cases hz : z ∈ A <;> simp [hz]⟩,
          fun _ => rfl⟩
      refine ⟨h, hh, ?_⟩
      let T : G → ℂ := fun x => ∑ i : Fin n, c i * (χ i (Multiplicative.ofAdd x) : ℂ)
      have hT_cont : Continuous T := continuous_finset_sum' Finset.univ _ fun i _ =>
        continuous_const.mul (continuous_subtype_val.comp (χ i).continuous)
      have hle : ∀ p : Z × G, ‖(A ×ˢ B).indicator (1 : Z × G → ℂ) p - h p‖ ≤
          ‖B.indicator (1 : G → ℂ) p.2 - T p.2‖ := by
        intro ⟨z, x⟩
        by_cases hz : z ∈ A
        · have heq1 : (A ×ˢ B).indicator (1 : Z × G → ℂ) (z, x) = B.indicator (1 : G → ℂ) x := by
            by_cases hx : x ∈ B <;> simp [hz, hx]
          have heq2 : h (z, x) = T x := by
            simp [h, T, hz]
          rw [heq1, heq2]
        · have heq1 : (A ×ˢ B).indicator (1 : Z × G → ℂ) (z, x) = 0 := by simp [hz]
          have heq2 : h (z, x) = 0 := by simp [h, hz]
          rw [heq1, heq2, sub_self, norm_zero]
          exact norm_nonneg _
      have hint_lhs : Integrable (fun p : Z × G => ‖(A ×ˢ B).indicator (1 : Z × G → ℂ) p - h p‖) μ := by
        obtain ⟨Mh, hMh⟩ := isCharTensor_bounded hh
        refine integrable_of_bound'
          ((((measurable_const.indicator (hA.prod hB)).sub (isCharTensor_measurable hh)).norm).aestronglyMeasurable)
          (1 + max Mh 0) (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have h1 : ‖(A ×ˢ B).indicator (1 : Z × G → ℂ) p‖ ≤ 1 := by
          by_cases hp : p ∈ A ×ˢ B <;> simp [hp]
        linarith [norm_sub_le ((A ×ˢ B).indicator (1 : Z × G → ℂ) p) (h p), hMh p,
          le_max_left Mh (0 : ℝ)]
      have hmap_snd : μ.map Prod.snd = mG := by
        dsimp only [μ]
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      have hint_rhs_mG : Integrable (fun x : G => ‖B.indicator (1 : G → ℂ) x - T x‖) mG := by
        obtain ⟨MT, hMT⟩ : ∃ MT : ℝ, ∀ x : G, ‖T x‖ ≤ MT := by
          refine ⟨∑ i : Fin n, ‖c i‖, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
          rw [norm_mul, mem_sphere_zero_iff_norm.mp (χ i (Multiplicative.ofAdd x)).2, mul_one]
        refine integrable_of_bound'
          ((((measurable_const.indicator hB).sub hT_cont.measurable).norm).aestronglyMeasurable)
          (1 + max MT 0) (Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have h1 : ‖B.indicator (1 : G → ℂ) x‖ ≤ 1 := by
          by_cases hx : x ∈ B <;> simp [hx]
        linarith [norm_sub_le (B.indicator (1 : G → ℂ) x) (T x), hMT x, le_max_left MT (0 : ℝ)]
      have hint_rhs : Integrable (fun p : Z × G => ‖B.indicator (1 : G → ℂ) p.2 - T p.2‖) μ := by
        obtain ⟨MT, hMT⟩ : ∃ MT : ℝ, ∀ x : G, ‖T x‖ ≤ MT := by
          refine ⟨∑ i : Fin n, ‖c i‖, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
          rw [norm_mul, mem_sphere_zero_iff_norm.mp (χ i (Multiplicative.ofAdd x)).2, mul_one]
        refine integrable_of_bound'
          (((((measurable_const.indicator hB).sub hT_cont.measurable).norm).comp measurable_snd).aestronglyMeasurable)
          (1 + max MT 0) (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have h1 : ‖B.indicator (1 : G → ℂ) p.2‖ ≤ 1 := by
          by_cases hx : p.2 ∈ B <;> simp [hx]
        linarith [norm_sub_le (B.indicator (1 : G → ℂ) p.2) (T p.2), hMT p.2, le_max_left MT (0 : ℝ)]
      have hInt_eq : (∫ p : Z × G, ‖B.indicator (1 : G → ℂ) p.2 - T p.2‖ ∂μ) =
          ∫ x : G, ‖B.indicator (1 : G → ℂ) x - T x‖ ∂mG := by
        have h1 := integral_map (μ := μ) (φ := Prod.snd)
          (f := fun x : G => ‖B.indicator (1 : G → ℂ) x - T x‖)
          measurable_snd.aemeasurable
          (by rw [hmap_snd]; exact hint_rhs_mG.aestronglyMeasurable)
        rw [hmap_snd] at h1
        exact h1.symm
      calc ∫ p : Z × G, ‖(A ×ˢ B).indicator (1 : Z × G → ℂ) p - h p‖ ∂μ
          ≤ ∫ p : Z × G, ‖B.indicator (1 : G → ℂ) p.2 - T p.2‖ ∂μ :=
            integral_mono hint_lhs hint_rhs hle
        _ = ∫ x : G, ‖B.indicator (1 : G → ℂ) x - T x‖ ∂mG := hInt_eq
        _ < δ := hB_approx
    · intro E _ ih δ hδ
      obtain ⟨h, hh, happrox⟩ := ih δ hδ
      refine ⟨fun p => 1 - h p, isCharTensor_sub (isCharTensor_const 1) hh, ?_⟩
      have heq : ∀ p : Z × G, ‖Eᶜ.indicator (1 : Z × G → ℂ) p - (1 - h p)‖ =
          ‖E.indicator (1 : Z × G → ℂ) p - h p‖ := by
        intro p
        rcases Classical.em (p ∈ E) with hp | hp
        · simp only [Set.indicator_of_mem hp,
            Set.indicator_of_notMem (show p ∉ Eᶜ from not_not.mpr hp),
            Pi.one_apply, zero_sub, neg_sub]
          exact norm_sub_rev (h p) 1
        · simp only [Set.indicator_of_notMem hp, Set.indicator_of_mem (show p ∈ Eᶜ from hp),
            Pi.one_apply, zero_sub, norm_neg]
          congr 1
          ring
      simpa only [heq] using happrox
    · intro s hs_disj hs_meas ih δ hδ
      have hanti : Antitone (fun K : ℕ => ⋃ k ≥ K, s k) := by
        intro K₁ K₂ hK x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
        exact Set.mem_iUnion₂.mpr ⟨k, hK.trans hk, hxk⟩
      have hinter : (⋂ K : ℕ, ⋃ k ≥ K, s k) = ∅ := by
        ext p
        simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_forall]
        by_contra hall
        push_neg at hall
        obtain ⟨k₁, _, hp₁⟩ := hall 0
        obtain ⟨k₂, hk₂, hp₂⟩ := hall (k₁ + 1)
        exact Set.disjoint_left.mp (hs_disj (by omega : k₁ ≠ k₂)) hp₁ hp₂
      have hten := tendsto_measure_iInter_atTop
        (fun K => (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hs_meas k).nullMeasurableSet)
        hanti ⟨0, measure_ne_top μ _⟩
      rw [hinter, measure_empty] at hten
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
        (hten.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ))))
      have htail_lt : μ (⋃ k ≥ K + 1, s k) < ENNReal.ofReal (δ / 2) := hK (K + 1) (Nat.le_succ K)
      have hδk : 0 < δ / (2 * ((K + 1 : ℕ) : ℝ)) := by positivity
      let H : ℕ → Z × G → ℂ := fun k => Classical.choose (ih k (δ / (2 * ((K + 1 : ℕ) : ℝ))) hδk)
      have hH_spec : ∀ k, IsCharTensor (H k) ∧
          (∫ p : Z × G, ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ) <
            δ / (2 * ((K + 1 : ℕ) : ℝ)) :=
        fun k => Classical.choose_spec (ih k (δ / (2 * ((K + 1 : ℕ) : ℝ))) hδk)
      let T : Z × G → ℂ := fun p => ∑ k ∈ Finset.range (K + 1), H k p
      have hT : IsCharTensor T := isCharTensor_sum _ _ fun k _ => (hH_spec k).1
      refine ⟨T, hT, ?_⟩
      let tail : Set (Z × G) := ⋃ k ≥ K + 1, s k
      have htail_meas : MeasurableSet tail :=
        MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hs_meas k
      have hdecomp : ∀ p : Z × G,
          (⋃ k, s k).indicator (1 : Z × G → ℂ) p =
            tail.indicator (1 : Z × G → ℂ) p +
              ∑ k ∈ Finset.range (K + 1), (s k).indicator (1 : Z × G → ℂ) p := by
        intro p
        by_cases hp : p ∈ ⋃ k, s k
        · rcases Set.mem_iUnion.mp hp with ⟨k₀, hpk₀⟩
          rw [Set.indicator_of_mem hp]
          by_cases hk₀ : k₀ < K + 1
          · have hntail : p ∉ tail := by
              intro hpt
              rcases Set.mem_iUnion₂.mp hpt with ⟨k₁, hk₁, hpk₁⟩
              exact Set.disjoint_left.mp (hs_disj (by omega : k₀ ≠ k₁)) hpk₀ hpk₁
            rw [Set.indicator_of_notMem hntail, zero_add]
            rw [Finset.sum_eq_single k₀]
            · simp [hpk₀]
            · intro k _ hne
              exact Set.indicator_of_notMem (fun hpk => Set.disjoint_left.mp (hs_disj hne) hpk hpk₀) _
            · intro hnot
              exact False.elim (hnot (Finset.mem_range.mpr hk₀))
          · have hptail : p ∈ tail := Set.mem_iUnion₂.mpr ⟨k₀, by omega, hpk₀⟩
            rw [Set.indicator_of_mem hptail]
            have hsum0 : ∑ k ∈ Finset.range (K + 1), (s k).indicator (1 : Z × G → ℂ) p = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hk' : k < K + 1 := Finset.mem_range.mp hk
              exact Set.indicator_of_notMem (fun hpk => Set.disjoint_left.mp (hs_disj (by omega)) hpk hpk₀) _
            rw [hsum0, add_zero]
        · rw [Set.indicator_of_notMem hp]
          have hntail : p ∉ tail := fun hpt => by
            rcases Set.mem_iUnion₂.mp hpt with ⟨k, _, hpk⟩
            exact hp (Set.mem_iUnion.mpr ⟨k, hpk⟩)
          rw [Set.indicator_of_notMem hntail, zero_add]
          exact (Finset.sum_eq_zero fun k _ =>
            Set.indicator_of_notMem (fun hpk => hp (Set.mem_iUnion.mpr ⟨k, hpk⟩)) _).symm
      have hpw : ∀ p : Z × G,
          ‖(⋃ k, s k).indicator (1 : Z × G → ℂ) p - T p‖ ≤
            tail.indicator (fun _ => (1 : ℝ)) p +
              ∑ k ∈ Finset.range (K + 1), ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖ := by
        intro p
        rw [hdecomp p]
        have hsub : tail.indicator (1 : Z × G → ℂ) p +
            (∑ k ∈ Finset.range (K + 1), (s k).indicator (1 : Z × G → ℂ) p) - T p =
            tail.indicator (1 : Z × G → ℂ) p +
            ∑ k ∈ Finset.range (K + 1), ((s k).indicator (1 : Z × G → ℂ) p - H k p) := by
          dsimp only [T]; rw [Finset.sum_sub_distrib]; ring
        rw [hsub]
        calc ‖tail.indicator (1 : Z × G → ℂ) p +
                ∑ k ∈ Finset.range (K + 1), ((s k).indicator (1 : Z × G → ℂ) p - H k p)‖
            ≤ ‖tail.indicator (1 : Z × G → ℂ) p‖ +
              ‖∑ k ∈ Finset.range (K + 1), ((s k).indicator (1 : Z × G → ℂ) p - H k p)‖ :=
              norm_add_le _ _
          _ ≤ tail.indicator (fun _ => (1 : ℝ)) p +
              ∑ k ∈ Finset.range (K + 1), ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖ := by
              refine add_le_add ?_ (norm_sum_le _ _)
              by_cases hp : p ∈ tail <;> simp [hp]
      have hint_term : ∀ k, Integrable (fun p : Z × G => ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖) μ := by
        intro k
        obtain ⟨Mk, hMk⟩ := isCharTensor_bounded (hH_spec k).1
        refine integrable_of_bound'
          ((((measurable_const.indicator (hs_meas k)).sub (isCharTensor_measurable (hH_spec k).1)).norm).aestronglyMeasurable)
          (1 + max Mk 0) (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have h1 : ‖(s k).indicator (1 : Z × G → ℂ) p‖ ≤ 1 := by
          by_cases hp : p ∈ s k <;> simp [hp]
        linarith [norm_sub_le ((s k).indicator (1 : Z × G → ℂ) p) (H k p), hMk p, le_max_left Mk (0 : ℝ)]
      have hint_lhs : Integrable (fun p : Z × G => ‖(⋃ k, s k).indicator (1 : Z × G → ℂ) p - T p‖) μ := by
        obtain ⟨MT, hMT⟩ := isCharTensor_bounded hT
        refine integrable_of_bound'
          ((((measurable_const.indicator (MeasurableSet.iUnion hs_meas)).sub (isCharTensor_measurable hT)).norm).aestronglyMeasurable)
          (1 + max MT 0) (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        have h1 : ‖(⋃ k, s k).indicator (1 : Z × G → ℂ) p‖ ≤ 1 := by
          by_cases hp : p ∈ ⋃ k, s k <;> simp [hp]
        linarith [norm_sub_le ((⋃ k, s k).indicator (1 : Z × G → ℂ) p) (T p), hMT p, le_max_left MT (0 : ℝ)]
      have hint_tail : Integrable (tail.indicator (fun _ => (1 : ℝ))) μ :=
        integrable_indicator_of_measurable (integrable_const (1 : ℝ)) measurable_const htail_meas
      have hint_sum : Integrable (fun p => ∑ k ∈ Finset.range (K + 1),
          ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖) μ :=
        integrable_finset_sum' _ fun k _ => hint_term k
      have hI_tail : ∫ p, tail.indicator (fun _ => (1 : ℝ)) p ∂μ < δ / 2 := by
        rw [integral_indicator_const (1 : ℝ) htail_meas, smul_eq_mul, mul_one, Measure.real]
        have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr htail_lt
        rwa [ENNReal.toReal_ofReal (half_pos hδ).le] at hlt
      have hI_sum : (∫ p, ∑ k ∈ Finset.range (K + 1),
          ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ) < δ / 2 := by
        rw [integral_finset_sum' _ fun k _ => hint_term k]
        calc ∑ k ∈ Finset.range (K + 1), ∫ p, ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ
            < ∑ _k ∈ Finset.range (K + 1), (δ / (2 * ((K + 1 : ℕ) : ℝ))) :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
                fun k _ => (hH_spec k).2
          _ = δ / 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hKpos : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
              field_simp
      calc ∫ p : Z × G, ‖(⋃ k, s k).indicator (1 : Z × G → ℂ) p - T p‖ ∂μ
          ≤ ∫ p : Z × G, (tail.indicator (fun _ => (1 : ℝ)) p +
              ∑ k ∈ Finset.range (K + 1), ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖) ∂μ :=
            integral_mono hint_lhs (hint_tail.add hint_sum) hpw
        _ = (∫ p, tail.indicator (fun _ => (1 : ℝ)) p ∂μ) +
            ∫ p, ∑ k ∈ Finset.range (K + 1), ‖(s k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ :=
            integral_add hint_tail hint_sum
        _ < δ / 2 + δ / 2 := add_lt_add hI_tail hI_sum
        _ = δ := add_halves δ
  -- Approximate any bounded real measurable function in L¹ by a character tensor
  have hreal_approx : ∀ (u : Z × G → ℝ), Measurable u → (∃ M : ℝ, ∀ p, |u p| ≤ M) →
      ∀ δ : ℝ, 0 < δ → ∃ h : Z × G → ℂ, IsCharTensor h ∧
        (∫ p : Z × G, ‖(u p : ℂ) - h p‖ ∂μ) < δ := by
    intro u hu_m ⟨Mu, hMu⟩ δ hδ
    let M₀ : ℝ := max Mu 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let v : Z × G → ℝ := fun p => u p + M₀
    have hv_m : Measurable v := hu_m.add measurable_const
    have hv0 : ∀ p, 0 ≤ v p := fun p => by
      have := (abs_le.mp (hMu p)).1
      linarith [le_max_left Mu (1 : ℝ)]
    have hvB : ∀ p, v p ≤ 2 * M₀ := fun p => by
      have := (abs_le.mp (hMu p)).2
      linarith [le_max_left Mu (1 : ℝ)]
    obtain ⟨K, hK_gt⟩ := exists_nat_gt (4 * M₀ / δ)
    let K' : ℕ := K + 1
    have hK'_pos : 0 < K' := Nat.succ_pos K
    let step : ℝ := (2 * M₀) / (K' : ℝ)
    have hstep_pos : 0 < step := div_pos (by linarith) (Nat.cast_pos.mpr hK'_pos)
    have hstep_lt : step < δ / 2 := by
      dsimp only [step, K']
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hK'_pos)]
      have h1 : 4 * M₀ / δ < (K : ℝ) + 1 := lt_trans hK_gt (by linarith)
      have h2 := (div_lt_iff₀ hδ).mp h1
      push_cast
      linarith
    let E : Fin K' → Set (Z × G) := fun k => {p | ((k.1 : ℝ) + 1) * step ≤ v p}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k => measurableSet_le measurable_const hv_m
    have hδk : 0 < δ / (4 * M₀) := by positivity
    let H : Fin K' → Z × G → ℂ := fun k =>
      Classical.choose (hset_approx (E k) (hE_meas k) (δ / (4 * M₀)) hδk)
    have hH_spec : ∀ k, IsCharTensor (H k) ∧
        (∫ p : Z × G, ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ) < δ / (4 * M₀) :=
      fun k => Classical.choose_spec (hset_approx (E k) (hE_meas k) (δ / (4 * M₀)) hδk)
    let h : Z × G → ℂ := fun p => ((step : ℂ) * ∑ k : Fin K', H k p) - (M₀ : ℂ)
    have hh : IsCharTensor h :=
      isCharTensor_sub
        (isCharTensor_smul (step : ℂ) (isCharTensor_sum Finset.univ H fun k _ => (hH_spec k).1))
        (isCharTensor_const (M₀ : ℂ))
    refine ⟨h, hh, ?_⟩
    let s : Z × G → ℝ := fun p => step * ∑ k : Fin K',
      (E k).indicator (fun _ => (1 : ℝ)) p
    have hstep_err : ∀ p, ‖(v p : ℂ) - (s p : ℂ)‖ ≤ step := by
      intro p
      have hst := step_approx_nonneg v (by linarith : (0 : ℝ) < 2 * M₀) hv0 hvB hK'_pos p
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hst.1]
      exact hst.2
    have hpw : ∀ p : Z × G, ‖(u p : ℂ) - h p‖ ≤
        step + step * ∑ k : Fin K', ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ := by
      intro p
      have hdiff : (u p : ℂ) - h p =
          ((v p : ℂ) - (s p : ℂ)) +
            (step : ℂ) * ∑ k : Fin K', ((E k).indicator (1 : Z × G → ℂ) p - H k p) := by
        have hsC : (s p : ℂ) = (step : ℂ) * ∑ k : Fin K', (E k).indicator (1 : Z × G → ℂ) p := by
          dsimp only [s]
          push_cast
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rcases Classical.em (p ∈ E k) with hp | hp <;> simp [hp]
        dsimp only [v, h]
        rw [hsC, Finset.sum_sub_distrib]
        push_cast
        ring
      rw [hdiff]
      calc ‖((v p : ℂ) - (s p : ℂ)) +
              (step : ℂ) * ∑ k : Fin K', ((E k).indicator (1 : Z × G → ℂ) p - H k p)‖
          ≤ ‖(v p : ℂ) - (s p : ℂ)‖ +
            ‖(step : ℂ) * ∑ k : Fin K', ((E k).indicator (1 : Z × G → ℂ) p - H k p)‖ :=
            norm_add_le _ _
        _ ≤ step + step * ∑ k : Fin K', ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ := by
            refine add_le_add (hstep_err p) ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hstep_pos.le]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hstep_pos.le
    have hint_lhs : Integrable (fun p : Z × G => ‖(u p : ℂ) - h p‖) μ := by
      obtain ⟨Mh, hMh⟩ := isCharTensor_bounded hh
      refine integrable_of_bound'
        ((((Complex.continuous_ofReal.measurable.comp hu_m).sub (isCharTensor_measurable hh)).norm).aestronglyMeasurable)
        (M₀ + max Mh 0) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hu1 : ‖(u p : ℂ)‖ ≤ M₀ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (hMu p).trans (le_max_left _ _)
      linarith [norm_sub_le (u p : ℂ) (h p), hMh p, le_max_left Mh (0 : ℝ)]
    have hint_term : ∀ k : Fin K', Integrable (fun p : Z × G => ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖) μ := by
      intro k
      obtain ⟨Mk, hMk⟩ := isCharTensor_bounded (hH_spec k).1
      refine integrable_of_bound'
        ((((measurable_const.indicator (hE_meas k)).sub (isCharTensor_measurable (hH_spec k).1)).norm).aestronglyMeasurable)
        (1 + max Mk 0) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h1 : ‖(E k).indicator (1 : Z × G → ℂ) p‖ ≤ 1 := by
        rcases Classical.em (p ∈ E k) with hp | hp <;> simp [hp]
      linarith [norm_sub_le ((E k).indicator (1 : Z × G → ℂ) p) (H k p), hMk p, le_max_left Mk (0 : ℝ)]
    have hint_sum : Integrable (fun p => step * ∑ k : Fin K',
        ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖) μ :=
      (integrable_finset_sum' _ fun k _ => hint_term k).const_mul step
    have hI_sum : (∫ p, step * ∑ k : Fin K', ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ) < δ / 2 := by
      rw [integral_const_mul, integral_finset_sum' _ fun k _ => hint_term k]
      have hlt : (∑ k : Fin K', ∫ p, ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ) <
          (K' : ℝ) * (δ / (4 * M₀)) := by
        calc ∑ k : Fin K', ∫ p, ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ
            < ∑ _k : Fin K', (δ / (4 * M₀)) :=
              Finset.sum_lt_sum_of_nonempty
                ⟨⟨0, hK'_pos⟩, Finset.mem_univ _⟩ fun k _ => (hH_spec k).2
          _ = (K' : ℝ) * (δ / (4 * M₀)) := by simp
      calc step * ∑ k : Fin K', ∫ p, ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ
          < step * ((K' : ℝ) * (δ / (4 * M₀))) := mul_lt_mul_of_pos_left hlt hstep_pos
        _ = δ / 2 := by
            dsimp only [step]
            have hK'ne : (K' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK'_pos.ne'
            have hM₀ne : M₀ ≠ 0 := hM₀_pos.ne'
            field_simp
            ring
    calc ∫ p : Z × G, ‖(u p : ℂ) - h p‖ ∂μ
        ≤ ∫ p : Z × G, (step + step * ∑ k : Fin K', ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖) ∂μ :=
          integral_mono hint_lhs ((integrable_const step).add hint_sum) hpw
      _ = (∫ _ : Z × G, step ∂μ) +
          ∫ p : Z × G, step * ∑ k : Fin K', ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ :=
          integral_add (integrable_const step) hint_sum
      _ = step + ∫ p : Z × G, step * ∑ k : Fin K', ‖(E k).indicator (1 : Z × G → ℂ) p - H k p‖ ∂μ := by
          simp [integral_const, Measure.real]
      _ < δ / 2 + δ / 2 := add_lt_add hstep_lt hI_sum
      _ = δ := add_halves δ
  -- Decompose complex f into real and imaginary parts
  obtain ⟨M, hM⟩ := hf_b
  obtain ⟨h₁, hh₁, herr₁⟩ := hreal_approx (fun p => (f p).re) (Complex.continuous_re.measurable.comp hf_m)
    ⟨M, fun p => (Complex.abs_re_le_norm (f p)).trans (hM p)⟩ (ε / 2) (half_pos hε)
  obtain ⟨h₂, hh₂, herr₂⟩ := hreal_approx (fun p => (f p).im) (Complex.continuous_im.measurable.comp hf_m)
    ⟨M, fun p => (Complex.abs_im_le_norm (f p)).trans (hM p)⟩ (ε / 2) (half_pos hε)
  have hh : IsCharTensor (fun p => h₁ p + Complex.I * h₂ p) :=
    isCharTensor_add hh₁ (isCharTensor_smul Complex.I hh₂)
  rcases hh with ⟨n, a, χ, ha_m, ha_b, hh_eq⟩
  refine ⟨n, a, χ, ha_m, ha_b, ?_⟩
  have hpw : ∀ p : Z × G,
      ‖f p - ∑ i : Fin n, a i p.1 * (χ i (Multiplicative.ofAdd p.2) : ℂ)‖ ≤
        ‖((f p).re : ℂ) - h₁ p‖ + ‖((f p).im : ℂ) - h₂ p‖ := by
    intro p
    rw [← hh_eq p]
    have hdec : f p - (h₁ p + Complex.I * h₂ p) =
        (((f p).re : ℂ) - h₁ p) + Complex.I * (((f p).im : ℂ) - h₂ p) := by
      conv_lhs => rw [← Complex.re_add_im (f p)]
      ring
    rw [hdec]
    calc ‖(((f p).re : ℂ) - h₁ p) + Complex.I * (((f p).im : ℂ) - h₂ p)‖
        ≤ ‖((f p).re : ℂ) - h₁ p‖ + ‖Complex.I * (((f p).im : ℂ) - h₂ p)‖ := norm_add_le _ _
      _ = ‖((f p).re : ℂ) - h₁ p‖ + ‖((f p).im : ℂ) - h₂ p‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
  have hint_lhs : Integrable (fun p : Z × G =>
      ‖f p - ∑ i : Fin n, a i p.1 * (χ i (Multiplicative.ofAdd p.2) : ℂ)‖) μ := by
    obtain ⟨Mh, hMh⟩ := isCharTensor_bounded ⟨n, a, χ, ha_m, ha_b, fun _ => rfl⟩
    refine integrable_of_bound'
      (((hf_m.sub (isCharTensor_measurable ⟨n, a, χ, ha_m, ha_b, fun _ => rfl⟩)).norm).aestronglyMeasurable)
      (max M 0 + max Mh 0) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    linarith [norm_sub_le (f p) (∑ i : Fin n, a i p.1 * (χ i (Multiplicative.ofAdd p.2) : ℂ)),
      hM p, hMh p, le_max_left M (0 : ℝ), le_max_left Mh (0 : ℝ)]
  have hint_1 : Integrable (fun p : Z × G => ‖((f p).re : ℂ) - h₁ p‖) μ := by
    obtain ⟨M₁, hM₁⟩ := isCharTensor_bounded hh₁
    refine integrable_of_bound'
      ((((Complex.continuous_ofReal.measurable.comp (Complex.continuous_re.measurable.comp hf_m)).sub
        (isCharTensor_measurable hh₁)).norm).aestronglyMeasurable)
      (max M 0 + max M₁ 0) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hre : ‖((f p).re : ℂ)‖ ≤ M := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (f p)).trans (hM p)
    linarith [norm_sub_le ((f p).re : ℂ) (h₁ p), hM₁ p, le_max_left M (0 : ℝ), le_max_left M₁ (0 : ℝ)]
  have hint_2 : Integrable (fun p : Z × G => ‖((f p).im : ℂ) - h₂ p‖) μ := by
    obtain ⟨M₂, hM₂⟩ := isCharTensor_bounded hh₂
    refine integrable_of_bound'
      ((((Complex.continuous_ofReal.measurable.comp (Complex.continuous_im.measurable.comp hf_m)).sub
        (isCharTensor_measurable hh₂)).norm).aestronglyMeasurable)
      (max M 0 + max M₂ 0) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have him : ‖((f p).im : ℂ)‖ ≤ M := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm (f p)).trans (hM p)
    linarith [norm_sub_le ((f p).im : ℂ) (h₂ p), hM₂ p, le_max_left M (0 : ℝ), le_max_left M₂ (0 : ℝ)]
  calc ∫ p : Z × G, ‖f p - ∑ i : Fin n, a i p.1 * (χ i (Multiplicative.ofAdd p.2) : ℂ)‖ ∂μ
      ≤ ∫ p : Z × G, (‖((f p).re : ℂ) - h₁ p‖ + ‖((f p).im : ℂ) - h₂ p‖) ∂μ :=
        integral_mono hint_lhs (hint_1.add hint_2) hpw
    _ = (∫ p : Z × G, ‖((f p).re : ℂ) - h₁ p‖ ∂μ) +
        ∫ p : Z × G, ‖((f p).im : ℂ) - h₂ p‖ ∂μ := integral_add hint_1 hint_2
    _ < ε / 2 + ε / 2 := add_lt_add herr₁ herr₂
    _ = ε := add_halves ε

/-! ### 5. Tail diameter characterization of convergence -/

/-- Limiting tail diameter of a sequence `u : ℕ → ℂ`:
`lim_{M → ∞} sup_{N, N' ≥ M} ‖u N - u N'‖` (as an `ℝ≥0∞` value). -/
noncomputable def tailDiam (u : ℕ → ℂ) : ℝ≥0∞ :=
  ⨅ M : ℕ, ⨆ (N : ℕ) (_ : M ≤ N) (N' : ℕ) (_ : M ≤ N'), ENNReal.ofReal ‖u N - u N'‖

/-- A bounded sequence `u : ℕ → ℂ` converges iff its limiting tail diameter is zero. -/
theorem tendsto_iff_tailDiam_eq_zero (u : ℕ → ℂ) (hb : ∃ M : ℝ, ∀ N, ‖u N‖ ≤ M) :
    (∃ L : ℂ, Filter.Tendsto u Filter.atTop (𝓝 L)) ↔ tailDiam u = 0 := by
  let _ := hb
  constructor
  · rintro ⟨L, hL⟩
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.mpr hε)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL ((ε : ℝ) / 2) hε2
    refine iInf_le_of_le M ?_
    refine iSup₂_le fun N hN => iSup₂_le fun N' hN' => ?_
    have hdist : ‖u N - u N'‖ ≤ (ε : ℝ) := by
      have h1 : dist (u N) L < (ε : ℝ) / 2 := hM N hN
      have h2 : dist (u N') L < (ε : ℝ) / 2 := hM N' hN'
      rw [← dist_eq_norm]
      have htri := dist_triangle_right (u N) (u N') L
      linarith
    calc ENNReal.ofReal ‖u N - u N'‖
        ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hdist
      _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  · intro ht
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlt : tailDiam u < ENNReal.ofReal ε := by
      rw [ht]
      exact ENNReal.ofReal_pos.mpr hε
    obtain ⟨M, hM⟩ := iInf_lt_iff.mp hlt
    refine ⟨M, fun N hN N' hN' => ?_⟩
    have hle : ENNReal.ofReal ‖u N - u N'‖ ≤
        ⨆ (n : ℕ) (_ : M ≤ n) (n' : ℕ) (_ : M ≤ n'), ENNReal.ofReal ‖u n - u n'‖ :=
      le_iSup₂_of_le N hN (le_iSup₂_of_le N' hN' le_rfl)
    have hlt' : ENNReal.ofReal ‖u N - u N'‖ < ENNReal.ofReal ε := lt_of_le_of_lt hle hM
    rw [dist_eq_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hlt'

/-! ### 6. Birkhoff L¹ bound on limsup of ergodic averages -/

private lemma hopf_maximal_ergodic_bounded {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (f : Ω → ℝ) (hf_m : Measurable f) (hf_b : ∃ C : ℝ, ∀ ω, |f ω| ≤ C) :
    0 ≤ ∫ ω, ({ω : Ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < ∑ j ∈ Finset.range k, f (T^[j] ω)}).indicator f ω ∂μ := by
  obtain ⟨C, hC⟩ := hf_b
  let C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right _ _
  have hC₀ : ∀ ω, |f ω| ≤ C₀ := fun ω => (hC ω).trans (le_max_left _ _)
  let S : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, f (T^[j] ω)
  have hS_meas : ∀ k, Measurable (S k) := fun k =>
    measurable_finset_sum' _ _ fun j _ => hf_m.comp (hT.measurable.iterate j)
  have hS_succ : ∀ k ω, S (k + 1) ω = f ω + S k (T ω) := by
    intro k ω
    dsimp only [S]
    rw [Finset.sum_range_succ', add_comm]
    rfl
  let M : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun n prev ω => max (prev ω) (S (n + 1) ω))
  have hM_meas : ∀ N, Measurable (M N) := by
    intro N
    induction N with
    | zero => exact measurable_const
    | succ n ih => exact ih.max (hS_meas (n + 1))
  have hM_le : ∀ N k, k ≤ N → ∀ ω, S k ω ≤ M N ω := by
    intro N
    induction N with
    | zero =>
      intro k hk ω
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simp [S, M]
    | succ n ih =>
      intro k hk ω
      by_cases hkn : k ≤ n
      · exact (ih k hkn ω).trans (le_max_left _ _)
      · obtain rfl : k = n + 1 := by omega
        exact le_max_right _ _
  have hM_nn : ∀ N ω, 0 ≤ M N ω := fun N ω => by
    simpa [S] using hM_le N 0 (Nat.zero_le N) ω
  have hM_bound : ∀ N ω, |M N ω| ≤ (N : ℝ) * C₀ := by
    intro N ω
    rw [abs_of_nonneg (hM_nn N ω)]
    induction N with
    | zero => simp [M]
    | succ n ih =>
      refine max_le (ih.trans (by push_cast; nlinarith)) ?_
      have hS_le : S (n + 1) ω ≤ ((n + 1 : ℕ) : ℝ) * C₀ := by
        calc S (n + 1) ω
            ≤ ∑ j ∈ Finset.range (n + 1), |f (T^[j] ω)| :=
              Finset.sum_le_sum fun j _ => le_abs_self _
          _ ≤ ∑ _j ∈ Finset.range (n + 1), C₀ :=
              Finset.sum_le_sum fun j _ => hC₀ (T^[j] ω)
          _ = ((n + 1 : ℕ) : ℝ) * C₀ := by simp
      exact hS_le
  have hM_pos_iff : ∀ N ω, 0 < M N ω ↔ ∃ k, 1 ≤ k ∧ k ≤ N ∧ 0 < S k ω := by
    intro N ω
    induction N with
    | zero =>
      change 0 < (0 : ℝ) ↔ _
      simp only [lt_self_iff_false, false_iff, not_exists, not_and]
      intro k hk1 hk0
      omega
    | succ n ih =>
      change 0 < max (M n ω) (S (n + 1) ω) ↔ _
      rw [lt_max_iff, ih]
      constructor
      · rintro (⟨k, hk1, hkn, hpos⟩ | hpos)
        · exact ⟨k, hk1, hkn.trans (Nat.le_succ n), hpos⟩
        · exact ⟨n + 1, Nat.succ_pos n, le_rfl, hpos⟩
      · rintro ⟨k, hk1, hkn, hpos⟩
        by_cases hk : k ≤ n
        · exact Or.inl ⟨k, hk1, hk, hpos⟩
        · obtain rfl : k = n + 1 := by omega
          exact Or.inr hpos
  have hM_step : ∀ N n, n ≤ N → ∀ ω, 0 < M n ω → M n ω ≤ f ω + M N (T ω) := by
    intro N n
    induction n with
    | zero =>
      intro _ ω hpos
      simp [M] at hpos
    | succ n ih =>
      intro hn ω hpos
      change max (M n ω) (S (n + 1) ω) ≤ f ω + M N (T ω)
      rcases le_or_gt (M n ω) (S (n + 1) ω) with hle | hlt
      · rw [max_eq_right hle, hS_succ n ω]
        exact add_le_add le_rfl (hM_le N n (by omega) (T ω))
      · rw [max_eq_left hlt.le]
        have hpos' : 0 < M n ω := by
          change 0 < max (M n ω) (S (n + 1) ω) at hpos
          rwa [max_eq_left hlt.le] at hpos
        exact ih (by omega) ω hpos'
  let AN : ℕ → Set Ω := fun N => {ω | 0 < M N ω}
  have hAN_meas : ∀ N, MeasurableSet (AN N) := fun N =>
    measurableSet_lt measurable_const (hM_meas N)
  have hAN_nonneg : ∀ N, 0 ≤ ∫ ω, (AN N).indicator f ω ∂μ := by
    intro N
    have hpw : ∀ ω, M N ω - M N (T ω) ≤ (AN N).indicator f ω := by
      intro ω
      rcases Classical.em (ω ∈ AN N) with hω | hω
      · rw [Set.indicator_of_mem hω]
        linarith [hM_step N N le_rfl ω hω]
      · rw [Set.indicator_of_notMem hω]
        have h0 : M N ω = 0 := le_antisymm (not_lt.mp hω) (hM_nn N ω)
        linarith [hM_nn N (T ω)]
    have hint_M : Integrable (M N) μ :=
      integrable_of_bound' (hM_meas N).aestronglyMeasurable ((N : ℝ) * C₀)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM_bound N ω)
    have hint_MT : Integrable (fun ω => M N (T ω)) μ :=
      integrable_of_bound' ((hM_meas N).comp hT.measurable).aestronglyMeasurable ((N : ℝ) * C₀)
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM_bound N (T ω))
    have hint_ind : Integrable ((AN N).indicator f) μ :=
      integrable_indicator_of_measurable
        (integrable_of_bound' hf_m.aestronglyMeasurable C₀
          (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC₀ ω))
        hf_m (hAN_meas N)
    have hInt_eq : (∫ ω, M N (T ω) ∂μ) = ∫ ω, M N ω ∂μ := by
      have h1 := integral_map (μ := μ) (φ := T) (f := M N)
        hT.measurable.aemeasurable
        (by rw [hT.map_eq]; exact (hM_meas N).aestronglyMeasurable)
      rw [hT.map_eq] at h1
      exact h1.symm
    have h0 : (∫ ω, (M N ω - M N (T ω)) ∂μ) = 0 := by
      rw [integral_sub hint_M hint_MT, hInt_eq, sub_self]
    rw [← h0]
    exact integral_mono (hint_M.sub hint_MT) hint_ind hpw
  let A : Set Ω := {ω : Ω | ∃ k : ℕ, 1 ≤ k ∧ 0 < S k ω}
  have hA_eq : A = ⋃ N : ℕ, AN N := by
    ext ω
    simp only [A, AN, Set.mem_iUnion, Set.mem_setOf_eq, hM_pos_iff]
    exact ⟨fun ⟨k, hk1, hpos⟩ => ⟨k, k, hk1, le_rfl, hpos⟩, fun ⟨_, k, hk1, _, hpos⟩ => ⟨k, hk1, hpos⟩⟩
  have hA_meas : MeasurableSet A := hA_eq ▸ MeasurableSet.iUnion hAN_meas
  have hAN_sub : ∀ N, AN N ⊆ A := fun N => hA_eq ▸ Set.subset_iUnion AN N
  have hAN_mono : Monotone AN := by
    intro N₁ N₂ hN ω hω
    obtain ⟨k, hk1, hkN, hpos⟩ := (hM_pos_iff N₁ ω).mp hω
    exact (hM_pos_iff N₂ ω).mpr ⟨k, hk1, hkN.trans hN, hpos⟩
  have hdiff_anti : Antitone (fun N => A \ AN N) := fun _ _ hN =>
    Set.diff_subset_diff_right (hAN_mono hN)
  have hdiff_inter : (⋂ N : ℕ, A \ AN N) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_diff, Set.mem_empty_iff_false, iff_false, not_forall]
    rcases Classical.em (ω ∈ A) with hω | hω
    · rw [hA_eq] at hω
      rcases Set.mem_iUnion.mp hω with ⟨N, hN⟩
      exact ⟨N, fun h => h.2 hN⟩
    · exact ⟨0, fun h => hω h.1⟩
  have hten := tendsto_measure_iInter_atTop
    (fun N => (hA_meas.diff (hAN_meas N)).nullMeasurableSet)
    hdiff_anti ⟨0, measure_ne_top μ _⟩
  rw [hdiff_inter, measure_empty] at hten
  have hint_f : Integrable f μ :=
    integrable_of_bound' hf_m.aestronglyMeasurable C₀
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC₀ ω)
  have hbound_N : ∀ N, 0 ≤ (∫ ω, A.indicator f ω ∂μ) + (μ (A \ AN N)).toReal * C₀ := by
    intro N
    have hdiff_eq : ∀ ω, A.indicator f ω - (AN N).indicator f ω = (A \ AN N).indicator f ω := by
      intro ω
      rcases Classical.em (ω ∈ AN N) with h1 | h1
      · have h2 : ω ∈ A := hAN_sub N h1
        have h3 : ω ∉ A \ AN N := fun h => h.2 h1
        simp [h1, h2, h3]
      · rcases Classical.em (ω ∈ A) with h2 | h2
        · have h3 : ω ∈ A \ AN N := ⟨h2, h1⟩
          simp [h1, h2, h3]
        · have h3 : ω ∉ A \ AN N := fun h => h2 h.1
          simp [h1, h2, h3]
    have hle_diff : (∫ ω, (AN N).indicator f ω ∂μ) - (∫ ω, A.indicator f ω ∂μ) ≤
        (μ (A \ AN N)).toReal * C₀ := by
      have h1 : (∫ ω, (AN N).indicator f ω ∂μ) - (∫ ω, A.indicator f ω ∂μ) =
          ∫ ω, -((A \ AN N).indicator f ω) ∂μ := by
        rw [← integral_sub
          (integrable_indicator_of_measurable hint_f hf_m (hAN_meas N))
          (integrable_indicator_of_measurable hint_f hf_m hA_meas)]
        congr 1; ext ω; linarith [hdiff_eq ω]
      rw [h1]
      calc ∫ ω, -((A \ AN N).indicator f ω) ∂μ
          ≤ ∫ ω, (A \ AN N).indicator (fun _ => C₀) ω ∂μ := by
            refine integral_mono
              (integrable_indicator_of_measurable hint_f hf_m (hA_meas.diff (hAN_meas N))).neg
              (integrable_indicator_of_measurable (integrable_const C₀) measurable_const
                (hA_meas.diff (hAN_meas N))) fun ω => ?_
            rcases Classical.em (ω ∈ A \ AN N) with hω | hω
            · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
              linarith [(abs_le.mp (hC₀ ω)).1]
            · simp [hω]
        _ = (μ (A \ AN N)).toReal * C₀ := by
            rw [integral_indicator_const C₀ (hA_meas.diff (hAN_meas N)), smul_eq_mul, Measure.real]
    linarith [hAN_nonneg N]
  have hten_real : Tendsto (fun N => (μ (A \ AN N)).toReal * C₀) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => (μ (A \ AN N)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hten
    simpa using h1.mul_const C₀
  have hten_rhs : Tendsto (fun N => (∫ ω, A.indicator f ω ∂μ) + (μ (A \ AN N)).toReal * C₀)
      atTop (𝓝 (∫ ω, A.indicator f ω ∂μ)) := by
    simpa using tendsto_const_nhds.add hten_real
  exact ge_of_tendsto' hten_rhs hbound_N

/-- Birkhoff `L¹` control on limiting tail diameter: for any measure-preserving `T` on a
probability space `(Ω, μ)` and nonnegative integrable `g : Ω → ℝ`,
`∫⁻ ω, limsup_N ((N : ℝ)⁻¹ * ∑_{n=1}^N g (T^[n] ω)) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ`
(via the maximal ergodic theorem / Birkhoff). -/
theorem lintegral_limsup_birkhoff_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (g : Ω → ℝ) (hg_m : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hg_b : ∃ M : ℝ, ∀ ω, g ω ≤ M) :
    ∫⁻ ω, Filter.limsup
      (fun N : ℕ => ENNReal.ofReal (((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, g (T^[n] ω)))
      Filter.atTop ∂μ
    ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
  obtain ⟨M, hM⟩ := hg_b
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hg_le : ∀ ω, g ω ≤ M₀ := fun ω => (hM ω).trans (le_max_left _ _)
  let avg : ℕ → Ω → ℝ := fun N ω => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, g (T^[n] ω)
  have havg_meas : ∀ N, Measurable (avg N) := fun N =>
    measurable_const.mul (measurable_finset_sum' _ _ fun n _ => hg_m.comp (hT.measurable.iterate n))
  have havg_nn : ∀ N ω, 0 ≤ avg N ω := fun N ω =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun n _ => hg_nn (T^[n] ω))
  have havg_le : ∀ N ω, avg N ω ≤ M₀ := by
    intro N ω
    by_cases hN : N = 0
    · subst hN; simp [avg, hM₀_nn]
    · dsimp only [avg]
      have hsum : ∑ n ∈ Finset.Icc 1 N, g (T^[n] ω) ≤ (N : ℝ) * M₀ := by
        calc ∑ n ∈ Finset.Icc 1 N, g (T^[n] ω)
            ≤ ∑ _n ∈ Finset.Icc 1 N, M₀ := Finset.sum_le_sum fun n _ => hg_le (T^[n] ω)
          _ = (N : ℝ) * M₀ := by simp [Finset.sum_const, Nat.card_Icc]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      calc ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, g (T^[n] ω)
          ≤ ((N : ℝ)⁻¹) * ((N : ℝ) * M₀) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
        _ = M₀ := by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
  let L_enn : Ω → ℝ≥0∞ := fun ω =>
    Filter.limsup (fun N : ℕ => ENNReal.ofReal (avg N ω)) Filter.atTop
  have hL_eq_inf : ∀ ω, L_enn ω = ⨅ m : ℕ, ⨆ n ≥ m, ENNReal.ofReal (avg n ω) := fun ω =>
    Filter.limsup_eq_iInf_iSup_of_nat
  have hL_meas : Measurable L_enn := by
    have hfun : L_enn = fun ω => ⨅ m : ℕ, ⨆ n : ℕ, ⨆ (_ : m ≤ n), ENNReal.ofReal (avg n ω) :=
      funext hL_eq_inf
    rw [hfun]
    exact Measurable.iInf fun m => Measurable.iSup fun n => Measurable.iSup fun _ =>
      ENNReal.measurable_ofReal.comp (havg_meas n)
  have hL_le : ∀ ω, L_enn ω ≤ ENNReal.ofReal M₀ := fun ω => by
    rw [hL_eq_inf]
    exact iInf_le_of_le 0 (iSup₂_le fun n _ => ENNReal.ofReal_le_ofReal (havg_le n ω))
  let gstar : Ω → ℝ := fun ω => (L_enn ω).toReal
  have hgstar_meas : Measurable gstar := ENNReal.measurable_toReal.comp hL_meas
  have hgstar_nn : ∀ ω, 0 ≤ gstar ω := fun _ => ENNReal.toReal_nonneg
  have hgstar_le : ∀ ω, gstar ω ≤ M₀ := fun ω => by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hL_le ω)
    rwa [ENNReal.toReal_ofReal hM₀_nn] at this
  have hL_ofReal : ∀ ω, ENNReal.ofReal (gstar ω) = L_enn ω := fun ω =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hL_le ω))
  -- Show L_enn (T ω) = L_enn ω and gstar (T ω) = gstar ω
  have havg_shift_diff : ∀ N ω, 1 ≤ N → |avg N (T ω) - avg N ω| ≤ M₀ / (N : ℝ) := by
    intro N ω hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsum_rel : (∑ n ∈ Finset.Icc 1 N, g (T^[n] (T ω))) + g (T ω) =
        (∑ n ∈ Finset.Icc 1 N, g (T^[n] ω)) + g (T^[N + 1] ω) := by
      have h1 : (∑ n ∈ Finset.Icc 1 N, g (T^[n] (T ω))) =
          ∑ n ∈ Finset.Icc 2 (N + 1), g (T^[n] ω) := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_Icc] at hn ⊢; omega
        · intro a _ b _ h; omega
        · intro m hm
          rw [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro n _; rw [Function.iterate_succ_apply]
      have h2 : ∑ n ∈ Finset.Icc 1 (N + 1), g (T^[n] ω) =
          g (T ω) + ∑ n ∈ Finset.Icc 2 (N + 1), g (T^[n] ω) := by
        have hIcc : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        simp
      have h3 : ∑ n ∈ Finset.Icc 1 (N + 1), g (T^[n] ω) =
          (∑ n ∈ Finset.Icc 1 N, g (T^[n] ω)) + g (T^[N + 1] ω) := by
        have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), add_comm]
      linarith
    have hdiff : avg N (T ω) - avg N ω = (g (T^[N + 1] ω) - g (T ω)) / (N : ℝ) := by
      dsimp only [avg]
      rw [div_eq_inv_mul, ← mul_sub]
      congr 1
      linarith
    rw [hdiff, abs_div, abs_of_pos hNpos]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    rw [abs_le]
    constructor <;> linarith [hg_nn (T^[N + 1] ω), hg_le (T^[N + 1] ω), hg_nn (T ω), hg_le (T ω)]
  have hL_le_shift : ∀ ω, L_enn (T ω) ≤ L_enn ω := by
    intro ω
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M₀ / (δ : ℝ))
    have hbound : ∀ m : ℕ, ⨅ k : ℕ, ⨆ n ≥ k, ENNReal.ofReal (avg n (T ω)) ≤
        (⨆ n ≥ m, ENNReal.ofReal (avg n ω)) + (δ : ℝ≥0∞) := by
      intro m
      refine iInf_le_of_le (max (max m m₀) 1) ?_
      refine iSup₂_le fun n hn => ?_
      have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
      have hnm : m ≤ n := (le_max_left m m₀).trans ((le_max_left _ _).trans hn)
      have hnm₀ : m₀ ≤ n := (le_max_right m m₀).trans ((le_max_left _ _).trans hn)
      have hMn : M₀ / (n : ℝ) ≤ (δ : ℝ) := by
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [div_le_iff₀ hnpos]
        have h1 : M₀ / (δ : ℝ) < (n : ℝ) := lt_of_lt_of_le hm₀ (Nat.cast_le.mpr hnm₀)
        have h2 := (div_lt_iff₀ hδpos).mp h1
        linarith
      have hle_avg : avg n (T ω) ≤ avg n ω + (δ : ℝ) := by
        have := (abs_le.mp (havg_shift_diff n ω hn1)).2
        linarith
      calc ENNReal.ofReal (avg n (T ω))
          ≤ ENNReal.ofReal (avg n ω + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hle_avg
        _ = ENNReal.ofReal (avg n ω) + ENNReal.ofReal (δ : ℝ) :=
            ENNReal.ofReal_add (havg_nn n ω) hδpos.le
        _ = ENNReal.ofReal (avg n ω) + (δ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
        _ ≤ (⨆ k ≥ m, ENNReal.ofReal (avg k ω)) + (δ : ℝ≥0∞) :=
            add_le_add (le_iSup₂_of_le n hnm le_rfl) le_rfl
    rw [hL_eq_inf (T ω), hL_eq_inf ω, ENNReal.iInf_add]
    exact le_iInf hbound
  have hL_ge_shift : ∀ ω, L_enn ω ≤ L_enn (T ω) := by
    intro ω
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (M₀ / (δ : ℝ))
    have hbound : ∀ m : ℕ, ⨅ k : ℕ, ⨆ n ≥ k, ENNReal.ofReal (avg n ω) ≤
        (⨆ n ≥ m, ENNReal.ofReal (avg n (T ω))) + (δ : ℝ≥0∞) := by
      intro m
      refine iInf_le_of_le (max (max m m₀) 1) ?_
      refine iSup₂_le fun n hn => ?_
      have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
      have hnm : m ≤ n := (le_max_left m m₀).trans ((le_max_left _ _).trans hn)
      have hnm₀ : m₀ ≤ n := (le_max_right m m₀).trans ((le_max_left _ _).trans hn)
      have hMn : M₀ / (n : ℝ) ≤ (δ : ℝ) := by
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [div_le_iff₀ hnpos]
        have h1 : M₀ / (δ : ℝ) < (n : ℝ) := lt_of_lt_of_le hm₀ (Nat.cast_le.mpr hnm₀)
        have h2 := (div_lt_iff₀ hδpos).mp h1
        linarith
      have hle_avg : avg n ω ≤ avg n (T ω) + (δ : ℝ) := by
        have := (abs_le.mp (havg_shift_diff n ω hn1)).1
        linarith
      calc ENNReal.ofReal (avg n ω)
          ≤ ENNReal.ofReal (avg n (T ω) + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hle_avg
        _ = ENNReal.ofReal (avg n (T ω)) + ENNReal.ofReal (δ : ℝ) :=
            ENNReal.ofReal_add (havg_nn n (T ω)) hδpos.le
        _ = ENNReal.ofReal (avg n (T ω)) + (δ : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]
        _ ≤ (⨆ k ≥ m, ENNReal.ofReal (avg k (T ω))) + (δ : ℝ≥0∞) :=
            add_le_add (le_iSup₂_of_le n hnm le_rfl) le_rfl
    rw [hL_eq_inf ω, hL_eq_inf (T ω), ENNReal.iInf_add]
    exact le_iInf hbound
  have hgstar_inv : ∀ ω, gstar (T ω) = gstar ω := fun ω =>
    congrArg ENNReal.toReal (le_antisymm (hL_le_shift ω) (hL_ge_shift ω))
  have hgstar_inv_iter : ∀ n ω, gstar (T^[n] ω) = gstar ω := by
    intro n
    induction n with
    | zero => intro ω; rfl
    | succ n ih => intro ω; rw [Function.iterate_succ_apply, ih, hgstar_inv]
  have hint_g : Integrable g μ :=
    integrable_of_bound' hg_m.aestronglyMeasurable M₀
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn ω)]; exact hg_le ω)
  have hint_gstar : Integrable gstar μ :=
    integrable_of_bound' hgstar_meas.aestronglyMeasurable M₀
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgstar_nn ω)]; exact hgstar_le ω)
  -- Show ∫ gstar ≤ ∫ g via level sets + Hopf's maximal ergodic lemma
  have hint_le : (∫ ω, gstar ω ∂μ) ≤ ∫ ω, g ω ∂μ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    let K : ℕ := ⌊M₀ / δ⌋₊ + 1
    have hK_gt : M₀ < (K : ℝ) * δ := by
      have h1 : M₀ / δ < (K : ℝ) := by
        dsimp only [K]; push_cast; exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hδ).mp h1
    let E : Fin K → Set Ω := fun k =>
      {ω | (k.1 : ℝ) * δ ≤ gstar ω ∧ gstar ω < ((k.1 : ℝ) + 1) * δ}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k =>
      (measurableSet_le measurable_const hgstar_meas).inter
        (measurableSet_lt hgstar_meas measurable_const)
    have hE_part : ∀ ω, ∃! k : Fin K, ω ∈ E k := by
      intro ω
      let j : ℕ := ⌊gstar ω / δ⌋₊
      have hj_lt_K : j < K := by
        have h1 : (j : ℝ) ≤ gstar ω / δ := Nat.floor_le (div_nonneg (hgstar_nn ω) hδ.le)
        have h2 : gstar ω / δ < (K : ℝ) := (div_lt_iff₀ hδ).mpr ((hgstar_le ω).trans_lt hK_gt)
        exact Nat.cast_lt.mp (h1.trans_lt h2)
      refine ⟨⟨j, hj_lt_K⟩, ?_, ?_⟩
      · refine ⟨(le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (hgstar_nn ω) hδ.le)),
          (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)⟩
      · intro k hk
        apply Fin.ext
        have h1 : (k.1 : ℝ) * δ < ((j : ℝ) + 1) * δ :=
          lt_of_le_of_lt hk.1 ((div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _))
        have h2 : (j : ℝ) * δ < ((k.1 : ℝ) + 1) * δ :=
          lt_of_le_of_lt ((le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (hgstar_nn ω) hδ.le))) hk.2
        have h1' : (k.1 : ℝ) < (j : ℝ) + 1 := lt_of_mul_lt_mul_right h1 hδ.le
        have h2' : (j : ℝ) < (k.1 : ℝ) + 1 := lt_of_mul_lt_mul_right h2 hδ.le
        have h1n : k.1 < j + 1 := by exact_mod_cast h1'
        have h2n : j < k.1 + 1 := by exact_mod_cast h2'
        change k.1 = j
        omega
    have hE_sum : ∀ (h : Ω → ℝ) (ω : Ω), ∑ k : Fin K, (E k).indicator h ω = h ω := by
      intro h ω
      obtain ⟨k₀, hk₀, huniq⟩ := hE_part ω
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem hk₀ h
      · intro k _ hne
        exact Set.indicator_of_notMem (fun hk => hne (huniq k hk)) h
      · intro hnot; exact False.elim (hnot (Finset.mem_univ k₀))
    have hE_bound : ∀ k : Fin K,
        ∫ ω, (E k).indicator gstar ω ∂μ ≤
          (∫ ω, (E k).indicator g ω ∂μ) + ∫ ω, (E k).indicator (fun _ => 2 * δ) ω ∂μ := by
      intro k
      by_cases hk0 : k.1 = 0
      · have hpw : ∀ ω, (E k).indicator gstar ω ≤
            (E k).indicator g ω + (E k).indicator (fun _ => 2 * δ) ω := by
          intro ω
          rcases Classical.em (ω ∈ E k) with hω | hω
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω]
            have hlt := hω.2
            rw [hk0] at hlt
            simp only [Nat.cast_zero, zero_add, one_mul] at hlt
            linarith [hg_nn ω]
          · simp [hω]
        calc ∫ ω, (E k).indicator gstar ω ∂μ
            ≤ ∫ ω, ((E k).indicator g ω + (E k).indicator (fun _ => 2 * δ) ω) ∂μ :=
              integral_mono (integrable_indicator_of_measurable hint_gstar hgstar_meas (hE_meas k))
                ((integrable_indicator_of_measurable hint_g hg_m (hE_meas k)).add
                  (integrable_indicator_of_measurable (integrable_const _) measurable_const (hE_meas k))) hpw
          _ = (∫ ω, (E k).indicator g ω ∂μ) + ∫ ω, (E k).indicator (fun _ => 2 * δ) ω ∂μ :=
              integral_add (integrable_indicator_of_measurable hint_g hg_m (hE_meas k))
                (integrable_indicator_of_measurable (integrable_const _) measurable_const (hE_meas k))
      · let a : ℝ := ((k.1 : ℝ) - 1) * δ
        have ha_nn : 0 ≤ a := by
          have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hk0)
          exact mul_nonneg (by linarith) hδ.le
        let fk : Ω → ℝ := (E k).indicator (fun ω => g ω - a)
        have hfk_m : Measurable fk := (hg_m.sub measurable_const).indicator (hE_meas k)
        have hfk_b : ∃ C : ℝ, ∀ ω, |fk ω| ≤ C := by
          refine ⟨M₀ + a, fun ω => ?_⟩
          dsimp only [fk]
          rcases Classical.em (ω ∈ E k) with hω | hω
          · rw [Set.indicator_of_mem hω, abs_le]
            constructor <;> linarith [hg_nn ω, hg_le ω]
          · rw [Set.indicator_of_notMem hω, abs_zero]
            linarith
        have hA_eq : {ω : Ω | ∃ n : ℕ, 1 ≤ n ∧ 0 < ∑ j ∈ Finset.range n, fk (T^[j] ω)} = E k := by
          ext ω
          simp only [Set.mem_setOf_eq]
          constructor
          · rintro ⟨n, _, hpos⟩
            by_contra hnot
            have hzero : ∑ j ∈ Finset.range n, fk (T^[j] ω) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              refine Set.indicator_of_notMem (fun hmem => hnot ?_) _
              change (k.1 : ℝ) * δ ≤ gstar (T^[j] ω) ∧ gstar (T^[j] ω) < ((k.1 : ℝ) + 1) * δ at hmem
              rwa [hgstar_inv_iter j ω] at hmem
            linarith
          · intro hω
            have hgt : a + δ / 2 < gstar ω := by
              have h1 := hω.1
              dsimp only [a]; linarith
            have hgt_enn : ENNReal.ofReal (a + δ / 2) < L_enn ω := by
              rw [← hL_ofReal ω]
              exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hgt
            obtain ⟨m₀, hm₀⟩ := exists_nat_gt (2 * a / δ)
            have hsup : ENNReal.ofReal (a + δ / 2) <
                ⨆ n ≥ max m₀ 1, ENNReal.ofReal (avg n ω) := by
              rw [hL_eq_inf ω] at hgt_enn
              exact lt_of_lt_of_le hgt_enn (iInf_le _ (max m₀ 1))
            rcases lt_iSup_iff.mp hsup with ⟨N, hN_sup⟩
            rcases lt_iSup_iff.mp hN_sup with ⟨hN_ge, hN_lt⟩
            have hN_avg : a + δ / 2 < avg N ω := by
              by_contra hle
              push_neg at hle
              exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hN_lt
            have hN1 : 1 ≤ N := (le_max_right m₀ 1).trans hN_ge
            have hNm₀ : m₀ ≤ N := (le_max_left m₀ 1).trans hN_ge
            have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
            refine ⟨N + 1, Nat.succ_pos N, ?_⟩
            have hsum_eq : ∑ j ∈ Finset.range (N + 1), fk (T^[j] ω) =
                (g ω - a) + ∑ n ∈ Finset.Icc 1 N, (g (T^[n] ω) - a) := by
              have hmem_all : ∀ j : ℕ, fk (T^[j] ω) = g (T^[j] ω) - a := fun j => by
                refine Set.indicator_of_mem ?_ _
                change (k.1 : ℝ) * δ ≤ gstar (T^[j] ω) ∧ gstar (T^[j] ω) < ((k.1 : ℝ) + 1) * δ
                rw [hgstar_inv_iter j ω]
                exact hω
              simp_rw [hmem_all]
              rw [Finset.sum_range_succ', add_comm]
              congr 1
              refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
              · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
              · intro x _ y _ h; omega
              · intro m hm; rw [Finset.mem_Icc] at hm
                exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro j _; rw [Function.iterate_succ_apply]
            rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
            have havg_mul : (N : ℝ) * (a + δ / 2) < ∑ n ∈ Finset.Icc 1 N, g (T^[n] ω) := by
              have h1 := mul_lt_mul_of_pos_left hN_avg hNpos
              dsimp only [avg] at h1
              rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at h1
            have hNa : a < (N : ℝ) * (δ / 2) := by
              have h1 : 2 * a / δ < (N : ℝ) := lt_of_lt_of_le hm₀ (Nat.cast_le.mpr hNm₀)
              have h2 := (div_lt_iff₀ hδ).mp h1
              linarith
            linarith [hg_nn ω]
        have hhopf := hopf_maximal_ergodic_bounded μ T hT fk hfk_m hfk_b
        rw [hA_eq] at hhopf
        have hfk_idem : (E k).indicator fk = fk := by
          ext ω
          dsimp only [fk]
          rcases Classical.em (ω ∈ E k) with hω | hω <;> simp [hω]
        rw [hfk_idem] at hhopf
        have hpw : ∀ ω, (E k).indicator gstar ω ≤
            (E k).indicator g ω + (E k).indicator (fun _ => 2 * δ) ω - fk ω := by
          intro ω
          rcases Classical.em (ω ∈ E k) with hω | hω
          · simp only [fk, Set.indicator_of_mem hω]
            have hlt := hω.2
            dsimp only [a]
            linarith
          · simp [fk, hω]
        have hint_fk : Integrable fk μ :=
          integrable_indicator_of_measurable (hint_g.sub (integrable_const a))
            (hg_m.sub measurable_const) (hE_meas k)
        have hint_g_ind : Integrable ((E k).indicator g) μ :=
          integrable_indicator_of_measurable hint_g hg_m (hE_meas k)
        have hint_2δ_ind : Integrable ((E k).indicator (fun _ => 2 * δ)) μ :=
          integrable_indicator_of_measurable (integrable_const (2 * δ)) measurable_const (hE_meas k)
        have hint_sum_g : Integrable (fun ω => (E k).indicator g ω +
            (E k).indicator (fun _ => 2 * δ) ω) μ :=
          hint_g_ind.add hint_2δ_ind
        have hint_rhs : Integrable (fun ω => (E k).indicator g ω +
            (E k).indicator (fun _ => 2 * δ) ω - fk ω) μ :=
          hint_sum_g.sub hint_fk
        have hle := integral_mono
          (integrable_indicator_of_measurable hint_gstar hgstar_meas (hE_meas k)) hint_rhs hpw
        rw [integral_sub hint_sum_g hint_fk,
          integral_add hint_g_ind hint_2δ_ind] at hle
        linarith
    have hsum_gstar : (∫ ω, gstar ω ∂μ) = ∑ k : Fin K, ∫ ω, (E k).indicator gstar ω ∂μ := by
      rw [← integral_finset_sum' _ fun k _ =>
        integrable_indicator_of_measurable hint_gstar hgstar_meas (hE_meas k)]
      congr 1; ext ω; exact (hE_sum gstar ω).symm
    have hsum_g : (∫ ω, g ω ∂μ) = ∑ k : Fin K, ∫ ω, (E k).indicator g ω ∂μ := by
      rw [← integral_finset_sum' _ fun k _ =>
        integrable_indicator_of_measurable hint_g hg_m (hE_meas k)]
      congr 1; ext ω; exact (hE_sum g ω).symm
    have hsum_2δ : (∑ k : Fin K, ∫ ω, (E k).indicator (fun _ => 2 * δ) ω ∂μ) = ε := by
      rw [← integral_finset_sum' _ fun k _ =>
        integrable_indicator_of_measurable (integrable_const (2 * δ)) measurable_const (hE_meas k)]
      have hfun : (fun ω => ∑ k : Fin K, (E k).indicator (fun _ => 2 * δ) ω) = fun _ => 2 * δ := by
        ext ω; exact hE_sum (fun _ => 2 * δ) ω
      rw [hfun, integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
      dsimp only [δ]
      ring
    calc ∫ ω, gstar ω ∂μ
        = ∑ k : Fin K, ∫ ω, (E k).indicator gstar ω ∂μ := hsum_gstar
      _ ≤ ∑ k : Fin K, ((∫ ω, (E k).indicator g ω ∂μ) +
            ∫ ω, (E k).indicator (fun _ => 2 * δ) ω ∂μ) :=
          Finset.sum_le_sum fun k _ => hE_bound k
      _ = (∑ k : Fin K, ∫ ω, (E k).indicator g ω ∂μ) +
          ∑ k : Fin K, ∫ ω, (E k).indicator (fun _ => 2 * δ) ω ∂μ := Finset.sum_add_distrib
      _ = (∫ ω, g ω ∂μ) + ε := by rw [← hsum_g, hsum_2δ]
  calc ∫⁻ ω, L_enn ω ∂μ
      = ∫⁻ ω, ENNReal.ofReal (gstar ω) ∂μ := by simp_rw [← hL_ofReal]
    _ = ENNReal.ofReal (∫ ω, gstar ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint_gstar (Eventually.of_forall hgstar_nn)).symm
    _ ≤ ENNReal.ofReal (∫ ω, g ω ∂μ) := ENNReal.ofReal_le_ofReal hint_le
    _ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall hg_nn)

/-! ### 7. First-return induced transformation (Kac–Kakutani) -/

/-- First return time `h(y) ≥ 1` of an invertible measure-preserving map `R` to a measurable set
`D` (0 if never returning), and induced map `V y = R^[h(y)] y`. -/
noncomputable def firstReturnTime {Z : Type*} (R : Z → Z) (D : Set Z) (z : Z) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ R^[n] z ∈ D then Nat.find h else 0

noncomputable def inducedMap {Z : Type*} (R : Z → Z) (D : Set Z) (z : Z) : Z :=
  R^[firstReturnTime R D z] z

private lemma poincare_never_returns_zero {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] (R : Z → Z) (hR : MeasurePreserving R ν ν)
    (D : Set Z) (hD : MeasurableSet D) :
    ν {z : Z | z ∈ D ∧ ∀ n : ℕ, 1 ≤ n → R^[n] z ∉ D} = 0 := by
  let W : Set Z := {z : Z | z ∈ D ∧ ∀ n : ℕ, 1 ≤ n → R^[n] z ∉ D}
  have hW_eq : W = D ∩ ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), (R^[n])⁻¹' Dᶜ := by
    ext z; simp [W]
  have hW_meas : MeasurableSet W := by
    rw [hW_eq]
    exact hD.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      hD.compl.preimage (hR.measurable.iterate n))
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => (R^[k])⁻¹' W) := by
    intro k₁ k₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : R^[k₁] z ∈ W := hz₁
      have h2 : R^[k₂] z ∈ D := hz₂.1
      have hadd : R^[k₂ - k₁] (R^[k₁] z) = R^[k₂] z := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact h1.2 (k₂ - k₁) (by omega) (hadd.symm ▸ h2)
    · have h1 : R^[k₂] z ∈ W := hz₂
      have h2 : R^[k₁] z ∈ D := hz₁.1
      have hadd : R^[k₁ - k₂] (R^[k₂] z) = R^[k₁] z := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le]
      exact h1.2 (k₁ - k₂) (by omega) (hadd.symm ▸ h2)
  have hN : ∀ N : ℕ, (N : ℝ≥0∞) * ν W ≤ 1 := by
    intro N
    have hsum : ν (⋃ k ∈ Finset.range N, (R^[k])⁻¹' W) = ∑ k ∈ Finset.range N, ν ((R^[k])⁻¹' W) :=
      measure_biUnion_finset (fun i _ j _ hij => hdisj hij)
        (fun k _ => hW_meas.preimage (hR.measurable.iterate k))
    have hconst : ∀ k : ℕ, ν ((R^[k])⁻¹' W) = ν W := fun k => by
      rw [← Measure.map_apply (hR.measurable.iterate k) hW_meas, (hR.iterate k).map_eq]
    simp_rw [hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    rw [← hsum]
    exact (measure_mono (Set.subset_univ _)).trans (by simp)
  have hfin : ν W ≠ ⊤ := measure_ne_top ν W
  have hzero_real : (ν W).toReal = 0 := by
    by_contra hne
    have hpos : 0 < (ν W).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
    obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / (ν W).toReal)
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (hN N)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    have h2 : 1 < (N : ℝ) * (ν W).toReal := (div_lt_iff₀ hpos).mp hNgt
    linarith
  exact ((ENNReal.toReal_eq_zero_iff (ν W)).mp hzero_real).resolve_right hfin

/-- Kac–Kakutani invariance of the induced first-return map `V` on `ν.restrict D` (and a.e.
finiteness of `firstReturnTime` on `D`). -/
theorem inducedMap_measurePreserving {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν] (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    (D : Set Z) (hD : MeasurableSet D) :
    (∀ᵐ z ∂(ν.restrict D), 1 ≤ firstReturnTime R D z) ∧
    MeasurePreserving (inducedMap R D) (ν.restrict D) (ν.restrict D) := by
  have hfrt_zero : ∀ z : Z, firstReturnTime R D z = 0 ↔ ∀ n : ℕ, 1 ≤ n → R^[n] z ∉ D := by
    intro z
    dsimp only [firstReturnTime]
    split_ifs with h
    · constructor
      · intro h0
        have h1 := (Nat.find_spec h).1
        omega
      · intro hall
        rcases h with ⟨n, hn1, hD'⟩
        exact False.elim (hall n hn1 hD')
    · push_neg at h
      exact ⟨fun _ => h, fun _ => rfl⟩
  have hfrt_succ : ∀ (k : ℕ) (z : Z),
      firstReturnTime R D z = k + 1 ↔
        R^[k + 1] z ∈ D ∧ ∀ j : ℕ, 1 ≤ j → j < k + 1 → R^[j] z ∉ D := by
    intro k z
    dsimp only [firstReturnTime]
    split_ifs with h
    · rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨⟨_, hD'⟩, hmin⟩
        refine ⟨hD', fun j hj1 hjk hjD => hmin j hjk ⟨hj1, hjD⟩⟩
      · rintro ⟨hD', hmin⟩
        refine ⟨⟨Nat.succ_pos k, hD'⟩, fun j hjk ⟨hj1, hjD⟩ => hmin j hj1 hjk hjD⟩
    · constructor
      · intro h0; cases h0
      · rintro ⟨hD', _⟩
        exact False.elim (h ⟨k + 1, Nat.succ_pos k, hD'⟩)
  let level : ℕ → Set Z := fun k => {z : Z | firstReturnTime R D z = k}
  have hlevel_meas : ∀ k : ℕ, MeasurableSet (level k) := by
    intro k
    cases k with
    | zero =>
      have heq : level 0 = ⋂ n : ℕ, ⋂ (_ : 1 ≤ n), (R^[n])⁻¹' Dᶜ := by
        ext z; simp [level, hfrt_zero]
      rw [heq]
      exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        hD.compl.preimage (R.measurable.iterate n)
    | succ k =>
      have heq : level (k + 1) =
          (R^[k + 1])⁻¹' D ∩ ⋂ j : ℕ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j < k + 1), (R^[j])⁻¹' Dᶜ := by
        ext z; simp [level, hfrt_succ]
      rw [heq]
      exact (hD.preimage (R.measurable.iterate (k + 1))).inter
        (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          MeasurableSet.iInter fun _ => hD.compl.preimage (R.measurable.iterate j))
  have hV_meas : Measurable (inducedMap R D) := by
    intro E hE
    have hpre : (inducedMap R D)⁻¹' E = ⋃ k : ℕ, (level k ∩ (R^[k])⁻¹' E) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, level, Set.mem_setOf_eq,
        inducedMap]
      exact ⟨fun hz => ⟨firstReturnTime R D z, rfl, hz⟩, fun ⟨k, hk, hz⟩ => hk ▸ hz⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k => (hlevel_meas k).inter (hE.preimage (R.measurable.iterate k))
  have hae : ∀ᵐ z ∂(ν.restrict D), 1 ≤ firstReturnTime R D z := by
    rw [ae_iff]
    have hset : {z : Z | ¬ 1 ≤ firstReturnTime R D z} = level 0 := by
      ext z; simp only [Set.mem_setOf_eq, level]; omega
    rw [hset, Measure.restrict_apply (hlevel_meas 0)]
    have heq : level 0 ∩ D = {z : Z | z ∈ D ∧ ∀ n : ℕ, 1 ≤ n → R^[n] z ∉ D} := by
      ext z; simp [level, hfrt_zero, and_comm]
    rw [heq]
    exact poincare_never_returns_zero ν R hR D hD
  refine ⟨hae, ⟨hV_meas, ?_⟩⟩
  have hRsymm : MeasurePreserving R.symm ν ν := by
    refine ⟨R.symm.measurable, ?_⟩
    calc Measure.map R.symm ν
        = Measure.map R.symm (Measure.map R ν) := by rw [hR.map_eq]
      _ = Measure.map (R.symm ∘ R) ν := Measure.map_map R.symm.measurable R.measurable
      _ = Measure.map id ν := by congr 1; ext z; simp
      _ = ν := Measure.map_id
  have hiter_sub : ∀ (j k : ℕ) (z : Z), j ≤ k → (R.symm)^[j] (R^[k] z) = R^[k - j] z := by
    intro j
    induction j with
    | zero => intro k z _; simp
    | succ j ih =>
      intro k z hjk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', R.symm_apply_apply]
      simpa using ih k' z (by omega)
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply hV_meas hE, Measure.restrict_apply (hV_meas hE), Measure.restrict_apply hE]
  let B : Set Z := E ∩ D
  have hB_meas : MeasurableSet B := hE.inter hD
  let A : ℕ → Set Z := fun k => D ∩ level (k + 1) ∩ (R^[k + 1])⁻¹' B
  let C : ℕ → Set Z := fun k =>
    {w : Z | w ∈ B ∧ (R.symm)^[k + 1] w ∈ D ∧ ∀ j : ℕ, 1 ≤ j → j < k + 1 → (R.symm)^[j] w ∉ D}
  have hC_meas : ∀ k : ℕ, MeasurableSet (C k) := by
    intro k
    have heq : C k = B ∩ (R.symm^[k + 1])⁻¹' D ∩
        ⋂ j : ℕ, ⋂ (_ : 1 ≤ j), ⋂ (_ : j < k + 1), (R.symm^[j])⁻¹' Dᶜ := by
      ext w
      simp only [C, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Set.mem_compl_iff, and_assoc]
    rw [heq]
    exact (hB_meas.inter (hD.preimage (R.symm.measurable.iterate (k + 1)))).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => hD.compl.preimage (R.symm.measurable.iterate j))
  have hAC_pre : ∀ k : ℕ, A k = (R^[k + 1])⁻¹' (C k) := by
    intro k
    ext z
    simp only [A, C, level, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, hfrt_succ]
    constructor
    · rintro ⟨⟨hzD, _, hno⟩, hzB⟩
      refine ⟨hzB, ?_, ?_⟩
      · rw [hiter_sub (k + 1) (k + 1) z le_rfl, Nat.sub_self]; exact hzD
      · intro j hj1 hjk
        rw [hiter_sub j (k + 1) z hjk.le]
        exact hno (k + 1 - j) (by omega) (by omega)
    · rintro ⟨hzB, hzD, hno⟩
      rw [hiter_sub (k + 1) (k + 1) z le_rfl, Nat.sub_self] at hzD
      refine ⟨⟨hzD, hzB.2, ?_⟩, hzB⟩
      intro j hj1 hjk
      have h1 := hno (k + 1 - j) (by omega) (by omega)
      rw [hiter_sub (k + 1 - j) (k + 1) z (by omega)] at h1
      have hsub : k + 1 - (k + 1 - j) = j := by omega
      rwa [hsub] at h1
  have hA_eq_C : ∀ k : ℕ, ν (A k) = ν (C k) := fun k => by
    rw [hAC_pre k, ← Measure.map_apply (R.measurable.iterate (k + 1)) (hC_meas k),
      (hR.iterate (k + 1)).map_eq]
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro k₁ k₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have h1 : firstReturnTime R D z = k₁ + 1 := hz₁.1.2
    have h2 : firstReturnTime R D z = k₂ + 1 := hz₂.1.2
    omega
  have hC_disj : Pairwise (Function.onFun Disjoint C) := by
    intro k₁ k₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hw₂.2.2 (k₁ + 1) (Nat.succ_pos k₁) (by omega) hw₁.2.1
    · exact hw₁.2.2 (k₂ + 1) (Nat.succ_pos k₂) (by omega) hw₂.2.1
  let W0 : Set Z := {z : Z | z ∈ D ∧ ∀ n : ℕ, 1 ≤ n → R^[n] z ∉ D}
  have hW0_zero : ν W0 = 0 := poincare_never_returns_zero ν R hR D hD
  have hLHS_decomp : ((inducedMap R D)⁻¹' E ∩ D) \ W0 = ⋃ k : ℕ, A k := by
    ext z
    simp only [Set.mem_diff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, A, B, W0,
      level, Set.mem_setOf_eq, inducedMap]
    constructor
    · rintro ⟨⟨hzE, hzD⟩, hnotW0⟩
      have hne0 : firstReturnTime R D z ≠ 0 := by
        intro h0
        exact hnotW0 ⟨hzD, (hfrt_zero z).mp h0⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      have hk' : firstReturnTime R D z = k + 1 := hk
      refine ⟨k, ⟨hzD, hk'⟩, ?_, ?_⟩
      · rwa [← hk']
      · exact ((hfrt_succ k z).mp hk').1
    · rintro ⟨k, ⟨hzD, hk⟩, hzE, _⟩
      refine ⟨⟨?_, hzD⟩, ?_⟩
      · rwa [hk]
      · rintro ⟨_, hall⟩
        have h0 := (hfrt_zero z).mpr hall
        omega
  let W0' : Set Z := {w : Z | w ∈ D ∧ ∀ n : ℕ, 1 ≤ n → (R.symm)^[n] w ∉ D}
  have hW0'_zero : ν W0' = 0 := poincare_never_returns_zero ν R.symm hRsymm D hD
  have hRHS_decomp : B \ W0' = ⋃ k : ℕ, C k := by
    ext w
    simp only [Set.mem_diff, Set.mem_iUnion, C, W0', Set.mem_setOf_eq]
    constructor
    · rintro ⟨hwB, hnotW0'⟩
      have hex : ∃ n : ℕ, 1 ≤ n ∧ (R.symm)^[n] w ∈ D := by
        by_contra hno
        push_neg at hno
        exact hnotW0' ⟨hwB.2, hno⟩
      let n := Nat.find hex
      have hn := Nat.find_spec hex
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hk' : n = k + 1 := hk
      refine ⟨k, hwB, hk' ▸ hn.2, fun j hj1 hjk hjD => ?_⟩
      exact Nat.find_min hex (by omega : j < n) ⟨hj1, hjD⟩
    · rintro ⟨k, hwB, hwD, _⟩
      exact ⟨hwB, fun ⟨_, hall⟩ => hall (k + 1) (Nat.succ_pos k) hwD⟩
  calc ν ((inducedMap R D)⁻¹' E ∩ D)
      = ν (((inducedMap R D)⁻¹' E ∩ D) \ W0) := (measure_diff_null hW0_zero).symm
    _ = ν (⋃ k : ℕ, A k) := by rw [hLHS_decomp]
    _ = ∑' k : ℕ, ν (A k) :=
        measure_iUnion hA_disj fun k =>
          (hD.inter (hlevel_meas (k + 1))).inter (hB_meas.preimage (R.measurable.iterate (k + 1)))
    _ = ∑' k : ℕ, ν (C k) := by simp_rw [hA_eq_C]
    _ = ν (⋃ k : ℕ, C k) := (measure_iUnion hC_disj hC_meas).symm
    _ = ν (B \ W0') := by rw [hRHS_decomp]
    _ = ν B := measure_diff_null hW0'_zero

/-! ### 8. Profinite integers `ZHat` with Haar probability measure and cylinder approximation -/

/-- Concrete profinite completion of the integers along the factorial system `ZMod (n+1)!`. -/
def ZHat : Type :=
  { x : ∀ n : ℕ, ZMod (n + 1).factorial //
    ∀ n : ℕ, ZMod.castHom (Nat.factorial_dvd_factorial (Nat.le_succ (n + 1)))
      (ZMod (n + 1).factorial) (x (n + 1)) = x n }

private def zhatAddSubgroup : AddSubgroup (∀ n : ℕ, ZMod (n + 1).factorial) where
  carrier :=
    { x : ∀ n : ℕ, ZMod (n + 1).factorial |
      ∀ n : ℕ, ZMod.castHom (Nat.factorial_dvd_factorial (Nat.le_succ (n + 1)))
        (ZMod (n + 1).factorial) (x (n + 1)) = x n }
  zero_mem' := fun n => by simp
  add_mem' := fun hx hy n => by
    simp only [Pi.add_apply]
    rw [map_add, hx n, hy n]
  neg_mem' := fun hx n => by
    simp only [Pi.neg_apply]
    rw [map_neg, hx n]

private lemma exists_haar_prob_measure {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ (μ : Measure G), Measure.IsAddHaarMeasure μ ∧ IsProbabilityMeasure μ := by
  let K₀ : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ, isCompact_univ⟩, ⟨0, by simp⟩⟩
  refine ⟨Measure.addHaarMeasure K₀, inferInstance, ⟨?_⟩⟩
  exact Measure.addHaarMeasure_self (K₀ := K₀)

private lemma zhat_proj_le {m l : ℕ} (hml : m ≤ l) (x : ZHat) :
    ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right hml 1))
      (ZMod (m + 1).factorial) (x.1 l) = x.1 m := by
  induction l with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hml
    haveI : NeZero (0 + 1).factorial := ⟨Nat.factorial_ne_zero 1⟩
    rw [← ZMod.natCast_zmod_val (x.1 0), map_natCast]
  | succ l ih =>
    by_cases hm : m = l + 1
    · subst hm
      haveI : NeZero (l + 1 + 1).factorial := ⟨Nat.factorial_ne_zero _⟩
      rw [← ZMod.natCast_zmod_val (x.1 (l + 1)), map_natCast]
    · have hml' : m ≤ l := by omega
      haveI : NeZero (l + 1 + 1).factorial := ⟨Nat.factorial_ne_zero _⟩
      have hstep := x.2 l
      calc ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right hml 1))
              (ZMod (m + 1).factorial) (x.1 (l + 1))
          = ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right hml' 1))
              (ZMod (m + 1).factorial)
              (ZMod.castHom (Nat.factorial_dvd_factorial (Nat.le_succ (l + 1)))
                (ZMod (l + 1).factorial) (x.1 (l + 1))) := by
            rw [← ZMod.natCast_zmod_val (x.1 (l + 1)), map_natCast, map_natCast, map_natCast]
        _ = ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right hml' 1))
              (ZMod (m + 1).factorial) (x.1 l) := by rw [hstep]
        _ = x.1 m := ih hml'

/-- Existence of a compact metrizable abelian group structure and normalized Haar probability
measure on `ZHat` with canonical factorial projections `proj l : ZHat →+ ZMod l.factorial`
whose pushforward is uniform and whose cylinder functions are dense in `L²(Z × ZHat)`. -/
theorem exists_zhat_haar_and_cylinder_approx :
    ∃ (instG : AddCommGroup ZHat) (instT : TopologicalSpace ZHat)
      (_ : @IsTopologicalAddGroup ZHat instT instG.toAddGroup)
      (_ : @CompactSpace ZHat instT) (_ : @T2Space ZHat instT)
      (_ : @SecondCountableTopology ZHat instT)
      (instM : MeasurableSpace ZHat) (_ : @BorelSpace ZHat instT instM)
      (μZ : @Measure ZHat instM) (_ : @IsProbabilityMeasure ZHat instM μZ),
      (∀ (n : ℕ), @MeasurePreserving ZHat ZHat instM instM
        (fun x => ⟨fun m => x.1 m + (n : ZMod (m + 1).factorial), by
          intro m
          rw [map_add, x.2 m, map_natCast]⟩) μZ μZ) ∧
      (∀ (Z : Type*) [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
        (f : Z × ZHat → ℂ),
        @Measurable (Z × ZHat) ℂ (@Prod.instMeasurableSpace Z ZHat _ instM) _ f →
        (∃ M : ℝ, ∀ p, ‖f p‖ ≤ M) →
        ∀ ε : ℝ, 0 < ε →
        ∃ (l : ℕ) (g : Z → ZMod (l + 1).factorial → ℂ),
          (∀ r, Measurable (fun z => g z r)) ∧
          (∃ M : ℝ, ∀ z r, ‖g z r‖ ≤ M) ∧
          @MeasureTheory.integral (Z × ZHat) ℂ _ _ (@Prod.instMeasurableSpace Z ZHat _ instM)
            (@Measure.prod Z ZHat _ instM ν μZ)
            (fun p => ((‖f p - g p.1 (p.2.1 l)‖ ^ 2 : ℝ) : ℂ)) =
          ((@MeasureTheory.integral (Z × ZHat) ℝ _ _ (@Prod.instMeasurableSpace Z ZHat _ instM)
            (@Measure.prod Z ZHat _ instM ν μZ)
            (fun p => ‖f p - g p.1 (p.2.1 l)‖ ^ 2) : ℝ) : ℂ) ∧
          @MeasureTheory.integral (Z × ZHat) ℝ _ _ (@Prod.instMeasurableSpace Z ZHat _ instM)
            (@Measure.prod Z ZHat _ instM ν μZ)
            (fun p => ‖f p - g p.1 (p.2.1 l)‖ ^ 2) < ε) := by
  letI : ∀ n : ℕ, TopologicalSpace (ZMod (n + 1).factorial) := fun _ => ⊥
  haveI : ∀ n : ℕ, DiscreteTopology (ZMod (n + 1).factorial) := fun _ => ⟨rfl⟩
  haveI : ∀ n : ℕ, NeZero (n + 1).factorial := fun n => ⟨Nat.factorial_ne_zero (n + 1)⟩
  haveI : ∀ n : ℕ, Finite (ZMod (n + 1).factorial) := fun _ => inferInstance
  haveI : ∀ n : ℕ, CompactSpace (ZMod (n + 1).factorial) := fun _ => inferInstance
  haveI : ∀ n : ℕ, T2Space (ZMod (n + 1).factorial) := fun _ => inferInstance
  haveI : ∀ n : ℕ, SecondCountableTopology (ZMod (n + 1).factorial) := fun _ => inferInstance
  haveI : ∀ n : ℕ, IsTopologicalAddGroup (ZMod (n + 1).factorial) := fun _ =>
    { continuous_add := continuous_of_discreteTopology
      continuous_neg := continuous_of_discreteTopology }
  letI instG : AddCommGroup ZHat := (inferInstance : AddCommGroup zhatAddSubgroup)
  letI instT : TopologicalSpace ZHat := (inferInstance : TopologicalSpace zhatAddSubgroup)
  haveI instTAG : IsTopologicalAddGroup ZHat :=
    (inferInstance : IsTopologicalAddGroup zhatAddSubgroup)
  haveI instT2 : T2Space ZHat := (inferInstance : T2Space zhatAddSubgroup)
  haveI instSC : SecondCountableTopology ZHat := by
    let B₀ : Set (Set ZHat) :=
      Set.range fun p : (Σ l : ℕ, ZMod (l + 1).factorial) => {x : ZHat | x.1 p.1 = p.2}
    have hB₀_open : ∀ S ∈ B₀, IsOpen S := by
      rintro _ ⟨⟨l, r⟩, rfl⟩
      have hc : Continuous (fun x : ZHat => x.1 l) :=
        (continuous_apply l).comp continuous_subtypeVal
      exact (isOpen_discrete ({r} : Set (ZMod (l + 1).factorial))).preimage hc
    have hgen : instT = TopologicalSpace.generateFrom B₀ := by
      refine TopologicalSpace.ext_iff.mpr fun U => ⟨fun hU => ?_, fun hU => ?_⟩
      · have hU_eq : U = ⋃₀ {S : Set ZHat | S ∈ B₀ ∧ S ⊆ U} := by
          refine Set.Subset.antisymm ?_ (Set.sUnion_subset fun _ hS => hS.2)
          intro x hxU
          rcases isOpen_induced_iff.mp hU with ⟨W, hW_open, hW_eq⟩
          have hxW : x.1 ∈ W := by rwa [← hW_eq] at hxU
          obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hW_open x.1 hxW
          let l : ℕ := I.sup id
          have hsub : {y : ZHat | y.1 l = x.1 l} ⊆ U := by
            intro y hy
            rw [← hW_eq]
            refine hpi fun n hn => ?_
            have hnI : n ∈ I := by simpa using hn
            have hnl : n ≤ l := Finset.le_sup (f := id) hnI
            have hyn : y.1 n = x.1 n := by
              rw [← zhat_proj_le hnl y, ← zhat_proj_le hnl x, hy]
            rw [hyn]
            exact (hu n hnI).2
          exact Set.mem_sUnion.mpr ⟨{y : ZHat | y.1 l = x.1 l}, ⟨⟨⟨l, x.1 l⟩, rfl⟩, hsub⟩, rfl⟩
        rw [hU_eq]
        exact TopologicalSpace.GenerateOpen.sUnion _ fun S hS =>
          TopologicalSpace.GenerateOpen.basic S hS.1
      · induction hU with
        | basic s hs => exact hB₀_open s hs
        | univ => exact isOpen_univ
        | inter s t _ _ hs ht => exact hs.inter ht
        | sUnion k _ hk => exact isOpen_sUnion hk
    exact ⟨⟨B₀, Set.countable_range _, hgen⟩⟩
  have hclosed : IsClosed (zhatAddSubgroup : Set (∀ n : ℕ, ZMod (n + 1).factorial)) := by
    have heq : (zhatAddSubgroup : Set (∀ n : ℕ, ZMod (n + 1).factorial)) =
        ⋂ n : ℕ, {x | ZMod.castHom (Nat.factorial_dvd_factorial (Nat.le_succ (n + 1)))
          (ZMod (n + 1).factorial) (x (n + 1)) = x n} := by
      ext x; simp [zhatAddSubgroup]
    rw [heq]
    refine isClosed_iInter fun n => isClosed_eq ?_ (continuous_apply n)
    exact continuous_of_discreteTopology.comp (continuous_apply (n + 1))
  haveI instComp : CompactSpace ZHat := isCompact_iff_compactSpace.mp hclosed.isCompact
  letI instM : MeasurableSpace ZHat := borel ZHat
  haveI instBorel : BorelSpace ZHat := ⟨rfl⟩
  obtain ⟨μZ, hμZ_haar, hμZ_prob⟩ := exists_haar_prob_measure (G := ZHat)
  haveI : Measure.IsAddHaarMeasure μZ := hμZ_haar
  haveI : IsProbabilityMeasure μZ := hμZ_prob
  refine ⟨instG, instT, instTAG, instComp, instT2, instSC, instM, instBorel, μZ, hμZ_prob, ?_, ?_⟩
  · intro n
    let c : ZHat := ⟨fun m => (n : ZMod (m + 1).factorial), fun m => by simp⟩
    have hfun : (fun x : ZHat => (⟨fun m => x.1 m + (n : ZMod (m + 1).factorial), by
          intro m; rw [map_add, x.2 m, map_natCast]⟩ : ZHat)) = fun x : ZHat => c + x := by
      funext x
      apply Subtype.ext
      funext m
      exact add_comm (x.1 m) (n : ZMod (m + 1).factorial)
    rw [hfun]
    exact measurePreserving_add_left μZ c
  · intro Z _ ν _ f hf_m hf_b ε hε
    let μ : Measure (Z × ZHat) := ν.prod μZ
    -- Cylinder sets on ZHat generate the Borel σ-algebra
    let Cyl : Set (Set ZHat) :=
      {B : Set ZHat | ∃ (l : ℕ) (S : Set (ZMod (l + 1).factorial)), B = {x : ZHat | x.1 l ∈ S}}
    have hCyl_meas : ∀ B ∈ Cyl, MeasurableSet B := by
      rintro _ ⟨l, S, rfl⟩
      have hopen : IsOpen {x : ZHat | x.1 l ∈ S} :=
        (isOpen_discrete S).preimage ((continuous_apply l).comp continuous_subtype_val)
      exact hopen.measurableSet
    have hborel_eq : instM = MeasurableSpace.generateFrom Cyl := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le hCyl_meas)
      refine MeasurableSpace.generateFrom_le fun U hU => ?_
      let idx := {p : (Σ l : ℕ, ZMod (l + 1).factorial) // {x : ZHat | x.1 p.1 = p.2} ⊆ U}
      haveI : Countable idx := inferInstance
      have hU_eq : U = ⋃ p : idx, {x : ZHat | x.1 p.1.1 = p.1.2} := by
        refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun p => p.2)
        intro x hxU
        rcases isOpen_induced_iff.mp hU with ⟨W, hW_open, hW_eq⟩
        have hxW : x.1 ∈ W := by rwa [← hW_eq] at hxU
        obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hW_open x.1 hxW
        let l : ℕ := I.sup id
        have hsub : {y : ZHat | y.1 l = x.1 l} ⊆ U := by
          intro y hy
          rw [← hW_eq]
          refine hpi fun n hn => ?_
          have hnI : n ∈ I := by simpa using hn
          have hnl : n ≤ l := Finset.le_sup (f := id) hnI
          have hyn : y.1 n = x.1 n := by
            rw [← zhat_proj_le hnl y, ← zhat_proj_le hnl x, hy]
          rw [hyn]
          exact (hu n hnI).2
        exact Set.mem_iUnion.mpr ⟨⟨⟨l, x.1 l⟩, hsub⟩, rfl⟩
      rw [hU_eq]
      refine MeasurableSet.iUnion fun p => MeasurableSpace.measurableSet_generateFrom ?_
      exact ⟨p.1.1, {p.1.2}, by ext x; simp⟩
    let Rect : Set (Set (Z × ZHat)) :=
      Set.image2 (· ×ˢ ·) {A : Set Z | MeasurableSet A} Cyl
    have hProd_eq : (Prod.instMeasurableSpace : MeasurableSpace (Z × ZHat)) =
        MeasurableSpace.generateFrom Rect := by
      refine le_antisymm ?_ ?_
      · refine sup_le ?_ ?_
        · intro s hs
          rcases hs with ⟨A, hA, rfl⟩
          have huniv : (Set.univ : Set ZHat) ∈ Cyl :=
            ⟨0, Set.univ, Set.ext fun x => ⟨fun _ => Set.mem_univ (x.1 0), fun _ => Set.mem_univ x⟩⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨A, hA, Set.univ, huniv, Set.ext fun ⟨a, b⟩ => by simp⟩
        · intro s hs
          rcases hs with ⟨B, hB, rfl⟩
          have hle : instM ≤ (MeasurableSpace.generateFrom Rect).map Prod.snd := by
            rw [hborel_eq]
            refine MeasurableSpace.generateFrom_le fun C hC => ?_
            exact MeasurableSpace.measurableSet_generateFrom
              ⟨Set.univ, MeasurableSet.univ, C, hC, Set.ext fun ⟨a, b⟩ => by simp⟩
          exact hle B hB
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨A, hA, B, hB, rfl⟩
        exact hA.prod (hCyl_meas B hB)
    have hRect_Pi : IsPiSystem Rect := by
      rintro _ ⟨A₁, hA₁, _, ⟨l₁, S₁, rfl⟩, rfl⟩ _ ⟨A₂, hA₂, _, ⟨l₂, S₂, rfl⟩, rfl⟩ _
      let l : ℕ := max l₁ l₂
      let S : Set (ZMod (l + 1).factorial) :=
        {r | ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right (le_max_left l₁ l₂) 1))
              (ZMod (l₁ + 1).factorial) r ∈ S₁ ∧
            ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right (le_max_right l₁ l₂) 1))
              (ZMod (l₂ + 1).factorial) r ∈ S₂}
      refine ⟨A₁ ∩ A₂, hA₁.inter hA₂, {x : ZHat | x.1 l ∈ S}, ⟨l, S, rfl⟩, ?_⟩
      ext ⟨z, x⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_setOf_eq, S, l,
        zhat_proj_le (le_max_left l₁ l₂) x, zhat_proj_le (le_max_right l₁ l₂) x]
      tauto
    -- Helper: measurability of a cylinder function p ↦ g p.1 (p.2.1 l)
    have hcyl_meas_real : ∀ (l : ℕ) (g : Z → ZMod (l + 1).factorial → ℝ),
        (∀ r, Measurable (fun z => g z r)) →
        Measurable (fun p : Z × ZHat => g p.1 (p.2.1 l)) := by
      intro l g hg_m
      have hfun : (fun p : Z × ZHat => g p.1 (p.2.1 l)) =
          fun p => ∑ r : ZMod (l + 1).factorial,
            ({q : Z × ZHat | q.2.1 l = r}).indicator (fun q => g q.1 r) p := by
        ext p
        rw [Finset.sum_eq_single (p.2.1 l)]
        · simp
        · intro r _ hne
          exact Set.indicator_of_notMem (fun h : p.2.1 l = r => hne h.symm) _
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hfun]
      refine measurable_finset_sum' Finset.univ _ fun r _ => ?_
      have hset : MeasurableSet {q : Z × ZHat | q.2.1 l = r} := by
        have : {q : Z × ZHat | q.2.1 l = r} = Set.univ ×ˢ {x : ZHat | x.1 l ∈ ({r} : Set _)} := by
          ext ⟨z, x⟩; simp
        rw [this]
        exact MeasurableSet.univ.prod (hCyl_meas _ ⟨l, {r}, rfl⟩)
      exact ((hg_m r).comp measurable_fst).indicator hset
    have hcyl_meas_complex : ∀ (l : ℕ) (g : Z → ZMod (l + 1).factorial → ℂ),
        (∀ r, Measurable (fun z => g z r)) →
        Measurable (fun p : Z × ZHat => g p.1 (p.2.1 l)) := by
      intro l g hg_m
      have hfun : (fun p : Z × ZHat => g p.1 (p.2.1 l)) =
          fun p => ∑ r : ZMod (l + 1).factorial,
            ({q : Z × ZHat | q.2.1 l = r}).indicator (fun q => g q.1 r) p := by
        ext p
        rw [Finset.sum_eq_single (p.2.1 l)]
        · simp
        · intro r _ hne
          exact Set.indicator_of_notMem (fun h : p.2.1 l = r => hne h.symm) _
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      rw [hfun]
      refine measurable_finset_sum' Finset.univ _ fun r _ => ?_
      have hset : MeasurableSet {q : Z × ZHat | q.2.1 l = r} := by
        have : {q : Z × ZHat | q.2.1 l = r} = Set.univ ×ˢ {x : ZHat | x.1 l ∈ ({r} : Set _)} := by
          ext ⟨z, x⟩; simp
        rw [this]
        exact MeasurableSet.univ.prod (hCyl_meas _ ⟨l, {r}, rfl⟩)
      exact ((hg_m r).comp measurable_fst).indicator hset
    -- Approximate any measurable set indicator by a [0, 1]-valued real cylinder function in L¹
    have hset_approx : ∀ E : Set (Z × ZHat), MeasurableSet E → ∀ δ : ℝ, 0 < δ →
        ∃ (l : ℕ) (g : Z → ZMod (l + 1).factorial → ℝ),
          (∀ r, Measurable (fun z => g z r)) ∧
          (∀ z r, 0 ≤ g z r ∧ g z r ≤ 1) ∧
          (∫ p : Z × ZHat, |E.indicator (fun _ => (1 : ℝ)) p - g p.1 (p.2.1 l)| ∂μ) < δ := by
      intro E hE
      refine MeasurableSpace.induction_on_inter hProd_eq hRect_Pi ?_ ?_ ?_ ?_ E hE
      · intro δ hδ
        refine ⟨0, fun _ _ => 0, fun _ => measurable_const, fun _ _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
        simpa using hδ
      · rintro _ ⟨A, hA, _, ⟨l, S, rfl⟩, rfl⟩ δ hδ
        let g : Z → ZMod (l + 1).factorial → ℝ := fun z r =>
          if r ∈ S then A.indicator (fun _ => (1 : ℝ)) z else 0
        refine ⟨l, g, ?_, ?_, ?_⟩
        · intro r
          by_cases hr : r ∈ S
          · simpa [g, hr] using measurable_const.indicator hA
          · simpa [g, hr] using (measurable_const : Measurable fun _ : Z => (0 : ℝ))
        · intro z r
          dsimp only [g]
          split_ifs
          · by_cases hz : z ∈ A <;> simp [hz]
          · exact ⟨le_rfl, zero_le_one⟩
        · have hzero : ∀ p : Z × ZHat,
              (A ×ˢ {x : ZHat | x.1 l ∈ S}).indicator (fun _ => (1 : ℝ)) p - g p.1 (p.2.1 l) = 0 := by
            intro ⟨z, x⟩
            dsimp only [g]
            by_cases hz : z ∈ A <;> by_cases hx : x.1 l ∈ S <;> simp [hz, hx]
          simp_rw [hzero, abs_zero, integral_zero]
          exact hδ
      · intro E _ ih δ hδ
        obtain ⟨l, g, hg_m, hg01, herr⟩ := ih δ hδ
        refine ⟨l, fun z r => 1 - g z r, fun r => measurable_const.sub (hg_m r),
          fun z r => ⟨by linarith [(hg01 z r).2], by linarith [(hg01 z r).1]⟩, ?_⟩
        have heq : ∀ p : Z × ZHat,
            |Eᶜ.indicator (fun _ => (1 : ℝ)) p - (1 - g p.1 (p.2.1 l))| =
              |E.indicator (fun _ => (1 : ℝ)) p - g p.1 (p.2.1 l)| := by
          intro p
          rcases Classical.em (p ∈ E) with hp | hp
          · simp only [Set.indicator_of_mem hp,
              Set.indicator_of_notMem (show p ∉ Eᶜ from not_not.mpr hp),
              zero_sub, neg_sub]
            exact abs_sub_comm (g p.1 (p.2.1 l)) 1
          · simp only [Set.indicator_of_notMem hp, Set.indicator_of_mem (show p ∈ Eᶜ from hp),
              zero_sub, abs_neg]
            congr 1
            ring
        simpa only [heq] using herr
      · intro s hs_disj hs_meas ih δ hδ
        have hanti : Antitone (fun K : ℕ => ⋃ k ≥ K, s k) := by
          intro K₁ K₂ hK x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
          exact Set.mem_iUnion₂.mpr ⟨k, hK.trans hk, hxk⟩
        have hinter : (⋂ K : ℕ, ⋃ k ≥ K, s k) = ∅ := by
          ext p
          simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_forall]
          by_contra hall
          push_neg at hall
          obtain ⟨k₁, _, hp₁⟩ := hall 0
          obtain ⟨k₂, hk₂, hp₂⟩ := hall (k₁ + 1)
          exact Set.disjoint_left.mp (hs_disj (by omega : k₁ ≠ k₂)) hp₁ hp₂
        have hten := tendsto_measure_iInter_atTop
          (fun K => (MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hs_meas k).nullMeasurableSet)
          hanti ⟨0, measure_ne_top μ _⟩
        rw [hinter, measure_empty] at hten
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
          (hten.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ))))
        have htail_lt : μ (⋃ k ≥ K + 1, s k) < ENNReal.ofReal (δ / 2) := hK (K + 1) (Nat.le_succ K)
        have hδk : 0 < δ / (2 * ((K + 1 : ℕ) : ℝ)) := by positivity
        let lk : ℕ → ℕ := fun k => Classical.choose (ih k (δ / (2 * ((K + 1 : ℕ) : ℝ))) hδk)
        let gk : ∀ k : ℕ, Z → ZMod (lk k + 1).factorial → ℝ := fun k =>
          Classical.choose (Classical.choose_spec (ih k (δ / (2 * ((K + 1 : ℕ) : ℝ))) hδk))
        have hgk_spec : ∀ k : ℕ,
            (∀ r, Measurable (fun z => gk k z r)) ∧
            (∀ z r, 0 ≤ gk k z r ∧ gk k z r ≤ 1) ∧
            (∫ p : Z × ZHat, |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ) <
              δ / (2 * ((K + 1 : ℕ) : ℝ)) :=
          fun k => Classical.choose_spec (Classical.choose_spec (ih k (δ / (2 * ((K + 1 : ℕ) : ℝ))) hδk))
        let L : ℕ := (Finset.range (K + 1)).sup lk
        let g : Z → ZMod (L + 1).factorial → ℝ := fun z r =>
          min (∑ k ∈ Finset.range (K + 1),
            if hk : k ∈ Finset.range (K + 1) then
              gk k z (ZMod.castHom
                (Nat.factorial_dvd_factorial (Nat.add_le_add_right (Finset.le_sup (f := lk) hk) 1))
                (ZMod (lk k + 1).factorial) r)
            else 0) 1
        refine ⟨L, g, ?_, ?_, ?_⟩
        · intro r
          refine (measurable_finset_sum' _ _ fun k _ => ?_).min measurable_const
          by_cases hk : k ∈ Finset.range (K + 1)
          · simpa only [dif_pos hk] using (hgk_spec k).1 _
          · simpa only [dif_neg hk] using (measurable_const : Measurable fun _ : Z => (0 : ℝ))
        · intro z r
          refine ⟨le_min (Finset.sum_nonneg fun k hk => ?_) zero_le_one, min_le_right _ _⟩
          rw [dif_pos hk]
          exact ((hgk_spec k).2.1 z _).1
        · let tail : Set (Z × ZHat) := ⋃ k ≥ K + 1, s k
          have htail_meas : MeasurableSet tail :=
            MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hs_meas k
          have hg_eval : ∀ p : Z × ZHat,
              g p.1 (p.2.1 L) = min (∑ k ∈ Finset.range (K + 1), gk k p.1 (p.2.1 (lk k))) 1 := by
            intro p
            dsimp only [g]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [dif_pos hk, zhat_proj_le (Finset.le_sup (f := lk) hk) p.2]
          have hdecomp : ∀ p : Z × ZHat,
              (⋃ k, s k).indicator (fun _ => (1 : ℝ)) p =
                tail.indicator (fun _ => (1 : ℝ)) p +
                  ∑ k ∈ Finset.range (K + 1), (s k).indicator (fun _ => (1 : ℝ)) p := by
            intro p
            by_cases hp : p ∈ ⋃ k, s k
            · rcases Set.mem_iUnion.mp hp with ⟨k₀, hpk₀⟩
              rw [Set.indicator_of_mem hp]
              by_cases hk₀ : k₀ < K + 1
              · have hntail : p ∉ tail := by
                  intro hpt
                  rcases Set.mem_iUnion₂.mp hpt with ⟨k₁, hk₁, hpk₁⟩
                  exact Set.disjoint_left.mp (hs_disj (by omega : k₀ ≠ k₁)) hpk₀ hpk₁
                rw [Set.indicator_of_notMem hntail, zero_add, Finset.sum_eq_single k₀]
                · simp [hpk₀]
                · intro k _ hne
                  exact Set.indicator_of_notMem (fun hpk => Set.disjoint_left.mp (hs_disj hne) hpk hpk₀) _
                · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hk₀))
              · have hptail : p ∈ tail := Set.mem_iUnion₂.mpr ⟨k₀, by omega, hpk₀⟩
                rw [Set.indicator_of_mem hptail]
                have hsum0 : ∑ k ∈ Finset.range (K + 1), (s k).indicator (fun _ => (1 : ℝ)) p = 0 :=
                  Finset.sum_eq_zero fun k hk =>
                    Set.indicator_of_notMem (fun hpk =>
                      Set.disjoint_left.mp (hs_disj (by have := Finset.mem_range.mp hk; omega)) hpk hpk₀) _
                rw [hsum0, add_zero]
            · rw [Set.indicator_of_notMem hp]
              have hntail : p ∉ tail := fun hpt => by
                rcases Set.mem_iUnion₂.mp hpt with ⟨k, _, hpk⟩
                exact hp (Set.mem_iUnion.mpr ⟨k, hpk⟩)
              rw [Set.indicator_of_notMem hntail, zero_add]
              exact (Finset.sum_eq_zero fun k _ =>
                Set.indicator_of_notMem (fun hpk => hp (Set.mem_iUnion.mpr ⟨k, hpk⟩)) _).symm
          have hpw : ∀ p : Z × ZHat,
              |(⋃ k, s k).indicator (fun _ => (1 : ℝ)) p - g p.1 (p.2.1 L)| ≤
                tail.indicator (fun _ => (1 : ℝ)) p +
                  ∑ k ∈ Finset.range (K + 1),
                    |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| := by
            intro p
            rw [hg_eval p]
            let y : ℝ := (⋃ k, s k).indicator (fun _ => (1 : ℝ)) p
            let Sval : ℝ := ∑ k ∈ Finset.range (K + 1), gk k p.1 (p.2.1 (lk k))
            have hS_nn : 0 ≤ Sval := Finset.sum_nonneg fun k _ => ((hgk_spec k).2.1 p.1 _).1
            have hclamp : |y - min Sval 1| ≤ |y - Sval| := by
              by_cases hp : p ∈ ⋃ k, s k
              · have hy1 : y = 1 := Set.indicator_of_mem hp _
                rw [hy1]
                rcases le_or_gt Sval 1 with hS1 | hS1
                · rw [min_eq_left hS1]
                · rw [min_eq_right hS1.le, sub_self, abs_zero]
                  exact abs_nonneg _
              · have hy0 : y = 0 := Set.indicator_of_notMem hp _
                rw [hy0, zero_sub, zero_sub, abs_neg, abs_neg,
                  abs_of_nonneg (le_min hS_nn zero_le_one), abs_of_nonneg hS_nn]
                exact min_le_left Sval 1
            have hsub : y - Sval = tail.indicator (fun _ => (1 : ℝ)) p +
                ∑ k ∈ Finset.range (K + 1),
                  ((s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))) := by
              dsimp only [y, Sval]
              rw [hdecomp p, Finset.sum_sub_distrib, add_sub_assoc]
            calc |y - min Sval 1| ≤ |y - Sval| := hclamp
              _ = |tail.indicator (fun _ => (1 : ℝ)) p +
                    ∑ k ∈ Finset.range (K + 1),
                      ((s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k)))| := by rw [hsub]
              _ ≤ |tail.indicator (fun _ => (1 : ℝ)) p| +
                    |∑ k ∈ Finset.range (K + 1),
                      ((s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k)))| :=
                  abs_add_le _ _
              _ ≤ tail.indicator (fun _ => (1 : ℝ)) p +
                    ∑ k ∈ Finset.range (K + 1),
                      |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| := by
                  refine add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _)
                  by_cases hp : p ∈ tail <;> simp [hp]
          have hint_lhs : Integrable (fun p : Z × ZHat =>
              |(⋃ k, s k).indicator (fun _ => (1 : ℝ)) p - g p.1 (p.2.1 L)|) μ := by
            have hg_m : Measurable (fun p : Z × ZHat => g p.1 (p.2.1 L)) :=
              hcyl_meas_real L g fun r => by
                refine (measurable_finset_sum' _ _ fun k _ => ?_).min measurable_const
                by_cases hk : k ∈ Finset.range (K + 1)
                · simpa only [dif_pos hk] using (hgk_spec k).1 _
                · simpa only [dif_neg hk] using (measurable_const : Measurable fun _ : Z => (0 : ℝ))
            refine integrable_of_bound'
              ((continuous_abs.measurable.comp
                ((measurable_const.indicator (MeasurableSet.iUnion hs_meas)).sub hg_m)).aestronglyMeasurable)
              2 (Eventually.of_forall fun p => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
            have h1 : |(⋃ k, s k).indicator (fun _ => (1 : ℝ)) p| ≤ 1 := by
              by_cases hp : p ∈ ⋃ k, s k <;> simp [hp]
            have h2 : |g p.1 (p.2.1 L)| ≤ 1 := by
              dsimp only [g]
              rw [abs_of_nonneg (le_min (Finset.sum_nonneg fun k hk => by
                rw [dif_pos hk]
                exact ((hgk_spec k).2.1 p.1 _).1) zero_le_one)]
              exact min_le_right _ _
            have h1' := abs_le.mp h1
            have h2' := abs_le.mp h2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hint_term : ∀ k : ℕ, Integrable (fun p : Z × ZHat =>
              |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))|) μ := by
            intro k
            refine integrable_of_bound'
              ((continuous_abs.measurable.comp ((measurable_const.indicator (hs_meas k)).sub
                (hcyl_meas_real (lk k) (gk k) (hgk_spec k).1))).aestronglyMeasurable)
              2 (Eventually.of_forall fun p => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
            have h1 : |(s k).indicator (fun _ => (1 : ℝ)) p| ≤ 1 := by
              by_cases hp : p ∈ s k <;> simp [hp]
            have h2 : |gk k p.1 (p.2.1 (lk k))| ≤ 1 := by
              rw [abs_of_nonneg ((hgk_spec k).2.1 p.1 _).1]
              exact ((hgk_spec k).2.1 p.1 _).2
            have h1' := abs_le.mp h1
            have h2' := abs_le.mp h2
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hint_tail : Integrable (tail.indicator (fun _ => (1 : ℝ))) μ :=
            integrable_indicator_of_measurable (integrable_const (1 : ℝ)) measurable_const htail_meas
          have hint_sum : Integrable (fun p : Z × ZHat => ∑ k ∈ Finset.range (K + 1),
              |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))|) μ :=
            integrable_finset_sum' _ fun k _ => hint_term k
          have hI_tail : ∫ p, tail.indicator (fun _ => (1 : ℝ)) p ∂μ < δ / 2 := by
            rw [integral_indicator_const (1 : ℝ) htail_meas, smul_eq_mul, mul_one, Measure.real]
            have hlt := (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr htail_lt
            rwa [ENNReal.toReal_ofReal (half_pos hδ).le] at hlt
          have hI_sum : (∫ p, ∑ k ∈ Finset.range (K + 1),
              |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ) < δ / 2 := by
            rw [integral_finset_sum' _ fun k _ => hint_term k]
            calc ∑ k ∈ Finset.range (K + 1),
                    ∫ p, |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ
                < ∑ _k ∈ Finset.range (K + 1), (δ / (2 * ((K + 1 : ℕ) : ℝ))) :=
                  Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K))
                    fun k _ => (hgk_spec k).2.2
              _ = δ / 2 := by
                  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  have hKpos : ((K + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero K)
                  field_simp
          calc ∫ p : Z × ZHat, |(⋃ k, s k).indicator (fun _ => (1 : ℝ)) p - g p.1 (p.2.1 L)| ∂μ
              ≤ ∫ p : Z × ZHat, (tail.indicator (fun _ => (1 : ℝ)) p +
                  ∑ k ∈ Finset.range (K + 1),
                    |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))|) ∂μ :=
                integral_mono hint_lhs (hint_tail.add hint_sum) hpw
            _ = (∫ p, tail.indicator (fun _ => (1 : ℝ)) p ∂μ) +
                ∫ p, ∑ k ∈ Finset.range (K + 1),
                  |(s k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ :=
                integral_add hint_tail hint_sum
            _ < δ / 2 + δ / 2 := add_lt_add hI_tail hI_sum
            _ = δ := add_halves δ
    -- Approximate any bounded real measurable function in L¹ by a bounded real cylinder function
    have hreal_approx : ∀ (u : Z × ZHat → ℝ) (M₀ : ℝ), 1 ≤ M₀ → Measurable u →
        (∀ p, |u p| ≤ M₀) → ∀ δ : ℝ, 0 < δ →
        ∃ (l : ℕ) (g : Z → ZMod (l + 1).factorial → ℝ),
          (∀ r, Measurable (fun z => g z r)) ∧
          (∀ z r, |g z r| ≤ M₀) ∧
          (∫ p : Z × ZHat, |u p - g p.1 (p.2.1 l)| ∂μ) < δ := by
      intro u M₀ hM₀ hu_m hu_b δ hδ
      have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀
      let v : Z × ZHat → ℝ := fun p => u p + M₀
      have hv_m : Measurable v := hu_m.add measurable_const
      have hv0 : ∀ p, 0 ≤ v p := fun p => by linarith [(abs_le.mp (hu_b p)).1]
      have hvB : ∀ p, v p ≤ 2 * M₀ := fun p => by linarith [(abs_le.mp (hu_b p)).2]
      obtain ⟨K, hK_gt⟩ := exists_nat_gt (4 * M₀ / δ)
      let K' : ℕ := K + 1
      have hK'_pos : 0 < K' := Nat.succ_pos K
      let step : ℝ := (2 * M₀) / (K' : ℝ)
      have hstep_pos : 0 < step := div_pos (by linarith) (Nat.cast_pos.mpr hK'_pos)
      have hstep_lt : step < δ / 2 := by
        dsimp only [step, K']
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hK'_pos)]
        have h1 : 4 * M₀ / δ < (K : ℝ) + 1 := lt_trans hK_gt (by linarith)
        have h2 := (div_lt_iff₀ hδ).mp h1
        push_cast; linarith
      let E : Fin K' → Set (Z × ZHat) := fun k => {p | ((k.1 : ℝ) + 1) * step ≤ v p}
      have hE_meas : ∀ k, MeasurableSet (E k) := fun k => measurableSet_le measurable_const hv_m
      have hδk : 0 < δ / (4 * M₀) := by positivity
      let lk : Fin K' → ℕ := fun k =>
        Classical.choose (hset_approx (E k) (hE_meas k) (δ / (4 * M₀)) hδk)
      let gk : ∀ k : Fin K', Z → ZMod (lk k + 1).factorial → ℝ := fun k =>
        Classical.choose (Classical.choose_spec (hset_approx (E k) (hE_meas k) (δ / (4 * M₀)) hδk))
      have hgk_spec : ∀ k : Fin K',
          (∀ r, Measurable (fun z => gk k z r)) ∧
          (∀ z r, 0 ≤ gk k z r ∧ gk k z r ≤ 1) ∧
          (∫ p : Z × ZHat, |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ) <
            δ / (4 * M₀) :=
        fun k => Classical.choose_spec (Classical.choose_spec
          (hset_approx (E k) (hE_meas k) (δ / (4 * M₀)) hδk))
      let L : ℕ := Finset.univ.sup lk
      let g : Z → ZMod (L + 1).factorial → ℝ := fun z r =>
        (step * ∑ k : Fin K',
          gk k z (ZMod.castHom
            (Nat.factorial_dvd_factorial (Nat.add_le_add_right (Finset.le_sup (f := lk) (Finset.mem_univ k)) 1))
            (ZMod (lk k + 1).factorial) r)) - M₀
      refine ⟨L, g, ?_, ?_, ?_⟩
      · intro r
        exact (measurable_const.mul (measurable_finset_sum' _ _ fun k _ => (hgk_spec k).1 _)).sub
          measurable_const
      · intro z r
        have hsum0 : 0 ≤ ∑ k : Fin K',
            gk k z (ZMod.castHom
              (Nat.factorial_dvd_factorial (Nat.add_le_add_right (Finset.le_sup (f := lk) (Finset.mem_univ k)) 1))
              (ZMod (lk k + 1).factorial) r) :=
          Finset.sum_nonneg fun k _ => ((hgk_spec k).2.1 z _).1
        have hsumK : (∑ k : Fin K',
            gk k z (ZMod.castHom
              (Nat.factorial_dvd_factorial (Nat.add_le_add_right (Finset.le_sup (f := lk) (Finset.mem_univ k)) 1))
              (ZMod (lk k + 1).factorial) r)) ≤ (K' : ℝ) := by
          calc _ ≤ ∑ _k : Fin K', (1 : ℝ) := Finset.sum_le_sum fun k _ => ((hgk_spec k).2.1 z _).2
            _ = (K' : ℝ) := by simp
        have hmulK : step * (K' : ℝ) = 2 * M₀ := by
          dsimp only [step]
          exact div_mul_cancel₀ (2 * M₀) (Nat.cast_ne_zero.mpr hK'_pos.ne')
        rw [abs_le]
        dsimp only [g]
        constructor
        · nlinarith
        · nlinarith
      · let s : Z × ZHat → ℝ := fun p => step * ∑ k : Fin K', (E k).indicator (fun _ => (1 : ℝ)) p
        have hg_eval : ∀ p : Z × ZHat,
            g p.1 (p.2.1 L) = (step * ∑ k : Fin K', gk k p.1 (p.2.1 (lk k))) - M₀ := by
          intro p
          dsimp only [g]
          congr 2
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [zhat_proj_le (Finset.le_sup (f := lk) (Finset.mem_univ k)) p.2]
        have hpw : ∀ p : Z × ZHat, |u p - g p.1 (p.2.1 L)| ≤
            step + step * ∑ k : Fin K',
              |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| := by
          intro p
          have hst := step_approx_nonneg v (by linarith : (0 : ℝ) < 2 * M₀) hv0 hvB hK'_pos p
          have hdiff : u p - g p.1 (p.2.1 L) =
              (v p - s p) + step * ∑ k : Fin K',
                ((E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))) := by
            rw [hg_eval p]
            dsimp only [v, s]
            rw [Finset.sum_sub_distrib]; ring
          rw [hdiff]
          calc |(v p - s p) + step * ∑ k : Fin K',
                  ((E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k)))|
              ≤ |v p - s p| + |step * ∑ k : Fin K',
                  ((E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k)))| :=
                abs_add_le _ _
            _ ≤ step + step * ∑ k : Fin K',
                  |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| := by
                refine add_le_add (by rw [abs_of_nonneg hst.1]; exact hst.2) ?_
                rw [abs_mul, abs_of_nonneg hstep_pos.le]
                exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hstep_pos.le
        have hint_lhs : Integrable (fun p : Z × ZHat => |u p - g p.1 (p.2.1 L)|) μ := by
          have hg_m : Measurable (fun p : Z × ZHat => g p.1 (p.2.1 L)) :=
            hcyl_meas_real L g fun r =>
              (measurable_const.mul (measurable_finset_sum' _ _ fun k _ => (hgk_spec k).1 _)).sub
                measurable_const
          refine integrable_of_bound'
            ((continuous_abs.measurable.comp (hu_m.sub hg_m)).aestronglyMeasurable) (2 * M₀)
            (Eventually.of_forall fun p => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have hgb : |g p.1 (p.2.1 L)| ≤ M₀ := by
            have hsum0 : 0 ≤ ∑ k : Fin K', gk k p.1 (p.2.1 (lk k)) :=
              Finset.sum_nonneg fun k _ => ((hgk_spec k).2.1 p.1 _).1
            have hsumK : ∑ k : Fin K', gk k p.1 (p.2.1 (lk k)) ≤ (K' : ℝ) := by
              calc _ ≤ ∑ _k : Fin K', (1 : ℝ) := Finset.sum_le_sum fun k _ => ((hgk_spec k).2.1 p.1 _).2
                _ = (K' : ℝ) := by simp
            have hmulK : step * (K' : ℝ) = 2 * M₀ := by
              dsimp only [step]; exact div_mul_cancel₀ (2 * M₀) (Nat.cast_ne_zero.mpr hK'_pos.ne')
            rw [hg_eval p, abs_le]; constructor <;> nlinarith
          have h1' := abs_le.mp (hu_b p)
          have h2' := abs_le.mp hgb
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hint_term : ∀ k : Fin K', Integrable (fun p : Z × ZHat =>
            |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))|) μ := by
          intro k
          refine integrable_of_bound'
            ((continuous_abs.measurable.comp ((measurable_const.indicator (hE_meas k)).sub
              (hcyl_meas_real (lk k) (gk k) (hgk_spec k).1))).aestronglyMeasurable)
            2 (Eventually.of_forall fun p => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have h1 : |(E k).indicator (fun _ => (1 : ℝ)) p| ≤ 1 := by
            rcases Classical.em (p ∈ E k) with hp | hp <;> simp [hp]
          have h2 : |gk k p.1 (p.2.1 (lk k))| ≤ 1 := by
            rw [abs_of_nonneg ((hgk_spec k).2.1 p.1 _).1]
            exact ((hgk_spec k).2.1 p.1 _).2
          have h1' := abs_le.mp h1
          have h2' := abs_le.mp h2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hint_sum : Integrable (fun p : Z × ZHat => step * ∑ k : Fin K',
            |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))|) μ :=
          (integrable_finset_sum' _ fun k _ => hint_term k).const_mul step
        have hI_sum : (∫ p, step * ∑ k : Fin K',
            |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ) < δ / 2 := by
          rw [integral_const_mul, integral_finset_sum' _ fun k _ => hint_term k]
          have hlt : (∑ k : Fin K', ∫ p,
              |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ) <
              (K' : ℝ) * (δ / (4 * M₀)) := by
            calc _ < ∑ _k : Fin K', (δ / (4 * M₀)) :=
                  Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK'_pos⟩, Finset.mem_univ _⟩
                    fun k _ => (hgk_spec k).2.2
              _ = (K' : ℝ) * (δ / (4 * M₀)) := by simp
          calc step * ∑ k : Fin K', ∫ p,
                  |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ
              < step * ((K' : ℝ) * (δ / (4 * M₀))) := mul_lt_mul_of_pos_left hlt hstep_pos
            _ = δ / 2 := by
                dsimp only [step]
                have hK'ne : (K' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK'_pos.ne'
                have hM₀ne : M₀ ≠ 0 := hM₀_pos.ne'
                field_simp
                ring
        calc ∫ p : Z × ZHat, |u p - g p.1 (p.2.1 L)| ∂μ
            ≤ ∫ p : Z × ZHat, (step + step * ∑ k : Fin K',
                |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))|) ∂μ :=
              integral_mono hint_lhs ((integrable_const step).add hint_sum) hpw
          _ = (∫ _ : Z × ZHat, step ∂μ) + ∫ p : Z × ZHat, step * ∑ k : Fin K',
                |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ :=
              integral_add (integrable_const step) hint_sum
          _ = step + ∫ p : Z × ZHat, step * ∑ k : Fin K',
                |(E k).indicator (fun _ => (1 : ℝ)) p - gk k p.1 (p.2.1 (lk k))| ∂μ := by
              simp [integral_const, Measure.real]
          _ < δ / 2 + δ / 2 := add_lt_add hstep_lt hI_sum
          _ = δ := add_halves δ
    -- Combine real and imaginary approximations for L² bound
    obtain ⟨M, hM⟩ := hf_b
    let M₀ : ℝ := max M 1
    have hM₀_ge1 : 1 ≤ M₀ := le_max_right _ _
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM₀_ge1
    have hf_M₀ : ∀ p, ‖f p‖ ≤ M₀ := fun p => (hM p).trans (le_max_left _ _)
    have hδ : 0 < ε / (6 * M₀) := by positivity
    obtain ⟨l₁, g₁, hg₁_m, hg₁_b, herr₁⟩ := hreal_approx (fun p => (f p).re) M₀ hM₀_ge1
      (Complex.continuous_re.measurable.comp hf_m)
      (fun p => (Complex.abs_re_le_norm (f p)).trans (hf_M₀ p)) (ε / (6 * M₀)) hδ
    obtain ⟨l₂, g₂, hg₂_m, hg₂_b, herr₂⟩ := hreal_approx (fun p => (f p).im) M₀ hM₀_ge1
      (Complex.continuous_im.measurable.comp hf_m)
      (fun p => (Complex.abs_im_le_norm (f p)).trans (hf_M₀ p)) (ε / (6 * M₀)) hδ
    let L : ℕ := max l₁ l₂
    let g : Z → ZMod (L + 1).factorial → ℂ := fun z r =>
      ((g₁ z (ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right (le_max_left l₁ l₂) 1))
        (ZMod (l₁ + 1).factorial) r) : ℂ)) +
      ((g₂ z (ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right (le_max_right l₁ l₂) 1))
        (ZMod (l₂ + 1).factorial) r) : ℂ)) * Complex.I
    have hg_m : ∀ r, Measurable (fun z => g z r) := fun r =>
      (Complex.continuous_ofReal.measurable.comp (hg₁_m _)).add
        ((Complex.continuous_ofReal.measurable.comp (hg₂_m _)).mul measurable_const)
    have hg_b : ∀ z r, ‖g z r‖ ≤ 2 * M₀ := by
      intro z r
      dsimp only [g]
      set r₁ := ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right (le_max_left l₁ l₂) 1))
        (ZMod (l₁ + 1).factorial) r
      set r₂ := ZMod.castHom (Nat.factorial_dvd_factorial (Nat.add_le_add_right (le_max_right l₁ l₂) 1))
        (ZMod (l₂ + 1).factorial) r
      calc ‖(g₁ z r₁ : ℂ) + (g₂ z r₂ : ℂ) * Complex.I‖
          ≤ ‖(g₁ z r₁ : ℂ)‖ + ‖(g₂ z r₂ : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |g₁ z r₁| + |g₂ z r₂| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ M₀ + M₀ := add_le_add (hg₁_b z r₁) (hg₂_b z r₂)
        _ = 2 * M₀ := by ring
    have hg_eval : ∀ p : Z × ZHat,
        g p.1 (p.2.1 L) = (g₁ p.1 (p.2.1 l₁) : ℂ) + (g₂ p.1 (p.2.1 l₂) : ℂ) * Complex.I := by
      intro p
      dsimp only [g, L]
      rw [zhat_proj_le (le_max_left l₁ l₂) p.2, zhat_proj_le (le_max_right l₁ l₂) p.2]
    have hdiff_le : ∀ p : Z × ZHat,
        ‖f p - g p.1 (p.2.1 L)‖ ≤ |(f p).re - g₁ p.1 (p.2.1 l₁)| + |(f p).im - g₂ p.1 (p.2.1 l₂)| := by
      intro p
      rw [hg_eval p]
      have hdec : f p - ((g₁ p.1 (p.2.1 l₁) : ℂ) + (g₂ p.1 (p.2.1 l₂) : ℂ) * Complex.I) =
          (((f p).re - g₁ p.1 (p.2.1 l₁) : ℝ) : ℂ) +
          (((f p).im - g₂ p.1 (p.2.1 l₂) : ℝ) : ℂ) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (f p)]
        push_cast; ring
      rw [hdec]
      calc ‖(((f p).re - g₁ p.1 (p.2.1 l₁) : ℝ) : ℂ) +
              (((f p).im - g₂ p.1 (p.2.1 l₂) : ℝ) : ℂ) * Complex.I‖
          ≤ ‖(((f p).re - g₁ p.1 (p.2.1 l₁) : ℝ) : ℂ)‖ +
            ‖(((f p).im - g₂ p.1 (p.2.1 l₂) : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(f p).re - g₁ p.1 (p.2.1 l₁)| + |(f p).im - g₂ p.1 (p.2.1 l₂)| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hnorm_bound : ∀ p : Z × ZHat, ‖f p - g p.1 (p.2.1 L)‖ ≤ 3 * M₀ := fun p => by
      linarith [norm_sub_le (f p) (g p.1 (p.2.1 L)), hf_M₀ p, hg_b p.1 (p.2.1 L)]
    have hsq_pw : ∀ p : Z × ZHat,
        ‖f p - g p.1 (p.2.1 L)‖ ^ 2 ≤
          (3 * M₀) * (|(f p).re - g₁ p.1 (p.2.1 l₁)| + |(f p).im - g₂ p.1 (p.2.1 l₂)|) := by
      intro p
      calc ‖f p - g p.1 (p.2.1 L)‖ ^ 2
          = ‖f p - g p.1 (p.2.1 L)‖ * ‖f p - g p.1 (p.2.1 L)‖ := sq _
        _ ≤ (3 * M₀) * ‖f p - g p.1 (p.2.1 L)‖ :=
            mul_le_mul_of_nonneg_right (hnorm_bound p) (norm_nonneg _)
        _ ≤ (3 * M₀) * (|(f p).re - g₁ p.1 (p.2.1 l₁)| + |(f p).im - g₂ p.1 (p.2.1 l₂)|) :=
            mul_le_mul_of_nonneg_left (hdiff_le p) (by linarith)
    have hint_sq : Integrable (fun p : Z × ZHat => ‖f p - g p.1 (p.2.1 L)‖ ^ 2) μ := by
      refine integrable_of_bound'
        ((((hf_m.sub (hcyl_meas_complex L g hg_m)).norm).pow_const 2).aestronglyMeasurable)
        ((3 * M₀) ^ 2) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_bound p) 2
    have hint_1 : Integrable (fun p : Z × ZHat => |(f p).re - g₁ p.1 (p.2.1 l₁)|) μ :=
      integrable_of_bound'
        ((continuous_abs.measurable.comp ((Complex.continuous_re.measurable.comp hf_m).sub
          (hcyl_meas_real l₁ g₁ hg₁_m))).aestronglyMeasurable)
        (2 * M₀) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have h1 := abs_le.mp ((Complex.abs_re_le_norm (f p)).trans (hf_M₀ p))
          have h2 := abs_le.mp (hg₁_b p.1 (p.2.1 l₁))
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
    have hint_2 : Integrable (fun p : Z × ZHat => |(f p).im - g₂ p.1 (p.2.1 l₂)|) μ :=
      integrable_of_bound'
        ((continuous_abs.measurable.comp ((Complex.continuous_im.measurable.comp hf_m).sub
          (hcyl_meas_real l₂ g₂ hg₂_m))).aestronglyMeasurable)
        (2 * M₀) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
          have h1 := abs_le.mp ((Complex.abs_im_le_norm (f p)).trans (hf_M₀ p))
          have h2 := abs_le.mp (hg₂_b p.1 (p.2.1 l₂))
          exact abs_le.mpr ⟨by linarith, by linarith⟩)
    refine ⟨L, g, hg_m, ⟨2 * M₀, hg_b⟩, ?_, ?_⟩
    · have h1 : (fun p : Z × ZHat => ((‖f p - g p.1 (p.2.1 L)‖ ^ 2 : ℝ) : ℂ)) =
          fun p : Z × ZHat => (‖f p - g p.1 (p.2.1 L)‖ ^ 2) • (1 : ℂ) := by
        ext p; rw [Complex.real_smul, mul_one]
      rw [h1, integral_smul_const, Complex.real_smul, mul_one]
    · calc ∫ p : Z × ZHat, ‖f p - g p.1 (p.2.1 L)‖ ^ 2 ∂μ
          ≤ ∫ p : Z × ZHat, (3 * M₀) *
              (|(f p).re - g₁ p.1 (p.2.1 l₁)| + |(f p).im - g₂ p.1 (p.2.1 l₂)|) ∂μ :=
            integral_mono hint_sq ((hint_1.add hint_2).const_mul (3 * M₀)) hsq_pw
        _ = (3 * M₀) * ((∫ p : Z × ZHat, |(f p).re - g₁ p.1 (p.2.1 l₁)| ∂μ) +
              ∫ p : Z × ZHat, |(f p).im - g₂ p.1 (p.2.1 l₂)| ∂μ) := by
            rw [integral_const_mul, integral_add hint_1 hint_2]
        _ < (3 * M₀) * (ε / (6 * M₀) + ε / (6 * M₀)) :=
            mul_lt_mul_of_pos_left (add_lt_add herr₁ herr₂) (by linarith)
        _ = ε := by
            have hM₀ne : M₀ ≠ 0 := hM₀_pos.ne'
            field_simp; ring

end AbelianAffine
