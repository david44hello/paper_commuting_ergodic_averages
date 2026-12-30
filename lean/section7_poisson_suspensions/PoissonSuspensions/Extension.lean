-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Maximal
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# From test functions to bounded functions, one slot at a time
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PoissonSuspensions

private theorem extension_cesaro_add {u v : ℕ → ℂ}
    (hu : CesaroConverges u) (hv : CesaroConverges v) :
    CesaroConverges (fun n => u n + v n) := by
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  refine ⟨a + b, ?_⟩
  have heq : average (fun n => u n + v n) =
      fun N => average u N + average v N := by
    funext N
    simp only [average, Finset.sum_add_distrib, mul_add]
  rw [heq]
  exact ha.add hb

private theorem extension_cesaro_mul (c : ℂ) {u : ℕ → ℂ}
    (hu : CesaroConverges u) :
    CesaroConverges (fun n => c * u n) := by
  obtain ⟨a, ha⟩ := hu
  refine ⟨c * a, ?_⟩
  have heq : average (fun n => c * u n) =
      fun N => c * average u N := by
    funext N
    simp only [average]
    rw [← Finset.mul_sum, mul_left_comm]
  rw [heq]
  exact tendsto_const_nhds.mul ha

private theorem extension_span {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} {A : X → ℕ → ℂ} {𝒯 : Set (X → ℂ)}
    (h𝒯 : ∀ φ ∈ 𝒯, Measurable φ ∧ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C)
    (htest : ∀ g ∈ 𝒯, ∀ᵐ x ∂μ,
      CesaroConverges fun n => A x n * g (T^[n] x))
    {g : X → ℂ} (hg : g ∈ Submodule.span ℂ 𝒯) :
    Measurable g ∧
      ∀ᵐ x ∂μ, CesaroConverges fun n => A x n * g (T^[n] x) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    exact ⟨(h𝒯 g hg).1, htest g hg⟩
  | zero =>
    constructor
    · change Measurable (fun _ : X => (0 : ℂ))
      exact measurable_const
    · refine Eventually.of_forall fun x => ?_
      refine ⟨0, ?_⟩
      have heq : average (fun n => A x n * (0 : X → ℂ) (T^[n] x)) =
          fun _ => (0 : ℂ) := by
        funext N
        simp [average]
      rw [heq]
      exact tendsto_const_nhds
  | add g h _ _ ihg ihh =>
    refine ⟨ihg.1.add ihh.1, ?_⟩
    filter_upwards [ihg.2, ihh.2] with x hx hy
    simpa only [Pi.add_apply, mul_add] using extension_cesaro_add hx hy
  | smul c g _ ih =>
    constructor
    · change Measurable (fun x => c * g x)
      exact measurable_const.mul ih.1
    · filter_upwards [ih.2] with x hx
      change CesaroConverges (fun n => A x n * (c * g (T^[n] x)))
      have heq : (fun n => A x n * (c * g (T^[n] x))) =
          (fun n => c * (A x n * g (T^[n] x))) := by
        funext n
        exact mul_left_comm _ _ _
      rw [heq]
      exact extension_cesaro_mul c hx

private theorem extension_realAverage_le {u v : ℕ → ℂ} {r : ℕ → ℝ} {K : ℝ}
    (h : ∀ n, ‖u n - v n‖ ≤ K * r n) (N : ℕ) :
    realAverage (fun n => ‖u n - v n‖) N ≤ K * realAverage r N := by
  unfold realAverage
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, K * r n := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum fun n _ => h n
      · positivity
    _ = _ := by
      rw [← Finset.mul_sum, mul_left_comm]

private theorem extension_integral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hsmall : ∫⁻ x, ‖f x - g x‖ₑ ∂μ ≤ ENNReal.ofReal δ) :
    Integrable (fun x => ‖f x - g x‖) μ ∧
      (∫ x, ‖f x - g x‖ ∂μ) ≤ δ := by
  have hint : Integrable (fun x => f x - g x) μ := by
    refine ⟨(hf.sub hg).aestronglyMeasurable, ?_⟩
    exact lt_of_le_of_lt hsmall ENNReal.ofReal_lt_top
  refine ⟨hint.norm, ?_⟩
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ ‖f x - g x‖ :=
    Eventually.of_forall fun x => norm_nonneg _
  have heq (z : ℂ) : ENNReal.ofReal ‖z‖ = ‖z‖ₑ := by
    change ENNReal.ofReal (‖z‖₊ : ℝ) = (‖z‖₊ : ℝ≥0∞)
    rw [ENNReal.ofReal_coe_nnreal]
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint.norm.aestronglyMeasurable]
  simp only [heq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall).trans
    (ENNReal.toReal_ofReal hδ).le

private theorem extension_one_slot {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {A : X → ℕ → ℂ} {K : ℝ} (hK : 0 < K) (hA : ∀ x n, ‖A x n‖ ≤ K)
    {𝒯 : Set (X → ℂ)}
    (h𝒯 : ∀ φ ∈ 𝒯, Measurable φ ∧ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C)
    (hdense : ∀ g : X → ℂ, Measurable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) → ∀ ε : ℝ, 0 < ε →
      ∃ g' ∈ Submodule.span ℂ 𝒯, ∫⁻ x, ‖g x - g' x‖ₑ ∂μ ≤ ENNReal.ofReal ε)
    (htest : ∀ g ∈ 𝒯, ∀ᵐ x ∂μ,
      CesaroConverges fun n => A x n * g (T^[n] x))
    {f : X → ℂ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    ∀ᵐ x ∂μ, CesaroConverges fun n => A x n * f (T^[n] x) := by
  apply ae_cesaroConverges_of_approx
  intro ε hε
  let t : ℝ := ε / K
  have ht : 0 < t := div_pos hε hK
  obtain ⟨g, hg, hsmall⟩ := hdense f hf hb (ε * t) (mul_pos hε ht)
  obtain ⟨hgm, hconv⟩ := extension_span h𝒯 htest hg
  obtain ⟨hint, hreal⟩ :=
    extension_integral_le hf hgm (mul_pos hε ht).le hsmall
  refine ⟨fun x n => A x n * g (T^[n] x), hconv, ?_⟩
  have hmax := measure_exists_lt_realAverage_le hT hint
    (fun x => norm_nonneg _) ht
  have hquot : (∫ x, ‖f x - g x‖ ∂μ) / t ≤ ε :=
    (div_le_iff₀ ht).2 hreal
  refine le_trans (measure_mono ?_)
    (hmax.trans (ENNReal.ofReal_le_ofReal hquot))
  intro x hx
  by_contra hout
  apply hx
  refine Eventually.of_forall fun N => ?_
  have htN : realAverage (fun n => ‖f (T^[n] x) - g (T^[n] x)‖) N ≤ t := by
    exact le_of_not_gt fun h => hout ⟨N, h⟩
  calc
    realAverage (fun n =>
        ‖A x n * f (T^[n] x) - A x n * g (T^[n] x)‖) N
        ≤ K * realAverage (fun n => ‖f (T^[n] x) - g (T^[n] x)‖) N := by
          apply extension_realAverage_le
          intro n
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_right (hA x n) (norm_nonneg _)
    _ ≤ K * t := mul_le_mul_of_nonneg_left htN hK.le
    _ = ε := by
      change K * (ε / K) = ε
      rw [mul_comm, div_mul_cancel₀ _ hK.ne']

/-- Let `𝒯` be a set of bounded measurable functions whose linear span approximates every bounded
measurable function in `L¹`. If the weighted averages of `∏ i, f_i (T_i^n x)` converge almost
everywhere for all choices of `f_i ∈ 𝒯`, then they converge almost everywhere for all bounded
measurable `f_i`. -/
theorem ae_cesaroConverges_of_dense {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {k : ℕ} {T : Fin k → X → X} (hT : ∀ i, MeasurePreserving (T i) μ μ)
    {w : X → ℕ → ℂ} (hw : ∀ x n, ‖w x n‖ ≤ 1) {𝒯 : Set (X → ℂ)}
    (h𝒯 : ∀ φ ∈ 𝒯, Measurable φ ∧ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C)
    (hdense : ∀ g : X → ℂ, Measurable g → (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) → ∀ ε : ℝ, 0 < ε →
      ∃ g' ∈ Submodule.span ℂ 𝒯, ∫⁻ x, ‖g x - g' x‖ₑ ∂μ ≤ ENNReal.ofReal ε)
    (htest : ∀ f : Fin k → X → ℂ, (∀ i, f i ∈ 𝒯) →
      ∀ᵐ x ∂μ, CesaroConverges fun n => w x n * ∏ i, f i ((T i)^[n] x))
    {f : Fin k → X → ℂ} (hf : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ x ∂μ, CesaroConverges fun n => w x n * ∏ i, f i ((T i)^[n] x) := by
  classical
  have claim (S : Finset (Fin k)) :
      ∀ p : Fin k → X → ℂ, (∀ i, Measurable (p i)) →
        (∀ i, ∃ C : ℝ, ∀ x, ‖p i x‖ ≤ C) →
        (∀ i, i ∉ S → p i ∈ 𝒯) →
        ∀ᵐ x ∂μ, CesaroConverges fun n => w x n * ∏ i, p i ((T i)^[n] x) := by
    induction S using Finset.induction_on with
    | empty =>
      intro p _ _ hp
      exact htest p (fun i => hp i (by simp))
    | @insert m S hm ih =>
      intro p hp bp hmem
      let R : Finset (Fin k) := Finset.univ.erase m
      let A : X → ℕ → ℂ :=
        fun x n => w x n * ∏ i ∈ R, p i ((T i)^[n] x)
      have hsplit (q : Fin k → X → ℂ) (hq : ∀ i, i ≠ m → q i = p i)
          (x : X) (n : ℕ) :
          w x n * ∏ i, q i ((T i)^[n] x) =
            A x n * q m ((T m)^[n] x) := by
        have heq : (∏ i ∈ R, q i ((T i)^[n] x)) =
            ∏ i ∈ R, p i ((T i)^[n] x) := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          rw [hq i (Finset.mem_erase.mp hi).1]
        dsimp only [A]
        rw [mul_assoc, ← heq]
        exact congrArg (fun z => w x n * z)
          (Finset.prod_erase_mul Finset.univ
            (fun i => q i ((T i)^[n] x)) (Finset.mem_univ m)).symm
      choose C hC using bp
      let D : Fin k → ℝ := fun i => max (C i) 1
      have hD (i : Fin k) : 0 < D i :=
        lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let K : ℝ := ∏ i ∈ R, D i
      have hK : 0 < K := Finset.prod_pos fun i _ => hD i
      have hA (x : X) (n : ℕ) : ‖A x n‖ ≤ K := by
        have hprod (s : Finset (Fin k)) :
            ‖∏ i ∈ s, p i ((T i)^[n] x)‖ ≤ ∏ i ∈ s, D i := by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ihs =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi, norm_mul]
            have hi' : ‖p i ((T i)^[n] x)‖ ≤ D i :=
              (hC i ((T i)^[n] x)).trans (le_max_left _ _)
            exact mul_le_mul hi' ihs (norm_nonneg _) (hD i).le
        dsimp only [A]
        rw [norm_mul]
        calc
          _ ≤ ‖∏ i ∈ R, p i ((T i)^[n] x)‖ :=
            mul_le_of_le_one_left (norm_nonneg _) (hw x n)
          _ ≤ K := hprod R
      have hAtest : ∀ g ∈ 𝒯, ∀ᵐ x ∂μ,
          CesaroConverges fun n => A x n * g ((T m)^[n] x) := by
        intro g hg
        let q : Fin k → X → ℂ := Function.update p m g
        have hqm : q m = g := by simp [q]
        have hq (i : Fin k) (hi : i ≠ m) : q i = p i := by
          simp [q, hi]
        have hreg (i : Fin k) :
            Measurable (q i) ∧ ∃ B : ℝ, ∀ x, ‖q i x‖ ≤ B := by
          by_cases hi : i = m
          · rw [hi, hqm]
            exact h𝒯 g hg
          · rw [hq i hi]
            exact ⟨hp i, C i, hC i⟩
        have hqt (i : Fin k) (hi : i ∉ S) : q i ∈ 𝒯 := by
          by_cases him : i = m
          · rw [him, hqm]
            exact hg
          · rw [hq i him]
            exact hmem i (by simp [him, hi])
        have hconv := ih q (fun i => (hreg i).1) (fun i => (hreg i).2) hqt
        filter_upwards [hconv] with x hx
        simpa only [hsplit q hq, hqm] using hx
      have hmain := extension_one_slot (hT m) hK hA h𝒯 hdense hAtest
        (hp m) ⟨C m, hC m⟩
      filter_upwards [hmain] with x hx
      simpa only [hsplit p (fun _ _ => rfl)] using hx
  exact claim Finset.univ f hf hb (fun i hi => (hi (Finset.mem_univ i)).elim)

end PoissonSuspensions
