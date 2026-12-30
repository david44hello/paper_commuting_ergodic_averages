-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Defs
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# The maximal inequality and two closing lemmas
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PoissonSuspensions


private lemma realAverage_eq_birkhoffAverage {X : Type*} (T : X → X)
    (g : X → ℝ) (x : X) (N : ℕ) :
    realAverage (fun n => g (T^[n] x)) N =
      birkhoffAverage ℝ T (g ∘ T) N x := by
  unfold realAverage birkhoffAverage birkhoffSum
  rw [smul_eq_mul]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => i.succ) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    exact Nat.succ.inj hij
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    simp only [Function.comp_apply, Function.iterate_succ_apply']

private lemma shift_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (f ∘ T) μ ∧
      (∫ x, (f ∘ T) x ∂μ) = ∫ x, f x ∂μ := by
  have hfmap : Integrable f (μ.map T) := by
    rw [hT.map_eq]
    exact hf
  constructor
  · first
    | exact (integrable_map_measure hfmap.aestronglyMeasurable
        hT.measurable.aemeasurable).mp hfmap
    | exact hfmap.comp_measurable hT.measurable
    | exact hfmap.comp_aemeasurable hT.measurable.aemeasurable
  · calc
      _ = ∫ y, f y ∂(μ.map T) :=
        (integral_map hT.measurable.aemeasurable hfmap.aestronglyMeasurable).symm
      _ = _ := by rw [hT.map_eq]

private noncomputable def peak {X : Type*} (T : X → X) (g : X → ℝ)
    (t : ℝ) (n : ℕ) : X → ℝ :=
  Nat.rec (motive := fun _ => X → ℝ) (fun _ => 0)
    (fun _ p x => max 0 (g (T x) + p (T x) - t)) n

private lemma peak_succ {X : Type*} (T : X → X) (g : X → ℝ)
    (t : ℝ) (n : ℕ) (x : X) :
    peak T g t (n + 1) x =
      max 0 (g (T x) + peak T g t n (T x) - t) := by
  rfl

private lemma peak_nonneg {X : Type*} (T : X → X) (g : X → ℝ)
    (t : ℝ) (n : ℕ) (x : X) :
    0 ≤ peak T g t n x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [peak_succ]
    exact le_max_left _ _

private lemma peak_step {X : Type*} (T : X → X) (g : X → ℝ)
    (t : ℝ) (n : ℕ) (x : X) :
    peak T g t n x ≤ peak T g t (n + 1) x := by
  induction n generalizing x with
  | zero => exact peak_nonneg T g t 1 x
  | succ n ih =>
    rw [peak_succ T g t (n + 1) x, peak_succ T g t n x]
    exact max_le_max le_rfl
      (sub_le_sub (add_le_add le_rfl (ih (T x))) le_rfl)

private lemma peak_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : Integrable g μ) (t : ℝ) (n : ℕ) :
    Integrable (peak T g t n) μ := by
  have hz : Integrable (fun _ : X => (0 : ℝ)) μ := integrable_const _
  induction n with
  | zero => exact hz
  | succ n ih =>
    have hi : Integrable (fun y => g y + peak T g t n y) μ := hg.add ih
    have hj : Integrable (fun x => g (T x) + peak T g t n (T x) - t) μ :=
      (shift_integral hT hi).1.sub (integrable_const t)
    change Integrable (fun x => max 0 (g (T x) + peak T g t n (T x) - t)) μ
    first
    | exact hz.sup hj
    | exact hz.max hj
    | have hk := (hj.add hj.norm).const_mul (1 / 2 : ℝ)
      refine hk.congr ?_
      filter_upwards with x
      change (1 / 2 : ℝ) *
          ((g (T x) + peak T g t n (T x) - t) +
            ‖g (T x) + peak T g t n (T x) - t‖) =
        max 0 (g (T x) + peak T g t n (T x) - t)
      rw [Real.norm_eq_abs]
      rcases le_total 0 (g (T x) + peak T g t n (T x) - t) with h | h
      · rw [max_eq_right h, abs_of_nonneg h]
        linarith
      · rw [max_eq_left h, abs_of_nonpos h]
        linarith

private lemma sum_sub_le_peak {X : Type*} (T : X → X) (g : X → ℝ)
    (t : ℝ) (n : ℕ) (x : X) :
    (∑ i ∈ Finset.range n, g (T (T^[i] x))) - (n : ℝ) * t ≤
      peak T g t n x := by
  induction n generalizing x with
  | zero =>
    change (∑ i ∈ Finset.range 0, g (T (T^[i] x))) - (↑(0 : ℕ) : ℝ) * t ≤ 0
    simp
  | succ n ih =>
    rw [peak_succ, Finset.sum_range_succ', Nat.cast_succ, add_mul, one_mul]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    refine le_trans ?_ (le_max_right _ _)
    linarith only [ih (T x)]

private lemma measure_peak_pos_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {g : X → ℝ} (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    μ {x | 0 < peak T g t n x} ≤ ENNReal.ofReal ((∫ x, g x ∂μ) / t) := by
  let F := peak T g t n
  have hF : Integrable F μ := peak_integrable hT hg t n
  have hFm : AEMeasurable F μ := hF.aestronglyMeasurable.aemeasurable
  let f := hFm.mk F
  have hf : Measurable f := hFm.measurable_mk
  have he : F =ᵐ[μ] f := hFm.ae_eq_mk
  let A := {x | 0 < f x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf
  have hsub : μ {x | 0 < F x} ≤ μ A := by
    apply measure_mono_ae
    filter_upwards [he] with x hx
    change 0 < F x → 0 < f x
    intro hp
    exact hp.trans_eq hx
  have hind : Integrable (A.indicator (fun _ : X => t)) μ :=
    (integrable_const t).indicator hA
  have hsum : Integrable (fun y => g y + F y) μ := hg.add hF
  obtain ⟨hs, hi⟩ := shift_integral hT hsum
  have hpoint :
      (fun x => A.indicator (fun _ : X => t) x + F x) ≤ᵐ[μ]
        ((fun y => g y + F y) ∘ T) := by
    filter_upwards [he] with x hx
    change A.indicator (fun _ : X => t) x + F x ≤ g (T x) + F (T x)
    by_cases ha : x ∈ A
    · rw [Set.indicator_of_mem ha]
      have hpos : 0 < F x := by
        rw [hx]
        exact ha
      have hstep : F x ≤ max 0 (g (T x) + F (T x) - t) := by
        have hle := peak_step T g t n x
        rw [peak_succ] at hle
        exact hle
      have hle : F x ≤ g (T x) + F (T x) - t :=
        (le_max_iff.mp hstep).resolve_left (not_le_of_gt hpos)
      linarith only [hle]
    · rw [Set.indicator_of_notMem ha, zero_add]
      have hle : F x ≤ 0 := by
        rw [hx]
        exact le_of_not_gt ha
      exact hle.trans (add_nonneg (hg0 (T x)) (peak_nonneg T g t n (T x)))
  have hineq :
      (∫ x, A.indicator (fun _ : X => t) x + F x ∂μ) ≤
        ∫ x, ((fun y => g y + F y) ∘ T) x ∂μ :=
    integral_mono_ae (hind.add hF) hs hpoint
  rw [integral_add hind hF, hi, integral_add hg hF,
    integral_indicator hA, setIntegral_const, smul_eq_mul] at hineq
  have hb : μ.real A * t ≤ ∫ x, g x ∂μ := by
    linarith only [hineq]
  calc
    μ {x | 0 < peak T g t n x} ≤ μ A := hsub
    _ = ENNReal.ofReal (μ.real A) :=
      (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).mpr hb)

/-- The maximal ergodic inequality for the averages over `1 ≤ n ≤ N`. -/
theorem measure_exists_lt_realAverage_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {g : X → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ x, 0 ≤ g x) {t : ℝ} (ht : 0 < t) :
    μ {x | ∃ N : ℕ, t < realAverage (fun n => g (T^[n] x)) N} ≤
      ENNReal.ofReal ((∫ x, g x ∂μ) / t) := by
  let S : ℕ → Set X := fun n => {x | 0 < peak T g t n x}
  have hm : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n x hx
    exact lt_of_lt_of_le hx (peak_step T g t n x)
  have hsub : {x | ∃ N : ℕ, t < realAverage (fun n => g (T^[n] x)) N} ⊆
      ⋃ n, S n := by
    rintro x ⟨N, hN⟩
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    change 0 < peak T g t N x
    have hN0 : 0 < (N : ℝ) := by
      cases N with
      | zero =>
        have hneg : t < 0 := by simpa [realAverage] using hN
        exact (not_lt_of_ge ht.le hneg).elim
      | succ n => positivity
    rw [realAverage_eq_birkhoffAverage] at hN
    unfold birkhoffAverage birkhoffSum at hN
    rw [smul_eq_mul, mul_comm, ← div_eq_mul_inv, lt_div_iff₀ hN0,
      mul_comm t] at hN
    exact lt_of_lt_of_le (sub_pos.mpr hN) (sum_sub_le_peak T g t N x)
  have hb (n : ℕ) : μ (S n) ≤ ENNReal.ofReal ((∫ x, g x ∂μ) / t) :=
    measure_peak_pos_le hT hg hg0 ht n
  refine (measure_mono hsub).trans ?_
  first
  | rw [hm.measure_iUnion]
    exact iSup_le hb
  | exact le_of_tendsto (tendsto_measure_iUnion_atTop hm) (Eventually.of_forall hb)

private lemma ae_forall_pos_of_measure_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {P : X → ℝ → Prop}
    (hmono : ∀ x a b, a ≤ b → P x a → P x b)
    (h : ∀ ε : ℝ, 0 < ε → μ {x | ¬ P x ε} ≤ ENNReal.ofReal ε) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → P x ε := by
  have hfixed (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ x ∂μ, P x δ := by
    rw [ae_iff]
    let S := {x | ¬ P x δ}
    change μ S = 0
    by_contra hs
    have hfin : μ S ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (h δ hδ) ENNReal.ofReal_lt_top)
    have hpos : 0 < (μ S).toReal := ENNReal.toReal_pos hs hfin
    let ε := min δ ((μ S).toReal / 2)
    have hε : 0 < ε := lt_min hδ (half_pos hpos)
    have hsub : S ⊆ {x | ¬ P x ε} := by
      intro x hx hp
      exact hx (hmono x ε δ (min_le_left _ _) hp)
    have hle : μ S ≤ ENNReal.ofReal ε :=
      (measure_mono hsub).trans (h ε hε)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hε.le] at hreal
    have hlt : ε < (μ S).toReal :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hpos)
    exact (not_lt_of_ge hreal) hlt
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, P x (1 / ((n : ℝ) + 1)) := by
    apply ae_all_iff.mpr
    intro n
    exact hfixed _ (by positivity)
  filter_upwards [hall] with x hx
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact hmono x _ _ hn.le (hx n)

/-- If nonnegative sequences `w x` satisfy, for each `ε > 0` and outside a set of measure at most
`ε`, that their averages are eventually at most `ε`, then the averages tend to zero almost
everywhere. -/
theorem ae_tendsto_realAverage_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w : X → ℕ → ℝ} (hw : ∀ x n, 0 ≤ w x n)
    (h : ∀ ε : ℝ, 0 < ε →
      μ {x | ¬ ∀ᶠ N in atTop, realAverage (w x) N ≤ ε} ≤ ENNReal.ofReal ε) :
    ∀ᵐ x ∂μ, Tendsto (realAverage (w x)) atTop (𝓝 0) := by
  have hgood : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N in atTop, realAverage (w x) N ≤ ε := by
    refine ae_forall_pos_of_measure_le
      (P := fun x ε => ∀ᶠ N in atTop, realAverage (w x) N ≤ ε) ?_ h
    intro x a b hab ha
    exact ha.mono fun _ hN => hN.trans hab
  filter_upwards [hgood] with x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx (ε / 2) (half_pos hε)] with N hN
  have hnn : 0 ≤ realAverage (w x) N := by
    unfold realAverage
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => hw x n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact hN.trans_lt (half_lt_self hε)

private lemma dist_average_le_realAverage (u v : ℕ → ℂ) (N : ℕ) :
    dist (average u N) (average v N) ≤
      realAverage (fun n => ‖u n - v n‖) N := by
  have hc : ‖(N : ℂ)‖ = (N : ℝ) := by simp
  unfold average realAverage
  rw [dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, hc]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- If for each `ε > 0` there are sequences `v x` with convergent averages such that, outside a set
of measure at most `ε`, the averages of `‖u x n - v x n‖` are eventually at most `ε`, then the
averages of `u x` converge almost everywhere. -/
theorem ae_cesaroConverges_of_approx {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℕ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : X → ℕ → ℂ, (∀ᵐ x ∂μ, CesaroConverges (v x)) ∧
      μ {x | ¬ ∀ᶠ N in atTop, realAverage (fun n => ‖u x n - v x n‖) N ≤ ε} ≤ ENNReal.ofReal ε) :
    ∀ᵐ x ∂μ, CesaroConverges (u x) := by
  let P : X → ℝ → Prop := fun x ε =>
    ∃ v : ℕ → ℂ, CesaroConverges v ∧
      ∀ᶠ N in atTop, realAverage (fun n => ‖u x n - v n‖) N ≤ ε
  have hgood : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → P x ε := by
    apply ae_forall_pos_of_measure_le (P := P)
    · rintro x a b hab ⟨v, hv, ha⟩
      exact ⟨v, hv, ha.mono fun _ hN => hN.trans hab⟩
    · intro ε hε
      obtain ⟨v, hv, he⟩ := h ε hε
      refine (measure_mono_ae ?_).trans he
      filter_upwards [hv] with x hx
      intro hbad hgood'
      exact hbad ⟨v x, hx, hgood'⟩
  filter_upwards [hgood] with x hx
  unfold CesaroConverges
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  have hquarter : 0 < δ / 2 / 2 := half_pos (half_pos hδ)
  obtain ⟨v, ⟨L, hL⟩, hv⟩ := hx (δ / 2 / 2) hquarter
  have hclose : ∀ᶠ N in atTop, dist (average (u x) N) L < δ / 2 := by
    filter_upwards [hv, Metric.tendsto_nhds.mp hL (δ / 2 / 2) hquarter] with N hN hLN
    have hu : dist (average (u x) N) (average v N) ≤ δ / 2 / 2 :=
      (dist_average_le_realAverage (u x) v N).trans hN
    calc
      dist (average (u x) N) L ≤
          dist (average (u x) N) (average v N) + dist (average v N) L :=
        dist_triangle _ _ _
      _ < δ / 2 / 2 + δ / 2 / 2 := add_lt_add_of_le_of_lt hu hLN
      _ = δ / 2 := add_halves _
  obtain ⟨M, hM⟩ := eventually_atTop.mp hclose
  refine ⟨M, ?_⟩
  intro m hm n hn
  calc
    dist (average (u x) m) (average (u x) n) ≤
        dist (average (u x) m) L + dist L (average (u x) n) :=
      dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := by
      rw [dist_comm L]
      exact add_lt_add (hM m hm) (hM n hn)
    _ = δ := add_halves _

end PoissonSuspensions
