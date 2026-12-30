-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PoissonLaw
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic

/-!
# Density of the test functions
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PoissonSuspensions

variable {Z Y Ξ H : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The test function
`(z, ω, ξ) ↦ 1_D(z) exp (i ∑_j t_j ω(B_j)) exp (i W(v)(ξ))`. -/
noncomputable def testFunction {ρ : Measure Ξ} (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ) (D : Set Z) {q : ℕ}
    (B : Fin q → Set Y) (t : Fin q → ℝ) (v : H) (x : Z × (Measure Y × Ξ)) : ℂ :=
  D.indicator 1 x.1 *
    (Complex.exp (Complex.I * ((∑ j, t j * (x.2.1 (B j)).toReal : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((W v x.2.2 : ℝ) : ℂ)))

/-- The set of all test functions, where `D` and the `B_j` are measurable and the `B_j` have finite
intensity. -/
def testFunctions (Z : Type*) [MeasurableSpace Z] (lam : Measure Y) {ρ : Measure Ξ}
    (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ) : Set (Z × (Measure Y × Ξ) → ℂ) :=
  {φ | ∃ (D : Set Z) (q : ℕ) (B : Fin q → Set Y) (t : Fin q → ℝ) (v : H), MeasurableSet D ∧
    (∀ j, MeasurableSet (B j) ∧ lam (B j) ≠ ∞) ∧ φ = testFunction W D B t v}

private lemma norm_phase (r : ℝ) :
    ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I r

private lemma measurable_phase {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (hf : Measurable f) :
    Measurable fun x => Complex.exp (Complex.I * (f x : ℂ)) := by
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hf))

theorem measurable_of_mem_testFunctions {lam : Measure Y} {ρ : Measure Ξ}
    {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ} {φ : Z × (Measure Y × Ξ) → ℂ} (hφ : φ ∈ testFunctions Z lam W) :
    Measurable φ ∧ ∀ x, ‖φ x‖ ≤ 1 := by
  obtain ⟨D, q, B, t, v, hD, hB, rfl⟩ := hφ
  constructor
  · have h₁ : Measurable (D.indicator (1 : Z → ℂ)) :=
      measurable_const.indicator hD
    have h₂ : Measurable fun x : Z × (Measure Y × Ξ) =>
        ∑ j, t j * (x.2.1 (B j)).toReal := by
      apply Finset.measurable_sum
      intro j _
      exact measurable_const.mul
        (((Measure.measurable_coe (hB j).1).comp
          (measurable_fst.comp measurable_snd)).ennreal_toReal)
    have h₃ : Measurable fun x : Z × (Measure Y × Ξ) => W v x.2.2 :=
      (Lp.stronglyMeasurable (W v)).measurable.comp
        (measurable_snd.comp measurable_snd)
    exact (h₁.comp measurable_fst).mul
      ((measurable_phase h₂).mul (measurable_phase h₃))
  · intro x
    simp only [testFunction, norm_mul, norm_phase, one_mul, mul_one]
    by_cases hx : x.1 ∈ D
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]

section Approximation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set (X → ℂ)}

private def Multiplies (μ : Measure X) (S : Set (X → ℂ)) (a : X → ℂ) : Prop :=
  ∀ p ∈ S, ∃ q ∈ S, (fun x => a x * p x) =ᵐ[μ] q

private lemma Multiplies.span {a : X → ℂ} (ha : Multiplies μ S a)
    {p : X → ℂ} (hp : p ∈ Submodule.span ℂ S) :
    ∃ q ∈ Submodule.span ℂ S, (fun x => a x * p x) =ᵐ[μ] q := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
      obtain ⟨q, hq, he⟩ := ha p hp
      exact ⟨q, Submodule.subset_span hq, he⟩
  | zero =>
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      filter_upwards with x
      simp
  | add p r hp hr ihp ihr =>
      obtain ⟨q, hq, heq⟩ := ihp
      obtain ⟨s, hs, hes⟩ := ihr
      refine ⟨q + s, Submodule.add_mem _ hq hs, ?_⟩
      filter_upwards [heq, hes] with x hx hy
      simp only [Pi.add_apply, mul_add, hx, hy]
  | smul c p hp ih =>
      obtain ⟨q, hq, heq⟩ := ih
      refine ⟨c • q, Submodule.smul_mem _ c hq, ?_⟩
      filter_upwards [heq] with x hx
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← hx]
      ring

private inductive Built (μ : Measure X) (S : Set (X → ℂ)) : (X → ℂ) → Prop where
  | one : Built μ S (fun _ => 1)
  | step {a f : X → ℂ} (ha : Measurable a) (hb : ∀ x, ‖a x‖ ≤ 1)
      (hm : Multiplies μ S a) (hf : Built μ S f) :
      Built μ S (fun x => a x * f x)
  | add {f g : X → ℂ} (hf : Built μ S f) (hg : Built μ S g) :
      Built μ S (fun x => f x + g x)
  | scale {f : X → ℂ} (hf : Built μ S f) (c : ℂ) :
      Built μ S (fun x => c * f x)
  | lim {u : ℕ → X → ℂ} {f : X → ℂ} (hu : ∀ n, Built μ S (u n))
      (hf : Measurable f) (C : ℝ) (hb : ∀ n x, ‖u n x‖ ≤ C)
      (hb' : ∀ x, ‖f x‖ ≤ C) (hl : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
      Built μ S f

private lemma Built.pointwise {f g : X → ℂ} (hf : Built μ S f)
    (he : ∀ x, f x = g x) : Built μ S g := by
  rwa [← funext he]

private lemma Built.const (μ : Measure X) (S : Set (X → ℂ)) (c : ℂ) :
    Built μ S (fun _ => c) := by
  exact ((Built.one (μ := μ) (S := S)).scale c).pointwise (by simp)

private lemma Built.of_multiplier {a : X → ℂ} (ha : Measurable a)
    (hb : ∀ x, ‖a x‖ ≤ 1) (hm : Multiplies μ S a) : Built μ S a := by
  exact (Built.step ha hb hm Built.one).pointwise (by simp)

private lemma Built.reg {f : X → ℂ} (hf : Built μ S f) :
    Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  induction hf with
  | one =>
      exact ⟨measurable_const, 1, by simp⟩
  | @step a f ha hb hm hf ih =>
      obtain ⟨hfm, C, hC⟩ := ih
      refine ⟨ha.mul hfm, C, fun x => ?_⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb x)).trans (hC x)
  | @add f g hf hg ihf ihg =>
      obtain ⟨hfm, C, hC⟩ := ihf
      obtain ⟨hgm, D, hD⟩ := ihg
      exact ⟨hfm.add hgm, C + D, fun x =>
        (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩
  | @scale f hf c ih =>
      obtain ⟨hfm, C, hC⟩ := ih
      refine ⟨measurable_const.mul hfm, ‖c‖ * C, fun x => ?_⟩
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  | lim hu hf C hb hb' hl ih =>
      exact ⟨hf, C, hb'⟩

private lemma Built.integrable [IsFiniteMeasure μ] {f : X → ℂ} (hf : Built μ S f) :
    Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf.reg
  exact (integrable_const C).mono' hm.aestronglyMeasurable (ae_of_all _ hC)

private lemma Built.mul {f g : X → ℂ} (hf : Built μ S f) (hg : Built μ S g) :
    Built μ S (fun x => f x * g x) := by
  induction hf with
  | one =>
      simpa using hg
  | @step a f ha hb hm hf ih =>
      exact (Built.step ha hb hm ih).pointwise (fun x => (mul_assoc _ _ _).symm)
  | @add f f' hf hf' ih ih' =>
      exact (ih.add ih').pointwise (fun x => (add_mul _ _ _).symm)
  | @scale f hf c ih =>
      exact (ih.scale c).pointwise (fun x => (mul_assoc _ _ _).symm)
  | @lim u f hu hfm C hb hb' hl ih =>
      obtain ⟨hgm, D, hD⟩ := hg.reg
      refine Built.lim (u := fun n x => u n x * g x) ih (hfm.mul hgm)
        (C * D) ?_ ?_ ?_
      · intro n x
        rw [norm_mul]
        exact mul_le_mul (hb n x) (hD x) (norm_nonneg _)
          ((norm_nonneg _).trans (hb n x))
      · intro x
        rw [norm_mul]
        exact mul_le_mul (hb' x) (hD x) (norm_nonneg _)
          ((norm_nonneg _).trans (hb' x))
      · filter_upwards [hl] with x hx
        exact hx.mul tendsto_const_nhds

private lemma Built.sub {f g : X → ℂ} (hf : Built μ S f) (hg : Built μ S g) :
    Built μ S (fun x => f x - g x) := by
  exact (hf.add (hg.scale (-1))).pointwise (by intro x; ring)

private def Approximable (μ : Measure X) (S : Set (X → ℂ)) (f : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ p ∈ Submodule.span ℂ S, Integrable p μ ∧ (∫ x, ‖f x - p x‖ ∂μ) < ε

private lemma integral_error_triangle {f g p : X → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hp : Integrable p μ) :
    (∫ x, ‖f x - p x‖ ∂μ) ≤
      (∫ x, ‖f x - g x‖ ∂μ) + ∫ x, ‖g x - p x‖ ∂μ := by
  refine le_trans ?_ (integral_add (hf.sub hg).norm (hg.sub hp).norm).le
  apply integral_mono (hf.sub hp).norm ((hf.sub hg).norm.add (hg.sub hp).norm)
  intro x
  change ‖f x - p x‖ ≤ ‖f x - g x‖ + ‖g x - p x‖
  simpa only [dist_eq_norm] using dist_triangle (f x) (g x) (p x)

private lemma Built.approximable [IsFiniteMeasure μ]
    (h₁ : ∃ p ∈ S, (fun _ : X => (1 : ℂ)) =ᵐ[μ] p)
    {f : X → ℂ} (hf : Built μ S f) : Approximable μ S f := by
  induction hf with
  | one =>
      intro ε hε
      obtain ⟨p, hp, he⟩ := h₁
      refine ⟨p, Submodule.subset_span hp, (integrable_const (1 : ℂ)).congr he, ?_⟩
      have hz : (fun x => ‖(1 : ℂ) - p x‖) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [he] with x hx
        simp [← hx]
      rwa [integral_congr_ae hz, integral_zero]
  | @step a f ha hb hm hf ih =>
      intro ε hε
      obtain ⟨p, hp, hip, he⟩ := ih ε hε
      obtain ⟨q, hq, heq⟩ := hm.span hp
      have hi : Integrable (fun x => a x * p x) μ := by
        apply hip.norm.mono' (ha.aestronglyMeasurable.mul hip.aestronglyMeasurable)
        filter_upwards with x
        change ‖a x * p x‖ ≤ ‖p x‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
      have hiq : Integrable q μ := hi.congr heq
      refine ⟨q, hq, hiq, lt_of_le_of_lt ?_ he⟩
      apply integral_mono_ae
        (((Built.step ha hb hm hf).integrable).sub hiq).norm
        (hf.integrable.sub hip).norm
      filter_upwards [heq] with x hx
      change ‖a x * f x - q x‖ ≤ ‖f x - p x‖
      rw [← hx, ← mul_sub, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
  | @add f g hf hg ihf ihg =>
      intro ε hε
      obtain ⟨p, hp, hip, hep⟩ := ihf (ε / 2) (by positivity)
      obtain ⟨q, hq, hiq, heq⟩ := ihg (ε / 2) (by positivity)
      refine ⟨p + q, Submodule.add_mem _ hp hq, hip.add hiq, ?_⟩
      calc
        (∫ x, ‖f x + g x - (p + q) x‖ ∂μ) ≤
            (∫ x, ‖f x - p x‖ ∂μ) + ∫ x, ‖g x - q x‖ ∂μ := by
          refine le_trans ?_
            (integral_add (hf.integrable.sub hip).norm (hg.integrable.sub hiq).norm).le
          apply integral_mono ((hf.integrable.add hg.integrable).sub (hip.add hiq)).norm
            ((hf.integrable.sub hip).norm.add (hg.integrable.sub hiq).norm)
          intro x
          change ‖f x + g x - (p x + q x)‖ ≤ ‖f x - p x‖ + ‖g x - q x‖
          rw [show f x + g x - (p x + q x) = (f x - p x) + (g x - q x) by ring]
          exact norm_add_le _ _
        _ < ε := by linarith
  | @scale f hf c ih =>
      intro ε hε
      have hc : 0 < ‖c‖ + 1 := by positivity
      obtain ⟨p, hp, hip, he⟩ := ih (ε / (‖c‖ + 1)) (by positivity)
      refine ⟨c • p, Submodule.smul_mem _ c hp, hip.const_mul c, ?_⟩
      have he' := (lt_div_iff₀ hc).mp he
      have hn : 0 ≤ ∫ x, ‖f x - p x‖ ∂μ :=
        integral_nonneg fun _ => norm_nonneg _
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, integral_const_mul]
      nlinarith
  | @lim u f hu hfm C hb hb' hl ih =>
      intro ε hε
      have hif : Integrable f μ :=
        (integrable_const C).mono' hfm.aestronglyMeasurable (ae_of_all _ hb')
      have hconv : Tendsto (fun n => ∫ x, ‖f x - u n x‖ ∂μ) atTop (𝓝 0) := by
        have ht : Tendsto (fun n => ∫ x, ‖f x - u n x‖ ∂μ)
            atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
          apply tendsto_integral_of_dominated_convergence (fun _ => C + C)
          · intro n
            exact (hif.sub (hu n).integrable).norm.aestronglyMeasurable
          · exact integrable_const _
          · intro n
            filter_upwards with x
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact (norm_sub_le _ _).trans (add_le_add (hb' x) (hb n x))
          · filter_upwards [hl] with x hx
            simpa using (tendsto_const_nhds (x := f x) |>.sub hx).norm
        simpa using ht
      obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))).exists
      obtain ⟨p, hp, hip, he⟩ := ih n (ε / 2) (by positivity)
      refine ⟨p, hp, hip, lt_of_le_of_lt
        (integral_error_triangle hif (hu n).integrable hip) ?_⟩
      change (∫ x, ‖f x - u n x‖ ∂μ) < ε / 2 at hn
      linarith

private lemma indicator_bound (A : Set X) (x : X) :
    ‖A.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
  by_cases hx : x ∈ A <;> simp [hx]

private lemma Built.indicator_compl {A : Set X}
    (hA : Built μ S (A.indicator fun _ => (1 : ℂ))) :
    Built μ S (Aᶜ.indicator fun _ => (1 : ℂ)) := by
  refine (Built.one.sub hA).pointwise ?_
  intro x
  by_cases hx : x ∈ A <;> simp [hx]

private lemma Built.indicator_inter {A B : Set X}
    (hA : Built μ S (A.indicator fun _ => (1 : ℂ)))
    (hB : Built μ S (B.indicator fun _ => (1 : ℂ))) :
    Built μ S ((A ∩ B).indicator fun _ => (1 : ℂ)) := by
  refine (hA.mul hB).pointwise ?_
  intro x
  by_cases hx : x ∈ A <;> by_cases hy : x ∈ B <;> simp [hx, hy]

private lemma Built.indicator_union {A B : Set X}
    (hA : Built μ S (A.indicator fun _ => (1 : ℂ)))
    (hB : Built μ S (B.indicator fun _ => (1 : ℂ))) :
    Built μ S ((A ∪ B).indicator fun _ => (1 : ℂ)) := by
  simpa only [Set.compl_inter, compl_compl] using
    (hA.indicator_compl.indicator_inter hB.indicator_compl).indicator_compl

private lemma Built.indicator_iUnion {A : ℕ → Set X} (hm : ∀ n, MeasurableSet (A n))
    (hA : ∀ n, Built μ S ((A n).indicator fun _ => (1 : ℂ))) :
    Built μ S ((⋃ n, A n).indicator fun _ => (1 : ℂ)) := by
  let U : ℕ → Set X := Nat.rec ∅ (fun n s => s ∪ A n)
  have hU : ∀ n, Built μ S ((U n).indicator fun _ => (1 : ℂ)) := by
    intro n
    induction n with
    | zero =>
        simpa [U] using Built.const μ S 0
    | succ n ih =>
        exact ih.indicator_union (hA n)
  have hmono : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n
    exact Set.subset_union_left
  have hsub : ∀ n, U n ⊆ ⋃ i, A i := by
    intro n
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
        exact Set.union_subset ih (Set.subset_iUnion A n)
  refine Built.lim (u := fun n => (U n).indicator fun _ => (1 : ℂ))
    hU (measurable_const.indicator (MeasurableSet.iUnion hm)) 1
    (fun n => indicator_bound _) (indicator_bound _) ?_
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  by_cases hx : x ∈ ⋃ n, A n
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    have hxn : x ∈ U (n + 1) := Or.inr hn
    filter_upwards [eventually_ge_atTop (n + 1)] with k hk
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hmono hk hxn)]
  · filter_upwards with k
    have hk : x ∉ U k := fun h => hx (hsub k h)
    simp [hx, hk]

private def builtSpace (μ : Measure X) (S : Set (X → ℂ)) : MeasurableSpace X where
  MeasurableSet' A :=
    MeasurableSet A ∧ Built μ S (A.indicator fun _ => (1 : ℂ))
  measurableSet_empty := by
    refine ⟨MeasurableSet.empty, ?_⟩
    simpa using Built.const μ S 0
  measurableSet_compl := by
    intro A hA
    exact ⟨hA.1.compl, hA.2.indicator_compl⟩
  measurableSet_iUnion := by
    intro A hA
    exact ⟨MeasurableSet.iUnion (fun n => (hA n).1),
      Built.indicator_iUnion (fun n => (hA n).1) (fun n => (hA n).2)⟩

private lemma builtSpace_ae {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet[builtSpace μ S] B) (he : A =ᵐ[μ] B) :
    MeasurableSet[builtSpace μ S] A := by
  change MeasurableSet B ∧ Built μ S (B.indicator fun _ => (1 : ℂ)) at hB
  refine ⟨hA, Built.lim (u := fun _ => B.indicator fun _ => (1 : ℂ))
    (fun _ => hB.2) (measurable_const.indicator hA) 1
    (fun _ => indicator_bound _) (indicator_bound _) ?_⟩
  filter_upwards [he] with x hx
  have hiff : x ∈ A ↔ x ∈ B := hx
  by_cases hxA : x ∈ A
  · simp [hxA, hiff.mp hxA, tendsto_const_nhds]
  · have hxB : x ∉ B := fun h => hxA (hiff.mpr h)
    simp [hxA, hxB, tendsto_const_nhds]

private lemma measurable_builtSpace_ae {E : Type*} [MeasurableSpace E]
    {f g : X → E} (hf : Measurable f) (hg : Measurable[builtSpace μ S, inferInstance] g)
    (he : f =ᵐ[μ] g) : Measurable[builtSpace μ S, inferInstance] f := by
  intro A hA
  refine builtSpace_ae (hf hA) (hg hA) ?_
  filter_upwards [he] with x hx
  simp [Set.mem_preimage, hx]

private noncomputable def boost (x : ℝ) : ℝ := (3 * x - x * x * x) / 2

private noncomputable def boostIter (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => boost (boostIter a n)

private lemma boost_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ boost x ∧ boost x ≤ 1 := by
  unfold boost
  constructor
  · have h : 0 ≤ x * (1 - x * x) :=
      mul_nonneg hx (by nlinarith)
    nlinarith
  · have h : 0 ≤ (1 - x) ^ 2 * (x + 2) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith

private lemma boostIter_pos {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (∀ n, |boostIter a n| ≤ 1) ∧
      Tendsto (boostIter a) atTop (𝓝 1) := by
  have hb : ∀ n, a ≤ boostIter a n ∧ boostIter a n ≤ 1 := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, ha'⟩
    | succ n ih =>
        have h := boost_bounds (ha.le.trans ih.1) ih.2
        exact ⟨ih.1.trans h.1, h.2⟩
  have hm : Monotone (boostIter a) := by
    apply monotone_nat_of_le_succ
    intro n
    exact (boost_bounds (ha.le.trans (hb n).1) (hb n).2).1
  have hbd : BddAbove (Set.range (boostIter a)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hb n).2
  let L := ⨆ n, boostIter a n
  have ht : Tendsto (boostIter a) atTop (𝓝 L) :=
    tendsto_atTop_ciSup hm hbd
  have hL : 0 < L := by
    exact ha.trans_le ((hb 0).1.trans (le_ciSup hbd 0))
  have hcont : Continuous boost := by
    unfold boost
    fun_prop
  have ht' : Tendsto (fun n => boostIter a (n + 1)) atTop (𝓝 L) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have he : L = boost L := tendsto_nhds_unique ht' (hcont.continuousAt.tendsto.comp ht)
  have hL1 : L = 1 := by
    unfold boost at he
    have hz : L * (L - 1) * (L + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · linarith
    · linarith
  constructor
  · intro n
    rw [abs_of_nonneg (ha.le.trans (hb n).1)]
    exact (hb n).2
  · rwa [← hL1]

private lemma boostIter_neg (a : ℝ) (n : ℕ) :
    boostIter (-a) n = -boostIter a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [boostIter, ih, boost]
      ring

private noncomputable def thresholdSign (a : ℝ) : ℝ :=
  if 0 < a then 1 else if a < 0 then -1 else 0

private lemma boostIter_spec {a : ℝ} (ha : |a| ≤ 1) :
    (∀ n, |boostIter a n| ≤ 1) ∧
      Tendsto (boostIter a) atTop (𝓝 (thresholdSign a)) := by
  rcases lt_trichotomy a 0 with h | h | h
  · have hp := boostIter_pos (neg_pos.mpr h) (by
      have := (abs_le.mp ha).1
      linarith)
    constructor
    · intro n
      simpa [boostIter_neg] using hp.1 n
    · have ht := hp.2.neg
      simpa [boostIter_neg, thresholdSign, h, not_lt.mpr h.le] using ht
  · subst a
    have hz : ∀ n, boostIter 0 n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [boostIter, ih, boost]
    constructor
    · simp [hz]
    · have he : boostIter 0 = (fun _ : ℕ => (0 : ℝ)) := funext hz
      rw [he, show thresholdSign 0 = 0 by simp [thresholdSign]]
      exact tendsto_const_nhds
  · simpa [thresholdSign, h] using boostIter_pos h (abs_le.mp ha).2

private lemma Built.positive {f : X → ℝ} (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) (hf : Built μ S (fun x => (f x : ℂ))) :
    Built μ S ({x | 0 < f x}.indicator fun _ => (1 : ℂ)) := by
  have hi : ∀ n, Built μ S (fun x => (boostIter (f x) n : ℂ)) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
        refine (((ih.scale 3).sub ((ih.mul ih).mul ih)).scale
          (2 : ℂ)⁻¹).pointwise ?_
        intro x
        simp only [boostIter, boost]
        push_cast
        ring
  have hsm : Measurable fun x => thresholdSign (f x) := by
    unfold thresholdSign
    exact Measurable.ite (measurableSet_lt measurable_const hm) measurable_const
      (Measurable.ite (measurableSet_lt hm measurable_const) measurable_const measurable_const)
  have hs : Built μ S (fun x => (thresholdSign (f x) : ℂ)) := by
    refine Built.lim (u := fun n x => (boostIter (f x) n : ℂ)) hi
      (Complex.continuous_ofReal.measurable.comp hsm) 1 ?_ ?_ ?_
    · intro n x
      simpa using (boostIter_spec (hb x)).1 n
    · intro x
      unfold thresholdSign
      split_ifs <;> norm_num
    · filter_upwards with x
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp (boostIter_spec (hb x)).2
  refine ((hs.mul (hs.add Built.one)).scale (2 : ℂ)⁻¹).pointwise ?_
  intro x
  by_cases hx : 0 < f x
  · norm_num [thresholdSign, hx]
  · by_cases hy : f x < 0
    · norm_num [thresholdSign, hx, hy]
    · norm_num [thresholdSign, hx, hy]

private lemma measurable_built_real {f : X → ℝ} (hm : Measurable f)
    (hf : Built μ S (fun x => (f x : ℂ))) :
    Measurable[builtSpace μ S, inferInstance] f := by
  obtain ⟨C, hC⟩ := hf.reg.2
  apply measurable_of_Ioi
  intro r
  let D := |C| + |r| + 1
  have hD : 0 < D := by unfold D; positivity
  let u : X → ℝ := fun x => (f x - r) / D
  have hu : Measurable u := (hm.sub measurable_const).div_const D
  have hub : ∀ x, |u x| ≤ 1 := by
    intro x
    have hx : |f x| ≤ C := by simpa using hC x
    unfold u
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, one_mul]
    exact (abs_sub _ _).trans (by unfold D; linarith [le_abs_self C])
  have hubuilt : Built μ S (fun x => (u x : ℂ)) := by
    refine ((hf.sub (Built.const μ S (r : ℂ))).scale (↑D : ℂ)⁻¹).pointwise ?_
    intro x
    unfold u
    push_cast
    ring
  have he : f ⁻¹' Set.Ioi r = {x | 0 < u x} := by
    ext x
    simp [u, lt_div_iff₀ hD, sub_pos]
  refine ⟨hm measurableSet_Ioi, ?_⟩
  rw [he]
  exact Built.positive hu hub hubuilt

private lemma measurable_built_phases {f : X → ℝ} (hm : Measurable f)
    (hf : ∀ t : ℝ, Built μ S
      (fun x => Complex.exp (Complex.I * ((t * f x : ℝ) : ℂ)))) :
    Measurable[builtSpace μ S, inferInstance] f := by
  have hsin (t : ℝ) :
      Measurable[builtSpace μ S, inferInstance] (fun x => Real.sin (t * f x)) := by
    apply measurable_built_real (f := fun x => Real.sin (t * f x))
      (Real.continuous_sin.measurable.comp (measurable_const.mul hm))
    refine (((hf t).sub (hf (-t))).scale (2 * Complex.I)⁻¹).pointwise ?_
    intro x
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [neg_mul, Complex.ofReal_neg, mul_neg, mul_comm Complex.I,
      ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  let r : ℕ → ℝ := fun n => (n : ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝[≠] 0) := by
    exact (tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mono_right (nhdsGT_le_nhdsNE 0)
  have hlim : Tendsto (fun n : ℕ => fun x => (r n)⁻¹ * Real.sin (r n * f x))
      atTop (𝓝 f) := by
    apply tendsto_pi_nhds.mpr
    intro x
    have hd := (Real.hasDerivAt_sin ((0 : ℝ) * f x)).comp 0
      ((hasDerivAt_id' (0 : ℝ)).mul_const (f x))
    have ht : Tendsto (fun t : ℝ => t⁻¹ * Real.sin (t * f x))
        (𝓝[≠] 0) (𝓝 (f x)) := by
      simpa [Function.comp_def, smul_eq_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hd)
    exact ht.comp hr
  let : MeasurableSpace X := builtSpace μ S
  refine measurable_of_tendsto_metrizable
    (f := fun n : ℕ => fun x => (r n)⁻¹ * Real.sin (r n * f x)) ?_ hlim
  intro n
  exact measurable_const.mul (hsin (r n))

private lemma binary_approx (μ : Measure X) (S : Set (X → ℂ)) (n : ℕ)
    {f : X → ℝ} (hm : Measurable[builtSpace μ S, inferInstance] f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    ∃ u : X → ℝ, Built μ S (fun x => (u x : ℂ)) ∧
      ∀ x, |f x - u x| ≤ C * (1 / 2 : ℝ) ^ n := by
  induction n generalizing f C with
  | zero =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simpa using Built.const μ S 0
      · simpa using hb
  | succ n ih =>
      let A := {x | 0 < f x}
      have hA : MeasurableSet[builtSpace μ S] A :=
        measurableSet_lt measurable_const hm
      have hAi : Built μ S (A.indicator fun _ => (1 : ℂ)) := hA.2
      let k : X → ℝ := fun x => C * A.indicator (fun _ => (1 : ℝ)) x - C / 2
      have hkm : Measurable[builtSpace μ S, inferInstance] k :=
        (measurable_const.mul (measurable_const.indicator hA)).sub measurable_const
      have hki : Built μ S (fun x => (k x : ℂ)) := by
        refine ((hAi.scale (C : ℂ)).sub
          (Built.const μ S ((C / 2 : ℝ) : ℂ))).pointwise ?_
        intro x
        by_cases hx : x ∈ A <;> simp [k, hx]
      have hres : ∀ x, |f x - k x| ≤ C / 2 := by
        intro x
        have hx := abs_le.mp (hb x)
        by_cases he : 0 < f x
        · simp only [k, Set.indicator_of_mem (show x ∈ A from he), mul_one]
          rw [abs_le]
          constructor <;> linarith
        · simp only [k, Set.indicator_of_notMem (show x ∉ A from he), mul_zero]
          rw [abs_le]
          constructor <;> linarith
      obtain ⟨u, hu, herror⟩ := ih (hm.sub hkm) (by positivity : 0 ≤ C / 2) hres
      refine ⟨fun x => k x + u x, ?_, ?_⟩
      · simpa only [Complex.ofReal_add] using hki.add hu
      · intro x
        rw [show f x - (k x + u x) = f x - k x - u x by ring, pow_succ]
        convert herror x using 1
        ring

private lemma built_of_measurable_real {f : X → ℝ} (hf : Measurable f)
    (hm : Measurable[builtSpace μ S, inferInstance] f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    Built μ S (fun x => (f x : ℂ)) := by
  choose u hu he using fun n => binary_approx μ S n hm hC hb
  have hpow : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 :=
    fun n => pow_le_one₀ (by norm_num) (by norm_num)
  refine Built.lim (u := fun n x => (u n x : ℂ)) hu
    (Complex.continuous_ofReal.measurable.comp hf) (C + C) ?_ ?_ ?_
  · intro n x
    have hx := he n x
    have hx' := mul_le_mul_of_nonneg_left (hpow n) hC
    have h := abs_sub (f x) (f x - u n x)
    rw [sub_sub_cancel] at h
    simpa using h.trans (show |f x| + |f x - u n x| ≤ C + C from
      add_le_add (hb x) (by linarith))
  · intro x
    simpa using (hb x).trans (show C ≤ C + C by linarith)
  · filter_upwards with x
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    have ht : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun n => dist_nonneg) _ ht
    intro n
    rw [Real.dist_eq, abs_sub_comm]
    exact he n x

private lemma built_of_measurable_complex
    (hid : Measurable[builtSpace μ S, inferInstance] (fun x : X => x))
    {f : X → ℂ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Built μ S f := by
  obtain ⟨C, hC⟩ := hb
  have hr : Measurable fun x => (f x).re := Complex.continuous_re.measurable.comp hf
  have hi : Measurable fun x => (f x).im := Complex.continuous_im.measurable.comp hf
  have hbr := built_of_measurable_real hr (hr.comp hid) (abs_nonneg C)
    (fun x => (Complex.abs_re_le_norm (f x)).trans ((hC x).trans (le_abs_self C)))
  have hbi := built_of_measurable_real hi (hi.comp hid) (abs_nonneg C)
    (fun x => (Complex.abs_im_le_norm (f x)).trans ((hC x).trans (le_abs_self C)))
  refine (hbr.add (hbi.scale Complex.I)).pointwise ?_
  intro x
  rw [mul_comm Complex.I, Complex.re_add_im]

end Approximation

section Coordinates

private lemma ae_second {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (α : Measure A) {β : Measure B} [SFinite β] {p : B → Prop}
    (h : ∀ᵐ y ∂β, p y) : ∀ᵐ x ∂(α.prod β), p x.2 := by
  rw [ae_iff] at h ⊢
  rw [show {x : A × B | ¬p x.2} = Set.univ ×ˢ {y | ¬p y} by ext x; simp,
    Measure.prod_prod, h, mul_zero]

private lemma ae_first {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {α : Measure A} (β : Measure B) [SFinite β] {p : A → Prop}
    (h : ∀ᵐ y ∂α, p y) : ∀ᵐ x ∂(α.prod β), p x.1 := by
  rw [ae_iff] at h ⊢
  rw [show {x : A × B | ¬p x.1} = {y | ¬p y} ×ˢ Set.univ by ext x; simp,
    Measure.prod_prod, h, zero_mul]

private lemma poisson_count_finite {lam : Measure Y} [SigmaFinite lam]
    {P : Measure (Measure Y)} (hP : IsPoissonLaw lam P)
    {A : Set Y} (hA : MeasurableSet A) (hfin : lam A ≠ ∞) :
    ∀ᵐ ω ∂P, ω A < ∞ := by
  obtain ⟨Ω, mΩ, P₀, η, hη⟩ :=
    StatLean.TimeSeries.PointProcess.exists_isPoissonProcess lam
  have he := hP.eq (isPoissonLaw_map hη)
  rw [he]
  have hm : MeasurableSet {ω : Measure Y | ω A < ∞} :=
    measurableSet_lt (Measure.measurable_coe hA) measurable_const
  rw [ae_map_iff hη.measurable.aemeasurable hm]
  exact hη.ae_apply_lt_top hA hfin

variable {ν : Measure Z} {lam : Measure Y} {P : Measure (Measure Y)}
  {ρ : Measure Ξ} {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ}

private lemma test_one_ae [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] :
    ∃ p ∈ testFunctions Z lam W,
      (fun _ : Z × (Measure Y × Ξ) => (1 : ℂ)) =ᵐ[ν.prod (P.prod ρ)] p := by
  let B : Fin 0 → Set Y := Fin.elim0
  let t : Fin 0 → ℝ := Fin.elim0
  refine ⟨testFunction W Set.univ B t 0,
    ⟨Set.univ, 0, B, t, 0, MeasurableSet.univ, fun j => Fin.elim0 j, rfl⟩, ?_⟩
  have hz : ∀ᵐ ξ ∂ρ, W 0 ξ = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [ae_second ν (ae_second P hz)] with x hx
  simp [testFunction, hx]

private lemma base_multiplier (D : Set Z) (hD : MeasurableSet D) :
    Multiplies (ν.prod (P.prod ρ)) (testFunctions Z lam W)
      (fun x : Z × (Measure Y × Ξ) => D.indicator (fun _ => (1 : ℂ)) x.1) := by
  rintro p ⟨E, q, B, t, v, hE, hB, rfl⟩
  refine ⟨testFunction W (D ∩ E) B t v,
    ⟨D ∩ E, q, B, t, v, hD.inter hE, hB, rfl⟩, ?_⟩
  filter_upwards with x
  by_cases hx : x.1 ∈ D <;> by_cases hy : x.1 ∈ E <;>
    simp [testFunction, hx, hy]

private lemma count_multiplier (A : Set Y) (hA : MeasurableSet A)
    (hfin : lam A ≠ ∞) (r : ℝ) :
    Multiplies (ν.prod (P.prod ρ)) (testFunctions Z lam W)
      (fun x : Z × (Measure Y × Ξ) =>
        Complex.exp (Complex.I * ((r * (x.2.1 A).toReal : ℝ) : ℂ))) := by
  rintro p ⟨D, q, B, t, v, hD, hB, rfl⟩
  let B' : Fin (q + 1) → Set Y := Fin.cons A B
  let t' : Fin (q + 1) → ℝ := Fin.cons r t
  have hB' : ∀ j, MeasurableSet (B' j) ∧ lam (B' j) ≠ ∞ := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [B'] using And.intro hA hfin
    · simpa [B'] using hB i
  refine ⟨testFunction W D B' t' v,
    ⟨D, q + 1, B', t', v, hD, hB', rfl⟩, ?_⟩
  filter_upwards with x
  have he : (∑ j, t' j * (x.2.1 (B' j)).toReal) =
      r * (x.2.1 A).toReal + ∑ j, t j * (x.2.1 (B j)).toReal := by
    rw [Fin.sum_univ_succ]
    simp [t', B']
  simp only [testFunction, he, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private lemma field_multiplier [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    (w : H) (r : ℝ) :
    Multiplies (ν.prod (P.prod ρ)) (testFunctions Z lam W)
      (fun x : Z × (Measure Y × Ξ) =>
        Complex.exp (Complex.I * ((r * W w x.2.2 : ℝ) : ℂ))) := by
  rintro p ⟨D, q, B, t, v, hD, hB, rfl⟩
  refine ⟨testFunction W D B t (r • w + v),
    ⟨D, q, B, t, r • w + v, hD, hB, rfl⟩, ?_⟩
  have he : ∀ᵐ ξ ∂ρ, W (r • w + v) ξ = r * W w ξ + W v ξ := by
    rw [map_add, map_smul]
    filter_upwards [Lp.coeFn_add (r • W w) (W v), Lp.coeFn_smul r (W w)]
      with ξ hξ hξ'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hξ hξ'
    rw [hξ, hξ']
  filter_upwards [ae_second ν (ae_second P he)] with x hx
  simp only [testFunction, hx, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private lemma measurable_base_built :
    Measurable[builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W), inferInstance]
      (fun x : Z × (Measure Y × Ξ) => x.1) := by
  intro D hD
  have hm : Measurable (D.indicator (fun _ => (1 : ℂ))) :=
    measurable_const.indicator hD
  have hb := Built.of_multiplier (hm.comp
      (measurable_fst : Measurable (fun x : Z × (Measure Y × Ξ) => x.1)))
    (fun x => indicator_bound D x.1)
    (base_multiplier (ν := ν) (P := P) (lam := lam) (W := W) D hD)
  refine ⟨measurable_fst hD, hb.pointwise ?_⟩
  intro x
  by_cases hx : x.1 ∈ D <;> simp [Function.comp_def, hx]

private lemma measurable_count_built [SigmaFinite lam] [IsProbabilityMeasure ρ]
    (hP : IsPoissonLaw lam P) (A : Set Y) (hA : MeasurableSet A)
    (hfin : lam A ≠ ∞) :
    Measurable[builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W), inferInstance]
      (fun x : Z × (Measure Y × Ξ) => x.2.1 A) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hm : Measurable fun x : Z × (Measure Y × Ξ) => x.2.1 A :=
    (Measure.measurable_coe hA).comp (measurable_fst.comp measurable_snd)
  have hr : Measurable[builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W), inferInstance]
      (fun x : Z × (Measure Y × Ξ) => (x.2.1 A).toReal) := by
    apply measurable_built_phases hm.ennreal_toReal
    intro r
    exact Built.of_multiplier
      (measurable_phase (measurable_const.mul hm.ennreal_toReal))
      (fun x => (norm_phase _).le)
      (count_multiplier A hA hfin r)
  apply measurable_builtSpace_ae hm hr.ennreal_ofReal
  filter_upwards [ae_second ν (ae_first ρ (poisson_count_finite hP hA hfin))] with x hx
  exact (ENNReal.ofReal_toReal hx.ne).symm

private lemma measurable_configuration_built [SigmaFinite lam] [IsProbabilityMeasure ρ]
    (hP : IsPoissonLaw lam P) :
    Measurable[builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W), inferInstance]
      (fun x : Z × (Measure Y × Ξ) => x.2.1) := by
  let m := builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W)
  have heval (A : Set Y) (hA : MeasurableSet A) :
      Measurable[m, inferInstance] (fun x : Z × (Measure Y × Ξ) => x.2.1 A) := by
    let B : ℕ → Set Y := fun n => A ∩ spanningSets lam n
    have hB : ∀ n, MeasurableSet (B n) :=
      fun n => hA.inter (measurableSet_spanningSets lam n)
    have hfin : ∀ n, lam (B n) ≠ ∞ := by
      intro n
      exact ((measure_mono (Set.inter_subset_right : B n ⊆ spanningSets lam n)).trans_lt
        (measure_spanningSets_lt_top lam n)).ne
    have hmono : Monotone B := by
      intro i j hij y hy
      exact ⟨hy.1, monotone_spanningSets lam hij hy.2⟩
    have hcov : (⋃ n, B n) = A := by
      simp only [B, ← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    have he : (fun x : Z × (Measure Y × Ξ) => x.2.1 A) =
        fun x => ⨆ n, x.2.1 (B n) := by
      funext x
      rw [← hmono.measure_iUnion, hcov]
    rw [he]
    exact Measurable.iSup (fun n =>
      measurable_count_built (ν := ν) (W := W) hP (B n) (hB n) (hfin n))
  apply Measure.measurable_of_measurable_coe
  exact heval

private lemma measurable_field_built [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    (hW : IsIsonormalField ρ W) :
    Measurable[builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W), inferInstance]
      (fun x : Z × (Measure Y × Ξ) => x.2.2) := by
  let π : Z × (Measure Y × Ξ) → Ξ := fun x => x.2.2
  have hπ : Measurable π := measurable_snd.comp measurable_snd
  have hv (v : H) :
      Measurable[builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W), inferInstance]
        (fun x => W v (π x)) := by
    have hm : Measurable fun x => W v (π x) :=
      (Lp.stronglyMeasurable (W v)).measurable.comp hπ
    apply measurable_built_phases hm
    intro r
    exact Built.of_multiplier (measurable_phase (measurable_const.mul hm))
      (fun x => (norm_phase _).le) (field_multiplier v r)
  have hle : (⨆ v : H, MeasurableSpace.comap (W v) inferInstance) ≤
      MeasurableSpace.map π
        (builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W)) := by
    refine iSup_le fun v => ?_
    intro A hA
    obtain ⟨B, hB, rfl⟩ := hA
    exact hv v hB
  intro A hA
  obtain ⟨B, hB, he⟩ := hW.generates A hA
  have hpre : MeasurableSet[builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W)]
      (π ⁻¹' B) := hle B hB
  refine builtSpace_ae (hπ hA) hpre ?_
  filter_upwards [ae_second ν (ae_second P he)] with x hx
  exact hx

private lemma measurable_all_built [SigmaFinite lam] [IsProbabilityMeasure ρ]
    (hP : IsPoissonLaw lam P) (hW : IsIsonormalField ρ W) :
    Measurable[builtSpace (ν.prod (P.prod ρ)) (testFunctions Z lam W), inferInstance]
      (fun x : Z × (Measure Y × Ξ) => x) := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hz := measurable_base_built (ν := ν) (P := P) (lam := lam) (W := W)
  have hω := measurable_configuration_built (ν := ν) (W := W) hP
  have hξ := measurable_field_built (ν := ν) (P := P) (lam := lam) hW
  exact hz.prodMk (hω.prodMk hξ)

end Coordinates

/-- The linear span of the test functions approximates every bounded measurable function in
`L¹`. -/
theorem exists_mem_span_testFunctions {ν : Measure Z} [IsProbabilityMeasure ν] {lam : Measure Y}
    [SigmaFinite lam] {P : Measure (Measure Y)} (hP : IsPoissonLaw lam P) {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ} (hW : IsIsonormalField ρ W)
    {g : Z × (Measure Y × Ξ) → ℂ} (hg : Measurable g) (hb : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g' ∈ Submodule.span ℂ (testFunctions Z lam W),
      ∫⁻ x, ‖g x - g' x‖ₑ ∂(ν.prod (P.prod ρ)) ≤ ENNReal.ofReal ε := by
  let : IsProbabilityMeasure P := hP.isProbabilityMeasure
  let μ := ν.prod (P.prod ρ)
  let S := testFunctions Z lam W
  have hbuilt : Built μ S g :=
    built_of_measurable_complex (measurable_all_built (ν := ν) hP hW) hg hb
  have h₁ : ∃ p ∈ S, (fun _ : Z × (Measure Y × Ξ) => (1 : ℂ)) =ᵐ[μ] p :=
    test_one_ae
  obtain ⟨g', hg', hi, he⟩ := hbuilt.approximable h₁ ε hε
  refine ⟨g', hg', ?_⟩
  have hint : Integrable (fun x => ‖g x - g' x‖) μ :=
    (hbuilt.integrable.sub hi).norm
  have hnorm : ENNReal.ofReal (∫ x, ‖g x - g' x‖ ∂μ) =
      ∫⁻ x, ‖g x - g' x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => norm_nonneg _)]
    apply lintegral_congr
    intro x
    simp
  exact hnorm.symm.le.trans (ENNReal.ofReal_le_ofReal he.le)

end PoissonSuspensions
