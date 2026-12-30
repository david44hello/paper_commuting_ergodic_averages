-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GaussianCocycles.Defs
public import GaussianCocycles.Infra.Birkhoff
public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ergodic, maximal, conditional-expectation, and base-enlargement tools

Provides:
1. `measurePreserving_skew`: measure preservation for skew products `(z, x) ↦ (R z, τ z x)` and
   their iterates / relative products.
2. `birkhoff_ae_Icc`: Birkhoff's pointwise ergodic theorem indexed over `Finset.Icc 1 N`.
3. `maximal_ergodic_L2`: strong `L²` maximal ergodic inequality derived from Mathlib's weak `(1,1)`
   maximal ergodic theorem (`Mathlib.Dynamics.BirkhoffSum.Maximal`).
4. `condExp_ae_tendsto_of_bdd_ae_tendsto`: conditional dominated convergence for uniformly bounded
   a.e.-convergent complex sequences via decreasing tail suprema.
5. `weightedAvg_one_slot_L1_approx`: one-slot `L¹` approximation for weighted multiple ergodic
   averages via Birkhoff and limiting tail oscillation.
6. Base-enlargement preservation of `IsAffineThm1`, `IsAffineCor5`, `IsAffineThm6`, `IsAffineThm7`,
   `IsAffineCor8`, and torsion-free finite-rank dual of the `d`-torus `Fin d → CircleT`.
-/

@[expose] public section

namespace GaussianCocycles

open MeasureTheory Filter Topology Complex

/-! ## Skew-product measure preservation -/

/-- A measurable skew product `(z, x) ↦ (R z, τ z x)` preserves `ν.prod m` whenever `R` preserves
`ν` and every fiber map `τ z` preserves `m`. -/
theorem measurePreserving_skew
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {ν : Measure Z} {m : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure m]
    {R : Z → Z} {τ : Z → X → X}
    (hR : MeasurePreserving R ν ν)
    (hτ_meas : Measurable (fun p : Z × X => τ p.1 p.2))
    (hτ_mp : ∀ z : Z, MeasurePreserving (τ z) m m) :
    MeasurePreserving (fun p : Z × X => (R p.1, τ p.1 p.2)) (ν.prod m) (ν.prod m) := by
  classical
  have hmeas : Measurable (fun p : Z × X => (R p.1, τ p.1 p.2)) :=
    (hR.measurable.comp measurable_fst).prodMk hτ_meas
  refine ⟨hmeas, ?_⟩
  haveI : IsFiniteMeasure ((ν.prod m).map (fun p : Z × X => (R p.1, τ p.1 p.2))) :=
    Measure.isFiniteMeasure_map _ _
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hmeas (hs.prod ht)]
  rw [Measure.prod_apply (hmeas (hs.prod ht))]
  have hfiber : ∀ z : Z,
      m (Prod.mk z ⁻¹' ((fun p : Z × X => (R p.1, τ p.1 p.2)) ⁻¹' (s ×ˢ t))) =
        (R ⁻¹' s).indicator (fun _ => m t) z := by
    intro z
    by_cases hz : R z ∈ s
    · rw [Set.indicator_of_mem (show z ∈ R ⁻¹' s from hz)]
      have hset : Prod.mk z ⁻¹' ((fun p : Z × X => (R p.1, τ p.1 p.2)) ⁻¹' (s ×ˢ t)) =
          τ z ⁻¹' t := by
        ext x
        simp [hz]
      rw [hset, (hτ_mp z).measure_preimage ht.nullMeasurableSet]
    · rw [Set.indicator_of_notMem (show z ∉ R ⁻¹' s from hz)]
      have hset : Prod.mk z ⁻¹' ((fun p : Z × X => (R p.1, τ p.1 p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext x
        simp [hz]
      rw [hset, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator (hR.measurable hs), setLIntegral_const,
    hR.measure_preimage hs.nullMeasurableSet, mul_comm]

/-- Each Gaussian skew-product map `F.T i` preserves `ν.prod ρ`. -/
theorem GaussianCocycleFamily.measurePreserving_T
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {GF : IsonormalGaussianField H Ω ρ} {k : ℕ}
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) (i : Fin k) :
    MeasurePreserving (F.T i) (ν.prod ρ) (ν.prod ρ) :=
  measurePreserving_skew hR (F.measurable_τ i) (F.mp_τ i)

/-- Every continuous group automorphism of a compact metrizable topological group preserves
normalized Haar measure. -/
theorem measurePreserving_continuousMulEquiv_haar
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m]
    (A : G ≃ₜ* G) :
    MeasurePreserving A m m := by
  have hA : Measurable A := A.continuous.measurable
  refine ⟨hA, ?_⟩
  haveI : IsProbabilityMeasure (m.map A) := ⟨by
    rw [Measure.map_apply hA MeasurableSet.univ]
    simp⟩
  haveI : Measure.IsMulLeftInvariant (m.map A) := by
    constructor
    intro g
    have hg : Measurable (fun x : G => g * x) :=
      (continuous_const.mul continuous_id).measurable
    have hg' : Measurable (fun x : G => A.symm g * x) :=
      (continuous_const.mul continuous_id).measurable
    have he : (fun x : G => g * x) ∘ A = A ∘ (fun x : G => A.symm g * x) := by
      funext x
      simp [Function.comp_def, map_mul]
    rw [Measure.map_map hg hA, he, ← Measure.map_map hA hg',
      (measurePreserving_mul_left m (A.symm g)).map_eq]
  haveI : Measure.IsOpenPosMeasure (m.map A) := by
    constructor
    intro U hU hne
    rw [Measure.map_apply hA hU.measurableSet]
    have hpre_open : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
    have hpre_ne : (A ⁻¹' U).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      exact ⟨A.symm y, by simpa using hy⟩
    exact hpre_open.measure_ne_zero m hpre_ne
  haveI : Measure.IsHaarMeasure (m.map A) := {}
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (m.map A) m

/-- Every continuous additive automorphism of a compact metrizable additive group preserves
normalized Haar measure. -/
theorem measurePreserving_continuousAddEquiv_haar
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m]
    (A : G ≃ₜ+ G) :
    MeasurePreserving A m m := by
  have hA : Measurable A := A.continuous.measurable
  refine ⟨hA, ?_⟩
  haveI : IsProbabilityMeasure (m.map A) := ⟨by
    rw [Measure.map_apply hA MeasurableSet.univ]
    simp⟩
  haveI : Measure.IsAddLeftInvariant (m.map A) := by
    constructor
    intro g
    have hg : Measurable (fun x : G => g + x) :=
      (continuous_const.add continuous_id).measurable
    have hg' : Measurable (fun x : G => A.symm g + x) :=
      (continuous_const.add continuous_id).measurable
    have he : (fun x : G => g + x) ∘ A = A ∘ (fun x : G => A.symm g + x) := by
      funext x
      simp [Function.comp_def, map_add]
    rw [Measure.map_map hg hA, he, ← Measure.map_map hA hg',
      (measurePreserving_add_left m (A.symm g)).map_eq]
  haveI : Measure.IsOpenPosMeasure (m.map A) := by
    constructor
    intro U hU hne
    rw [Measure.map_apply hA hU.measurableSet]
    have hpre_open : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
    have hpre_ne : (A ⁻¹' U).Nonempty := by
      obtain ⟨y, hy⟩ := hne
      exact ⟨A.symm y, by simpa using hy⟩
    exact hpre_open.measure_ne_zero m hpre_ne
  haveI : Measure.IsAddHaarMeasure (m.map A) := {}
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (m.map A) m

/-! ## Birkhoff ergodic theorem over `Icc 1 N` and `L²` maximal ergodic theorem -/

private lemma sum_Icc_eq_shifted_birkhoffSum
    {X : Type*} (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    (∑ n ∈ Finset.Icc 1 N, f (T^[n] x)) = birkhoffSum T (f ∘ T) N x := by
  symm
  simp only [birkhoffSum, Function.comp_apply]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro k₁ _ k₂ _ h
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨n - 1, Finset.mem_range.2 (by omega), by omega⟩
  · intro k _
    rw [Function.iterate_succ_apply']

private lemma birkhoffSum_succ_shift
    {X : Type*} (T : X → X) (f : X → ℝ) (N : ℕ) (x : X) :
    birkhoffSum T f (N + 1) x = birkhoffSum T (f ∘ T) N x + f x := by
  simp only [birkhoffSum, Finset.sum_range_succ', Function.iterate_succ_apply',
    Function.iterate_zero_apply, Function.comp_apply]

/-- Birkhoff's pointwise ergodic theorem indexed by `1 ≤ n ≤ N`: for a probability-preserving
transformation `T` and integrable `f : X → ℝ`, `(1 / N) ∑_{n=1}^N f(T^n x)` converges `μ`-a.e.
to `μ[f | MeasurableSpace.invariants T] x`. -/
theorem birkhoff_ae_Icc
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f (T^[n] x))
      atTop (𝓝 ((μ[f | MeasurableSpace.invariants T]) x)) := by
  filter_upwards [BoxLike.birkhoff_ae hT hf] with x hx
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsucc : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul
    (hx.comp hsucc)
  have hlim' := hlim.sub (hinv.mul_const (f x))
  simp only [add_zero, one_mul, zero_mul, sub_zero] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply, birkhoffAverage, smul_eq_mul, Nat.cast_add,
    Nat.cast_one, birkhoffSum_succ_shift, sum_Icc_eq_shifted_birkhoffSum]
  field_simp
  ring

private lemma level_count_square_aux
    (u v g k b : ℝ) (hu : u ≤ k) (hb : b = 0 ∨ b = 1)
    (h : u ^ 2 + 2 * v ≤ (2 * g + 1) * u) :
    (u + b) ^ 2 + 2 * (v + b * (g - k)) ≤ (2 * g + 1) * (u + b) := by
  rcases hb with rfl | rfl <;> nlinarith

private lemma level_count_lower_aux
    (a k u b : ℝ) (hu : min a k ≤ u) (hb : 0 ≤ b)
    (h : k < a → b = 1) :
    min a (k + 1) ≤ u + b := by
  by_cases hk : k < a
  · rw [h hk]
    rw [min_eq_right hk.le] at hu
    exact (min_le_right _ _).trans (by linarith)
  · rw [min_eq_left (le_of_not_gt hk)] at hu
    exact (min_le_left _ _).trans (by linarith)

private lemma square_majorant_of_levels
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {g : X → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun x => g x ^ 2) μ)
    (s : ℕ → Set X) (hs : ∀ k, MeasurableSet (s k))
    (hlevel : ∀ k : ℕ, 0 ≤ ∫ x in s k, (g x - (k : ℝ)) ∂μ) :
    ∃ H : X → ℝ, Integrable H μ ∧
      ∀ᵐ x ∂μ, ∀ a : ℝ, 0 ≤ a →
        (∀ k : ℕ, (k : ℝ) < a → x ∈ s k) → a ^ 2 ≤ H x := by
  classical
  let b : ℕ → X → ℝ := fun k => (s k).indicator (fun _ => (1 : ℝ))
  let u : ℕ → X → ℝ := fun N x => ∑ k ∈ Finset.range N, b k x
  let v : ℕ → X → ℝ := fun N x =>
    ∑ k ∈ Finset.range N, (s k).indicator (fun y => g y - (k : ℝ)) x
  have hb (k : ℕ) (x : X) : b k x = 0 ∨ b k x = 1 := by
    by_cases h : x ∈ s k <;> simp [b, h]
  have hb0 (k : ℕ) (x : X) : 0 ≤ b k x := by
    rcases hb k x with h | h <;> simp [h]
  have hb1 (k : ℕ) (x : X) : b k x ≤ 1 := by
    rcases hb k x with h | h <;> simp [h]
  have hu0 (N : ℕ) (x : X) : 0 ≤ u N x :=
    Finset.sum_nonneg fun k _ => hb0 k x
  have hu1 (N : ℕ) (x : X) : u N x ≤ (N : ℝ) := by
    calc
      u N x ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hb1 k x
      _ = (N : ℝ) := by simp
  have hum (N : ℕ) : Measurable (u N) := by
    exact Finset.measurable_sum _ fun k _ => measurable_const.indicator (hs k)
  have hui (N : ℕ) : Integrable (fun x => u N x ^ 2) μ := by
    refine (integrable_const ((N : ℝ) ^ 2)).mono'
      ((hum N).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hu0 N x) (hu1 N x) 2
  have hvi (N : ℕ) : Integrable (v N) μ := by
    exact integrable_finsetSum _ fun k _ =>
      (hg.sub (integrable_const (k : ℝ))).indicator (hs k)
  have hv0 (N : ℕ) : 0 ≤ ∫ x, v N x ∂μ := by
    unfold v
    rw [integral_finsetSum]
    · apply Finset.sum_nonneg
      intro k _
      rw [integral_indicator (hs k)]
      exact hlevel k
    · intro k _
      exact (hg.sub (integrable_const (k : ℝ))).indicator (hs k)
  have huv (N : ℕ) (x : X) :
      u N x ^ 2 + 2 * v N x ≤ (2 * g x + 1) * u N x := by
    induction N with
    | zero => simp [u, v]
    | succ N ih =>
      have he : (s N).indicator (fun y => g y - (N : ℝ)) x =
          b N x * (g x - (N : ℝ)) := by
        by_cases hx : x ∈ s N <;> simp [b, hx]
      have hu : u (N + 1) x = u N x + b N x := by
        simp only [u, Finset.sum_range_succ]
      have hv : v (N + 1) x = v N x + b N x * (g x - (N : ℝ)) := by
        simp only [v, Finset.sum_range_succ, he]
      rw [hu, hv]
      exact level_count_square_aux _ _ _ _ _ (hu1 N x) (hb N x) ih
  let W : X → ℝ := fun x => (2 * g x + 1) ^ 2
  have hWi : Integrable W μ := by
    have hw := ((hg2.const_mul 4).add (hg.const_mul 4)).add
      (integrable_const (μ := μ) (1 : ℝ))
    convert hw using 1
    funext x
    simp only [W, Pi.add_apply]
    ring
  have hbound (N : ℕ) : (∫ x, u N x ^ 2 ∂μ) ≤ ∫ x, W x ∂μ := by
    have hh : (∫ x, u N x ^ 2 + 4 * v N x ∂μ) ≤ ∫ x, W x ∂μ := by
      refine integral_mono ((hui N).add ((hvi N).const_mul 4)) hWi ?_
      intro x
      dsimp [W]
      nlinarith [huv N x, sq_nonneg (u N x - (2 * g x + 1))]
    rw [integral_add (hui N) ((hvi N).const_mul 4), integral_const_mul] at hh
    linarith [hv0 N]
  let w : ℕ → X → ENNReal := fun N x => ENNReal.ofReal (u N x ^ 2)
  let Q : X → ENNReal := fun x => ⨆ N, w N x
  have hwm (N : ℕ) : Measurable (w N) :=
    ((hum N).pow_const 2).ennreal_ofReal
  have hQm : Measurable Q := Measurable.iSup hwm
  have hmono : Monotone w := by
    intro n m hnm x
    have hu : u n x ≤ u m x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm)
        (fun k _ _ => hb0 k x)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hu0 n x) hu 2)
  have hQfin : (∫⁻ x, Q x ∂μ) < ⊤ := by
    unfold Q
    rw [lintegral_iSup hwm hmono]
    refine lt_of_le_of_lt (b := ENNReal.ofReal (∫ x, W x ∂μ)) ?_
      ENNReal.ofReal_lt_top
    refine iSup_le fun N => ?_
    unfold w
    rw [← ofReal_integral_eq_lintegral_ofReal (hui N)
      (Eventually.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbound N)
  have hQt : ∀ᵐ x ∂μ, Q x < ⊤ := ae_lt_top hQm hQfin.ne
  have hQi : Integrable (fun x => (Q x).toReal) μ := by
    refine ⟨hQm.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun x => ENNReal.toReal_nonneg)]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hQfin
    exact ENNReal.ofReal_toReal_le
  refine ⟨fun x => (Q x).toReal, hQi, ?_⟩
  filter_upwards [hQt] with x hx
  intro a ha hax
  obtain ⟨N, hN⟩ := exists_nat_gt a
  have hlower (n : ℕ) : min a (n : ℝ) ≤ u n x := by
    induction n with
    | zero => simp [u, min_eq_right ha]
    | succ n ih =>
      have hu : u (n + 1) x = u n x + b n x := by
        simp only [u, Finset.sum_range_succ]
      rw [hu, Nat.cast_succ]
      refine level_count_lower_aux _ _ _ _ ih (hb0 n x) ?_
      intro hn
      simp [b, hax n hn]
  have hau : a ≤ u N x := by
    simpa [min_eq_left hN.le] using hlower N
  have hle : ENNReal.ofReal (a ^ 2) ≤ Q x :=
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha hau 2)).trans
      (le_iSup (fun n => w n x) N)
  simpa [ENNReal.toReal_ofReal (sq_nonneg a)] using
    ENNReal.toReal_mono hx.ne hle

/-- **Strong `L²` maximal ergodic theorem**: for a probability-preserving transformation `T` and
nonnegative `f ∈ L²(μ)`, the one-sided maximal function
`M_T f x = ⨆ N : ℕ, ENNReal.ofReal (((N + 1 : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 (N + 1), f (T^[n] x))`
satisfies `∫⁻ x, (M_T f x)^2 ∂μ ≤ 16 * ∫⁻ x, (ENNReal.ofReal (f x))^2 ∂μ` (in particular
`(M_T f).toReal ∈ L²(μ)`). -/
theorem maximal_ergodic_L2
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_L2 : MemLp f 2 μ) :
    let M : X → ℝ := fun x =>
      (⨆ N : ℕ, ENNReal.ofReal
        (((N + 1 : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 (N + 1), f (T^[n] x))).toReal
    Measurable M ∧ MemLp M 2 μ ∧
      ∀ᵐ x ∂μ, ∀ N : ℕ, 1 ≤ N →
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f (T^[n] x) ≤ M x := by
  classical
  let g := f ∘ T
  have hg : Integrable g μ :=
    hT.integrable_comp_of_integrable (hf_L2.integrable (by norm_num))
  have hgm : Measurable g := hf_meas.comp hT.measurable
  have hg2 : Integrable (fun x => g x ^ 2) μ :=
    hT.integrable_comp_of_integrable hf_L2.integrable_sq
  let s : ℕ → Set X := fun k =>
    {x | ∃ n : ℕ, 0 < birkhoffSum T (fun y => g y - (k : ℝ)) n x}
  have hs (k : ℕ) : MeasurableSet (s k) := by
    simp only [s, Set.setOf_exists]
    exact MeasurableSet.iUnion fun n =>
      measurableSet_lt measurable_const
        (BoxLike.measurable_birkhoffSum hT.measurable (hgm.sub measurable_const) n)
  have hlevel (k : ℕ) : 0 ≤ ∫ x in s k, (g x - (k : ℝ)) ∂μ :=
    BoxLike.maximal_ergodic hT (hg.sub (integrable_const (k : ℝ)))
  obtain ⟨H, hHi, hH⟩ := square_majorant_of_levels hg hg2 s hs hlevel
  let a : ℕ → X → ℝ := fun N x =>
    ((N + 1 : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 (N + 1), f (T^[n] x)
  let P : X → ENNReal := fun x => ⨆ N : ℕ, ENNReal.ofReal (a N x)
  let M : X → ℝ := fun x => (P x).toReal
  change Measurable M ∧ MemLp M 2 μ ∧
    ∀ᵐ x ∂μ, ∀ N : ℕ, 1 ≤ N →
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f (T^[n] x) ≤ M x
  have ha (N : ℕ) (x : X) :
      a N x = ((N + 1 : ℝ)⁻¹) * birkhoffSum T g (N + 1) x := by
    dsimp only [a]
    rw [sum_Icc_eq_shifted_birkhoffSum]
  have ham (N : ℕ) : Measurable (a N) := by
    have he : a N = fun x => ((N + 1 : ℝ)⁻¹) * birkhoffSum T g (N + 1) x :=
      funext (ha N)
    rw [he]
    exact measurable_const.mul
      (BoxLike.measurable_birkhoffSum hT.measurable hgm (N + 1))
  have ha0 (N : ℕ) (x : X) : 0 ≤ a N x := by
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun n _ => hf_nonneg _)
  have hPm : Measurable P :=
    Measurable.iSup fun N => (ham N).ennreal_ofReal
  have hMm : Measurable M := hPm.ennreal_toReal
  have hmax : ∀ᵐ x ∂μ, M x ^ 2 ≤ H x ∧ ∀ N : ℕ, a N x ≤ M x := by
    filter_upwards [hH] with x hx
    have hH0 : 0 ≤ H x := by
      have hz := hx 0 le_rfl (fun k hk => by
        exact False.elim ((not_lt_of_ge (Nat.cast_nonneg k)) hk))
      simpa using hz
    have hsq (N : ℕ) : a N x ^ 2 ≤ H x := by
      refine hx _ (ha0 N x) ?_
      intro k hk
      refine ⟨N + 1, ?_⟩
      rw [ha N x] at hk
      have hpos : 0 < (N : ℝ) + 1 := by positivity
      have hk' : (k : ℝ) * ((N : ℝ) + 1) < birkhoffSum T g (N + 1) x := by
        rw [inv_mul_eq_div] at hk
        exact (lt_div_iff₀ hpos).mp hk
      have he : birkhoffSum T (fun y => g y - (k : ℝ)) (N + 1) x =
          birkhoffSum T g (N + 1) x - ((N : ℝ) + 1) * (k : ℝ) := by
        simp [birkhoffSum, Finset.sum_sub_distrib, nsmul_eq_mul]
      rw [he]
      linarith
    have hP : P x ≤ ENNReal.ofReal (Real.sqrt (H x)) := by
      refine iSup_le fun N => ENNReal.ofReal_le_ofReal ?_
      exact Real.le_sqrt_of_sq_le (hsq N)
    have hPfin : P x ≠ ⊤ := (lt_of_le_of_lt hP ENNReal.ofReal_lt_top).ne
    have hMs : M x ≤ Real.sqrt (H x) := by
      simpa [M, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    constructor
    · calc
        M x ^ 2 ≤ Real.sqrt (H x) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hMs 2
        _ = H x := Real.sq_sqrt hH0
    · intro N
      have hle : ENNReal.ofReal (a N x) ≤ P x :=
        le_iSup (fun n => ENNReal.ofReal (a n x)) N
      simpa [M, ENNReal.toReal_ofReal (ha0 N x)] using
        ENNReal.toReal_mono hPfin hle
  refine ⟨hMm, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq hMm.aestronglyMeasurable).2
    refine hHi.mono' (hMm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hmax] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx.1
  · filter_upwards [hmax] with x hx
    intro N hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
    simpa only [a, Nat.cast_succ] using hx.2 n

/-! ## Conditional dominated convergence via decreasing tail suprema -/

private lemma ae_exists_lt_of_integral_tendsto_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {B : ℕ → X → ℝ} (hi : ∀ n, Integrable (B n) μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0 ≤ B n x)
    (ht : Tendsto (fun n => ∫ x, B n x ∂μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∃ n, B n x < ε := by
  let D : X → ENNReal := fun x => ⨅ n, ENNReal.ofReal (B n x)
  have hDm : AEMeasurable D μ :=
    AEMeasurable.iInf fun n => (hi n).aemeasurable.ennreal_ofReal
  have ht' : Tendsto (fun n => ENNReal.ofReal (∫ x, B n x ∂μ)) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp ht
    rw [ENNReal.ofReal_zero] at h1
    exact h1
  have hz : (∫⁻ x, D x ∂μ) = 0 := by
    refine le_antisymm (ge_of_tendsto ht' ?_) bot_le
    filter_upwards with n
    rw [ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact lintegral_mono fun x => iInf_le (fun k => ENNReal.ofReal (B k x)) n
  have hzero := (lintegral_eq_zero_iff' hDm).mp hz
  filter_upwards [hzero] with x hx
  intro ε hε
  by_contra! h
  have hle : ENNReal.ofReal ε ≤ D x :=
    le_iInf fun n => ENNReal.ofReal_le_ofReal (h n)
  change D x = 0 at hx
  rw [hx] at hle
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hε)) hle

private lemma conditional_dominated_convergence_aux
    {X E : Type*} {m mX : MeasurableSpace X} (hm : m ≤ mX)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ℕ → X → E} {L : X → E} {g : X → ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) μ)
    (hg : Integrable g μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖A n x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (L x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (μ[A n | m]) x) atTop (𝓝 ((μ[L | m]) x)) := by
  have hAi (n : ℕ) : Integrable (A n) μ := hg.mono' (hA n) (hdom n)
  have hall : ∀ᵐ x ∂μ, ∀ n, ‖A n x‖ ≤ g x := ae_all_iff.mpr hdom
  have hLm : AEStronglyMeasurable L μ :=
    aestronglyMeasurable_of_tendsto_ae _ hA hlim
  have hLd : ∀ᵐ x ∂μ, ‖L x‖ ≤ g x := by
    filter_upwards [hall, hlim] with x hx hxl
    exact le_of_tendsto hxl.norm (Eventually.of_forall hx)
  have hLi : Integrable L μ := hg.mono' hLm hLd
  let D : ℕ → X → ℝ := fun n x => ‖A n x - L x‖
  let U : ℕ → X → ENNReal := fun n x =>
    ⨆ k : ℕ, ENNReal.ofReal (D (n + k) x)
  let S : ℕ → X → ℝ := fun n x => (U n x).toReal
  have hDm (n : ℕ) : AEMeasurable (D n) μ :=
    ((hA n).sub hLm).norm.aemeasurable
  have hUm (n : ℕ) : AEMeasurable (U n) μ :=
    AEMeasurable.iSup fun k => (hDm (n + k)).ennreal_ofReal
  have hSm (n : ℕ) : AEStronglyMeasurable (S n) μ :=
    (hUm n).ennreal_toReal.aestronglyMeasurable
  have hS0 (n : ℕ) (x : X) : 0 ≤ S n x := ENNReal.toReal_nonneg
  have hbounds : ∀ᵐ x ∂μ, ∀ n, S n x ≤ 2 * g x ∧ ∀ k, D (n + k) x ≤ S n x := by
    filter_upwards [hall, hLd] with x hx hxl
    intro n
    have hg0 : 0 ≤ g x := (norm_nonneg _).trans hxl
    have hub : U n x ≤ ENNReal.ofReal (2 * g x) := by
      refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
      dsimp [D]
      linarith [norm_sub_le (A (n + k) x) (L x), hx (n + k)]
    have hufin : U n x ≠ ⊤ :=
      (lt_of_le_of_lt hub ENNReal.ofReal_lt_top).ne
    constructor
    · have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
      rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg0)] at h1
      exact h1
    · intro k
      have hle : ENNReal.ofReal (D (n + k) x) ≤ U n x :=
        le_iSup (fun j => ENNReal.ofReal (D (n + j) x)) k
      have hd0 : 0 ≤ D (n + k) x := norm_nonneg _
      simpa [S, ENNReal.toReal_ofReal hd0] using ENNReal.toReal_mono hufin hle
  have hSd (n : ℕ) : ∀ᵐ x ∂μ, ‖S n x‖ ≤ 2 * g x := by
    filter_upwards [hbounds] with x hx
    rw [Real.norm_of_nonneg (hS0 n x)]
    exact (hx n).1
  have hSi (n : ℕ) : Integrable (S n) μ :=
    (hg.const_mul 2).mono' (hSm n) (hSd n)
  have hSlim : ∀ᵐ x ∂μ, Tendsto (fun n => S n x) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 hx) (ε / 2) (half_pos hε))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hub : U n x ≤ ENNReal.ofReal (ε / 2) := by
      refine iSup_le fun k => ENNReal.ofReal_le_ofReal ?_
      have hk := hN (n + k) (by omega)
      rw [dist_eq_norm] at hk
      exact hk.le
    have hle : S n x ≤ ε / 2 := by
      simpa [S, ENNReal.toReal_ofReal (half_pos hε).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hub
    rw [dist_zero_right, Real.norm_of_nonneg (hS0 n x)]
    exact hle.trans_lt (half_lt_self hε)
  have hInt : Tendsto (fun n => ∫ x, S n x ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence
      (fun x => 2 * g x) hSm (hg.const_mul 2) hSd hSlim
    simpa using ht
  let B : ℕ → X → ℝ := fun n => μ[S n | m]
  have hBi (n : ℕ) : Integrable (B n) μ := integrable_condExp
  have hBn (n : ℕ) : ∀ᵐ x ∂μ, 0 ≤ B n x := by
    apply condExp_nonneg
    exact Eventually.of_forall (hS0 n)
  have hBt : Tendsto (fun n => ∫ x, B n x ∂μ) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ x, B n x ∂μ) = ∫ x, S n x ∂μ := by
      exact integral_condExp hm
    simpa only [he] using hInt
  have hsmall := ae_exists_lt_of_integral_tendsto_zero hBi hBn hBt
  have hcomp (n k : ℕ) : ∀ᵐ x ∂μ,
      ‖(μ[A (n + k) | m]) x - (μ[L | m]) x‖ ≤ B n x := by
    have hdiff : Integrable (A (n + k) - L) μ := (hAi _).sub hLi
    have hsub : μ[A (n + k) - L | m] =ᵐ[μ] μ[A (n + k) | m] - μ[L | m] := by
      apply condExp_sub <;> first | exact hAi _ | exact hLi
    have hnorm : (fun x => ‖(μ[A (n + k) - L | m]) x‖) ≤ᵐ[μ]
        μ[fun x => ‖(A (n + k) - L) x‖ | m] :=
      norm_condExp_le (A (n + k) - L)
    have hmono : μ[fun x => ‖(A (n + k) - L) x‖ | m] ≤ᵐ[μ] μ[S n | m] := by
      refine condExp_mono hdiff.norm (hSi n) ?_
      filter_upwards [hbounds] with x hx
      exact (hx n).2 k
    filter_upwards [hsub, hnorm, hmono] with x hx hs ht
    rw [hx] at hs
    exact hs.trans ht
  have hcomp' : ∀ᵐ x ∂μ, ∀ n k : ℕ,
      ‖(μ[A (n + k) | m]) x - (μ[L | m]) x‖ ≤ B n x :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr (hcomp n)
  filter_upwards [hsmall, hcomp'] with x hx hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := hx ε hε
  filter_upwards [eventually_ge_atTop n] with j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [dist_eq_norm]
  exact (hc n k).trans_lt hn

/-- **Conditional dominated convergence for uniformly bounded sequences**:
On a probability space `(X, μ)` with sub-σ-algebra `m ≤ mX`, if `A : ℕ → X → ℂ` is uniformly
bounded (`‖A N x‖ ≤ C`) and converges `μ`-a.e. to `L`, then the conditional expectations
`μ[A N | m]` converge `μ`-a.e. to `μ[L | m]`. -/
theorem condExp_ae_tendsto_of_bdd_ae_tendsto
    {X : Type*} {m mX : MeasurableSpace X} (hm : m ≤ mX)
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ℕ → X → ℂ} {L : X → ℂ} {C : ℝ}
    (hA_meas : ∀ N : ℕ, AEStronglyMeasurable (A N) μ)
    (hA_bdd : ∀ N : ℕ, ∀ᵐ x ∂μ, ‖A N x‖ ≤ C)
    (hA_lim : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => A N x) atTop (𝓝 (L x))) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (μ[A N | m]) x) atTop (𝓝 ((μ[L | m]) x)) := by
  exact conditional_dominated_convergence_aux hm hA_meas (integrable_const C)
    hA_bdd hA_lim

/-- Variant for a sequence of nonnegative real functions bounded by an integrable majorant `g`. -/
theorem condExp_ae_tendsto_of_dom_real
    {X : Type*} {m mX : MeasurableSpace X} (hm : m ≤ mX)
    {μ : Measure X} [IsProbabilityMeasure μ]
    {A : ℕ → X → ℝ} {L g : X → ℝ}
    (hA_meas : ∀ N : ℕ, AEStronglyMeasurable (A N) μ)
    (hg_int : Integrable g μ)
    (hA_dom : ∀ N : ℕ, ∀ᵐ x ∂μ, |A N x| ≤ g x)
    (hA_lim : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => A N x) atTop (𝓝 (L x))) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => (μ[A N | m]) x) atTop (𝓝 ((μ[L | m]) x)) := by
  refine conditional_dominated_convergence_aux hm hA_meas hg_int ?_ hA_lim
  intro n
  simpa only [Real.norm_eq_abs] using hA_dom n

/-! ## One-slot `L¹` approximation for weighted multiple ergodic averages -/

private lemma integrable_of_bounded_measurable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : IsBoundedMeasurable f) : Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall hC)

private lemma weightedAvg_update_bound
    {Z X : Type*} {k : ℕ} (R : Z → Z) (T : Fin k → X → X) (base : X → Z)
    (θ : Z → CircleT) (f : Fin k → X → ℂ) (r : Fin k)
    (C : Fin k → ℝ) (hC : ∀ i x, ‖f i x‖ ≤ C i)
    (hC0 : ∀ i, 0 ≤ C i) (g : X → ℂ) (N : ℕ) (x : X) :
    ‖weightedAvg R T base θ f N x -
      weightedAvg R T base θ (Function.update f r g) N x‖ ≤
      (∏ i ∈ Finset.univ.erase r, C i) *
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          ‖f r ((T r)^[n] x) - g ((T r)^[n] x)‖) := by
  classical
  let K := ∏ i ∈ Finset.univ.erase r, C i
  let z : ℕ → ℂ := fun n => eCircle ((n : ℤ) • θ (R^[n] (base x)))
  let p : ℕ → Fin k → ℂ := fun n i => f i ((T i)^[n] x)
  let q : ℕ → Fin k → ℂ := fun n i => Function.update f r g i ((T i)^[n] x)
  have hz (n : ℕ) : ‖z n‖ = 1 := by
    simp [z, eCircle, AddCircle.fourier_apply]
  have hpq (n : ℕ) :
      (∏ i ∈ Finset.univ.erase r, q n i) =
        ∏ i ∈ Finset.univ.erase r, p n i := by
    refine Finset.prod_congr rfl ?_
    intro i hi
    simp [q, p, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hp (n : ℕ) : ‖∏ i ∈ Finset.univ.erase r, p n i‖ ≤ K := by
    dsimp only [K]
    rw [norm_prod]
    have hprod : ∀ s : Finset (Fin k), ∏ i ∈ s, ‖p n i‖ ≤ ∏ i ∈ s, C i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hC a _) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hC0 a)
    exact hprod (Finset.univ.erase r)
  have hterm (n : ℕ) :
      ‖z n * (∏ i, p n i) - z n * (∏ i, q n i)‖ ≤
        K * ‖f r ((T r)^[n] x) - g ((T r)^[n] x)‖ := by
    rw [← mul_sub, norm_mul, hz, one_mul,
      ← Finset.mul_prod_erase Finset.univ (p n) (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ (q n) (Finset.mem_univ r),
      hpq, ← sub_mul, norm_mul]
    have hr : q n r = g ((T r)^[n] x) := by simp [q]
    rw [hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (hp n) (norm_nonneg _)
  change ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, z n * ∏ i, p n i) -
    (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, z n * ∏ i, q n i)‖ ≤
      K * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ‖f r ((T r)^[n] x) - g ((T r)^[n] x)‖)
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← Finset.sum_sub_distrib]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        ‖z n * (∏ i, p n i) - z n * (∏ i, q n i)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        K * ‖f r ((T r)^[n] x) - g ((T r)^[n] x)‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hterm n) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma convergence_of_approximating_sequences
    {u : ℕ → ℂ} {v : ℕ → ℕ → ℂ} {d : ℕ → ℕ → ℝ}
    {b : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ j, ∃ l : ℂ, Tendsto (v j) atTop (𝓝 l))
    (hd : ∀ j, Tendsto (d j) atTop (𝓝 (b j)))
    (he : ∀ j n, ‖u n - v j n‖ ≤ K * d j n)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ j, b j < ε) :
    ∃ l : ℂ, Tendsto u atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hK1 : 0 < K + 1 := by linarith
  obtain ⟨j, hj⟩ := hb ((ε / 4) / (K + 1)) (by positivity)
  have hj' : K * b j < ε / 4 := by
    by_cases h : 0 ≤ b j
    · have hh := (lt_div_iff₀ hK1).mp hj
      nlinarith
    · have hh : K * b j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK (le_of_not_ge h)
      linarith
  obtain ⟨l, hl⟩ := hv j
  have hclose : ∀ᶠ n in atTop, dist (u n) l < ε / 2 := by
    filter_upwards [((hd j).const_mul K).eventually (gt_mem_nhds hj'),
      (Metric.tendsto_nhds.mp hl) (ε / 4) (by positivity)] with n hn hn'
    have hdist : dist (u n) (v j n) ≤ K * d j n := by
      rw [dist_eq_norm]
      exact he j n
    exact lt_of_le_of_lt (dist_triangle (u n) (v j n) l) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hclose
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hm' := hN m hm
  have hn' := hN n hn
  rw [dist_comm (u n) l] at hn'
  exact lt_of_le_of_lt (dist_triangle (u m) l (u n)) (by linarith)

/-- **One-slot `L¹` approximation**: if `T_i` are probability-preserving on `(X, μ)`, all
`f_i` are bounded measurable, and at slot `r : Fin k` we can approximate `f r` in `L¹(μ)` to
arbitrary accuracy `ε > 0` by bounded measurable functions `g` for which `WeightedAvgAEConverges`
holds with `f r` replaced by `g`, then `WeightedAvgAEConverges` holds for `f`. -/
theorem weightedAvg_one_slot_L1_approx
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {k : ℕ} {R : Z → Z} {T : Fin k → X → X} {base : X → Z}
    (hT : ∀ i : Fin k, MeasurePreserving (T i) μ μ)
    {θ : Z → CircleT}
    {f : Fin k → X → ℂ} (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (r : Fin k)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ g : X → ℂ, IsBoundedMeasurable g ∧
        (∫ x, ‖f r x - g x‖ ∂μ) < ε ∧
        WeightedAvgAEConverges μ R T base θ (Function.update f r g)) :
    WeightedAvgAEConverges μ R T base θ f := by
  classical
  choose C hC using fun i => (hf i).2
  let c : Fin k → ℝ := fun i => |C i|
  have hc (i : Fin k) (x : X) : ‖f i x‖ ≤ c i :=
    (hC i x).trans (le_abs_self _)
  have hc0 (i : Fin k) : 0 ≤ c i := abs_nonneg _
  let K := ∏ i ∈ Finset.univ.erase r, c i
  have hK : 0 ≤ K := Finset.prod_nonneg fun i _ => hc0 i
  let δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδ (j : ℕ) : 0 < δ j := by unfold δ; positivity
  choose g hg hsmall hconv using fun j => happrox (δ j) (hδ j)
  let e : ℕ → X → ℝ := fun j x => ‖f r x - g j x‖
  have hei (j : ℕ) : Integrable (e j) μ :=
    ((integrable_of_bounded_measurable (μ := μ) (hf r)).sub
      (integrable_of_bounded_measurable (μ := μ) (hg j))).norm
  have he0 (j : ℕ) (x : X) : 0 ≤ e j x := norm_nonneg _
  let B : ℕ → X → ℝ := fun j => μ[e j | MeasurableSpace.invariants (T r)]
  have hBi (j : ℕ) : Integrable (B j) μ := integrable_condExp
  have hBn (j : ℕ) : ∀ᵐ x ∂μ, 0 ≤ B j x := by
    apply condExp_nonneg
    exact Eventually.of_forall (he0 j)
  have hBe (j : ℕ) : (∫ x, B j x ∂μ) = ∫ x, e j x ∂μ := by
    apply integral_condExp
    exact MeasurableSpace.invariants_le _
  have hBt : Tendsto (fun j => ∫ x, B j x ∂μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · intro j
      exact integral_nonneg_of_ae (hBn j)
    · intro j
      dsimp only
      rw [hBe]
      exact (hsmall j).le
  have hBsmall := ae_exists_lt_of_integral_tendsto_zero hBi hBn hBt
  have hbir : ∀ᵐ x ∂μ, ∀ j : ℕ,
      Tendsto (fun N : ℕ =>
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, e j ((T r)^[n] x))
          atTop (𝓝 (B j x)) :=
    ae_all_iff.mpr fun j => birkhoff_ae_Icc (hT r) (hei j)
  have hconv' : ∀ᵐ x ∂μ, ∀ j : ℕ, ∃ l : ℂ,
      Tendsto (fun N => weightedAvg R T base θ (Function.update f r (g j)) N x)
        atTop (𝓝 l) :=
    ae_all_iff.mpr hconv
  filter_upwards [hBsmall, hbir, hconv'] with x hbx hdx hvx
  exact convergence_of_approximating_sequences
    (u := fun N => weightedAvg R T base θ f N x)
    (v := fun j N => weightedAvg R T base θ (Function.update f r (g j)) N x)
    (d := fun j N => (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, e j ((T r)^[n] x))
    (b := fun j => B j x) hK hvx hdx
    (fun j N => weightedAvg_update_bound R T base θ f r c hc hc0 (g j) N x) hbx

/-! ## Base-enlargement preservation of `Affine` companion hypotheses -/

/-- Pullback of a `CompactAffineFamily` along a factor map `π : Z' → Z` intertwining `R'` and `R`. -/
def CompactAffineFamily.pullback
    {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Z'] [StandardBorelSpace Z']
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ν' : Measure Z'} [IsProbabilityMeasure ν']
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    (R' : Z' ≃ᵐ Z') (hR' : MeasurePreserving R' ν' ν')
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m] {k : ℕ}
    (π : Z' → Z) (hπ_mp : MeasurePreserving π ν' ν) (hπ_inter : ∀ z', π (R' z') = R (π z'))
    (A : CompactAffineFamily Z ν R hR G m k) :
    CompactAffineFamily Z' ν' R' hR' G m k where
  trans i z' := A.trans i (π z')
  lin i z' := A.lin i (π z')
  measurable_trans i := (A.measurable_trans i).comp hπ_mp.measurable
  measurable_lin i := (A.measurable_lin i).comp (hπ_mp.measurable.prodMap measurable_id)
  measurable_lin_symm i := (A.measurable_lin_symm i).comp (hπ_mp.measurable.prodMap measurable_id)
  comm i j z' x := by
    simpa only [hπ_inter z'] using A.comm i j (π z') x

/-- Pullback of a `FiberSkewFamily` along a factor map `π : Z' → Z`. -/
def FiberSkewFamily.pullback
    {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Z'] [StandardBorelSpace Z']
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ν' : Measure Z'} [IsProbabilityMeasure ν']
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    (R' : Z' ≃ᵐ Z') (hR' : MeasurePreserving R' ν' ν')
    {X : Type} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m] {k : ℕ}
    (π : Z' → Z) (hπ_mp : MeasurePreserving π ν' ν) (hπ_inter : ∀ z', π (R' z') = R (π z'))
    (F : FiberSkewFamily Z ν R hR X m k) :
    FiberSkewFamily Z' ν' R' hR' X m k where
  L i z' := F.L i (π z')
  measurable_L i := (F.measurable_L i).comp (hπ_mp.measurable.prodMap measurable_id)
  measurable_L_symm i := (F.measurable_L_symm i).comp (hπ_mp.measurable.prodMap measurable_id)
  mp_L i z' := F.mp_L i (π z')
  comm i j z' x := by
    simpa only [hπ_inter z'] using F.comm i j (π z') x

/-- Pullback of a `CompactAbelianAffineFamily` along a factor map `π : Z' → Z`. -/
def CompactAbelianAffineFamily.pullback
    {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Z'] [StandardBorelSpace Z']
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ν' : Measure Z'} [IsProbabilityMeasure ν']
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    (R' : Z' ≃ᵐ Z') (hR' : MeasurePreserving R' ν' ν')
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m] {k : ℕ}
    (π : Z' → Z) (hπ_mp : MeasurePreserving π ν' ν) (hπ_inter : ∀ z', π (R' z') = R (π z'))
    (A : CompactAbelianAffineFamily Z ν R hR G m k) :
    CompactAbelianAffineFamily Z' ν' R' hR' G m k where
  trans i z' := A.trans i (π z')
  lin i z' := A.lin i (π z')
  measurable_trans i := (A.measurable_trans i).comp hπ_mp.measurable
  measurable_lin i := (A.measurable_lin i).comp (hπ_mp.measurable.prodMap measurable_id)
  measurable_lin_symm i := (A.measurable_lin_symm i).comp (hπ_mp.measurable.prodMap measurable_id)
  comm i j z' x := by
    simpa only [hπ_inter z'] using A.comm i j (π z') x

lemma intertwines_symm {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    {R : Z ≃ᵐ Z} {R' : Z' ≃ᵐ Z'} {π : Z' → Z}
    (hπ : ∀ z', π (R' z') = R (π z')) (z' : Z') :
    π (R'.symm z') = R.symm (π z') := by
  apply R.injective
  rw [R.apply_symm_apply, ← hπ, R'.apply_symm_apply]

theorem isAffineThm1_pullback
    {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Z'] [StandardBorelSpace Z']
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ν' : Measure Z'} [IsProbabilityMeasure ν']
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {R' : Z' ≃ᵐ Z'} {hR' : MeasurePreserving R' ν' ν'}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m] {k : ℕ}
    {π : Z' → Z} (hπ_mp : MeasurePreserving π ν' ν) (hπ_inter : ∀ z', π (R' z') = R (π z'))
    {A : CompactAffineFamily Z ν R hR G m k} (hA : IsAffineThm1 A) :
    IsAffineThm1 (A.pullback R' hR' π hπ_mp hπ_inter) := by
  intro i j hij
  filter_upwards [hπ_mp.quasiMeasurePreserving.ae (hA i j hij)] with z' hz'
  simpa only [CompactAffineFamily.ratioLin, CompactAffineFamily.pullback,
    intertwines_symm hπ_inter z'] using hz'

def isAffineCor5_pullback
    {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Z'] [StandardBorelSpace Z']
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ν' : Measure Z'} [IsProbabilityMeasure ν']
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {R' : Z' ≃ᵐ Z'} {hR' : MeasurePreserving R' ν' ν'}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m] {k : ℕ}
    {π : Z' → Z} (hπ_mp : MeasurePreserving π ν' ν) (hπ_inter : ∀ z', π (R' z') = R (π z'))
    {F : FiberSkewFamily Z ν R hR G m k} (hF : IsAffineCor5 F) :
    IsAffineCor5 (F.pullback R' hR' π hπ_mp hπ_inter) where
  retained := hF.retained
  trans i z' := hF.trans i (π z')
  retained_nonempty := hF.retained_nonempty
  lin i z' := hF.lin i (π z')
  measurable_trans i hi := (hF.measurable_trans i hi).comp hπ_mp.measurable
  measurable_lin i hi := (hF.measurable_lin i hi).comp (hπ_mp.measurable.prodMap measurable_id)
  measurable_lin_symm i hi :=
    (hF.measurable_lin_symm i hi).comp (hπ_mp.measurable.prodMap measurable_id)
  eq_affine i hi z' x := hF.eq_affine i hi (π z') x
  ergodic_retained i hi j hj hij := by
    filter_upwards [hπ_mp.quasiMeasurePreserving.ae (hF.ergodic_retained i hi j hj hij)] with z' hz'
    simpa only [intertwines_symm hπ_inter z'] using hz'
  partner := hF.partner
  partner_mem := hF.partner_mem
  purePoint_ratio j hj := by
    filter_upwards [hπ_mp.quasiMeasurePreserving.ae (hF.purePoint_ratio j hj)] with z' hz'
    simpa only [FiberSkewFamily.pullback, intertwines_symm hπ_inter z'] using hz'

def isAffineThm6_pullback
    {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Z'] [StandardBorelSpace Z']
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ν' : Measure Z'} [IsProbabilityMeasure ν']
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {R' : Z' ≃ᵐ Z'} {hR' : MeasurePreserving R' ν' ν'}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m] {k : ℕ} {hk : 1 ≤ k}
    {π : Z' → Z} (hπ_mp : MeasurePreserving π ν' ν) (hπ_inter : ∀ z', π (R' z') = R (π z'))
    {A : CompactAffineFamily Z ν R hR G m k} (hA : IsAffineThm6 hk A) :
    IsAffineThm6 hk (A.pullback R' hR' π hπ_mp hπ_inter) where
  H z' := hA.H (π z')
  isClosed_H z' := hA.isClosed_H (π z')
  isNormal_H z' := hA.isNormal_H (π z')
  measurable_H U hU := hπ_mp.measurable (hA.measurable_H U hU)
  inv_H i := by
    filter_upwards [hπ_mp.quasiMeasurePreserving.ae (hA.inv_H i)] with z' hz'
    simpa only [CompactAffineFamily.pullback, hπ_inter z'] using hz'
  ergodic_H i j hij := by
    filter_upwards [hπ_mp.quasiMeasurePreserving.ae (hA.ergodic_H i j hij)] with z' hz'
    simpa only [CompactAffineFamily.ratioLin, CompactAffineFamily.pullback,
      intertwines_symm hπ_inter z'] using hz'
  bounded_orbits := by
    filter_upwards [hπ_mp.quasiMeasurePreserving.ae hA.bounded_orbits] with z' hz'
    simpa only [CompactAffineFamily.ratioLin, CompactAffineFamily.pullback,
      intertwines_symm hπ_inter z'] using hz'

theorem isAffineThm7_pullback
    {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Z'] [StandardBorelSpace Z']
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ν' : Measure Z'} [IsProbabilityMeasure ν']
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {R' : Z' ≃ᵐ Z'} {hR' : MeasurePreserving R' ν' ν'}
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m] {k : ℕ} {hk : 1 ≤ k}
    {π : Z' → Z} (hπ_mp : MeasurePreserving π ν' ν) (hπ_inter : ∀ z', π (R' z') = R (π z'))
    {A : CompactAbelianAffineFamily Z ν R hR G m k} (hA : IsAffineThm7 hk A) :
    IsAffineThm7 hk (A.pullback R' hR' π hπ_mp hπ_inter) := by
  rcases hA with ⟨b, hb, hae⟩
  refine ⟨b, hb, ?_⟩
  filter_upwards [hπ_mp.quasiMeasurePreserving.ae hae] with z' hz'
  have h1 : ∀ i : Fin k,
      (A.pullback R' hR' π hπ_mp hπ_inter).ratioLin i ⟨0, hk⟩ z' =
        A.ratioLin i ⟨0, hk⟩ (π z') := fun i => by
    simp [CompactAbelianAffineFamily.ratioLin, CompactAbelianAffineFamily.pullback,
      intertwines_symm hπ_inter z']
  have h2 : ∀ i : Fin k,
      (A.pullback R' hR' π hπ_mp hπ_inter).ratioFiber i ⟨0, hk⟩ z' =
        A.ratioFiber i ⟨0, hk⟩ (π z') := fun i => by
    ext x
    simp [CompactAbelianAffineFamily.ratioFiber, CompactAbelianAffineFamily.fiberEquiv,
      CompactAbelianAffineFamily.pullback, intertwines_symm hπ_inter z']
  simpa only [h1, h2] using hz'

theorem isAffineCor8_pullback
    {Z Z' : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace Z'] [StandardBorelSpace Z']
    {ν : Measure Z} [IsProbabilityMeasure ν]
    {ν' : Measure Z'} [IsProbabilityMeasure ν']
    {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
    {R' : Z' ≃ᵐ Z'} {hR' : MeasurePreserving R' ν' ν'}
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m] {k : ℕ}
    {π : Z' → Z} (hπ_mp : MeasurePreserving π ν' ν) (hπ_inter : ∀ z', π (R' z') = R (π z'))
    {A : CompactAbelianAffineFamily Z ν R hR G m k} (hA : IsAffineCor8 A) :
    IsAffineCor8 (A.pullback R' hR' π hπ_mp hπ_inter) := by
  rcases hA with ⟨htf, hfin, hcase⟩
  refine ⟨htf, hfin, ?_⟩
  rcases hcase with haut | hss
  · exact Or.inl fun i z' => haut i (π z')
  · refine Or.inr fun i j => ?_
    filter_upwards [hπ_mp.quasiMeasurePreserving.ae (hss i j)] with z' hz'
    simpa only [CompactAbelianAffineFamily.ratioLin, CompactAbelianAffineFamily.pullback,
      intertwines_symm hπ_inter z'] using hz'

private noncomputable def torusQuotient : ℝ →+ CircleT :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

private lemma torusQuotient_surjective : Function.Surjective torusQuotient := by
  intro x
  exact Quotient.exists_rep x

private lemma torusQuotient_eq_zero_iff (x : ℝ) :
    torusQuotient x = 0 ↔ ∃ k : ℤ, (k : ℝ) = x := by
  change (QuotientAddGroup.mk x : ℝ ⧸ AddSubgroup.zmultiples (1 : ℝ)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp [zsmul_eq_mul]

private lemma torusQuotient_small_kernel {x : ℝ}
    (hx : torusQuotient x = 0) (hs : |x| < 1) : x = 0 := by
  obtain ⟨k, rfl⟩ := (torusQuotient_eq_zero_iff x).mp hx
  have hk : |k| < (1 : ℤ) := by exact_mod_cast hs
  rw [abs_lt] at hk
  have hk0 : k = 0 := by omega
  simp [hk0]

private lemma small_image_hom_zero (D : ℝ →+ CircleT)
    (h : ∀ x : ℝ, ∃ y : ℝ, |y| < 1 / 4 ∧ torusQuotient y = D x) :
    ∀ x, D x = 0 := by
  choose b hb he using h
  have hadd (x y : ℝ) : b (x + y) = b x + b y := by
    apply sub_eq_zero.mp
    apply torusQuotient_small_kernel
    · rw [map_sub, map_add, he, he, he, map_add, sub_self]
    · have h1 := abs_sub (b (x + y)) (b x + b y)
      have h2 := abs_add_le (b x) (b y)
      linarith [hb (x + y), hb x, hb y]
  have hb0 : b 0 = 0 := by
    have h0 := hadd 0 0
    simp only [add_zero] at h0
    linarith
  have hmul (x : ℝ) (n : ℕ) : b (n • x) = (n : ℝ) * b x := by
    induction n with
    | zero => simp [hb0]
    | succ n ih =>
      rw [succ_nsmul, hadd, ih, Nat.cast_succ]
      ring
  intro x
  have hx : b x = 0 := by
    by_contra hne
    have hp := abs_pos.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / |b x|)
    have hn' : 1 < (n : ℝ) * |b x| := (div_lt_iff₀ hp).mp hn
    have hbound := hb (n • x)
    rw [hmul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)] at hbound
    linarith
  rw [← he, hx, map_zero]

private lemma torus_character_integer (φ : DualGroup CircleT) :
    ∃ k : ℤ, ∀ x : CircleT, φ x = k • x := by
  let F : ℝ →+ CircleT := φ.toAddMonoidHom.comp torusQuotient
  have hq : Continuous torusQuotient := by
    exact continuous_quotient_mk'
  have hqo : IsOpenMap torusQuotient := by
    exact QuotientAddGroup.isOpenMap_coe
  have hF : Continuous F := φ.continuous.comp hq
  have hq1 : torusQuotient 1 = 0 :=
    (torusQuotient_eq_zero_iff 1).mpr ⟨1, by simp⟩
  have hF1 : F 1 = 0 := by
    change φ (torusQuotient 1) = 0
    rw [hq1, map_zero]
  let V : Set ℝ := {x | |x| < 1 / 8}
  have hVo : IsOpen V := isOpen_lt continuous_id.abs continuous_const
  have hV : IsOpen (F ⁻¹' (torusQuotient '' V)) :=
    (hqo V hVo).preimage hF
  have hV0 : (0 : ℝ) ∈ F ⁻¹' (torusQuotient '' V) := by
    refine ⟨0, ?_, ?_⟩
    · norm_num [V]
    · simp
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV 0 hV0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let d : ℕ := n + 1
  let t : ℝ := (d : ℝ)⁻¹
  have hd : 0 < (d : ℝ) := by unfold d; positivity
  have ht : 0 < t := inv_pos.mpr hd
  have htd : t < δ := by
    simpa [t, d, one_div] using hn
  have hdt : (d : ℝ) * t = 1 := mul_inv_cancel₀ hd.ne'
  have hlift (x : ℝ) (hx : |x| ≤ t) :
      ∃ y : ℝ, |y| < 1 / 8 ∧ torusQuotient y = F x := by
    have hx' : x ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hx.trans_lt htd
    exact hball hx'
  obtain ⟨y, hy, hye⟩ := hlift t (by rw [abs_of_pos ht])
  have hy0 : torusQuotient ((d : ℝ) * y) = 0 := by
    rw [← nsmul_eq_mul, map_nsmul, hye, ← map_nsmul, nsmul_eq_mul, hdt, hF1]
  obtain ⟨k, hk⟩ := (torusQuotient_eq_zero_iff _).mp hy0
  have hkt : (k : ℝ) * t = y := by
    rw [hk]
    calc
      (d : ℝ) * y * t = ((d : ℝ) * t) * y := by ring
      _ = y := by rw [hdt, one_mul]
  let D : ℝ →+ CircleT := F - k • torusQuotient
  have hDe (x : ℝ) : D x = F x - k • torusQuotient x := by
    simp [D]
  have hDt : D t = 0 := by
    rw [hDe, ← map_zsmul, zsmul_eq_mul, hkt, hye, sub_self]
  have hsmall (x : ℝ) :
      ∃ z : ℝ, |z| < 1 / 4 ∧ torusQuotient z = D x := by
    let j : ℤ := ⌊x / t⌋
    let u : ℝ := x - (j : ℝ) * t
    have hj : (j : ℝ) ≤ x / t := Int.floor_le _
    have hj' : x / t < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hu0 : 0 ≤ u := sub_nonneg.mpr ((le_div_iff₀ ht).mp hj)
    have hut : u < t := by
      have h := (div_lt_iff₀ ht).mp hj'
      unfold u
      linarith
    have hu : |u| ≤ t := by rw [abs_of_nonneg hu0]; exact hut.le
    obtain ⟨z, hz, hze⟩ := hlift u hu
    have hku : |(k : ℝ) * u| ≤ |y| := by
      rw [← hkt, abs_mul, abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
    have hDu : D u = D x := by
      unfold u
      rw [← zsmul_eq_mul, map_sub, map_zsmul, hDt, smul_zero, sub_zero]
    refine ⟨z - (k : ℝ) * u, ?_, ?_⟩
    · linarith [abs_sub z ((k : ℝ) * u)]
    · rw [map_sub, hze, ← zsmul_eq_mul, map_zsmul, ← hDe, hDu]
  have hzero := small_image_hom_zero D hsmall
  refine ⟨k, ?_⟩
  intro x
  obtain ⟨r, rfl⟩ := torusQuotient_surjective x
  have hr := hzero r
  rw [hDe] at hr
  exact sub_eq_zero.mp hr

private lemma torus_nsmul_surjective (d : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (fun x : Fin d → CircleT => n • x) := by
  intro x
  choose r hr using fun i => torusQuotient_surjective (x i)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨fun i => torusQuotient (r i / (n : ℝ)), ?_⟩
  funext i
  change n • torusQuotient (r i / (n : ℝ)) = x i
  rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn', hr]

private noncomputable def torusEval {d : ℕ} (x : Fin d → CircleT) :
    DualGroup (Fin d → CircleT) →+ CircleT where
  toFun χ := χ x
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def torusCoord {d : ℕ} (i : Fin d) :
    DualGroup (Fin d → CircleT) where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  continuous_toFun := continuous_apply i

private noncomputable def torusSingle {d : ℕ} (i : Fin d) :
    ContinuousAddMonoidHom CircleT (Fin d → CircleT) where
  toFun x j := if j = i then x else 0
  map_zero' := by
    funext j
    simp
  map_add' x y := by
    funext j
    by_cases h : j = i <;> simp [h]
  continuous_toFun := by
    apply continuous_pi
    intro j
    by_cases h : j = i
    · simp only [h, ↓reduceIte]
      exact continuous_id
    · simp only [h, ↓reduceIte]
      exact continuous_const

private noncomputable def torusCharacterMap (d : ℕ) :
    (Fin d → ℤ) →+ DualGroup (Fin d → CircleT) where
  toFun z := ∑ i, z i • torusCoord i
  map_zero' := by simp
  map_add' z w := by
    simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

private lemma torusCharacterMap_surjective (d : ℕ) :
    Function.Surjective (torusCharacterMap d) := by
  classical
  intro χ
  choose z hz using fun i : Fin d => torus_character_integer (χ.comp (torusSingle i))
  refine ⟨z, ?_⟩
  apply ContinuousAddMonoidHom.ext
  intro x
  have hx : (∑ i : Fin d, torusSingle i (x i)) = x := by
    funext j
    rw [Finset.sum_apply]
    change ∑ c : Fin d, (if j = c then x c else 0) = x j
    simp
  change torusEval x (∑ i : Fin d, z i • torusCoord i) = χ x
  rw [map_sum]
  calc
    (∑ i : Fin d, torusEval x (z i • torusCoord i)) =
        ∑ i : Fin d, χ (torusSingle i (x i)) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [map_zsmul]
      exact (hz i (x i)).symm
    _ = χ x := by rw [← map_sum, hx]

/-- The continuous dual group of the `d`-torus `Fin d → CircleT` is torsion-free and of finite
rank over `ℚ`. -/
theorem dualGroup_torus_torsionFree_finiteRank (d : ℕ) :
    IsAddTorsionFree (DualGroup (Fin d → CircleT)) ∧
      Module.Finite ℚ (TensorProduct ℤ ℚ (DualGroup (Fin d → CircleT))) := by
  constructor
  · constructor
    intro n hn χ ψ _ h
    apply ContinuousAddMonoidHom.ext
    intro x
    obtain ⟨y, rfl⟩ := torus_nsmul_surjective d hn x
    rw [map_nsmul, map_nsmul]
    have he := congrArg (torusEval y) h
    rw [map_nsmul, map_nsmul] at he
    exact he
  · haveI : Module.Finite ℤ (DualGroup (Fin d → CircleT)) :=
      Module.Finite.of_surjective (torusCharacterMap d).toIntLinearMap
        (torusCharacterMap_surjective d)
    infer_instance

end GaussianCocycles
