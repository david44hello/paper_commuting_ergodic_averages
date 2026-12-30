-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs
public import SpectralErgodicAverages.Proofs.Sec2_Selection
public import SpectralErgodicAverages.Proofs.Sec3_WordDistance
public import SpectralErgodicAverages.Proofs.Sec4_Transfer
public import SpectralErgodicAverages.Proofs.Sec5_PathCoupling
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Probability.Kernel.Composition.MapComap

@[expose] public section

/-!
# Section 5 (Part 2) & Section 1: Main Theorems 2 (`thm:main`) and 1 (`thm:singular`)
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace SpectralErgodicAverages

private lemma orth_closed_span
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : E) (s : Set E)
    (h : ∀ u ∈ s, inner ℂ F u = 0) :
    ∀ u ∈ (Submodule.span ℂ s).topologicalClosure, inner ℂ F u = 0 := by
  have hs : ∀ u ∈ Submodule.span ℂ s, inner ℂ F u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
  have hc : IsClosed {u : E | inner ℂ F u = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  intro u hu
  change u ∈ closure (↑(Submodule.span ℂ s) : Set E) at hu
  exact closure_minimal (fun x hx => hs x hx) hc hu

private lemma projection_spec
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (m : SubSigmaAlgebra X) (F : Lp ℂ 2 μ) :
    (((condExpL2 ℂ ℂ m.le F : lpMeas ℂ ℂ m.ms 2 μ) : Lp ℂ 2 μ) : X → ℂ)
        =ᵐ[μ] μ[(F : X → ℂ) | m.ms] ∧
    ∀ G : Lp ℂ 2 μ,
      inner ℂ ((condExpL2 ℂ ℂ m.le F : lpMeas ℂ ℂ m.ms 2 μ) : Lp ℂ 2 μ) G =
      inner ℂ F ((condExpL2 ℂ ℂ m.le G : lpMeas ℂ ℂ m.ms 2 μ) : Lp ℂ 2 μ) := by
  refine ⟨?_, fun G => inner_condExpL2_left_eq_right m.le⟩
  let Q : Lp ℂ 2 μ := (condExpL2 ℂ ℂ m.le F : lpMeas ℂ ℂ m.ms 2 μ)
  have hQ_m : AEStronglyMeasurable[m.ms] (Q : X → ℂ) μ :=
    aestronglyMeasurable_condExpL2 m.le F
  have hQ_int : Integrable (Q : X → ℂ) μ :=
    (Lp.memLp Q).integrable one_le_two
  have hF_int : Integrable (F : X → ℂ) μ :=
    (Lp.memLp F).integrable one_le_two
  have : IsFiniteMeasure (μ.trim m.le) := isFiniteMeasure_trim m.le
  have : SigmaFinite (μ.trim m.le) := inferInstance
  refine ae_eq_condExp_of_forall_setIntegral_eq m.le hF_int
    (fun s _ _ => hQ_int.integrableOn) ?_ hQ_m
  intro s hs _
  exact integral_condExpL2_eq m.le F hs (measure_ne_top μ s)

private lemma centered_rep
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℂ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g)
    (m : SubSigmaAlgebra X)
    (he : g =ᵐ[μ] fun x => f x - μ[f | m.ms] x) :
    hg.memLp_two.toLp g = hf.centeredToLp (μ := μ) m := by
  let F : Lp ℂ 2 μ := hf.memLp_two.toLp f
  let G : Lp ℂ 2 μ := hg.memLp_two.toLp g
  let Q : Lp ℂ 2 μ := (condExpL2 ℂ ℂ m.le F : lpMeas ℂ ℂ m.ms 2 μ)
  have hF : (F : X → ℂ) =ᵐ[μ] f := hf.memLp_two.coeFn_toLp
  have hG : (G : X → ℂ) =ᵐ[μ] g := hg.memLp_two.coeFn_toLp
  have hQ : (Q : X → ℂ) =ᵐ[μ] μ[f | m.ms] :=
    (projection_spec m F).1.trans (condExp_congr_ae hF)
  change G = F - Q
  apply Lp.ext
  filter_upwards [hF, hG, hQ, he, Lp.coeFn_sub F Q] with x hx hy hz hw hs
  rw [hs, Pi.sub_apply, hx, hy, hz, hw]

private lemma centered_inner_of_condExp_zero
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : IsBoundedMeasurable f)
    (m : SubSigmaAlgebra X) (u : Lp ℂ 2 μ)
    (hu : μ[(u : X → ℂ) | m.ms] =ᵐ[μ] 0) :
    inner ℂ (hf.centeredToLp m) u =
      inner ℂ (hf.memLp_two.toLp f) u := by
  let F : Lp ℂ 2 μ := hf.memLp_two.toLp f
  have hz : ((condExpL2 ℂ ℂ m.le u : lpMeas ℂ ℂ m.ms 2 μ) : Lp ℂ 2 μ) = 0 := by
    apply Lp.ext
    exact (projection_spec m u).1.trans (hu.trans (Lp.coeFn_zero ..).symm)
  unfold IsBoundedMeasurable.centeredToLp
  rw [inner_sub_left, (projection_spec m F).2 u, hz, inner_zero_right, sub_zero]

private lemma bounded_bessel_mem
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} {π : X → Y} {u : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBoundedSet μ S π) :
    u ∈ besselSubspace μ S π := by
  obtain ⟨_, b, hb⟩ := hu
  have hs : u ∈ condBesselAllSet μ S π := Set.mem_iUnion.mpr ⟨b, hb⟩
  change u ∈ closure (↑(Submodule.span ℂ (condBesselAllSet μ S π)) : Set (Lp ℂ 2 μ))
  exact subset_closure (Submodule.subset_span hs)

private lemma bounded_bessel_generator
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} {π : X → Y} {u : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBoundedSet μ S π) :
    u ∈ boundedBesselSubspace μ S π := by
  change u ∈ closure
    (↑(Submodule.span ℂ (condBesselBoundedSet μ S π)) : Set (Lp ℂ 2 μ))
  exact subset_closure (Submodule.subset_span hu)

private noncomputable def barFun {X : Type} (f : X → ℂ) : X → ℂ :=
  fun x => starRingEnd ℂ (f x)

private lemma bounded_bar
    {X : Type} [MeasurableSpace X] {f : X → ℂ}
    (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (barFun f) := by
  obtain ⟨hm, C, hC⟩ := hf
  refine ⟨Complex.continuous_conj.measurable.comp hm, C, ?_⟩
  intro x
  simpa [barFun] using hC x

private lemma normalize_other_coordinates
    {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}
    (lam : SelectedJoining sys W) (i : Fin k)
    (g : Fin k → X → ℂ) (hg : ∀ l, IsBoundedMeasurable (g l))
    (hnz : (∫ y : Fin k → X, ∏ l, g l (y l) ∂lam.law) ≠ 0) :
    ∃ a : Fin k → X → ℂ,
      a i = g i ∧
      (∀ l, IsBoundedMeasurable (a l)) ∧
      (∀ l, l ≠ i → ∀ x, ‖a l x‖ ≤ 1) ∧
      (∫ y : Fin k → X, ∏ l, a l (y l) ∂lam.law) ≠ 0 := by
  choose C hC using fun l => (hg l).2
  let c : Fin k → ℂ := fun l =>
    if l = i then 1 else ((max 1 (C l) : ℝ) : ℂ)⁻¹
  let a : Fin k → X → ℂ := fun l x => c l * g l x
  have hpos (l : Fin k) : 0 < max 1 (C l) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc (l : Fin k) : c l ≠ 0 := by
    by_cases h : l = i
    · simp [c, h]
    · have hr : ((max 1 (C l) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (hpos l).ne'
      simp [c, h, hr]
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · funext x
    simp [a, c]
  · intro l
    refine ⟨measurable_const.mul (hg l).1, ‖c l‖ * C l, ?_⟩
    intro x
    dsimp [a]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC l x) (norm_nonneg _)
  · intro l hli x
    dsimp [a, c]
    simp only [hli, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hpos l), inv_mul_le_iff₀ (hpos l), mul_one]
    exact (hC l x).trans (le_max_right _ _)
  · have he :
        (∫ y : Fin k → X, ∏ l, a l (y l) ∂lam.law) =
          (∏ l, c l) * ∫ y : Fin k → X, ∏ l, g l (y l) ∂lam.law := by
      simp only [a, Finset.prod_mul_distrib, integral_const_mul]
    rw [he]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => hc l) hnz

private lemma disintegration_map_id
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π : X → Y) (hπ : Measurable π) :
    (μ.map π) ⊗ₘ condDistrib id π μ = μ.map (fun x => (π x, x)) :=
  compProd_map_condDistrib hπ.aemeasurable measurable_id.aemeasurable

private lemma integral_on_fibers
    {X Y E : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π : X → Y) (hπ : Measurable π)
    (F : Y × X → E)
    (hm : AEStronglyMeasurable F (μ.map (fun x => (π x, x))))
    (hi : Integrable (fun x => F (π x, x)) μ) :
    (∫ w, ∫ x, F (w, x) ∂condDistrib id π μ w ∂μ.map π) =
      ∫ x, F (π x, x) ∂μ := by
  have hq : Measurable (fun x => (π x, x)) := hπ.prodMk measurable_id
  have hi' : Integrable F ((μ.map π) ⊗ₘ condDistrib id π μ) := by
    rw [disintegration_map_id π hπ]
    exact (integrable_map_measure hm hq.aemeasurable).mpr hi
  calc
    _ = ∫ z, F z ∂((μ.map π) ⊗ₘ condDistrib id π μ) :=
      (Measure.integral_compProd hi').symm
    _ = _ := by
      rw [disintegration_map_id π hπ]
      exact integral_map hq.aemeasurable hm

private lemma ae_on_fibers
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π : X → Y) (hπ : Measurable π)
    {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ w ∂(μ.map π), ∀ᵐ x ∂(condDistrib id π μ w), p x := by
  let N := toMeasurable μ {x | ¬ p x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hnull : μ N = 0 := by
    rw [show N = toMeasurable μ {x | ¬ p x} from rfl,
      measure_toMeasurable]
    exact ae_iff.mp hp
  have hq : Measurable (fun x => (π x, x)) := hπ.prodMk measurable_id
  have hpair : ∀ᵐ z : Y × X ∂((μ.map π) ⊗ₘ condDistrib id π μ), z.2 ∉ N := by
    rw [disintegration_map_id π hπ]
    apply (ae_map_iff hq.aemeasurable (measurable_snd hN.compl)).mpr
    rw [ae_iff]
    simpa using hnull
  have hdis : ∀ᵐ w ∂(μ.map π), ∀ᵐ x ∂condDistrib id π μ w, x ∉ N :=
    Measure.ae_ae_of_ae_compProd hpair
  filter_upwards [hdis] with w hw
  filter_upwards [hw] with x hx
  by_contra hn
  exact hx (subset_toMeasurable μ {x | ¬ p x} hn)

private lemma bounded_mul_fun
    {X : Type} [MeasurableSpace X] {f g : X → ℂ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun x => f x * g x) := by
  obtain ⟨hf, C, hC⟩ := hf
  obtain ⟨hg, D, hD⟩ := hg
  refine ⟨hf.mul hg, C * D, ?_⟩
  intro x
  rw [norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

private lemma bounded_coordinate_product
    {k : ℕ} {X : Type} [MeasurableSpace X]
    (a : Fin k → X → ℂ) (ha : ∀ l, IsBoundedMeasurable (a l))
    (s : Finset (Fin k)) :
    IsBoundedMeasurable (fun y : Fin k → X => ∏ l ∈ s, a l (y l)) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact ⟨measurable_const, 1, fun _ => le_of_eq (norm_one)⟩
  | @insert l s hl ih =>
      simp only [Finset.prod_insert hl]
      apply bounded_mul_fun _ ih
      obtain ⟨hm, C, hC⟩ := ha l
      exact ⟨hm.comp (measurable_pi_apply l), C, fun y => hC (y l)⟩

private lemma transfer_integral
    {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}
    (lam : SelectedJoining sys W)
    (i j : Fin k) (_hij : i ≠ j)
    (a : Fin k → X → ℂ) (ha : ∀ l, IsBoundedMeasurable (a l))
    (u : X → ℂ) (hu : MemLp u 2 μ) :
    (∀ v : X → ℂ, MemLp v 2 μ →
      (∫ x, transferOp lam i j a u x * v x ∂μ) =
        ∫ y : Fin k → X, u (y i) * v (y j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, a l (y l) ∂lam.law) ∧
    (IsBoundedMeasurable u → IsBoundedMeasurable (transferOp lam i j a u)) := by
  let R : (Fin k → X) → ℂ := fun y =>
    ∏ l ∈ (Finset.univ.erase i).erase j, a l (y l)
  have hR : IsBoundedMeasurable R :=
    bounded_coordinate_product a ha ((Finset.univ.erase i).erase j)
  have hi : MeasurePreserving (fun y : Fin k → X => y i) lam.law μ :=
    ⟨measurable_pi_apply i, lam.marginal i⟩
  have hj : MeasurePreserving (fun y : Fin k → X => y j) lam.law μ :=
    ⟨measurable_pi_apply j, lam.marginal j⟩
  constructor
  · intro v hv
    let q : (Fin k → X) → X × (Fin k → X) := fun y => (y j, y)
    let F : X × (Fin k → X) → ℂ :=
      fun z => u (z.2 i) * v z.1 * R z.2
    have hq : Measurable q := (measurable_pi_apply j).prodMk measurable_id
    have hqi : MeasurePreserving (fun z : X × (Fin k → X) => z.2 i)
        (lam.law.map q) μ := by
      have hm : Measurable (fun z : X × (Fin k → X) => z.2 i) :=
        (measurable_pi_apply i).comp measurable_snd
      refine ⟨hm, ?_⟩
      rw [Measure.map_map hm hq]
      exact lam.marginal i
    have hqj : MeasurePreserving (Prod.fst : X × (Fin k → X) → X)
        (lam.law.map q) μ := by
      refine ⟨measurable_fst, ?_⟩
      rw [Measure.map_map measurable_fst hq]
      exact lam.marginal j
    have hm : AEStronglyMeasurable F (lam.law.map q) :=
      ((hu.comp_measurePreserving hqi).aestronglyMeasurable.mul
        (hv.comp_measurePreserving hqj).aestronglyMeasurable).mul
        (hR.1.comp measurable_snd).aestronglyMeasurable
    have huv : Integrable (fun y : Fin k → X => u (y i) * v (y j)) lam.law :=
      (hu.comp_measurePreserving hi).integrable_mul (hv.comp_measurePreserving hj)
    obtain ⟨C, hC⟩ := hR.2
    have hint : Integrable (fun y => F (q y)) lam.law := by
      refine (huv.norm.mul_const C).mono'
        (huv.aestronglyMeasurable.mul hR.1.aestronglyMeasurable) ?_
      filter_upwards with y
      change ‖u (y i) * v (y j) * R y‖ ≤ ‖u (y i) * v (y j)‖ * C
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)
    have he := integral_on_fibers (μ := lam.law)
      (fun y : Fin k → X => y j) (measurable_pi_apply j) F hm hint
    rw [lam.marginal j] at he
    refine Eq.trans ?_ he
    apply integral_congr_ae
    filter_upwards with x
    unfold transferOp
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    change u (y i) * R y * v x = u (y i) * v x * R y
    exact mul_right_comm _ _ _
  · intro hub
    have hfun : IsBoundedMeasurable (fun y : Fin k → X => u (y i) * R y) := by
      apply bounded_mul_fun _ hR
      obtain ⟨hm, C, hC⟩ := hub
      exact ⟨hm.comp (measurable_pi_apply i), C, fun y => hC (y i)⟩
    obtain ⟨hm, C, hC⟩ := hfun
    let κ := condDistrib id (fun y : Fin k → X => y j) lam.law
    refine ⟨?_, C, ?_⟩
    · exact (hm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    · intro x
      have hb := norm_integral_le_of_norm_le_const (μ := κ x)
        (f := fun y : Fin k → X => u (y i) * R y) (ae_of_all _ hC)
      simpa [transferOp, κ, R] using hb

private lemma transfer_scalar_ae
    {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}
    (lam : SelectedJoining sys W)
    (i j : Fin k) (a : Fin k → X → ℂ)
    (u v : X → ℂ) (c : ℂ)
    (he : v =ᵐ[μ] fun x => c * u x) :
    transferOp lam i j a v =ᵐ[μ] fun x => c * transferOp lam i j a u x := by
  have hi : MeasurePreserving (fun y : Fin k → X => y i) lam.law μ :=
    ⟨measurable_pi_apply i, lam.marginal i⟩
  have he' : ∀ᵐ y : Fin k → X ∂lam.law, v (y i) = c * u (y i) :=
    hi.quasiMeasurePreserving.ae he
  have hd := ae_on_fibers (fun y : Fin k → X => y j) (measurable_pi_apply j) he'
  rw [lam.marginal j] at hd
  filter_upwards [hd] with x hx
  unfold transferOp
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  rw [hy, mul_assoc]

private lemma transfer_bessel_bounded
    {k : ℕ} (hk : 3 ≤ k)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (i j : Fin k) (hij : i ≠ j)
    (a : Fin k → X → ℂ) (ha : ∀ l, IsBoundedMeasurable (a l))
    (ha1 : ∀ l, l ≠ i → l ≠ j → ∀ x, ‖a l x‖ ≤ 1)
    (b : ℝ) (v : Lp ℂ 2 μ)
    (hv : v ∈ condBesselBall μ (sys.S i) (W i).proj b) :
    ∃ C : ℝ, ∀ᵐ x ∂μ, ‖transferOp lam i j a v x‖ ≤ C := by
  let C : ℝ := max 1 b
  let c : ℂ := (C : ℂ)⁻¹
  let v₁ : Lp ℂ 2 μ := c • v
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : 0 ≤ b := hv.1
  have hbc : b ≤ C := le_max_right _ _
  have hc : ‖c‖ = C⁻¹ := by
    simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC]
  have hv₁ : (v₁ : X → ℂ) =ᵐ[μ] fun x => c * v x := by
    exact Lp.coeFn_smul _ _
  have hzero (x : X) : zpowMap (sys.S i) 0 x = x := by
    change (((sys.S i).toEquiv : Equiv.Perm X) ^ ((0 : ℕ) : ℤ)) x = x
    simp
  have hfib : ∀ᵐ w ∂(W i).baseLaw,
      (∫ x, ‖v₁ x‖ ^ 2 ∂((W i).fiberLaw w)) ≤ 1 := by
    have he := ae_on_fibers (W i).proj (W i).measurable_proj hv₁
    filter_upwards [hv.2.2, he] with w hw hew
    have htest := (hw {0} (fun _ => 1)).2
    have hsq : (∫ x, ‖v x‖ ^ 2 ∂((W i).fiberLaw w)) ≤ b ^ 2 := by
      simpa [DirectionalFactor.fiberLaw, hzero] using htest
    calc
      (∫ x, ‖v₁ x‖ ^ 2 ∂((W i).fiberLaw w)) =
          (C⁻¹) ^ 2 * ∫ x, ‖v x‖ ^ 2 ∂((W i).fiberLaw w) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [hew] with x hx
        rw [hx, norm_mul, hc, mul_pow]
      _ ≤ (C⁻¹) ^ 2 * C ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact hsq.trans (pow_le_pow_left₀ hb hbc 2)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hC.ne', one_pow]
  have ht := (lemma_4_word_transfer hk sys W lam i j hij a ha ha1).2.2.2 v₁ hfib
  have he := transfer_scalar_ae lam i j a v v₁ c hv₁
  refine ⟨C, ?_⟩
  filter_upwards [ht, he] with x hx hex
  rw [hex, norm_mul, hc, inv_mul_le_iff₀ hC, mul_one] at hx
  exact hx

private lemma transfer_orth
    {k : ℕ} (hk : 3 ≤ k)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (i j : Fin k) (hij : i ≠ j)
    (a : Fin k → X → ℂ) (ha : ∀ l, IsBoundedMeasurable (a l))
    (ha1 : ∀ l, l ≠ i → l ≠ j → ∀ x, ‖a l x‖ ≤ 1)
    (G P : Lp ℂ 2 μ)
    (hG : (G : X → ℂ) =ᵐ[μ] a i)
    (hP : (P : X → ℂ) =ᵐ[μ] transferOp lam i j a (a i))
    (horth : ∀ u ∈ boundedBesselSubspace μ (sys.S i) (W i).proj,
      inner ℂ G u = 0) :
    P ∈ besselOrthSubspace μ (sys.S j) (W j).proj := by
  let a' : Fin k → X → ℂ := fun l => barFun (a l)
  have ha' : ∀ l, IsBoundedMeasurable (a' l) := fun l => bounded_bar (ha l)
  have ha'1 : ∀ l, l ≠ j → l ≠ i → ∀ x, ‖a' l x‖ ≤ 1 := by
    intro l hlj hli x
    simpa [a', barFun] using ha1 l hli hlj x
  have hbar (x : X) :
      starRingEnd ℂ (transferOp lam i j a (a i) x) =
        transferOp lam i j a' (a' i) x := by
    unfold transferOp
    rw [← integral_conj]
    simp only [a', barFun, map_mul, map_prod]
  have hgen : ∀ v ∈ condBesselAllSet μ (sys.S j) (W j).proj,
      inner ℂ P v = 0 := by
    intro v hv
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hv
    obtain ⟨V, hV, hVb⟩ :=
      (lemma_4_word_transfer hk sys W lam j i hij.symm a' ha' ha'1).1 b v hb
    obtain ⟨C, hC⟩ :=
      transfer_bessel_bounded hk sys W lam j i hij.symm a' ha' ha'1 b v hb
    have hVH : V ∈ boundedBesselSubspace μ (sys.S i) (W i).proj := by
      apply bounded_bessel_generator
      refine ⟨⟨C, ?_⟩, b, hVb⟩
      filter_upwards [hV, hC] with x hx hcx
      rw [hx]
      exact hcx
    have hforward := (transfer_integral lam i j hij a' ha' (a' i)
      (ha' i).memLp_two).1 v (Lp.memLp v)
    have hreverse := (transfer_integral lam j i hij.symm a' ha' v
      (Lp.memLp v)).1 (a' i) (ha' i).memLp_two
    calc
      inner ℂ P v =
          ∫ x, transferOp lam i j a' (a' i) x * v x ∂μ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hP] with x hx
        change v x * starRingEnd ℂ (P x) = _
        rw [hx, hbar, mul_comm]
      _ = ∫ x, transferOp lam j i a' v x * a' i x ∂μ := by
        rw [hforward, hreverse]
        apply integral_congr_ae
        filter_upwards with y
        rw [Finset.erase_right_comm, mul_comm (a' i (y i)) (v (y j))]
      _ = inner ℂ G V := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hG, hV] with x hx hy
        change _ = V x * starRingEnd ℂ (G x)
        rw [hx, hy]
        rfl
      _ = 0 := horth V hVH
  have hall : ∀ v ∈ besselSubspace μ (sys.S j) (W j).proj,
      inner ℂ P v = 0 :=
    orth_closed_span P _ hgen
  intro v hv
  rw [← inner_conj_symm, hall v hv, map_zero]

private lemma split_product
    {k : ℕ} (i j : Fin k) (hij : i ≠ j) (a : Fin k → ℂ) :
    (∏ l, a l) = a i * a j * ∏ l ∈ (Finset.univ.erase i).erase j, a l := by
  have hj : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  rw [mul_assoc, Finset.mul_prod_erase _ _ hj,
    Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private lemma transfer_replacement_integral
    {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}
    (lam : SelectedJoining sys W)
    (i j : Fin k) (hij : i ≠ j)
    (a : Fin k → X → ℂ) (ha : ∀ l, IsBoundedMeasurable (a l))
    (v : X → ℂ) (hv : IsBoundedMeasurable v) :
    (∫ y : Fin k → X, ∏ l, Function.update a j v l (y l) ∂lam.law) =
      ∫ x, transferOp lam i j a (a i) x * v x ∂μ := by
  rw [(transfer_integral lam i j hij a ha (a i) (ha i).memLp_two).1 v hv.memLp_two]
  apply integral_congr_ae
  filter_upwards with y
  rw [split_product i j hij (fun l => Function.update a j v l (y l))]
  simp only [Function.update_of_ne hij, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

private lemma transfer_replacement_nonzero
    {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}
    (lam : SelectedJoining sys W)
    (i j : Fin k) (hij : i ≠ j)
    (a : Fin k → X → ℂ) (ha : ∀ l, IsBoundedMeasurable (a l))
    (hnz : (∫ y : Fin k → X, ∏ l, a l (y l) ∂lam.law) ≠ 0)
    (p : X → ℂ) (hp : IsBoundedMeasurable p)
    (he : p = transferOp lam i j a (a i)) :
    (∫ y : Fin k → X, ∏ l, Function.update a j (barFun p) l (y l) ∂lam.law) ≠ 0 := by
  have htest : (∫ x, p x * a j x ∂μ) ≠ 0 := by
    have h := transfer_replacement_integral lam i j hij a ha (a j) (ha j)
    rw [← he] at h
    have hu : Function.update a j (a j) = a := by
      funext l
      by_cases hl : l = j
      · subst l
        rw [Function.update_self]
      · rw [Function.update_of_ne hl]
    rw [hu] at h
    rw [← h]
    exact hnz
  rw [transfer_replacement_integral lam i j hij a ha (barFun p) (bounded_bar hp), ← he]
  let P : Lp ℂ 2 μ := hp.memLp_two.toLp p
  have hP : (P : X → ℂ) =ᵐ[μ] p := hp.memLp_two.coeFn_toLp
  intro hz
  have hPP : inner ℂ P P = 0 := by
    rw [L2.inner_def, ← hz]
    apply integral_congr_ae
    filter_upwards [hP] with x hx
    change P x * starRingEnd ℂ (P x) = _
    rw [hx]
    rfl
  have hzero : P = 0 := inner_self_eq_zero.mp hPP
  have hpzero : p =ᵐ[μ] 0 := by
    rw [hzero] at hP
    exact hP.symm.trans (Lp.coeFn_zero ..)
  apply htest
  calc
    (∫ x, p x * a j x ∂μ) = ∫ _ : X, (0 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hpzero] with x hx
      simp [hx]
    _ = 0 := integral_zero _ _

private lemma exists_orthogonal_replacement
    {k : ℕ} (hk : 3 ≤ k)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (i j : Fin k) (hij : i ≠ j)
    (g : Fin k → X → ℂ) (hg : ∀ l, IsBoundedMeasurable (g l))
    (hcent : μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (horth : ∀ u ∈ boundedBesselSubspace μ (sys.S i) (W i).proj,
      inner ℂ ((hg i).memLp_two.toLp (g i)) u = 0)
    (hnz : (∫ y : Fin k → X, ∏ l, g l (y l) ∂lam.law) ≠ 0) :
    ∃ (a : Fin k → X → ℂ) (p : X → ℂ) (P : Lp ℂ 2 μ),
      (∀ l, IsBoundedMeasurable (a l)) ∧
      IsBoundedMeasurable p ∧
      a j = barFun p ∧
      (P : X → ℂ) =ᵐ[μ] p ∧
      μ[p | (W j).sigmaAlgebra.ms] =ᵐ[μ] 0 ∧
      P ∈ besselOrthSubspace μ (sys.S j) (W j).proj ∧
      (∫ y : Fin k → X, ∏ l, a l (y l) ∂lam.law) ≠ 0 := by
  obtain ⟨a, hai, ha, ha1, hna⟩ :=
    normalize_other_coordinates lam i g hg hnz
  let G : Lp ℂ 2 μ := (hg i).memLp_two.toLp (g i)
  let p := transferOp lam i j a (a i)
  have hp : IsBoundedMeasurable p :=
    (transfer_integral lam i j hij a ha (a i) (ha i).memLp_two).2 (ha i)
  let P : Lp ℂ 2 μ := hp.memLp_two.toLp p
  have hP : (P : X → ℂ) =ᵐ[μ] p := hp.memLp_two.coeFn_toLp
  have hGg : (G : X → ℂ) =ᵐ[μ] g i := (hg i).memLp_two.coeFn_toLp
  have hG : (G : X → ℂ) =ᵐ[μ] a i := by
    rw [hai]
    exact hGg
  have ha' : ∀ l, l ≠ i → l ≠ j → ∀ x, ‖a l x‖ ≤ 1 :=
    fun l hli _ => ha1 l hli
  have hD := transfer_orth hk sys W lam i j hij a ha ha' G P hG hP horth
  have hCG : μ[(G : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 :=
    (condExp_congr_ae hGg).trans hcent
  have hCT := (lemma_4_word_transfer hk sys W lam i j hij a ha ha').2.2.1 G hCG
  have he : transferOp lam i j a G =ᵐ[μ] p := by
    have hG' : (G : X → ℂ) =ᵐ[μ] fun x => (1 : ℂ) * a i x := by
      simpa using hG
    simpa [p] using transfer_scalar_ae lam i j a (a i) G 1 hG'
  have hCp : μ[p | (W j).sigmaAlgebra.ms] =ᵐ[μ] 0 :=
    (condExp_congr_ae he.symm).trans hCT
  refine ⟨Function.update a j (barFun p), p, P, ?_, hp,
    Function.update_self _ _ _, hP, hCp, hD, ?_⟩
  · intro l
    by_cases hl : l = j
    · subst l
      rw [Function.update_self]
      exact bounded_bar hp
    · rw [Function.update_of_ne hl]
      exact ha l
  · exact transfer_replacement_nonzero lam i j hij a ha hna p hp rfl

private def EndpointMarginal
    {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    (ν : Measure Ω) (μ : Measure X) [IsProbabilityMeasure μ]
    (A : Ω → X) (π : X → Y) (mC : SubSigmaAlgebra Ω) : Prop :=
  ∀ (h : X → ℂ) (g : Ω → ℂ), IsBoundedMeasurable h →
    Measurable[mC.ms] g → (∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) →
    (∫ ω, h (A ω) * g ω ∂ν) =
      ∫ ω, (∫ x, h x ∂(condDistrib id π μ (π (A ω)))) * g ω ∂ν

private def EndpointProduct
    {Ω X YA YB : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace YA] [MeasurableSpace YB]
    (ν : Measure Ω) (μ : Measure X) [IsProbabilityMeasure μ]
    (A B : Ω → X) (πA : X → YA) (πB : X → YB) : Prop :=
  ∀ (hA hB : X → ℂ) (g : YA × YB → ℂ),
    IsBoundedMeasurable hA → IsBoundedMeasurable hB →
    Measurable g → (∃ C : ℝ, ∀ p, ‖g p‖ ≤ C) →
    (∫ ω, hA (A ω) * hB (B ω) * g (πA (A ω), πB (B ω)) ∂ν) =
      ∫ ω, (∫ x, hA x ∂(condDistrib id πA μ (πA (A ω)))) *
        (∫ y, hB y ∂(condDistrib id πB μ (πB (B ω)))) *
        g (πA (A ω), πB (B ω)) ∂ν

private def EndpointDensity
    {Ω X YA YB : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace YA] [MeasurableSpace YB]
    (ν : Measure Ω) (A B : Ω → X) (πA : X → YA) (πB : X → YB) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ s : Set (YA × YB), MeasurableSet s →
    ν.map (fun ω => (πA (A ω), πB (B ω))) s ≤
      ENNReal.ofReal M * ((ν.map (πA ∘ A)).prod (ν.map (πB ∘ B))) s

/-! ### Helper infrastructure for `periodic_component` -/

private def piClosure {α : Type} (b : Set (Set α)) : Set (Set α) :=
  {t | ∃ s : Finset (Set α), (∀ u ∈ s, u ∈ b) ∧ t = ⋂ u ∈ s, u}

private lemma piClosure_countable {α : Type} {b : Set (Set α)} (hb : b.Countable) :
    (piClosure b).Countable := by
  have : Countable b := hb.to_subtype
  have hsub : piClosure b ⊆ Set.range (fun s : Finset b => ⋂ u ∈ s, (u : Set α)) := by
    rintro t ⟨s, hs, rfl⟩
    refine ⟨s.attach.map ⟨fun x => ⟨x.1, hs x.1 x.2⟩, fun x y h => by
      cases x; cases y; simpa using h⟩, ?_⟩
    ext x
    simp only [Set.mem_iInter, Finset.mem_map, Finset.mem_attach,
      true_and, Subtype.exists, forall_exists_index]
    constructor
    · intro h u hu
      exact h ⟨u, hs u hu⟩ u hu rfl
    · rintro h ⟨u, _⟩ v hv hv'
      cases hv'
      exact h v hv
  exact (Set.countable_range _).mono hsub

private lemma piClosure_isPiSystem {α : Type} (b : Set (Set α)) :
    IsPiSystem (piClosure b) := by
  classical
  rintro t₁ ⟨s₁, hs₁, rfl⟩ t₂ ⟨s₂, hs₂, rfl⟩ _
  refine ⟨s₁ ∪ s₂, fun u hu => by
    rcases Finset.mem_union.mp hu with h | h
    · exact hs₁ u h
    · exact hs₂ u h, ?_⟩
  ext x
  simp [or_imp, forall_and]

private lemma univ_mem_piClosure {α : Type} (b : Set (Set α)) :
    Set.univ ∈ piClosure b :=
  ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩

private lemma generateFrom_piClosure {α : Type} (b : Set (Set α)) :
    MeasurableSpace.generateFrom (piClosure b) = MeasurableSpace.generateFrom b := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_le ?_
    rintro t ⟨s, hs, rfl⟩
    exact MeasurableSet.biInter s.countable_toSet fun u hu =>
      MeasurableSpace.measurableSet_generateFrom (hs u hu)
  · refine MeasurableSpace.generateFrom_le fun u hu =>
      MeasurableSpace.measurableSet_generateFrom ⟨{u}, by simpa using hu, by simp⟩

private lemma setIntegral_eq_of_piSystem
    {Ω : Type} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    (m : SubSigmaAlgebra Ω) (Pset : Set (Set Ω))
    (hgen : m.ms = MeasurableSpace.generateFrom Pset)
    (hpi : IsPiSystem Pset) (huniv : Set.univ ∈ Pset)
    {φ₁ φ₂ : Ω → ℂ} (h₁ : Integrable φ₁ ρ) (h₂ : Integrable φ₂ ρ)
    (hP : ∀ s ∈ Pset, (∫ ω in s, φ₁ ω ∂ρ) = ∫ ω in s, φ₂ ω ∂ρ) :
    ∀ s : Set Ω, MeasurableSet[m.ms] s →
      (∫ ω in s, φ₁ ω ∂ρ) = ∫ ω in s, φ₂ ω ∂ρ := by
  have huniv_eq : (∫ ω, φ₁ ω ∂ρ) = ∫ ω, φ₂ ω ∂ρ := by
    simpa [Measure.restrict_univ] using hP Set.univ huniv
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic t ht => exact hP t ht
  | compl t htm ih =>
      have htm' : MeasurableSet t := m.le t htm
      have h1c := integral_add_compl htm' h₁
      have h2c := integral_add_compl htm' h₂
      rw [ih, huniv_eq] at h1c
      exact add_left_cancel (h1c.trans h2c.symm)
  | iUnion f hdisj hfm ih =>
      have hfm' : ∀ i, MeasurableSet (f i) := fun i => m.le (f i) (hfm i)
      rw [integral_iUnion hfm' hdisj h₁.integrableOn,
        integral_iUnion hfm' hdisj h₂.integrableOn]
      congr 1
      ext i
      exact ih i

private noncomputable def dyadicFloor (n : ℕ) (x : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ n * x⌋ : ℝ) / (2 : ℝ) ^ n

private lemma dyadicFloor_le (n : ℕ) (x : ℝ) : dyadicFloor n x ≤ x := by
  unfold dyadicFloor
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hp, mul_comm]
  exact Int.floor_le _

private lemma dyadicFloor_gt (n : ℕ) (x : ℝ) : x - 1 / (2 : ℝ) ^ n < dyadicFloor n x := by
  unfold dyadicFloor
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h := Int.sub_one_lt_floor ((2 : ℝ) ^ n * x)
  have h2 : x - 1 / (2 : ℝ) ^ n = ((2 : ℝ) ^ n * x - 1) / (2 : ℝ) ^ n := by
    field_simp [hp.ne']
  rw [h2]
  exact div_lt_div_of_pos_right h hp

private lemma tendsto_dyadicFloor (x : ℝ) :
    Tendsto (fun n : ℕ => dyadicFloor n x) atTop (𝓝 x) := by
  have h0 : Tendsto (fun n : ℕ => x - (1 / 2 : ℝ) ^ n) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds ?_ ?_
  · intro n
    dsimp only
    rw [one_div_pow]
    exact (dyadicFloor_gt n x).le
  · intro n
    exact dyadicFloor_le n x

private lemma integral_mul_eq_of_setIntegral_eq
    {Ω : Type} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    (m : SubSigmaAlgebra Ω)
    {φ₁ φ₂ : Ω → ℂ} (h₁ : Integrable φ₁ ρ) (h₂ : Integrable φ₂ ρ)
    (hS : ∀ s : Set Ω, MeasurableSet[m.ms] s →
      (∫ ω in s, φ₁ ω ∂ρ) = ∫ ω in s, φ₂ ω ∂ρ)
    (g : Ω → ℂ) (hg : Measurable[m.ms] g) (hgb : ∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) :
    (∫ ω, φ₁ ω * g ω ∂ρ) = ∫ ω, φ₂ ω * g ω ∂ρ := by
  obtain ⟨C, hC⟩ := hgb
  let M : ℝ := max 1 C
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCM (ω : Ω) : ‖g ω‖ ≤ M := (hC ω).trans (le_max_right _ _)
  let approx : ℕ → Ω → ℂ := fun n ω =>
    ⟨dyadicFloor n (g ω).re, dyadicFloor n (g ω).im⟩
  have hstep : ∀ n : ℕ, (∫ ω, φ₁ ω * approx n ω ∂ρ) = ∫ ω, φ₂ ω * approx n ω ∂ρ := by
    intro n
    let K : ℤ := ⌈(2 : ℝ) ^ n * M⌉ + 1
    let I : Finset ℤ := Finset.Icc (-K) K
    let cell (a b : ℤ) : Set Ω :=
      {ω | ⌊(2 : ℝ) ^ n * (g ω).re⌋ = a ∧ ⌊(2 : ℝ) ^ n * (g ω).im⌋ = b}
    let val (a b : ℤ) : ℂ := ⟨(a : ℝ) / (2 : ℝ) ^ n, (b : ℝ) / (2 : ℝ) ^ n⟩
    have hcell_m (a b : ℤ) : MeasurableSet[m.ms] (cell a b) := by
      have hre : Measurable[m.ms] (fun ω => (2 : ℝ) ^ n * (g ω).re) :=
        measurable_const.mul (Complex.continuous_re.measurable.comp hg)
      have him : Measurable[m.ms] (fun ω => (2 : ℝ) ^ n * (g ω).im) :=
        measurable_const.mul (Complex.continuous_im.measurable.comp hg)
      have hfl (u : Ω → ℝ) (hu : Measurable[m.ms] u) (a : ℤ) :
          MeasurableSet[m.ms] {ω | ⌊u ω⌋ = a} := by
        have heq : {ω | ⌊u ω⌋ = a} = u ⁻¹' Set.Ico (a : ℝ) ((a : ℝ) + 1) := by
          ext ω
          simp [Int.floor_eq_iff]
        rw [heq]
        exact hu measurableSet_Ico
      exact (hfl _ hre a).inter (hfl _ him b)
    have hmem (ω : Ω) :
        ⌊(2 : ℝ) ^ n * (g ω).re⌋ ∈ I ∧ ⌊(2 : ℝ) ^ n * (g ω).im⌋ ∈ I := by
      have hb_re : |(g ω).re| ≤ M := (Complex.abs_re_le_norm (g ω)).trans (hCM ω)
      have hb_im : |(g ω).im| ≤ M := (Complex.abs_im_le_norm (g ω)).trans (hCM ω)
      have hbound (x : ℝ) (hx : |x| ≤ M) : ⌊(2 : ℝ) ^ n * x⌋ ∈ I := by
        rw [abs_le] at hx
        have hp : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        have h1 : -((2 : ℝ) ^ n * M) ≤ (2 : ℝ) ^ n * x := by nlinarith
        have h2 : (2 : ℝ) ^ n * x ≤ (2 : ℝ) ^ n * M := by nlinarith
        have hceil : (2 : ℝ) ^ n * M ≤ (⌈(2 : ℝ) ^ n * M⌉ : ℝ) := Int.le_ceil _
        have hup : ⌊(2 : ℝ) ^ n * x⌋ ≤ K := by
          have : ((⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ) ≤ (K : ℝ) := by
            have := Int.floor_le ((2 : ℝ) ^ n * x)
            push_cast [K]
            linarith
          exact_mod_cast this
        have hlo : -K ≤ ⌊(2 : ℝ) ^ n * x⌋ := by
          have : ((-K : ℤ) : ℝ) < (⌊(2 : ℝ) ^ n * x⌋ : ℝ) + 1 := by
            have := Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
            push_cast [K]
            linarith
          have : (-K : ℤ) < ⌊(2 : ℝ) ^ n * x⌋ + 1 := by exact_mod_cast this
          omega
        exact Finset.mem_Icc.mpr ⟨hlo, hup⟩
      exact ⟨hbound _ hb_re, hbound _ hb_im⟩
    have hdecomp (φ : Ω → ℂ) (ω : Ω) :
        φ ω * approx n ω =
          ∑ p ∈ I ×ˢ I, (cell p.1 p.2).indicator (fun x => φ x * val p.1 p.2) ω := by
      let p₀ : ℤ × ℤ := (⌊(2 : ℝ) ^ n * (g ω).re⌋, ⌊(2 : ℝ) ^ n * (g ω).im⌋)
      rw [Finset.sum_eq_single p₀]
      · simp [Set.indicator, cell, p₀, approx, dyadicFloor, val]
      · intro p _ hp
        have hnot : ω ∉ cell p.1 p.2 := by
          intro h
          apply hp
          exact Prod.ext h.1.symm h.2.symm
        simp [Set.indicator, hnot]
      · intro hnot
        exact (hnot (Finset.mem_product.mpr (hmem ω))).elim
    have hsum (φ : Ω → ℂ) (hφ : Integrable φ ρ) :
        (∫ ω, φ ω * approx n ω ∂ρ) =
          ∑ p ∈ I ×ˢ I, (∫ ω in cell p.1 p.2, φ ω ∂ρ) * val p.1 p.2 := by
      have heq : (fun ω => φ ω * approx n ω) =
          fun ω => ∑ p ∈ I ×ˢ I, (cell p.1 p.2).indicator (fun x => φ x * val p.1 p.2) ω :=
        funext (hdecomp φ)
      rw [heq, integral_finsetSum]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [integral_indicator (m.le _ (hcell_m p.1 p.2)), integral_mul_const]
      · intro p _
        exact (hφ.mul_const _).indicator (m.le _ (hcell_m p.1 p.2))
    rw [hsum φ₁ h₁, hsum φ₂ h₂]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hS (cell p.1 p.2) (hcell_m p.1 p.2)]
  have hm_approx (n : ℕ) : Measurable (approx n) := by
    have hfl_real : Measurable (fun r : ℝ => (⌊r⌋ : ℤ)) := by
      refine measurable_to_countable' fun a => ?_
      have heq : (fun r : ℝ => (⌊r⌋ : ℤ)) ⁻¹' {a} = Set.Ico (a : ℝ) ((a : ℝ) + 1) := by
        ext r
        simp
      rw [heq]
      exact measurableSet_Ico
    have hfl (u : Ω → ℝ) (hu : Measurable u) : Measurable (fun ω => dyadicFloor n (u ω)) := by
      unfold dyadicFloor
      have h1 : Measurable (fun ω => ⌊(2 : ℝ) ^ n * u ω⌋) :=
        hfl_real.comp (measurable_const.mul hu)
      exact ((measurable_of_countable (f := (Int.cast : ℤ → ℝ))).comp h1).div_const _
    have hg' : Measurable g := hg.mono m.le le_rfl
    have hp : Measurable (fun ω => (dyadicFloor n (g ω).re, dyadicFloor n (g ω).im)) :=
      (hfl _ (Complex.continuous_re.measurable.comp hg')).prodMk
        (hfl _ (Complex.continuous_im.measurable.comp hg'))
    exact Complex.equivRealProdCLM.symm.continuous.measurable.comp hp
  have htend (φ : Ω → ℂ) (hφ : Integrable φ ρ) :
      Tendsto (fun n : ℕ => ∫ ω, φ ω * approx n ω ∂ρ) atTop
        (𝓝 (∫ ω, φ ω * g ω ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖φ ω‖ * (2 * (M + 1)))
      (fun n => hφ.aestronglyMeasurable.mul (hm_approx n).aestronglyMeasurable)
      (hφ.norm.mul_const (2 * (M + 1))) ?_ ?_
    · intro n
      filter_upwards with ω
      rw [norm_mul]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hinv : 1 / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hpow
      have hre : |dyadicFloor n (g ω).re| ≤ M + 1 := by
        have h1 := dyadicFloor_le n (g ω).re
        have h2 := dyadicFloor_gt n (g ω).re
        have h3 := (Complex.abs_re_le_norm (g ω)).trans (hCM ω)
        rw [abs_le] at h3 ⊢
        constructor <;> linarith
      have him : |dyadicFloor n (g ω).im| ≤ M + 1 := by
        have h1 := dyadicFloor_le n (g ω).im
        have h2 := dyadicFloor_gt n (g ω).im
        have h3 := (Complex.abs_im_le_norm (g ω)).trans (hCM ω)
        rw [abs_le] at h3 ⊢
        constructor <;> linarith
      have hnb : ‖approx n ω‖ ≤ 2 * (M + 1) := by
        have := Complex.norm_le_abs_re_add_abs_im (approx n ω)
        dsimp [approx] at this ⊢
        linarith
      exact mul_le_mul_of_nonneg_left hnb (norm_nonneg _)
    · filter_upwards with ω
      have hpt : Tendsto (fun n => approx n ω) atTop (𝓝 (g ω)) := by
        have hpair : Tendsto (fun n => (dyadicFloor n (g ω).re, dyadicFloor n (g ω).im)) atTop
            (𝓝 ((g ω).re, (g ω).im)) :=
          (tendsto_dyadicFloor (g ω).re).prodMk_nhds (tendsto_dyadicFloor (g ω).im)
        have hcomp := Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp hpair
        have heq1 : (⇑Complex.equivRealProdCLM.symm ∘ fun n =>
            (dyadicFloor n (g ω).re, dyadicFloor n (g ω).im)) = fun n => approx n ω := by
          funext n
          apply Complex.ext <;> simp [approx]
        have heq2 : Complex.equivRealProdCLM.symm ((g ω).re, (g ω).im) = g ω := by
          apply Complex.ext <;> simp
        rwa [heq1, heq2] at hcomp
      exact tendsto_const_nhds.mul hpt
  exact tendsto_nhds_unique ((htend φ₁ h₁).congr hstep) (htend φ₂ h₂)

private lemma exists_factor_map_of_aeLe
    {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π₁ : X → Z) (hπ₁ : Measurable π₁)
    (π₂ : X → Y) (hπ₂ : Measurable π₂)
    (hle : (SubSigmaAlgebra.comap π₁ hπ₁).AELe μ (SubSigmaAlgebra.comap π₂ hπ₂)) :
    ∃ q : Y → Z, Measurable q ∧ ∀ᵐ x ∂μ, π₁ x = q (π₂ x) := by
  classical
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_subset_real_measurableEquiv Z
  have hemb : MeasurableEmbedding (fun z : Z => (e z : ℝ)) :=
    (MeasurableEmbedding.subtypeVal hs).comp e.measurableEmbedding
  let squ : ℝ → ℝ := fun r => r / (1 + |r|)
  let unsqu : ℝ → ℝ := fun u => u / (1 - |u|)
  have hsqu_meas : Measurable squ :=
    measurable_id.div (measurable_const.add continuous_abs.measurable)
  have hunsqu_meas : Measurable unsqu :=
    measurable_id.div (measurable_const.sub continuous_abs.measurable)
  have hsqu_lt (r : ℝ) : squ r < 1 := by
    unfold squ
    have hp : 0 < 1 + |r| := by positivity
    rw [div_lt_one hp]
    linarith [le_abs_self r]
  have hsqu_gt (r : ℝ) : -1 < squ r := by
    unfold squ
    have hp : 0 < 1 + |r| := by positivity
    rw [lt_div_iff₀ hp]
    linarith [neg_le_abs r]
  have hunsqu_squ (r : ℝ) : unsqu (squ r) = r := by
    unfold unsqu squ
    have hp : 0 < 1 + |r| := by positivity
    have habs : |r / (1 + |r|)| = |r| / (1 + |r|) := by
      rw [abs_div, abs_of_pos hp]
    rw [habs]
    have hsub : 1 - |r| / (1 + |r|) = 1 / (1 + |r|) := by
      field_simp [hp.ne']
      ring
    rw [hsub]
    field_simp [hp.ne']
  have harc : ∀ r : ℚ, MeasurableSet[(SubSigmaAlgebra.comap π₁ hπ₁).ms]
      {x : X | squ (e (π₁ x) : ℝ) < (r : ℝ)} := by
    intro r
    refine ⟨{z : Z | squ (e z : ℝ) < (r : ℝ)}, ?_, rfl⟩
    exact (hsqu_meas.comp hemb.measurable) measurableSet_Iio
  have hB : ∀ r : ℚ, ∃ B : Set Y, MeasurableSet B ∧
      {x : X | squ (e (π₁ x) : ℝ) < (r : ℝ)} =ᵐ[μ] π₂ ⁻¹' B := by
    intro r
    obtain ⟨t, ⟨B, hBm, rfl⟩, hte⟩ := hle _ (harc r)
    exact ⟨B, hBm, hte⟩
  choose B hBm hBae using hB
  let S : Y → Set ℝ := fun y =>
    insert (1 : ℝ) ((fun r : ℚ => (r : ℝ)) '' {r : ℚ | (-1 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 ∧ y ∈ B r})
  let h : Y → ℝ := fun y => sInf (S y)
  have hSne (y : Y) : (S y).Nonempty := ⟨1, Set.mem_insert 1 _⟩
  have hSbd (y : Y) : BddBelow (S y) := by
    refine ⟨-1, ?_⟩
    rintro a (rfl | ⟨r, ⟨hr1, _, _⟩, rfl⟩)
    · norm_num
    · exact hr1
  have hm_h : Measurable h := by
    refine measurable_of_Iio fun a => ?_
    by_cases ha : (1 : ℝ) < a
    · have : h ⁻¹' Set.Iio a = Set.univ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
        exact (csInf_le (hSbd y) (Set.mem_insert 1 _)).trans_lt ha
      rw [this]
      exact MeasurableSet.univ
    · have ha' : a ≤ 1 := not_lt.mp ha
      have : h ⁻¹' Set.Iio a =
          ⋃ (r : ℚ) (_ : (-1 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 ∧ (r : ℝ) < a), B r := by
        ext y
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, exists_prop]
        rw [csInf_lt_iff (hSbd y) (hSne y)]
        constructor
        · rintro ⟨x, (rfl | ⟨r, ⟨hr1, hr2, hy⟩, rfl⟩), hxa⟩
          · exact (not_lt_of_ge ha' hxa).elim
          · exact ⟨r, ⟨hr1, hr2, hxa⟩, hy⟩
        · rintro ⟨r, ⟨hr1, hr2, hxa⟩, hy⟩
          exact ⟨r, Or.inr ⟨r, ⟨hr1, hr2, hy⟩, rfl⟩, hxa⟩
      rw [this]
      exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => hBm r
  let z₀ : Z := Classical.arbitrary Z
  let q : Y → Z := fun y =>
    if hr : unsqu (h y) ∈ s then e.symm ⟨unsqu (h y), hr⟩ else z₀
  have hm_un : Measurable (fun y => unsqu (h y)) := hunsqu_meas.comp hm_h
  have hm_q : Measurable q := by
    intro U hU
    have himg : MeasurableSet ((fun z : Z => (e z : ℝ)) '' U) :=
      hemb.measurableSet_image.mpr hU
    have hpre : q ⁻¹' U =
        ({y | unsqu (h y) ∈ s} ∩ (fun y => unsqu (h y)) ⁻¹' ((fun z : Z => (e z : ℝ)) '' U)) ∪
        (if z₀ ∈ U then {y | unsqu (h y) ∉ s} else ∅) := by
      ext y
      by_cases hy : unsqu (h y) ∈ s
      · have hqy : q y = e.symm ⟨unsqu (h y), hy⟩ := by
          simp only [q, hy, ↓reduceDIte]
        simp only [Set.mem_preimage, hqy, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred_eq, hy, true_and, Set.mem_image]
        have hnot : y ∉ (if z₀ ∈ U then {y | unsqu (h y) ∉ s} else ∅) := by
          split_ifs <;> simp [hy]
        rw [or_iff_left hnot]
        constructor
        · intro hmem
          exact ⟨e.symm ⟨unsqu (h y), hy⟩, hmem, by simp⟩
        · rintro ⟨z, hz, hez⟩
          have : z = e.symm ⟨unsqu (h y), hy⟩ := by
            apply e.injective
            apply Subtype.ext
            simpa using hez
          rwa [← this]
      · have hqy : q y = z₀ := by
          simp only [q, hy, ↓reduceDIte]
        simp only [Set.mem_preimage, hqy, Set.mem_union, Set.mem_inter_iff,
          Set.mem_ofPred_eq, hy, false_and, false_or]
        split_ifs with hz
        · exact ⟨fun _ => hy, fun _ => hz⟩
        · exact ⟨fun h => (hz h).elim, fun h => h.elim⟩
    rw [hpre]
    refine ((hm_un hs).inter (hm_un himg)).union ?_
    split_ifs
    · exact (hm_un hs).compl
    · exact MeasurableSet.empty
  refine ⟨q, hm_q, ?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ r : ℚ,
      (squ (e (π₁ x) : ℝ) < (r : ℝ)) ↔ π₂ x ∈ B r := by
    rw [ae_all_iff]
    intro r
    filter_upwards [hBae r] with x hx
    exact hx
  filter_upwards [hall] with x hx
  set u : ℝ := squ (e (π₁ x) : ℝ)
  have hu_lt : u < 1 := hsqu_lt _
  have hu_gt : -1 < u := hsqu_gt _
  have hhu : h (π₂ x) = u := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨r, hur, hrlt⟩ := exists_rat_btwn (lt_min hu_lt (lt_add_of_pos_right u hε))
      have hr1 : (r : ℝ) ≤ 1 := (lt_of_lt_of_le hrlt (min_le_left _ _)).le
      have hrm1 : (-1 : ℝ) ≤ r := (hu_gt.trans hur).le
      have hmem : (r : ℝ) ∈ S (π₂ x) :=
        Or.inr ⟨r, ⟨hrm1, hr1, (hx r).mp hur⟩, rfl⟩
      exact (csInf_le (hSbd (π₂ x)) hmem).trans (lt_of_lt_of_le hrlt (min_le_right _ _)).le
    · refine le_csInf (hSne (π₂ x)) ?_
      rintro a (rfl | ⟨r, ⟨_, _, hy⟩, rfl⟩)
      · exact hu_lt.le
      · exact ((hx r).mpr hy).le
  have hun : unsqu (h (π₂ x)) = (e (π₁ x) : ℝ) := by
    rw [hhu]
    exact hunsqu_squ _
  have hmem : unsqu (h (π₂ x)) ∈ s := by
    rw [hun]
    exact (e (π₁ x)).2
  have hqy : q (π₂ x) = e.symm ⟨unsqu (h (π₂ x)), hmem⟩ := by
    simp only [q, hmem, ↓reduceDIte]
  rw [hqy]
  have hsub : (⟨unsqu (h (π₂ x)), hmem⟩ : s) = e (π₁ x) := Subtype.ext hun
  rw [hsub, e.symm_apply_apply]

private lemma exists_countable_sub_of_sup
    {Ω : Type} (m₁ m₂ : MeasurableSpace Ω)
    {s : Set Ω} (hs : MeasurableSet[m₁ ⊔ m₂] s) :
    ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧ (∀ t ∈ 𝒞, MeasurableSet[m₁] t) ∧
      MeasurableSet[MeasurableSpace.generateFrom 𝒞 ⊔ m₂] s := by
  let m' : MeasurableSpace Ω :=
    { MeasurableSet' := fun s =>
        ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧ (∀ t ∈ 𝒞, MeasurableSet[m₁] t) ∧
          MeasurableSet[MeasurableSpace.generateFrom 𝒞 ⊔ m₂] s
      measurableSet_empty :=
        ⟨∅, Set.countable_empty, fun _ h => h.elim,
          @MeasurableSet.empty Ω (MeasurableSpace.generateFrom ∅ ⊔ m₂)⟩
      measurableSet_compl := fun s ⟨𝒞, hC, hCm, hsm⟩ =>
        ⟨𝒞, hC, hCm, hsm.compl⟩
      measurableSet_iUnion := fun f hf => by
        choose 𝒞 hCc hCm hfm using hf
        refine ⟨⋃ n : ℕ, 𝒞 n, Set.countable_iUnion hCc, ?_, ?_⟩
        · rintro t ht
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ht
          exact hCm n t hn
        · refine @MeasurableSet.iUnion Ω ℕ (MeasurableSpace.generateFrom (⋃ k, 𝒞 k) ⊔ m₂) _ _ fun n => ?_
          have hle : MeasurableSpace.generateFrom (𝒞 n) ⊔ m₂ ≤
              MeasurableSpace.generateFrom (⋃ k, 𝒞 k) ⊔ m₂ :=
            sup_le_sup_right (MeasurableSpace.generateFrom_mono (Set.subset_iUnion 𝒞 n)) m₂
          exact hle _ (hfm n) }
  have hle1 : m₁ ≤ m' := fun s hs => by
    refine ⟨{s}, Set.countable_singleton s, by simpa using hs, ?_⟩
    have hsup : MeasurableSpace.generateFrom {s} ≤ MeasurableSpace.generateFrom {s} ⊔ m₂ :=
      le_sup_left
    exact hsup s (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton s))
  have hle2 : m₂ ≤ m' := fun s hs => by
    refine ⟨∅, Set.countable_empty, fun _ h => h.elim, ?_⟩
    have hsup : m₂ ≤ MeasurableSpace.generateFrom ∅ ⊔ m₂ := le_sup_right
    exact hsup s hs
  exact (sup_le hle1 hle2) s hs

private lemma exists_cg_inv_subsigma
    {Ω X YA YB : Type} [mΩ : MeasurableSpace Ω] [mX : MeasurableSpace X]
    [mYA : MeasurableSpace YA] [StandardBorelSpace YA]
    [mYB : MeasurableSpace YB] [StandardBorelSpace YB]
    (U : Ω ≃ᵐ Ω) (A B : Ω → X) (πA : X → YA) (πB : X → YB)
    (mC : SubSigmaAlgebra Ω)
    (hinv : ∀ s, MeasurableSet[mC.ms] s →
      MeasurableSet[mC.ms] (U ⁻¹' s) ∧ MeasurableSet[mC.ms] (U.symm ⁻¹' s))
    (hleA : MeasurableSpace.comap (πA ∘ A) mYA ≤ mC.ms)
    (hleB : MeasurableSpace.comap (πB ∘ B) mYB ≤ mC.ms)
    (L : Ω → ℂ) (hL : Measurable[mC.ms ⊔ MeasurableSpace.comap B mX] L) :
    ∃ (mD : SubSigmaAlgebra Ω) (Pset : Set (Set Ω)),
      mD.ms ≤ mC.ms ∧
      Pset.Countable ∧ IsPiSystem Pset ∧ Set.univ ∈ Pset ∧
      mD.ms = MeasurableSpace.generateFrom Pset ∧
      (∀ s, MeasurableSet[mD.ms] s →
        MeasurableSet[mD.ms] (U ⁻¹' s) ∧ MeasurableSet[mD.ms] (U.symm ⁻¹' s)) ∧
      MeasurableSpace.comap (πA ∘ A) mYA ≤ mD.ms ∧
      MeasurableSpace.comap (πB ∘ B) mYB ≤ mD.ms ∧
      Measurable[mD.ms ⊔ MeasurableSpace.comap B mX] L := by
  obtain ⟨bℂ, hbℂ_c, hbℂ_gen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated ℂ).isCountablyGenerated
  have hL_gen : ∀ u : bℂ, ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧
      (∀ t ∈ 𝒞, MeasurableSet[mC.ms] t) ∧
      MeasurableSet[MeasurableSpace.generateFrom 𝒞 ⊔ MeasurableSpace.comap B mX]
        (L ⁻¹' u.1) := by
    intro u
    exact exists_countable_sub_of_sup mC.ms (MeasurableSpace.comap B mX)
      (hL (by rw [hbℂ_gen]; exact MeasurableSpace.measurableSet_generateFrom u.2))
  choose 𝒞L h𝒞Lc h𝒞Lm h𝒞LL using hL_gen
  have : Countable bℂ := hbℂ_c.to_subtype
  obtain ⟨bA, hbAc, hbAgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated YA).isCountablyGenerated
  obtain ⟨bB, hbBc, hbBgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated YB).isCountablyGenerated
  let 𝒞₀ : Set (Set Ω) :=
    (⋃ u : bℂ, 𝒞L u) ∪ ((fun s => (πA ∘ A) ⁻¹' s) '' bA) ∪
      ((fun s => (πB ∘ B) ⁻¹' s) '' bB)
  have h𝒞₀c : 𝒞₀.Countable :=
    ((Set.countable_iUnion h𝒞Lc).union (hbAc.image _)).union (hbBc.image _)
  have h𝒞₀m : ∀ t ∈ 𝒞₀, MeasurableSet[mC.ms] t := by
    rintro t ((ht | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp ht
      exact h𝒞Lm u t hu
    · exact hleA _ ⟨s, by rw [hbAgen]; exact MeasurableSpace.measurableSet_generateFrom hs, rfl⟩
    · exact hleB _ ⟨s, by rw [hbBgen]; exact MeasurableSpace.measurableSet_generateFrom hs, rfl⟩
  have hinv_iter (f : Ω → Ω) (hf : ∀ s, MeasurableSet[mC.ms] s → MeasurableSet[mC.ms] (f ⁻¹' s)) :
      ∀ (m : ℕ) (s : Set Ω), MeasurableSet[mC.ms] s → MeasurableSet[mC.ms] (f^[m] ⁻¹' s) := by
    intro m
    induction m with
    | zero => intro s hs; simpa using hs
    | succ m ih =>
        intro s hs
        rw [Function.iterate_succ, Set.preimage_comp]
        exact hf _ (ih s hs)
  have hinv_z : ∀ (n : ℤ) (s : Set Ω), MeasurableSet[mC.ms] s →
      MeasurableSet[mC.ms] (zpowMap U n ⁻¹' s) := by
    intro n s hs
    cases n with
    | ofNat m =>
        have he : ⇑(zpowMap U (Int.ofNat m)) = U^[m] := by
          change ⇑((U.toEquiv : Equiv.Perm Ω) ^ (m : ℤ)) = U^[m]
          simp [Equiv.Perm.coe_pow]
        rw [he]
        exact hinv_iter U (fun t ht => (hinv t ht).1) m s hs
    | negSucc m =>
        have he : ⇑(zpowMap U (Int.negSucc m)) = U.symm^[m + 1] := by
          change ⇑((U.toEquiv : Equiv.Perm Ω) ^ (Int.negSucc m)) = U.symm^[m + 1]
          simp [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
        rw [he]
        exact hinv_iter U.symm (fun t ht => (hinv t ht).2) (m + 1) s hs
  let 𝒞 : Set (Set Ω) := ⋃ n : ℤ, (fun t => zpowMap U n ⁻¹' t) '' 𝒞₀
  have h𝒞c : 𝒞.Countable := Set.countable_iUnion fun _ => h𝒞₀c.image _
  have h𝒞m : ∀ t ∈ 𝒞, MeasurableSet[mC.ms] t := by
    rintro t ht
    obtain ⟨n, s, hs, rfl⟩ := Set.mem_iUnion.mp ht
    exact hinv_z n s (h𝒞₀m s hs)
  have h𝒞₀_sub : 𝒞₀ ⊆ 𝒞 := by
    intro s hs
    refine Set.mem_iUnion.mpr ⟨0, s, hs, ?_⟩
    have hz : ⇑(zpowMap U 0) = id := by
      ext ω
      change ((U.toEquiv : Equiv.Perm Ω) ^ ((0 : ℕ) : ℤ)) ω = ω
      simp
    simp [hz]
  let mD : SubSigmaAlgebra Ω :=
    ⟨MeasurableSpace.generateFrom 𝒞,
      (MeasurableSpace.generateFrom_le h𝒞m).trans mC.le⟩
  refine ⟨mD, piClosure 𝒞, MeasurableSpace.generateFrom_le h𝒞m,
    piClosure_countable h𝒞c, piClosure_isPiSystem 𝒞, univ_mem_piClosure 𝒞,
    (generateFrom_piClosure 𝒞).symm, ?_, ?_, ?_, ?_⟩
  · have hstep : ∀ (k : ℤ) (s : Set Ω), MeasurableSet[mD.ms] s →
        MeasurableSet[mD.ms] (zpowMap U k ⁻¹' s) := by
      intro k
      have hm_k : @Measurable Ω Ω mD.ms mD.ms (zpowMap U k) := by
        refine @measurable_generateFrom Ω Ω mD.ms 𝒞 (zpowMap U k) fun t ht => ?_
        obtain ⟨n, s, hs, rfl⟩ := Set.mem_iUnion.mp ht
        have heq : zpowMap U k ⁻¹' (zpowMap U n ⁻¹' s) = zpowMap U (n + k) ⁻¹' s := by
          ext ω
          simp only [Set.mem_preimage]
          have hcomp : zpowMap U n (zpowMap U k ω) = zpowMap U (n + k) ω := by
            have he (a : ℤ) : (zpowMap U a).toEquiv = (U.toEquiv : Equiv.Perm Ω) ^ a := by
              cases a <;> rfl
            change (zpowMap U n).toEquiv ((zpowMap U k).toEquiv ω) = (zpowMap U (n + k)).toEquiv ω
            rw [he, he, he, ← Equiv.Perm.mul_apply, ← zpow_add]
          rw [hcomp]
        rw [heq]
        exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨n + k, s, hs, rfl⟩)
      exact fun s hs => hm_k hs
    intro s hs
    have h1 : ⇑(zpowMap U 1) = U := by
      ext ω
      change ((U.toEquiv : Equiv.Perm Ω) ^ ((1 : ℕ) : ℤ)) ω = U ω
      simp
    have hm1 : ⇑(zpowMap U (-1)) = U.symm := by
      ext ω
      change ((U.toEquiv : Equiv.Perm Ω) ^ (Int.negSucc 0)) ω = U.symm ω
      simp
    exact ⟨h1 ▸ hstep 1 s hs, hm1 ▸ hstep (-1) s hs⟩
  · rw [hbAgen, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (h𝒞₀_sub (Or.inl (Or.inr ⟨s, hs, rfl⟩)))
  · rw [hbBgen, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨s, hs, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (h𝒞₀_sub (Or.inr ⟨s, hs, rfl⟩))
  · have hL' : @Measurable Ω ℂ (mD.ms ⊔ MeasurableSpace.comap B mX)
        (MeasurableSpace.generateFrom bℂ) L := by
      refine @measurable_generateFrom Ω ℂ (mD.ms ⊔ MeasurableSpace.comap B mX) bℂ L fun u hu => ?_
      have hle : MeasurableSpace.generateFrom (𝒞L ⟨u, hu⟩) ⊔ MeasurableSpace.comap B mX ≤
          mD.ms ⊔ MeasurableSpace.comap B mX :=
        sup_le_sup_right (MeasurableSpace.generateFrom_mono
          ((Set.subset_iUnion 𝒞L ⟨u, hu⟩).trans (Set.subset_union_left.trans
            (Set.subset_union_left.trans h𝒞₀_sub)))) _
      exact hle _ (h𝒞LL ⟨u, hu⟩)
    exact hbℂ_gen.symm ▸ hL'

/-! ### Periodic orbit selection & disintegration kernels -/

private def PerSet {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z) : Set Z :=
  {z | ∃ p : ℕ, 0 < p ∧ R^[p] z = z}

private noncomputable def perFun {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z) (z : Z) : ℕ :=
  by
    classical
    exact if h : ∃ p : ℕ, 0 < p ∧ R^[p] z = z then Nat.find h else 1

private lemma perFun_pos {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z) (z : Z) :
    0 < perFun R z := by
  classical
  unfold perFun
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact Nat.zero_lt_one

private lemma iterate_perFun_eq {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z)
    {z : Z} (hz : z ∈ PerSet R) : R^[perFun R z] z = z := by
  classical
  have hz' : ∃ p : ℕ, 0 < p ∧ R^[p] z = z := hz
  have hval : perFun R z = Nat.find hz' := by
    simp only [perFun, hz', ↓reduceDIte]
  rw [hval]
  exact (Nat.find_spec hz').2

private lemma perFun_min {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z)
    {z : Z} (hz : z ∈ PerSet R) {p : ℕ} (hp : 0 < p) (he : R^[p] z = z) :
    perFun R z ≤ p := by
  classical
  have hz' : ∃ q : ℕ, 0 < q ∧ R^[q] z = z := hz
  have hval : perFun R z = Nat.find hz' := by
    simp only [perFun, hz', ↓reduceDIte]
  rw [hval]
  exact Nat.find_min' hz' ⟨hp, he⟩

private lemma perSet_measurable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Z ≃ᵐ Z) : MeasurableSet (PerSet R) := by
  have heq : PerSet R = ⋃ (p : ℕ) (_ : 0 < p), {z : Z | R^[p] z = z} := by
    ext z
    simp [PerSet]
  rw [heq]
  exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun (R.measurable.iterate p) measurable_id

private lemma perFun_measurable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Z ≃ᵐ Z) : Measurable (perFun R) := by
  classical
  refine measurable_to_countable' fun p => ?_
  have hfix (q : ℕ) : MeasurableSet {z : Z | R^[q] z = z} :=
    measurableSet_eq_fun (R.measurable.iterate q) measurable_id
  by_cases hp0 : p = 0
  · subst hp0
    have : perFun R ⁻¹' {0} = ∅ := by
      ext z
      simp [(perFun_pos R z).ne']
    rw [this]
    exact MeasurableSet.empty
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp0
    have hpre : perFun R ⁻¹' {p} =
        (PerSet R ∩ {z | R^[p] z = z} ∩ ⋂ (q : ℕ) (_ : 0 < q ∧ q < p), {z | R^[q] z ≠ z}) ∪
        (if p = 1 then (PerSet R)ᶜ else ∅) := by
      ext z
      by_cases hz : z ∈ PerSet R
      · have hnot : z ∉ (if p = 1 then (PerSet R)ᶜ else ∅) := by
          split_ifs <;> simp [hz]
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union,
          Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, hz, true_and]
        rw [or_iff_left hnot]
        have hz' : ∃ q : ℕ, 0 < q ∧ R^[q] z = z := hz
        have hval : perFun R z = Nat.find hz' := by simp only [perFun, hz', ↓reduceDIte]
        rw [hval, Nat.find_eq_iff]
        constructor
        · rintro ⟨⟨_, he⟩, hmin⟩
          refine ⟨he, fun q ⟨hq1, hq2⟩ heq => hmin q hq2 ⟨hq1, heq⟩⟩
        · rintro ⟨he, hmin⟩
          refine ⟨⟨hpos, he⟩, fun q hq ⟨hq1, heq⟩ => hmin q ⟨hq1, hq⟩ heq⟩
      · have hz' : ¬ ∃ q : ℕ, 0 < q ∧ R^[q] z = z := hz
        have hval : perFun R z = 1 := by simp only [perFun, hz', ↓reduceDIte]
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hval, Set.mem_union,
          Set.mem_inter_iff, Set.mem_ofPred_eq, hz, false_and, false_or]
        split_ifs with hp1
        · subst hp1; simp [hz]
        · have : (1 : ℕ) ≠ p := fun h => hp1 h.symm
          simp [this]
    rw [hpre]
    refine (((perSet_measurable R).inter (hfix p)).inter
      (MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => (hfix q).compl)).union ?_
    split_ifs
    · exact (perSet_measurable R).compl
    · exact MeasurableSet.empty

private lemma perFun_R_inv {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z)
    {z : Z} (hz : z ∈ PerSet R) :
    R z ∈ PerSet R ∧ perFun R (R z) = perFun R z := by
  have hiff (p : ℕ) : R^[p] (R z) = R z ↔ R^[p] z = z := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact R.injective.eq_iff
  have hRz : R z ∈ PerSet R := by
    obtain ⟨p, hp, he⟩ := hz
    exact ⟨p, hp, (hiff p).mpr he⟩
  refine ⟨hRz, le_antisymm ?_ ?_⟩
  · exact perFun_min R hRz (perFun_pos R z) ((hiff _).mpr (iterate_perFun_eq R hz))
  · exact perFun_min R hz (perFun_pos R (R z)) ((hiff _).mp (iterate_perFun_eq R hRz))

private lemma iterate_inj_lt_perFun {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z)
    {z : Z} (hz : z ∈ PerSet R) {a b : ℕ} (ha : a < perFun R z) (hb : b < perFun R z)
    (he : R^[a] z = R^[b] z) : a = b := by
  have hcancel (d m : ℕ) (h : R^[m + d] z = R^[m] z) : R^[d] z = z := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
        apply ih
        apply R.injective
        rw [← Function.iterate_succ_apply' R m, ← Function.iterate_succ_apply' R (m + d)]
        simpa [Nat.succ_add] using h
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hpos : 0 < b - a := Nat.sub_pos_of_lt hab
    have heq : R^[a + (b - a)] z = R^[a] z := by rw [Nat.add_sub_cancel' hab.le, he]
    have hmin := perFun_min R hz hpos (hcancel (b - a) a heq)
    omega
  · rfl
  · have hpos : 0 < a - b := Nat.sub_pos_of_lt hba
    have heq : R^[b + (a - b)] z = R^[b] z := by rw [Nat.add_sub_cancel' hba.le, he]
    have hmin := perFun_min R hz hpos (hcancel (a - b) b heq)
    omega

private lemma exists_unique_min_orbit {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Z ≃ᵐ Z) {z : Z} (hz : z ∈ PerSet R) :
    ∃! m : Fin (perFun R z), ∀ k : Fin (perFun R z),
      embeddingReal Z (R^[m.1] z) ≤ embeddingReal Z (R^[k.1] z) := by
  have hne : (Finset.univ : Finset (Fin (perFun R z))).Nonempty :=
    ⟨⟨0, perFun_pos R z⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin (perFun R z) => embeddingReal Z (R^[k.1] z)) hne
  refine ⟨m, fun k => hm k (Finset.mem_univ k), fun k hk => ?_⟩
  have heq : embeddingReal Z (R^[k.1] z) = embeddingReal Z (R^[m.1] z) :=
    le_antisymm (hk m) (hm k (Finset.mem_univ k))
  have hR : R^[k.1] z = R^[m.1] z := (measurableEmbedding_embeddingReal Z).injective heq
  exact Fin.ext (iterate_inj_lt_perFun R hz k.2 m.2 hR)

private noncomputable def repFun {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Z ≃ᵐ Z) (z : Z) : Z :=
  by
    classical
    exact if hz : z ∈ PerSet R then
      R^[(exists_unique_min_orbit R hz).choose.1] z
    else z

private lemma repFun_spec {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Z ≃ᵐ Z) {z : Z} (hz : z ∈ PerSet R) {m : Fin (perFun R z)}
    (hm : ∀ k : Fin (perFun R z), embeddingReal Z (R^[m.1] z) ≤ embeddingReal Z (R^[k.1] z)) :
    repFun R z = R^[m.1] z := by
  classical
  have hval : repFun R z = R^[(exists_unique_min_orbit R hz).choose.1] z := by
    simp only [repFun, hz, ↓reduceDIte]
  rw [hval]
  have huniq := (exists_unique_min_orbit R hz).choose_spec.2 m hm
  rw [huniq]

private lemma repFun_measurable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Z ≃ᵐ Z) : Measurable (repFun R) := by
  intro U hU
  have hemb : Measurable (embeddingReal Z) := measurable_embeddingReal Z
  have hpre : repFun R ⁻¹' U =
      ((PerSet R)ᶜ ∩ U) ∪
      ⋃ (p : ℕ) (_ : 0 < p), ⋃ (m : Fin p),
        (PerSet R ∩ {z | perFun R z = p} ∩
          (⋂ k : Fin p, {z | embeddingReal Z (R^[m.1] z) ≤ embeddingReal Z (R^[k.1] z)}) ∩
          (R^[m.1] ⁻¹' U)) := by
    ext z
    by_cases hz : z ∈ PerSet R
    · simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        hz, not_true_eq_false, false_and, false_or, Set.mem_iUnion, exists_prop,
        Set.mem_ofPred_eq, Set.mem_iInter, true_and]
      constructor
      · intro hmem
        refine ⟨perFun R z, perFun_pos R z, (exists_unique_min_orbit R hz).choose,
          ⟨rfl, (exists_unique_min_orbit R hz).choose_spec.1⟩, ?_⟩
        have hr : repFun R z = R^[(exists_unique_min_orbit R hz).choose.1] z := by
          classical
          simp only [repFun, hz, ↓reduceDIte]
        rwa [← hr]
      · rintro ⟨p, _, m, ⟨hp, hmin⟩, hmem⟩
        subst hp
        rwa [repFun_spec R hz hmin]
    · have hr : repFun R z = z := by
        classical
        simp only [repFun, hz, ↓reduceDIte]
      simp [hz, hr]
  rw [hpre]
  refine ((perSet_measurable R).compl.inter hU).union ?_
  refine MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun m => ?_
  refine (((perSet_measurable R).inter
    (perFun_measurable R (measurableSet_singleton p))).inter
    (MeasurableSet.iInter fun (k : Fin p) =>
      measurableSet_le (hemb.comp (R.measurable.iterate m.1))
        (hemb.comp (R.measurable.iterate k.1)))).inter
    ((R.measurable.iterate m.1) hU)

private lemma iterate_mod_perFun {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z)
    {z : Z} (hz : z ∈ PerSet R) (n : ℕ) :
    R^[n] z = R^[n % perFun R z] z := by
  have hmul : ∀ q : ℕ, R^[q * perFun R z] z = z := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, iterate_perFun_eq R hz, ih]
  conv_lhs => rw [← Nat.div_add_mod n (perFun R z)]
  rw [Nat.add_comm, Function.iterate_add_apply, mul_comm, hmul]

private lemma repFun_R_inv {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Z ≃ᵐ Z) {z : Z} (hz : z ∈ PerSet R) :
    repFun R (R z) = repFun R z := by
  obtain ⟨hRz, hper⟩ := perFun_R_inv R hz
  let p := perFun R z
  have hp : 0 < p := perFun_pos R z
  obtain ⟨m, hm, _⟩ := exists_unique_min_orbit R hz
  have hr1 : repFun R z = R^[m.1] z := repFun_spec R hz hm
  let m' : Fin (perFun R (R z)) :=
    ⟨(m.1 + p - 1) % p, by rw [hper]; exact Nat.mod_lt _ hp⟩
  have hR_m' : R^[m'.1] (R z) = R^[m.1] z := by
    rw [← Function.iterate_succ_apply, iterate_mod_perFun R hz]
    have hmod : (m'.1 + 1) % p = m.1 := by
      dsimp only [m', p]
      have h1 : ((m.1 + perFun R z - 1) % perFun R z + 1) % perFun R z =
          (m.1 + perFun R z) % perFun R z := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega)]
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
    rw [hmod]
  have hm' : ∀ k : Fin (perFun R (R z)),
      embeddingReal Z (R^[m'.1] (R z)) ≤ embeddingReal Z (R^[k.1] (R z)) := by
    intro k
    rw [hR_m']
    conv_rhs => rw [← Function.iterate_succ_apply, iterate_mod_perFun R hz]
    exact hm ⟨(k.1 + 1) % p, Nat.mod_lt _ hp⟩
  rw [repFun_spec R hRz hm', hR_m', hr1]

private lemma repFun_orbit {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (R : Z ≃ᵐ Z) {z : Z} (hz : z ∈ PerSet R) :
    repFun R z ∈ PerSet R ∧
    perFun R (repFun R z) = perFun R z ∧
    ∃ m : Fin (perFun R (repFun R z)), z = R^[m.1] (repFun R z) := by
  have hiter_inv : ∀ n : ℕ, R^[n] z ∈ PerSet R ∧ perFun R (R^[n] z) = perFun R z := by
    intro n
    induction n with
    | zero => exact ⟨hz, rfl⟩
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        have h := perFun_R_inv R ih.1
        exact ⟨h.1, h.2.trans ih.2⟩
  obtain ⟨m, hm, _⟩ := exists_unique_min_orbit R hz
  have hr : repFun R z = R^[m.1] z := repFun_spec R hz hm
  rw [hr]
  refine ⟨(hiter_inv m.1).1, (hiter_inv m.1).2, ?_⟩
  let p := perFun R z
  have hp : 0 < p := perFun_pos R z
  refine ⟨⟨(p - m.1) % p, by rw [(hiter_inv m.1).2]; exact Nat.mod_lt _ hp⟩, ?_⟩
  rw [← Function.iterate_add_apply, iterate_mod_perFun R hz]
  have hmod : ((p - m.1) % p + m.1) % p = 0 := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel m.2.le, Nat.mod_self]
  rw [hmod]
  simp

private lemma ae_eq_Z_proj_AB
    {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (Z : CommonFactorRealization sys)
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    (A B : Ω → X) (hA : Measurable A) (hB : Measurable B)
    (hsq : IsRelIndepSquare (ν.map (fun ω => (A ω, B ω))) μ (commonFactor sys)) :
    ∀ᵐ ω ∂ν, Z.proj (A ω) = Z.proj (B ω) := by
  have hAB : Measurable (fun ω => (A ω, B ω)) := hA.prodMk hB
  have hrat : ∀ q : ℚ, ∀ᵐ ω ∂ν,
      embeddingReal Z.Z (Z.proj (A ω)) < (q : ℝ) ↔
        embeddingReal Z.Z (Z.proj (B ω)) < (q : ℝ) := by
    intro q
    let S : Set X := {x | embeddingReal Z.Z (Z.proj x) < (q : ℝ)}
    have hS_comap : MeasurableSet[(SubSigmaAlgebra.comap Z.proj Z.measurable_proj).ms] S :=
      ⟨{z | embeddingReal Z.Z z < (q : ℝ)},
        (measurable_embeddingReal Z.Z) measurableSet_Iio, rfl⟩
    obtain ⟨T, hTm, hST⟩ := Z.comap_ae_eq.1 S hS_comap
    have hSm : MeasurableSet S := (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le S hS_comap
    have hTm' : MeasurableSet T := (commonFactor sys).le T hTm
    have hind_ce (U : Set X) (hUm : MeasurableSet U) (V : Set X)
        (hVm : MeasurableSet[(commonFactor sys).ms] V) (hUV : U =ᵐ[μ] V) :
        μ[U.indicator (fun _ => (1 : ℂ)) | (commonFactor sys).ms] =ᵐ[μ]
          U.indicator (fun _ => (1 : ℂ)) := by
      have h1 : U.indicator (fun _ => (1 : ℂ)) =ᵐ[μ] V.indicator (fun _ => (1 : ℂ)) := by
        filter_upwards [hUV] with x hx
        by_cases h : x ∈ U
        · have hv : x ∈ V := hx.mp h
          simp [h, hv]
        · have hv : x ∉ V := fun hv => h (hx.mpr hv)
          simp [h, hv]
      have hVstr : StronglyMeasurable[(commonFactor sys).ms] (V.indicator (fun _ => (1 : ℂ))) :=
        stronglyMeasurable_const.indicator hVm
      have hVint : Integrable (V.indicator (fun _ => (1 : ℂ))) μ :=
        (integrable_const (1 : ℂ)).indicator ((commonFactor sys).le V hVm)
      exact (condExp_congr_ae h1).trans ((condExp_of_stronglyMeasurable (commonFactor sys).le
        hVstr hVint).symm ▸ h1.symm)
    have hceS := hind_ce S hSm T hTm hST
    have hceSc := hind_ce Sᶜ hSm.compl Tᶜ hTm.compl hST.compl
    have hzero_pair (U V : Set X) (hUm : MeasurableSet U) (hVm : MeasurableSet V)
        (hdisj : Disjoint U V)
        (hU : μ[U.indicator (fun _ => (1 : ℂ)) | (commonFactor sys).ms] =ᵐ[μ]
          U.indicator (fun _ => (1 : ℂ)))
        (hV : μ[V.indicator (fun _ => (1 : ℂ)) | (commonFactor sys).ms] =ᵐ[μ]
          V.indicator (fun _ => (1 : ℂ))) :
        ∀ᵐ ω ∂ν, ¬(A ω ∈ U ∧ B ω ∈ V) := by
      let fU : X → ℂ := U.indicator (fun _ => 1)
      let fV : X → ℂ := V.indicator (fun _ => 1)
      have hfU : IsBoundedMeasurable fU :=
        ⟨measurable_const.indicator hUm, 1, fun x => by by_cases hx : x ∈ U <;> simp [fU, hx]⟩
      have hfV : IsBoundedMeasurable fV :=
        ⟨measurable_const.indicator hVm, 1, fun x => by by_cases hx : x ∈ V <;> simp [fV, hx]⟩
      have hint0 : (∫ ω, fU (A ω) * fV (B ω) ∂ν) = 0 := by
        have hmap : (∫ p : X × X, fU p.1 * fV p.2 ∂(ν.map (fun ω => (A ω, B ω)))) =
            ∫ ω, fU (A ω) * fV (B ω) ∂ν :=
          integral_map hAB.aemeasurable
            ((hfU.1.comp measurable_fst).mul (hfV.1.comp measurable_snd)).aestronglyMeasurable
        rw [← hmap, hsq fU fV hfU hfV]
        calc
          _ = ∫ x, fU x * fV x ∂μ := by
            apply integral_congr_ae
            filter_upwards [hU, hV] with x h1 h2
            rw [h1, h2]
          _ = ∫ _ : X, (0 : ℂ) ∂μ := by
            apply integral_congr_ae
            filter_upwards with x
            by_cases hx : x ∈ U
            · have hv : x ∉ V := Set.disjoint_left.mp hdisj hx
              simp [fU, fV, hx, hv]
            · simp [fU, hx]
          _ = 0 := integral_zero _ _
      have hre : (∫ ω, (fU (A ω) * fV (B ω)).re ∂ν) = 0 := by
        have hint : Integrable (fun ω => fU (A ω) * fV (B ω)) ν := by
          refine (integrable_const (1 : ℝ)).mono'
            ((hfU.1.comp hA).mul (hfV.1.comp hB)).aestronglyMeasurable ?_
          filter_upwards with ω
          rw [norm_mul]
          have h1 : ‖fU (A ω)‖ ≤ 1 := by by_cases h : A ω ∈ U <;> simp [fU, h]
          have h2 : ‖fV (B ω)‖ ≤ 1 := by by_cases h : B ω ∈ V <;> simp [fV, h]
          exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
        have hcomp := congrArg (fun z : ℂ => Complex.reCLM z) hint0
        rw [← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint, map_zero] at hcomp
        exact hcomp
      have hnn : 0 ≤ᵐ[ν] fun ω => (fU (A ω) * fV (B ω)).re := by
        filter_upwards with ω
        by_cases h1 : A ω ∈ U <;> by_cases h2 : B ω ∈ V <;> simp [fU, fV, h1, h2]
      have hint_re : Integrable (fun ω => (fU (A ω) * fV (B ω)).re) ν := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Complex.continuous_re.measurable.comp ((hfU.1.comp hA).mul (hfV.1.comp hB))).aestronglyMeasurable) ?_
        filter_upwards with ω
        by_cases h1 : A ω ∈ U <;> by_cases h2 : B ω ∈ V <;> simp [fU, fV, h1, h2]
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint_re).mp hre
      filter_upwards [hae] with ω hω ⟨h1, h2⟩
      simp [fU, fV, h1, h2] at hω
    have h1 := hzero_pair S Sᶜ hSm hSm.compl disjoint_compl_right hceS hceSc
    have h2 := hzero_pair Sᶜ S hSm.compl hSm disjoint_compl_left hceSc hceS
    filter_upwards [h1, h2] with ω hω1 hω2
    constructor
    · intro hA_in
      by_contra hB_not
      exact hω1 ⟨hA_in, hB_not⟩
    · intro hB_in
      by_contra hA_not
      exact hω2 ⟨hA_not, hB_in⟩
  filter_upwards [ae_all_iff.mpr hrat] with ω hω
  apply (measurableEmbedding_embeddingReal Z.Z).injective
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    exact (not_lt_of_ge h2.le) ((hω q).mp h1)
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hgt
    exact (not_lt_of_ge h2.le) ((hω q).mpr h1)

private lemma ae_mp_of_ae_inv
    {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    (U : Ω ≃ᵐ Ω) (hU : MeasurePreserving U ν ν)
    (Φ : Ω → Z) (hΦ : Measurable Φ)
    (hΦ_inv : ∀ᵐ ω ∂ν, Φ (U ω) = Φ ω) :
    ∀ᵐ o ∂(ν.map Φ), MeasurePreserving U (condDistrib id Φ ν o) (condDistrib id Φ ν o) := by
  have hcomp : ν.map (fun ω => (Φ ω, ω)) = (ν.map Φ) ⊗ₘ (condDistrib id Φ ν).map U := by
    rw [Measure.compProd_map U.measurable,
      compProd_map_condDistrib hΦ.aemeasurable measurable_id.aemeasurable,
      Measure.map_map (measurable_id.prodMap U.measurable) (hΦ.prodMk measurable_id)]
    have h1 : (fun ω => (Φ ω, U ω)) =ᵐ[ν] (fun ω => (Φ (U ω), U ω)) := by
      filter_upwards [hΦ_inv] with ω hω
      exact Prod.ext hω.symm rfl
    have h2 : (Prod.map id U ∘ fun ω => (Φ ω, id ω)) = fun ω => (Φ ω, U ω) := rfl
    rw [h2, Measure.map_congr h1]
    have hprod : Measurable (fun ω : Ω => (Φ ω, ω)) := hΦ.prodMk measurable_id
    change ν.map (fun ω => (Φ ω, ω)) = ν.map ((fun ω => (Φ ω, ω)) ∘ U)
    rw [← Measure.map_map hprod U.measurable, hU.map_eq]
  have hae := (condDistrib_ae_eq_iff_measure_eq_compProd hΦ.aemeasurable
    measurable_id.aemeasurable ((condDistrib id Φ ν).map U)).mpr hcomp
  filter_upwards [hae] with o ho
  refine ⟨U.measurable, ?_⟩
  have hmap : ((condDistrib id Φ ν).map U) o = (condDistrib id Φ ν o).map U :=
    Kernel.map_apply _ U.measurable o
  rw [← hmap, ← ho]

private lemma ae_map_eq_condDistrib
    {Ω X Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A : Ω → X) (hA : Measurable A) (hmapA : ν.map A = μ)
    (ψ : X → Z) (hψ : Measurable ψ)
    (Φ : Ω → Z) (hΦ : Measurable Φ)
    (hΦA : ∀ᵐ ω ∂ν, Φ ω = ψ (A ω)) :
    ν.map Φ = μ.map ψ ∧
    ∀ᵐ o ∂(μ.map ψ), (condDistrib id Φ ν o).map A = condDistrib id ψ μ o := by
  have hmapΦ : ν.map Φ = μ.map ψ := by
    rw [Measure.map_congr hΦA]
    change ν.map (ψ ∘ A) = μ.map ψ
    rw [← Measure.map_map hψ hA, hmapA]
  refine ⟨hmapΦ, ?_⟩
  have hcomp : μ.map (fun x => (ψ x, x)) = (μ.map ψ) ⊗ₘ (condDistrib id Φ ν).map A := by
    rw [Measure.compProd_map hA, ← hmapΦ,
      compProd_map_condDistrib hΦ.aemeasurable measurable_id.aemeasurable,
      Measure.map_map (measurable_id.prodMap hA) (hΦ.prodMk measurable_id)]
    have h1 : (fun ω => (Φ ω, A ω)) =ᵐ[ν] (fun ω => (ψ (A ω), A ω)) := by
      filter_upwards [hΦA] with ω hω
      exact Prod.ext hω rfl
    have h2 : (Prod.map id A ∘ fun ω => (Φ ω, id ω)) = fun ω => (Φ ω, A ω) := rfl
    rw [h2, Measure.map_congr h1]
    have hprod : Measurable (fun x : X => (ψ x, x)) := hψ.prodMk measurable_id
    change μ.map (fun x => (ψ x, x)) = ν.map ((fun x => (ψ x, x)) ∘ A)
    rw [← Measure.map_map hprod hA, hmapA]
  have hae := (condDistrib_ae_eq_iff_measure_eq_compProd hψ.aemeasurable
    measurable_id.aemeasurable ((condDistrib id Φ ν).map A)).mpr hcomp
  filter_upwards [hae] with o ho
  have hmap : ((condDistrib id Φ ν).map A) o = (condDistrib id Φ ν o).map A :=
    Kernel.map_apply _ hA o
  rw [← hmap, ← ho]

private lemma ae_condDistrib_eq_of_factor
    {X Y Z : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π : X → Y) (hπ : Measurable π)
    (ψ : X → Z) (hψ : Measurable ψ)
    (q : Y → Z) (hq : Measurable q)
    (hfac : ∀ᵐ x ∂μ, ψ x = q (π x)) :
    ∀ᵐ o ∂(μ.map ψ),
      condDistrib id π (condDistrib id ψ μ o) =ᵐ[(condDistrib id ψ μ o).map π]
        condDistrib id π μ := by
  let θ := μ.map ψ
  let η := condDistrib id ψ μ
  let κ := condDistrib id π μ
  obtain ⟨bY, hbYc, hbYgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated Y).isCountablyGenerated
  obtain ⟨bX, hbXc, hbXgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated X).isCountablyGenerated
  let PY := piClosure bY
  let PX := piClosure bX
  have hPYc : PY.Countable := piClosure_countable hbYc
  have hPXc : PX.Countable := piClosure_countable hbXc
  have hPYgen : mY = MeasurableSpace.generateFrom PY :=
    hbYgen.trans (generateFrom_piClosure bY).symm
  have hPXgen : mX = MeasurableSpace.generateFrom PX :=
    hbXgen.trans (generateFrom_piClosure bX).symm
  have hPYm : ∀ E ∈ PY, MeasurableSet E := fun E hE =>
    hPYgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
  have hPXm : ∀ F ∈ PX, MeasurableSet F := fun F hF =>
    hPXgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hF
  have : Countable PY := hPYc.to_subtype
  have : Countable PX := hPXc.to_subtype
  have hrect : ∀ (E : PY) (F : PX), ∀ᵐ o ∂θ,
      ((η o).map (fun x => (π x, x))) (E.1 ×ˢ F.1) =
        (((η o).map π) ⊗ₘ κ) (E.1 ×ˢ F.1) := by
    intro E F
    have hEm : MeasurableSet E.1 := hPYm E.1 E.2
    have hFm : MeasurableSet F.1 := hPXm F.1 F.2
    let f1 : Z → ℝ := fun o => (((η o).map (fun x => (π x, x))) (E.1 ×ˢ F.1)).toReal
    let f2 : Z → ℝ := fun o => ((((η o).map π) ⊗ₘ κ) (E.1 ×ˢ F.1)).toReal
    have hf1_eq (o : Z) : f1 o = ∫ x, (E.1.indicator (fun _ => (1 : ℝ)) (π x) *
        F.1.indicator (fun _ => (1 : ℝ)) x) ∂(η o) := by
      dsimp only [f1]
      have hprod : Measurable (fun x : X => (π x, x)) := hπ.prodMk measurable_id
      rw [Measure.map_apply hprod (hEm.prod hFm)]
      have hpre : (fun x => (π x, x)) ⁻¹' (E.1 ×ˢ F.1) = (π ⁻¹' E.1) ∩ F.1 := rfl
      rw [hpre]
      change ((η o).real ((π ⁻¹' E.1) ∩ F.1)) = _
      rw [← integral_indicator_one ((hπ hEm).inter hFm)]
      congr 1
      ext x
      by_cases h1 : π x ∈ E.1 <;> by_cases h2 : x ∈ F.1 <;> simp [h1, h2]
    have hf2_eq (o : Z) : f2 o = ∫ x, (E.1.indicator (fun _ => (1 : ℝ)) (π x) *
        ∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))) ∂(η o) := by
      dsimp only [f2]
      have hprob : IsProbabilityMeasure ((η o).map π) :=
        (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
      have hprod_meas : MeasurableSet (E.1 ×ˢ F.1) := hEm.prod hFm
      have hint_EF : Integrable ((E.1 ×ˢ F.1).indicator (1 : Y × X → ℝ)) (((η o).map π) ⊗ₘ κ) :=
        (integrable_const (1 : ℝ)).indicator hprod_meas
      change ((((η o).map π) ⊗ₘ κ).real (E.1 ×ˢ F.1)) = _
      rw [← integral_indicator_one hprod_meas, Measure.integral_compProd hint_EF,
        integral_map hπ.aemeasurable]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : π x ∈ E.1
        · simp only [Set.indicator_of_mem hx, one_mul]
          congr 1
          ext y
          by_cases hy : y ∈ F.1 <;> simp [hx, hy]
        · simp only [Set.indicator_of_notMem hx, zero_mul]
          have : (fun y => (E.1 ×ˢ F.1).indicator (1 : Y × X → ℝ) (π x, y)) = fun _ => 0 := by
            ext y; simp [hx]
          rw [this, integral_zero]
      · have hsm : StronglyMeasurable (Function.uncurry fun (w : Y) (x : X) =>
            (E.1 ×ˢ F.1).indicator (1 : Y × X → ℝ) (w, x)) :=
          stronglyMeasurable_const.indicator hprod_meas
        exact hsm.integral_kernel_prod_right.aestronglyMeasurable
    have hker1 : Measurable f1 := by
      have heq : f1 = fun o => ∫ x, (E.1.indicator (fun _ => (1 : ℝ)) (π x) *
          F.1.indicator (fun _ => (1 : ℝ)) x) ∂(η o) := funext hf1_eq
      rw [heq]
      exact (((measurable_const.indicator hEm).comp hπ).mul
        (measurable_const.indicator hFm)).stronglyMeasurable.integral_kernel.measurable
    have hker2 : Measurable f2 := by
      have heq : f2 = fun o => ∫ x, (E.1.indicator (fun _ => (1 : ℝ)) (π x) *
          ∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))) ∂(η o) := funext hf2_eq
      rw [heq]
      have hinner : Measurable (fun w : Y => ∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ w)) :=
        (measurable_const.indicator hFm).stronglyMeasurable.integral_kernel.measurable
      exact (((measurable_const.indicator hEm).comp hπ).mul (hinner.comp hπ)).stronglyMeasurable.integral_kernel.measurable
    have hprobθ : IsProbabilityMeasure θ :=
      (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
    have hf1_int : Integrable f1 θ := by
      refine (integrable_const (1 : ℝ)).mono' hker1.aestronglyMeasurable ?_
      filter_upwards with o
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hle : ((η o).map (fun x => (π x, x))) (E.1 ×ˢ F.1) ≤ 1 := by
        have : IsProbabilityMeasure ((η o).map (fun x => (π x, x))) :=
          (Measure.isProbabilityMeasure_map_iff (hπ.prodMk measurable_id).aemeasurable).mpr inferInstance
        exact prob_le_one
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    have hf2_int : Integrable f2 θ := by
      refine (integrable_const (1 : ℝ)).mono' hker2.aestronglyMeasurable ?_
      filter_upwards with o
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have hprob1 : IsProbabilityMeasure ((η o).map π) :=
        (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
      have hle : (((η o).map π) ⊗ₘ κ) (E.1 ×ˢ F.1) ≤ 1 := prob_le_one
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
    have hset : ∀ B : Set Z, MeasurableSet B →
        (∫ o in B, f1 o ∂θ) = ∫ o in B, f2 o ∂θ := by
      intro B hB
      have hL : (∫ o in B, f1 o ∂θ) =
          ∫ x, B.indicator (fun _ => (1 : ℝ)) (ψ x) *
            E.1.indicator (fun _ => (1 : ℝ)) (π x) *
            F.1.indicator (fun _ => (1 : ℝ)) x ∂μ := by
        rw [← integral_indicator hB]
        have hstep : (∫ o, B.indicator f1 o ∂θ) =
            ∫ o, ∫ x, B.indicator (fun _ => (1 : ℝ)) o *
              (E.1.indicator (fun _ => (1 : ℝ)) (π x) *
               F.1.indicator (fun _ => (1 : ℝ)) x) ∂(η o) ∂θ := by
          refine integral_congr_ae (Eventually.of_forall fun o => ?_)
          by_cases ho : o ∈ B
          · simp [ho, hf1_eq o]
          · simp [ho]
        rw [hstep]
        have hG_m : Measurable (fun z : Z × X =>
            B.indicator (fun _ => (1 : ℝ)) z.1 *
              (E.1.indicator (fun _ => (1 : ℝ)) (π z.2) *
               F.1.indicator (fun _ => (1 : ℝ)) z.2)) :=
          ((measurable_const.indicator hB).comp measurable_fst).mul
            ((((measurable_const.indicator hEm).comp hπ).comp measurable_snd).mul
              ((measurable_const.indicator hFm).comp measurable_snd))
        have hG_i : Integrable (fun x =>
            B.indicator (fun _ => (1 : ℝ)) (ψ x) *
              (E.1.indicator (fun _ => (1 : ℝ)) (π x) *
               F.1.indicator (fun _ => (1 : ℝ)) x)) μ := by
          refine (integrable_const (1 : ℝ)).mono'
            (hG_m.comp (hψ.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards with x
          by_cases h1 : ψ x ∈ B <;> by_cases h2 : π x ∈ E.1 <;> by_cases h3 : x ∈ F.1 <;>
            simp [h1, h2, h3]
        rw [integral_on_fibers ψ hψ _ hG_m.aestronglyMeasurable hG_i]
        congr 1; ext x; ring
      have hR : (∫ o in B, f2 o ∂θ) =
          ∫ x, B.indicator (fun _ => (1 : ℝ)) (ψ x) *
            E.1.indicator (fun _ => (1 : ℝ)) (π x) *
            (∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))) ∂μ := by
        rw [← integral_indicator hB]
        have hstep : (∫ o, B.indicator f2 o ∂θ) =
            ∫ o, ∫ x, B.indicator (fun _ => (1 : ℝ)) o *
              (E.1.indicator (fun _ => (1 : ℝ)) (π x) *
               ∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))) ∂(η o) ∂θ := by
          refine integral_congr_ae (Eventually.of_forall fun o => ?_)
          by_cases ho : o ∈ B
          · simp [ho, hf2_eq o]
          · simp [ho]
        rw [hstep]
        have hinner : Measurable (fun w : Y => ∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ w)) :=
          (measurable_const.indicator hFm).stronglyMeasurable.integral_kernel.measurable
        have hG_m : Measurable (fun z : Z × X =>
            B.indicator (fun _ => (1 : ℝ)) z.1 *
              (E.1.indicator (fun _ => (1 : ℝ)) (π z.2) *
               ∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π z.2)))) :=
          ((measurable_const.indicator hB).comp measurable_fst).mul
            ((((measurable_const.indicator hEm).comp hπ).comp measurable_snd).mul
              ((hinner.comp hπ).comp measurable_snd))
        have hG_i : Integrable (fun x =>
            B.indicator (fun _ => (1 : ℝ)) (ψ x) *
              (E.1.indicator (fun _ => (1 : ℝ)) (π x) *
               ∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x)))) μ := by
          refine (integrable_const (1 : ℝ)).mono'
            (hG_m.comp (hψ.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards with x
          rw [norm_mul, norm_mul]
          have h1 : ‖B.indicator (fun _ => (1 : ℝ)) (ψ x)‖ ≤ 1 := by
            by_cases h : ψ x ∈ B <;> simp [h]
          have h2 : ‖E.1.indicator (fun _ => (1 : ℝ)) (π x)‖ ≤ 1 := by
            by_cases h : π x ∈ E.1 <;> simp [h]
          have h3 : ‖∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))‖ ≤ 1 := by
            have hb := norm_integral_le_of_norm_le_const (μ := κ (π x)) (C := 1)
              (f := F.1.indicator (fun _ => (1 : ℝ)))
              (Eventually.of_forall fun y => by by_cases h : y ∈ F.1 <;> simp [h])
            simpa using hb
          have h23 : ‖E.1.indicator (fun _ => (1 : ℝ)) (π x)‖ *
              ‖∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))‖ ≤ 1 :=
            (mul_le_mul h2 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)
          exact (mul_le_mul h1 h23 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one).trans
            (by norm_num)
        rw [integral_on_fibers ψ hψ _ hG_m.aestronglyMeasurable hG_i]
        congr 1; ext x; ring
      rw [hL, hR]
      have hsub1 : (∫ x, B.indicator (fun _ => (1 : ℝ)) (ψ x) *
            E.1.indicator (fun _ => (1 : ℝ)) (π x) *
            F.1.indicator (fun _ => (1 : ℝ)) x ∂μ) =
          ∫ x, (B.indicator (fun _ => (1 : ℝ)) (q (π x)) *
            E.1.indicator (fun _ => (1 : ℝ)) (π x)) *
            F.1.indicator (fun _ => (1 : ℝ)) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hfac] with x hx
        rw [hx]
      have hsub2 : (∫ x, B.indicator (fun _ => (1 : ℝ)) (ψ x) *
            E.1.indicator (fun _ => (1 : ℝ)) (π x) *
            (∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))) ∂μ) =
          ∫ x, (B.indicator (fun _ => (1 : ℝ)) (q (π x)) *
            E.1.indicator (fun _ => (1 : ℝ)) (π x)) *
            (∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hfac] with x hx
        rw [hx]
      rw [hsub1, hsub2]
      have hG_m : Measurable (fun z : Y × X =>
          (B.indicator (fun _ => (1 : ℝ)) (q z.1) *
            E.1.indicator (fun _ => (1 : ℝ)) z.1) *
            F.1.indicator (fun _ => (1 : ℝ)) z.2) :=
        ((((measurable_const.indicator hB).comp hq).mul
          (measurable_const.indicator hEm)).comp measurable_fst).mul
          ((measurable_const.indicator hFm).comp measurable_snd)
      have hG_i : Integrable (fun x =>
          (B.indicator (fun _ => (1 : ℝ)) (q (π x)) *
            E.1.indicator (fun _ => (1 : ℝ)) (π x)) *
            F.1.indicator (fun _ => (1 : ℝ)) x) μ := by
        refine (integrable_const (1 : ℝ)).mono'
          (hG_m.comp (hπ.prodMk measurable_id)).aestronglyMeasurable ?_
        filter_upwards with x
        by_cases h1 : q (π x) ∈ B <;> by_cases h2 : π x ∈ E.1 <;> by_cases h3 : x ∈ F.1 <;>
          simp [h1, h2, h3]
      rw [← integral_on_fibers π hπ _ hG_m.aestronglyMeasurable hG_i]
      have hmap_w : (∫ w, (B.indicator (fun _ => (1 : ℝ)) (q w) *
            E.1.indicator (fun _ => (1 : ℝ)) w) *
            (∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ w)) ∂(μ.map π)) =
          ∫ x, (B.indicator (fun _ => (1 : ℝ)) (q (π x)) *
            E.1.indicator (fun _ => (1 : ℝ)) (π x)) *
            (∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ (π x))) ∂μ := by
        have hinner : Measurable (fun w : Y => ∫ y, F.1.indicator (fun _ => (1 : ℝ)) y ∂(κ w)) :=
          (measurable_const.indicator hFm).stronglyMeasurable.integral_kernel.measurable
        exact integral_map hπ.aemeasurable
          ((((measurable_const.indicator hB).comp hq).mul
            (measurable_const.indicator hEm)).mul hinner).aestronglyMeasurable
      rw [← hmap_w]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      exact integral_const_mul _ _
    have hae_real : f1 =ᵐ[θ] f2 :=
      ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun _ _ _ => hf1_int.integrableOn) (fun _ _ _ => hf2_int.integrableOn)
        fun B hB _ => hset B hB
    filter_upwards [hae_real] with o ho
    have hprob1 : IsProbabilityMeasure ((η o).map (fun x => (π x, x))) :=
      (Measure.isProbabilityMeasure_map_iff (hπ.prodMk measurable_id).aemeasurable).mpr inferInstance
    have hprob2 : IsProbabilityMeasure ((η o).map π) :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ho
  have hall : ∀ᵐ o ∂θ, ∀ (E : PY) (F : PX),
      ((η o).map (fun x => (π x, x))) (E.1 ×ˢ F.1) =
        (((η o).map π) ⊗ₘ κ) (E.1 ×ˢ F.1) :=
    ae_all_iff.mpr fun E => ae_all_iff.mpr fun F => hrect E F
  filter_upwards [hall] with o ho
  have hmeq : (η o).map (fun x => (π x, x)) = ((η o).map π) ⊗ₘ κ := by
    have hprob1 : IsProbabilityMeasure ((η o).map (fun x => (π x, x))) :=
      (Measure.isProbabilityMeasure_map_iff (hπ.prodMk measurable_id).aemeasurable).mpr inferInstance
    have hprob2 : IsProbabilityMeasure ((η o).map π) :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
    apply Measure.ext_prod
    intro E F hEm hFm
    have hfixE : ∀ E' ∈ PY, ∀ F' : Set X, MeasurableSet F' →
        ((η o).map (fun x => (π x, x))) (E' ×ˢ F') = (((η o).map π) ⊗ₘ κ) (E' ×ˢ F') := by
      intro E' hE'
      let μ₁ : Measure X := (((η o).map (fun x => (π x, x))).restrict (E' ×ˢ Set.univ)).map Prod.snd
      let μ₂ : Measure X := ((((η o).map π) ⊗ₘ κ).restrict (E' ×ˢ Set.univ)).map Prod.snd
      have heq_m : μ₁ = μ₂ := by
        apply Measure.ext_of_generateFrom_of_iUnion PX (fun _ => Set.univ) hPXgen
          (piClosure_isPiSystem bX) (Set.iUnion_const Set.univ) (fun _ => univ_mem_piClosure bX)
          (fun _ => measure_ne_top _ _)
        intro F' hF'
        have hF'm : MeasurableSet F' := hPXm F' hF'
        simp only [μ₁, μ₂, Measure.map_apply measurable_snd hF'm,
          Measure.restrict_apply (measurable_snd hF'm)]
        have hinter : (Prod.snd ⁻¹' F') ∩ (E' ×ˢ Set.univ) = E' ×ˢ F' := by
          ext ⟨y, x⟩; simp [and_comm]
        rw [hinter]
        exact ho ⟨E', hE'⟩ ⟨F', hF'⟩
      intro F' hF'
      have h := congrArg (fun m : Measure X => m F') heq_m
      simp only [μ₁, μ₂, Measure.map_apply measurable_snd hF',
        Measure.restrict_apply (measurable_snd hF')] at h
      have hinter : (Prod.snd ⁻¹' F') ∩ (E' ×ˢ Set.univ) = E' ×ˢ F' := by
        ext ⟨y, x⟩; simp [and_comm]
      rwa [hinter] at h
    let ν₁ : Measure Y := (((η o).map (fun x => (π x, x))).restrict (Set.univ ×ˢ F)).map Prod.fst
    let ν₂ : Measure Y := ((((η o).map π) ⊗ₘ κ).restrict (Set.univ ×ˢ F)).map Prod.fst
    have heq_n : ν₁ = ν₂ := by
      apply Measure.ext_of_generateFrom_of_iUnion PY (fun _ => Set.univ) hPYgen
        (piClosure_isPiSystem bY) (Set.iUnion_const Set.univ) (fun _ => univ_mem_piClosure bY)
        (fun _ => measure_ne_top _ _)
      intro E' hE'
      have hE'm : MeasurableSet E' := hPYm E' hE'
      simp only [ν₁, ν₂, Measure.map_apply measurable_fst hE'm,
        Measure.restrict_apply (measurable_fst hE'm)]
      have hinter : (Prod.fst ⁻¹' E') ∩ (Set.univ ×ˢ F) = E' ×ˢ F := by
        ext ⟨y, x⟩; simp
      rw [hinter]
      exact hfixE E' hE' F hFm
    have h := congrArg (fun m : Measure Y => m E) heq_n
    simp only [ν₁, ν₂, Measure.map_apply measurable_fst hEm,
      Measure.restrict_apply (measurable_fst hEm)] at h
    have hinter : (Prod.fst ⁻¹' E) ∩ (Set.univ ×ˢ F) = E ×ˢ F := by
      ext ⟨y, x⟩; simp
    rwa [hinter] at h
  exact (condDistrib_ae_eq_iff_measure_eq_compProd hπ.aemeasurable
    measurable_id.aemeasurable κ).mpr hmeq

/-! ### Pi-system lifting, `EndpointMarginal`, `EndpointProduct`, and `EndpointDensity` -/

private lemma eq_of_piSystem_bdd
    {α : Type} [mα : MeasurableSpace α]
    (Pset : Set (Set α)) (hgen : mα = MeasurableSpace.generateFrom Pset)
    (hpi : IsPiSystem Pset) (huniv : Set.univ ∈ Pset)
    (T : (α → ℂ) → ℂ)
    (hzero : T (fun _ => 0) = 0)
    (hadd : ∀ f g, IsBoundedMeasurable f → IsBoundedMeasurable g →
      T (fun x => f x + g x) = T f + T g)
    (hsmul : ∀ (c : ℂ) f, IsBoundedMeasurable f →
      T (fun x => c * f x) = c * T f)
    (hlim : ∀ (fn : ℕ → α → ℂ) (f : α → ℂ) (M : ℝ),
      (∀ n, IsBoundedMeasurable (fn n)) → IsBoundedMeasurable f →
      (∀ n x, ‖fn n x‖ ≤ M) →
      (∀ x, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) →
      Tendsto (fun n => T (fn n)) atTop (𝓝 (T f)))
    (hP : ∀ s ∈ Pset, T (s.indicator (fun _ => 1)) = 0) :
    ∀ f : α → ℂ, IsBoundedMeasurable f → T f = 0 := by
  have hind_bm (s : Set α) (hs : MeasurableSet s) :
      IsBoundedMeasurable (s.indicator (fun _ => (1 : ℂ))) :=
    ⟨measurable_const.indicator hs, 1, fun x => by by_cases hx : x ∈ s <;> simp [hx]⟩
  have hbm_add {f g : α → ℂ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
      IsBoundedMeasurable (fun x => f x + g x) := by
    obtain ⟨hm1, C1, hC1⟩ := hf
    obtain ⟨hm2, C2, hC2⟩ := hg
    exact ⟨hm1.add hm2, C1 + C2, fun x => (norm_add_le _ _).trans (add_le_add (hC1 x) (hC2 x))⟩
  have hbm_smul (c : ℂ) {f : α → ℂ} (hf : IsBoundedMeasurable f) :
      IsBoundedMeasurable (fun x => c * f x) := by
    obtain ⟨hm, C, hC⟩ := hf
    exact ⟨measurable_const.mul hm, ‖c‖ * C, fun x => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)⟩
  have hsub {f g : α → ℂ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
      T (fun x => f x - g x) = T f - T g := by
    have heq : (fun x => f x - g x) = fun x => f x + (-1 : ℂ) * g x := by ext x; ring
    rw [heq, hadd f _ hf (hbm_smul (-1) hg), hsmul (-1) g hg]
    ring
  have hind : ∀ s : Set α, MeasurableSet s → T (s.indicator (fun _ => 1)) = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simpa using hzero
    | basic t ht => exact hP t ht
    | compl t htm ih =>
        have heq : tᶜ.indicator (fun _ => (1 : ℂ)) =
            fun x => Set.univ.indicator (fun _ => (1 : ℂ)) x - t.indicator (fun _ => (1 : ℂ)) x := by
          ext x
          by_cases hx : x ∈ t <;> simp [hx]
        rw [heq, hsub (hind_bm Set.univ MeasurableSet.univ) (hind_bm t htm),
          hP Set.univ huniv, ih, sub_zero]
    | iUnion f hdisj hfm ih =>
        let g : ℕ → α → ℂ := fun N x =>
          ∑ n ∈ Finset.range N, (f n).indicator (fun _ => (1 : ℂ)) x
        have hg_bm : ∀ N, IsBoundedMeasurable (g N) := by
          intro N
          induction N with
          | zero => exact ⟨measurable_const, 0, fun _ => by simp [g]⟩
          | succ N ihN =>
              have heq : g (N + 1) = fun x => g N x + (f N).indicator (fun _ => (1 : ℂ)) x := by
                ext x; simp [g, Finset.sum_range_succ]
              rw [heq]
              exact hbm_add ihN (hind_bm (f N) (hfm N))
        have hg_T : ∀ N, T (g N) = 0 := by
          intro N
          induction N with
          | zero => simpa [g] using hzero
          | succ N ihN =>
              have heq : g (N + 1) = fun x => g N x + (f N).indicator (fun _ => (1 : ℂ)) x := by
                ext x; simp [g, Finset.sum_range_succ]
              rw [heq, hadd _ _ (hg_bm N) (hind_bm (f N) (hfm N)), ihN, ih N, add_zero]
        have hg_le : ∀ N x, ‖g N x‖ ≤ 1 := by
          intro N x
          by_cases hex : ∃ n ∈ Finset.range N, x ∈ f n
          · obtain ⟨n, hn, hxn⟩ := hex
            have hsum : g N x = 1 := by
              dsimp only [g]
              rw [Finset.sum_eq_single n]
              · simp [hxn]
              · intro m _ hmn
                have hxm : x ∉ f m := Set.disjoint_left.mp (hdisj hmn.symm) hxn
                simp [hxm]
              · intro hnot; exact (hnot hn).elim
            simp [hsum]
          · push Not at hex
            have hsum : g N x = 0 := Finset.sum_eq_zero fun n hn => by simp [hex n hn]
            simp [hsum]
        have hg_pt : ∀ x, Tendsto (fun N => g N x) atTop
            (𝓝 ((⋃ n, f n).indicator (fun _ => (1 : ℂ)) x)) := by
          intro x
          by_cases hx : x ∈ ⋃ n, f n
          · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx
            have hev : ∀ᶠ N in atTop, g N x = 1 := by
              filter_upwards [eventually_gt_atTop n₀] with N hN
              dsimp only [g]
              rw [Finset.sum_eq_single n₀]
              · simp [hn₀]
              · intro m _ hmn
                have hxm : x ∉ f m := Set.disjoint_left.mp (hdisj hmn.symm) hn₀
                simp [hxm]
              · intro hnot; exact (hnot (Finset.mem_range.mpr hN)).elim
            rw [Set.indicator_of_mem hx]
            exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
          · have hnot : ∀ n, x ∉ f n := fun n hn => hx (Set.mem_iUnion.mpr ⟨n, hn⟩)
            rw [Set.indicator_of_notMem hx]
            have h0 : ∀ N, g N x = 0 := fun N => Finset.sum_eq_zero fun n _ => by simp [hnot n]
            exact tendsto_const_nhds.congr fun N => (h0 N).symm
        have hTlim := hlim g ((⋃ n, f n).indicator (fun _ => 1)) 1
          hg_bm (hind_bm _ (MeasurableSet.iUnion hfm)) hg_le hg_pt
        have hT0 : Tendsto (fun N => T (g N)) atTop (𝓝 0) := by
          simp [hg_T]
        exact tendsto_nhds_unique hTlim hT0
  intro f hf
  obtain ⟨hfm, C, hC⟩ := hf
  let M : ℝ := max 1 C
  have hCM (x : α) : ‖f x‖ ≤ M := (hC x).trans (le_max_right _ _)
  let approx : ℕ → α → ℂ := fun n x =>
    ⟨dyadicFloor n (f x).re, dyadicFloor n (f x).im⟩
  have hfl_real : Measurable (fun r : ℝ => (⌊r⌋ : ℤ)) := by
    refine measurable_to_countable' fun a => ?_
    have heq : (fun r : ℝ => (⌊r⌋ : ℤ)) ⁻¹' {a} = Set.Ico (a : ℝ) ((a : ℝ) + 1) := by
      ext r; simp
    rw [heq]
    exact measurableSet_Ico
  have happrox_bm : ∀ n, IsBoundedMeasurable (approx n) := by
    intro n
    have hfl (u : α → ℝ) (hu : Measurable u) : Measurable (fun x => dyadicFloor n (u x)) := by
      unfold dyadicFloor
      exact ((measurable_of_countable (f := (Int.cast : ℤ → ℝ))).comp
        (hfl_real.comp (measurable_const.mul hu))).div_const _
    refine ⟨Complex.equivRealProdCLM.symm.continuous.measurable.comp
      ((hfl _ (Complex.continuous_re.measurable.comp hfm)).prodMk
        (hfl _ (Complex.continuous_im.measurable.comp hfm))), 2 * (M + 1), ?_⟩
    intro x
    have hinv : 1 / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hre : |dyadicFloor n (f x).re| ≤ M + 1 := by
      have h1 := dyadicFloor_le n (f x).re
      have h2 := dyadicFloor_gt n (f x).re
      have h3 := (Complex.abs_re_le_norm (f x)).trans (hCM x)
      rw [abs_le] at h3 ⊢; constructor <;> linarith
    have him : |dyadicFloor n (f x).im| ≤ M + 1 := by
      have h1 := dyadicFloor_le n (f x).im
      have h2 := dyadicFloor_gt n (f x).im
      have h3 := (Complex.abs_im_le_norm (f x)).trans (hCM x)
      rw [abs_le] at h3 ⊢; constructor <;> linarith
    have hnb := Complex.norm_le_abs_re_add_abs_im (approx n x)
    dsimp [approx] at hnb ⊢
    linarith
  have hT_fin {ι : Type} (s : Finset ι) (c : ι → ℂ) (E : ι → Set α)
      (hE : ∀ i ∈ s, MeasurableSet (E i)) :
      T (fun x => ∑ i ∈ s, c i * (E i).indicator (fun _ => 1) x) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | @insert i s hi ih =>
        have heq : (fun x => ∑ j ∈ insert i s, c j * (E j).indicator (fun _ => 1) x) =
            fun x => c i * (E i).indicator (fun _ => 1) x +
              ∑ j ∈ s, c j * (E j).indicator (fun _ => 1) x := by
          ext x; exact Finset.sum_insert hi
        have hbm_s : IsBoundedMeasurable (fun x => ∑ j ∈ s, c j * (E j).indicator (fun _ => 1) x) := by
          have : ∀ (t : Finset ι), (∀ j ∈ t, MeasurableSet (E j)) →
              IsBoundedMeasurable (fun x => ∑ j ∈ t, c j * (E j).indicator (fun _ => 1) x) := by
            intro t
            induction t using Finset.induction_on with
            | empty => intro _; exact ⟨measurable_const, 0, fun _ => by simp⟩
            | @insert j t hj iht =>
                intro ht
                have he : (fun x => ∑ l ∈ insert j t, c l * (E l).indicator (fun _ => 1) x) =
                    fun x => c j * (E j).indicator (fun _ => 1) x +
                      ∑ l ∈ t, c l * (E l).indicator (fun _ => 1) x := by
                  ext x; exact Finset.sum_insert hj
                rw [he]
                exact hbm_add (hbm_smul (c j) (hind_bm (E j) (ht j (Finset.mem_insert_self _ _))))
                  (iht fun l hl => ht l (Finset.mem_insert_of_mem hl))
          exact this s fun j hj => hE j (Finset.mem_insert_of_mem hj)
        rw [heq, hadd _ _ (hbm_smul (c i) (hind_bm (E i) (hE i (Finset.mem_insert_self _ _)))) hbm_s,
          hsmul (c i) _ (hind_bm (E i) (hE i (Finset.mem_insert_self _ _))),
          hind (E i) (hE i (Finset.mem_insert_self _ _)),
          ih fun j hj => hE j (Finset.mem_insert_of_mem hj)]
        simp
  have hT_approx : ∀ n, T (approx n) = 0 := by
    intro n
    let K : ℤ := ⌈(2 : ℝ) ^ n * M⌉ + 1
    let I : Finset ℤ := Finset.Icc (-K) K
    let cell (p : ℤ × ℤ) : Set α :=
      {x | ⌊(2 : ℝ) ^ n * (f x).re⌋ = p.1 ∧ ⌊(2 : ℝ) ^ n * (f x).im⌋ = p.2}
    let val (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ) / (2 : ℝ) ^ n, (p.2 : ℝ) / (2 : ℝ) ^ n⟩
    have hcell_m (p : ℤ × ℤ) : MeasurableSet (cell p) := by
      have hre : Measurable (fun x => (2 : ℝ) ^ n * (f x).re) :=
        measurable_const.mul (Complex.continuous_re.measurable.comp hfm)
      have him : Measurable (fun x => (2 : ℝ) ^ n * (f x).im) :=
        measurable_const.mul (Complex.continuous_im.measurable.comp hfm)
      exact ((hfl_real.comp hre) (measurableSet_singleton p.1)).inter
        ((hfl_real.comp him) (measurableSet_singleton p.2))
    have hmem (x : α) :
        (⌊(2 : ℝ) ^ n * (f x).re⌋, ⌊(2 : ℝ) ^ n * (f x).im⌋) ∈ I ×ˢ I := by
      have hbound (r : ℝ) (hr : |r| ≤ M) : ⌊(2 : ℝ) ^ n * r⌋ ∈ I := by
        rw [abs_le] at hr
        have hp : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        have h1 : -((2 : ℝ) ^ n * M) ≤ (2 : ℝ) ^ n * r := by nlinarith
        have h2 : (2 : ℝ) ^ n * r ≤ (2 : ℝ) ^ n * M := by nlinarith
        have hceil : (2 : ℝ) ^ n * M ≤ (⌈(2 : ℝ) ^ n * M⌉ : ℝ) := Int.le_ceil _
        have hup : ⌊(2 : ℝ) ^ n * r⌋ ≤ K := by
          have : ((⌊(2 : ℝ) ^ n * r⌋ : ℤ) : ℝ) ≤ (K : ℝ) := by
            have := Int.floor_le ((2 : ℝ) ^ n * r)
            push_cast [K]; linarith
          exact_mod_cast this
        have hlo : -K ≤ ⌊(2 : ℝ) ^ n * r⌋ := by
          have : ((-K : ℤ) : ℝ) < (⌊(2 : ℝ) ^ n * r⌋ : ℝ) + 1 := by
            have := Int.lt_floor_add_one ((2 : ℝ) ^ n * r)
            push_cast [K]; linarith
          have : (-K : ℤ) < ⌊(2 : ℝ) ^ n * r⌋ + 1 := by exact_mod_cast this
          omega
        exact Finset.mem_Icc.mpr ⟨hlo, hup⟩
      exact Finset.mem_product.mpr
        ⟨hbound _ ((Complex.abs_re_le_norm (f x)).trans (hCM x)),
         hbound _ ((Complex.abs_im_le_norm (f x)).trans (hCM x))⟩
    have heq : approx n = fun x => ∑ p ∈ I ×ˢ I, val p * (cell p).indicator (fun _ => 1) x := by
      ext x
      let p₀ : ℤ × ℤ := (⌊(2 : ℝ) ^ n * (f x).re⌋, ⌊(2 : ℝ) ^ n * (f x).im⌋)
      rw [Finset.sum_eq_single p₀]
      · simp [cell, p₀, approx, dyadicFloor, val]
      · intro p _ hp
        have hnot : x ∉ cell p := fun h => hp (Prod.ext h.1.symm h.2.symm)
        simp [hnot]
      · intro hnot; exact (hnot (hmem x)).elim
    rw [heq]
    exact hT_fin (I ×ˢ I) val cell fun p _ => hcell_m p
  have hlim_T := hlim approx f (2 * (M + 1)) happrox_bm ⟨hfm, C, hC⟩
    (fun n x => by
      have hinv : 1 / (2 : ℝ) ^ n ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have hre : |dyadicFloor n (f x).re| ≤ M + 1 := by
        have h1 := dyadicFloor_le n (f x).re
        have h2 := dyadicFloor_gt n (f x).re
        have h3 := (Complex.abs_re_le_norm (f x)).trans (hCM x)
        rw [abs_le] at h3 ⊢; constructor <;> linarith
      have him : |dyadicFloor n (f x).im| ≤ M + 1 := by
        have h1 := dyadicFloor_le n (f x).im
        have h2 := dyadicFloor_gt n (f x).im
        have h3 := (Complex.abs_im_le_norm (f x)).trans (hCM x)
        rw [abs_le] at h3 ⊢; constructor <;> linarith
      have hnb := Complex.norm_le_abs_re_add_abs_im (approx n x)
      dsimp [approx] at hnb ⊢; linarith)
    (fun x => by
      have hpair := (tendsto_dyadicFloor (f x).re).prodMk_nhds (tendsto_dyadicFloor (f x).im)
      have hcomp := Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp hpair
      have h1 : (⇑Complex.equivRealProdCLM.symm ∘ fun n =>
          (dyadicFloor n (f x).re, dyadicFloor n (f x).im)) = fun n => approx n x := by
        funext n; apply Complex.ext <;> simp [approx]
      have h2 : Complex.equivRealProdCLM.symm ((f x).re, (f x).im) = f x := by
        apply Complex.ext <;> simp
      rwa [h1, h2] at hcomp)
  have h0 : Tendsto (fun n => T (approx n)) atTop (𝓝 0) := by simp [hT_approx]
  exact tendsto_nhds_unique hlim_T h0

private lemma ae_endpointMarginal_of_disint
    {Ω X Y Z : Type} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A : Ω → X) (hA : Measurable A) (hmapA : ν.map A = μ)
    (π : X → Y) (hπ : Measurable π)
    (ψ : X → Z) (hψ : Measurable ψ)
    (Φ : Ω → Z) (hΦ : Measurable Φ)
    (hΦA : ∀ᵐ ω ∂ν, Φ ω = ψ (A ω))
    (q : Y → Z) (hq : Measurable q) (hfac : ∀ᵐ x ∂μ, ψ x = q (π x))
    (mC mD : SubSigmaAlgebra Ω) (hmDC : mD.ms ≤ mC.ms)
    (Pset : Set (Set Ω)) (hPc : Pset.Countable) (hPpi : IsPiSystem Pset)
    (hPuniv : Set.univ ∈ Pset) (hPgen : mD.ms = MeasurableSpace.generateFrom Pset)
    (hle : MeasurableSpace.comap (π ∘ A) mY ≤ mD.ms)
    (hm : EndpointMarginal ν μ A π mC) :
    ∀ᵐ o ∂(μ.map ψ),
      EndpointMarginal (condDistrib id Φ ν o) (condDistrib id ψ μ o) A π mD := by
  let θ := μ.map ψ
  let ρ := condDistrib id Φ ν
  let η := condDistrib id ψ μ
  let κ := condDistrib id π μ
  obtain ⟨hmapΦ, hmap_ae⟩ := ae_map_eq_condDistrib A hA hmapA ψ hψ Φ hΦ hΦA
  have hcd_ae := ae_condDistrib_eq_of_factor π hπ ψ hψ q hq hfac
  obtain ⟨bX, hbXc, hbXgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated X).isCountablyGenerated
  let PX := piClosure bX
  have hPXc : PX.Countable := piClosure_countable hbXc
  have hPXgen : mX = MeasurableSpace.generateFrom PX :=
    hbXgen.trans (generateFrom_piClosure bX).symm
  have hPXm : ∀ E ∈ PX, MeasurableSet E := fun E hE =>
    hPXgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
  have hPm : ∀ S ∈ Pset, MeasurableSet[mD.ms] S := fun S hS =>
    hPgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hS
  have : Countable PX := hPXc.to_subtype
  have : Countable Pset := hPc.to_subtype
  have hpair : ∀ (E : PX) (S : Pset), ∀ᵐ o ∂θ,
      (∫ ω in S.1, E.1.indicator (fun _ => (1 : ℂ)) (A ω) ∂(ρ o)) =
        ∫ ω in S.1, (∫ x, E.1.indicator (fun _ => (1 : ℂ)) x ∂(κ (π (A ω)))) ∂(ρ o) := by
    intro E S
    have hEm : MeasurableSet E.1 := hPXm E.1 E.2
    have hSmD : MeasurableSet[mD.ms] S.1 := hPm S.1 S.2
    have hSm : MeasurableSet S.1 := mD.le S.1 hSmD
    let hE : X → ℂ := E.1.indicator (fun _ => 1)
    have hhE : IsBoundedMeasurable hE :=
      ⟨measurable_const.indicator hEm, 1, fun x => by by_cases hx : x ∈ E.1 <;> simp [hE, hx]⟩
    let kE : Y → ℂ := fun w => ∫ x, hE x ∂(κ w)
    have hkE_m : Measurable kE :=
      hhE.1.stronglyMeasurable.integral_kernel.measurable
    have hkE_b : ∀ w, ‖kE w‖ ≤ 1 := fun w => by
      have hb := norm_integral_le_of_norm_le_const (μ := κ w) (C := 1) (f := hE)
        (Eventually.of_forall fun x => by by_cases hx : x ∈ E.1 <;> simp [hE, hx])
      simpa using hb
    let f1 : Z → ℂ := fun o => ∫ ω in S.1, hE (A ω) ∂(ρ o)
    let f2 : Z → ℂ := fun o => ∫ ω in S.1, kE (π (A ω)) ∂(ρ o)
    have hf1_eq (o : Z) : f1 o = ∫ ω, S.1.indicator (fun ω => hE (A ω)) ω ∂(ρ o) :=
      (integral_indicator hSm).symm
    have hf2_eq (o : Z) : f2 o = ∫ ω, S.1.indicator (fun ω => kE (π (A ω))) ω ∂(ρ o) :=
      (integral_indicator hSm).symm
    have hf1_m : Measurable f1 := by
      have heq : f1 = fun o => ∫ ω, S.1.indicator (fun ω => hE (A ω)) ω ∂(ρ o) := funext hf1_eq
      rw [heq]
      exact ((hhE.1.comp hA).indicator hSm).stronglyMeasurable.integral_kernel.measurable
    have hf2_m : Measurable f2 := by
      have heq : f2 = fun o => ∫ ω, S.1.indicator (fun ω => kE (π (A ω))) ω ∂(ρ o) := funext hf2_eq
      rw [heq]
      exact (((hkE_m.comp hπ).comp hA).indicator hSm).stronglyMeasurable.integral_kernel.measurable
    have hprobθ : IsProbabilityMeasure θ :=
      (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
    have hf1_int : Integrable f1 θ := by
      refine (integrable_const (1 : ℝ)).mono' hf1_m.aestronglyMeasurable ?_
      filter_upwards with o
      rw [hf1_eq o]
      have hb := norm_integral_le_of_norm_le_const (μ := ρ o) (C := 1)
        (f := S.1.indicator (fun ω => hE (A ω)))
        (Eventually.of_forall fun ω => by
          by_cases h1 : ω ∈ S.1 <;> by_cases h2 : A ω ∈ E.1 <;> simp [hE, h1, h2])
      simpa using hb
    have hf2_int : Integrable f2 θ := by
      refine (integrable_const (1 : ℝ)).mono' hf2_m.aestronglyMeasurable ?_
      filter_upwards with o
      rw [hf2_eq o]
      have hb := norm_integral_le_of_norm_le_const (μ := ρ o) (C := 1)
        (f := S.1.indicator (fun ω => kE (π (A ω))))
        (Eventually.of_forall fun ω => by
          by_cases h1 : ω ∈ S.1
          · simpa [h1] using hkE_b (π (A ω))
          · simp [h1])
      simpa using hb
    have hΦq : ∀ᵐ ω ∂ν, Φ ω = q (π (A ω)) := by
      have hA_mp : MeasurePreserving A ν μ := ⟨hA, hmapA⟩
      filter_upwards [hΦA, hA_mp.quasiMeasurePreserving.ae hfac] with ω h1 h2
      exact h1.trans h2
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => hf1_int.integrableOn) (fun _ _ _ => hf2_int.integrableOn) ?_
    intro B hB _
    let gB : Ω → ℂ := fun ω =>
      B.indicator (fun _ => (1 : ℂ)) (q (π (A ω))) * S.1.indicator (fun _ => (1 : ℂ)) ω
    have hgB_mC : Measurable[mC.ms] gB := by
      have h1 : Measurable[mD.ms] (fun ω => B.indicator (fun _ => (1 : ℂ)) (q (π (A ω)))) := by
        have hcomp : Measurable (fun w : Y => B.indicator (fun _ => (1 : ℂ)) (q w)) :=
          (measurable_const.indicator hB).comp hq
        exact (hcomp.comp (comap_measurable (π ∘ A))).mono hle le_rfl
      have h2 : Measurable[mD.ms] (S.1.indicator (fun _ => (1 : ℂ))) :=
        measurable_const.indicator hSmD
      exact (h1.mul h2).mono hmDC le_rfl
    have hgB_b : ∃ C : ℝ, ∀ ω, ‖gB ω‖ ≤ C :=
      ⟨1, fun ω => by
        by_cases h1 : q (π (A ω)) ∈ B <;> by_cases h2 : ω ∈ S.1 <;> simp [gB, h1, h2]⟩
    have hL : (∫ o in B, f1 o ∂θ) = ∫ ω, hE (A ω) * gB ω ∂ν := by
      dsimp only [θ]
      rw [← hmapΦ, ← integral_indicator hB]
      have hstep : (∫ o, B.indicator f1 o ∂(ν.map Φ)) =
          ∫ o, ∫ ω, hE (A ω) *
            (B.indicator (fun _ => (1 : ℂ)) o * S.1.indicator (fun _ => (1 : ℂ)) ω)
            ∂(ρ o) ∂(ν.map Φ) := by
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        by_cases ho : o ∈ B
        · simp only [Set.indicator_of_mem ho, one_mul, hf1_eq o]
          congr 1; ext ω; by_cases hω : ω ∈ S.1 <;> simp [hω]
        · simp [ho]
      rw [hstep]
      have hGm : Measurable (fun z : Z × Ω =>
          hE (A z.2) * (B.indicator (fun _ => (1 : ℂ)) z.1 * S.1.indicator (fun _ => (1 : ℂ)) z.2)) :=
        ((hhE.1.comp hA).comp measurable_snd).mul
          (((measurable_const.indicator hB).comp measurable_fst).mul
            ((measurable_const.indicator hSm).comp measurable_snd))
      have hGi : Integrable (fun ω =>
          hE (A ω) * (B.indicator (fun _ => (1 : ℂ)) (Φ ω) * S.1.indicator (fun _ => (1 : ℂ)) ω)) ν := by
        refine (integrable_const (1 : ℝ)).mono'
          (hGm.comp (hΦ.prodMk measurable_id)).aestronglyMeasurable ?_
        filter_upwards with ω
        by_cases h1 : A ω ∈ E.1 <;> by_cases h2 : Φ ω ∈ B <;> by_cases h3 : ω ∈ S.1 <;>
          simp [hE, h1, h2, h3]
      rw [integral_on_fibers Φ hΦ _ hGm.aestronglyMeasurable hGi]
      apply integral_congr_ae
      filter_upwards [hΦq] with ω hω
      simp [gB, hω]
    have hR : (∫ o in B, f2 o ∂θ) = ∫ ω, kE (π (A ω)) * gB ω ∂ν := by
      dsimp only [θ]
      rw [← hmapΦ, ← integral_indicator hB]
      have hstep : (∫ o, B.indicator f2 o ∂(ν.map Φ)) =
          ∫ o, ∫ ω, kE (π (A ω)) *
            (B.indicator (fun _ => (1 : ℂ)) o * S.1.indicator (fun _ => (1 : ℂ)) ω)
            ∂(ρ o) ∂(ν.map Φ) := by
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        by_cases ho : o ∈ B
        · simp only [Set.indicator_of_mem ho, one_mul, hf2_eq o]
          congr 1; ext ω; by_cases hω : ω ∈ S.1 <;> simp [hω]
        · simp [ho]
      rw [hstep]
      have hGm : Measurable (fun z : Z × Ω =>
          kE (π (A z.2)) * (B.indicator (fun _ => (1 : ℂ)) z.1 * S.1.indicator (fun _ => (1 : ℂ)) z.2)) :=
        (((hkE_m.comp hπ).comp hA).comp measurable_snd).mul
          (((measurable_const.indicator hB).comp measurable_fst).mul
            ((measurable_const.indicator hSm).comp measurable_snd))
      have hGi : Integrable (fun ω =>
          kE (π (A ω)) * (B.indicator (fun _ => (1 : ℂ)) (Φ ω) * S.1.indicator (fun _ => (1 : ℂ)) ω)) ν := by
        refine (integrable_const (1 : ℝ)).mono'
          (hGm.comp (hΦ.prodMk measurable_id)).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [norm_mul]
        have h1 : ‖kE (π (A ω))‖ ≤ 1 := hkE_b _
        have h2 : ‖B.indicator (fun _ => (1 : ℂ)) (Φ ω) * S.1.indicator (fun _ => (1 : ℂ)) ω‖ ≤ 1 := by
          by_cases h2 : Φ ω ∈ B <;> by_cases h3 : ω ∈ S.1 <;> simp [h2, h3]
        exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
      rw [integral_on_fibers Φ hΦ _ hGm.aestronglyMeasurable hGi]
      apply integral_congr_ae
      filter_upwards [hΦq] with ω hω
      simp [gB, hω]
    rw [hL, hR]
    exact hm hE gB hhE hgB_mC hgB_b
  have hall : ∀ᵐ o ∂θ, ∀ (E : PX) (S : Pset),
      (∫ ω in S.1, E.1.indicator (fun _ => (1 : ℂ)) (A ω) ∂(ρ o)) =
        ∫ ω in S.1, (∫ x, E.1.indicator (fun _ => (1 : ℂ)) x ∂(κ (π (A ω)))) ∂(ρ o) :=
    ae_all_iff.mpr fun E => ae_all_iff.mpr fun S => hpair E S
  filter_upwards [hall, hmap_ae, hcd_ae] with o ho hmapo hcdo
  intro h g hh hg hgb
  obtain ⟨Cg, hCg⟩ := hgb
  have hstep1 : (∫ ω, h (A ω) * g ω ∂(ρ o)) =
      ∫ ω, (∫ x, h x ∂(κ (π (A ω)))) * g ω ∂(ρ o) := by
    let T : (X → ℂ) → ℂ := fun u =>
      (∫ ω, u (A ω) * g ω ∂(ρ o)) - ∫ ω, (∫ x, u x ∂(κ (π (A ω)))) * g ω ∂(ρ o)
    have hint_L (u : X → ℂ) (hu : IsBoundedMeasurable u) :
        Integrable (fun ω => u (A ω) * g ω) (ρ o) := by
      obtain ⟨hm_u, Cu, hCu⟩ := hu
      have hCu' : 0 ≤ max 0 Cu := le_max_left _ _
      have hCg' : 0 ≤ max 0 Cg := le_max_left _ _
      refine (integrable_const (max 0 Cu * max 0 Cg)).mono'
        ((hm_u.comp hA).mul (hg.mono mD.le le_rfl)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [norm_mul]
      exact mul_le_mul ((hCu (A ω)).trans (le_max_right _ _))
        ((hCg ω).trans (le_max_right _ _)) (norm_nonneg _) hCu'
    have hint_R (u : X → ℂ) (hu : IsBoundedMeasurable u) :
        Integrable (fun ω => (∫ x, u x ∂(κ (π (A ω)))) * g ω) (ρ o) := by
      obtain ⟨hm_u, Cu, hCu⟩ := hu
      have hCu' : 0 ≤ max 0 Cu := le_max_left _ _
      have hker : Measurable (fun w : Y => ∫ x, u x ∂(κ w)) :=
        hm_u.stronglyMeasurable.integral_kernel.measurable
      refine (integrable_const (max 0 Cu * max 0 Cg)).mono'
        (((hker.comp hπ).comp hA).mul (hg.mono mD.le le_rfl)).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [norm_mul]
      have hb : ‖∫ x, u x ∂(κ (π (A ω)))‖ ≤ max 0 Cu := by
        have h1 := norm_integral_le_of_norm_le_const (μ := κ (π (A ω))) (C := max 0 Cu) (f := u)
          (Eventually.of_forall fun x => (hCu x).trans (le_max_right _ _))
        simpa using h1
      exact mul_le_mul hb ((hCg ω).trans (le_max_right _ _)) (norm_nonneg _) hCu'
    have hT0 : T h = 0 := by
      apply eq_of_piSystem_bdd PX hPXgen (piClosure_isPiSystem bX) (univ_mem_piClosure bX) T
      · simp [T]
      · intro u₁ u₂ hu₁ hu₂
        dsimp only [T]
        have h1 : (∫ ω, (u₁ (A ω) + u₂ (A ω)) * g ω ∂(ρ o)) =
            (∫ ω, u₁ (A ω) * g ω ∂(ρ o)) + ∫ ω, u₂ (A ω) * g ω ∂(ρ o) := by
          simp_rw [add_mul]
          exact integral_add (hint_L u₁ hu₁) (hint_L u₂ hu₂)
        have h2 : (∫ ω, (∫ x, (u₁ x + u₂ x) ∂(κ (π (A ω)))) * g ω ∂(ρ o)) =
            (∫ ω, (∫ x, u₁ x ∂(κ (π (A ω)))) * g ω ∂(ρ o)) +
              ∫ ω, (∫ x, u₂ x ∂(κ (π (A ω)))) * g ω ∂(ρ o) := by
          have heq : (fun ω => (∫ x, (u₁ x + u₂ x) ∂(κ (π (A ω)))) * g ω) =
              fun ω => (∫ x, u₁ x ∂(κ (π (A ω)))) * g ω +
                (∫ x, u₂ x ∂(κ (π (A ω)))) * g ω := by
            ext ω
            rw [integral_add hu₁.integrable hu₂.integrable, add_mul]
          rw [heq]
          exact integral_add (hint_R u₁ hu₁) (hint_R u₂ hu₂)
        rw [h1, h2]; ring
      · intro c u hu
        dsimp only [T]
        have h1 : (∫ ω, c * u (A ω) * g ω ∂(ρ o)) = c * ∫ ω, u (A ω) * g ω ∂(ρ o) := by
          simp_rw [mul_assoc, integral_const_mul]
        have h2 : (∫ ω, (∫ x, c * u x ∂(κ (π (A ω)))) * g ω ∂(ρ o)) =
            c * ∫ ω, (∫ x, u x ∂(κ (π (A ω)))) * g ω ∂(ρ o) := by
          simp_rw [integral_const_mul, mul_assoc, integral_const_mul]
        rw [h1, h2]; ring
      · intro fn u M hfn hu hM hpt
        have hM' : 0 ≤ max 0 M := le_max_left _ _
        have hL_lim : Tendsto (fun n => ∫ ω, fn n (A ω) * g ω ∂(ρ o)) atTop
            (𝓝 (∫ ω, u (A ω) * g ω ∂(ρ o))) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => max 0 M * max 0 Cg)
            (fun n => (((hfn n).1.comp hA).mul (hg.mono mD.le le_rfl)).aestronglyMeasurable)
            (integrable_const _) ?_ ?_
          · intro n; filter_upwards with ω
            rw [norm_mul]
            exact mul_le_mul ((hM n (A ω)).trans (le_max_right _ _))
              ((hCg ω).trans (le_max_right _ _)) (norm_nonneg _) hM'
          · filter_upwards with ω
            exact (hpt (A ω)).mul tendsto_const_nhds
        have hR_lim : Tendsto (fun n => ∫ ω, (∫ x, fn n x ∂(κ (π (A ω)))) * g ω ∂(ρ o)) atTop
            (𝓝 (∫ ω, (∫ x, u x ∂(κ (π (A ω)))) * g ω ∂(ρ o))) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => max 0 M * max 0 Cg)
            (fun n => (((((hfn n).1.stronglyMeasurable.integral_kernel.measurable).comp hπ).comp hA).mul
              (hg.mono mD.le le_rfl)).aestronglyMeasurable)
            (integrable_const _) ?_ ?_
          · intro n; filter_upwards with ω
            rw [norm_mul]
            have hb : ‖∫ x, fn n x ∂(κ (π (A ω)))‖ ≤ max 0 M := by
              have h1 := norm_integral_le_of_norm_le_const (μ := κ (π (A ω))) (C := max 0 M)
                (f := fn n) (Eventually.of_forall fun x => (hM n x).trans (le_max_right _ _))
              simpa using h1
            exact mul_le_mul hb ((hCg ω).trans (le_max_right _ _)) (norm_nonneg _) hM'
          · filter_upwards with ω
            have hinner : Tendsto (fun n => ∫ x, fn n x ∂(κ (π (A ω)))) atTop
                (𝓝 (∫ x, u x ∂(κ (π (A ω))))) :=
              tendsto_integral_of_dominated_convergence (fun _ => max 0 M)
                (fun n => (hfn n).1.aestronglyMeasurable) (integrable_const _)
                (fun n => Eventually.of_forall fun x => (hM n x).trans (le_max_right _ _))
                (Eventually.of_forall hpt)
            exact hinner.mul tendsto_const_nhds
        exact hL_lim.sub hR_lim
      · intro E hE
        dsimp only [T]
        have hEm : MeasurableSet E := hPXm E hE
        let hE_f : X → ℂ := E.indicator (fun _ => 1)
        have hhE_f : IsBoundedMeasurable hE_f :=
          ⟨measurable_const.indicator hEm, 1, fun x => by by_cases hx : x ∈ E <;> simp [hE_f, hx]⟩
        have h1 : Integrable (fun ω => hE_f (A ω)) (ρ o) := by
          refine (integrable_const (1 : ℝ)).mono' (hhE_f.1.comp hA).aestronglyMeasurable ?_
          filter_upwards with ω; by_cases hx : A ω ∈ E <;> simp [hE_f, hx]
        have h2 : Integrable (fun ω => ∫ x, hE_f x ∂(κ (π (A ω)))) (ρ o) := by
          refine (integrable_const (1 : ℝ)).mono'
            (((hhE_f.1.stronglyMeasurable.integral_kernel.measurable).comp hπ).comp hA).aestronglyMeasurable ?_
          filter_upwards with ω
          have hb := norm_integral_le_of_norm_le_const (μ := κ (π (A ω))) (C := 1) (f := hE_f)
            (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hE_f, hx])
          simpa using hb
        have hS := setIntegral_eq_of_piSystem mD Pset hPgen hPpi hPuniv h1 h2
          (fun S hS => ho ⟨E, hE⟩ ⟨S, hS⟩)
        have heq := integral_mul_eq_of_setIntegral_eq mD h1 h2 hS g hg ⟨Cg, hCg⟩
        exact sub_eq_zero.mpr heq
      · exact hh
    exact sub_eq_zero.mp hT0
  rw [hstep1]
  have hmp : MeasurePreserving (π ∘ A) (ρ o) ((η o).map π) := by
    refine ⟨hπ.comp hA, ?_⟩
    rw [← Measure.map_map hπ hA, hmapo]
  apply integral_congr_ae
  filter_upwards [hmp.quasiMeasurePreserving.ae hcdo] with ω hω
  exact congrArg (fun ν => (∫ x, h x ∂ν) * g ω) hω.symm

private lemma condExp_commonFactor_congr_fiber
    {k : ℕ} (hk : 3 ≤ k)
    {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (i : Fin k) (h : X → ℂ) (hh : IsBoundedMeasurable h)
    (g : (W i).Y → ℂ) (hg : IsBoundedMeasurable g) :
    μ[fun x => h x * g ((W i).proj x) | (commonFactor sys).ms] =ᵐ[μ]
      μ[fun x => (∫ y, h y ∂((W i).fiberLaw ((W i).proj x))) * g ((W i).proj x) | (commonFactor sys).ms] := by
  obtain ⟨j, hij⟩ : ∃ j : Fin k, i ≠ j := by
    by_cases h0 : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [h0]
      intro he; have := congrArg Fin.val he; simp at this
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hle_ZW : (commonFactor sys).AELe μ (W i).sigmaAlgebra := by
    intro s hs
    have hs_pair : MeasurableSet[(pairInvFactor sys i j).ms] s := by
      have hsub : (commonFactor sys).ms ≤ (pairInvFactor sys i j).ms :=
        inf_le_left.trans (iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hij)))
      exact hsub s hs
    exact hW.contains_pairInv i j hij s hs_pair
  let f1 : X → ℂ := fun x => h x * g ((W i).proj x)
  let f2 : X → ℂ := fun x => (∫ y, h y ∂((W i).fiberLaw ((W i).proj x))) * g ((W i).proj x)
  have hf1 : IsBoundedMeasurable f1 :=
    bounded_mul_fun hh ⟨hg.1.comp (W i).measurable_proj, hg.2.choose, fun x => hg.2.choose_spec _⟩
  have hf2_ker : IsBoundedMeasurable (fun w : (W i).Y => ∫ y, h y ∂((W i).fiberLaw w)) := by
    obtain ⟨Ch, hCh⟩ := hh.2
    refine ⟨hh.1.stronglyMeasurable.integral_kernel.measurable, max 0 Ch, fun w => ?_⟩
    dsimp only [DirectionalFactor.fiberLaw]
    have hb := norm_integral_le_of_norm_le_const (μ := condDistrib id (W i).proj μ w)
      (C := max 0 Ch) (f := h)
      (Eventually.of_forall fun x => (hCh x).trans (le_max_right _ _))
    simpa using hb
  have hf2 : IsBoundedMeasurable f2 :=
    bounded_mul_fun ⟨hf2_ker.1.comp (W i).measurable_proj, hf2_ker.2.choose, fun x => hf2_ker.2.choose_spec _⟩
      ⟨hg.1.comp (W i).measurable_proj, hg.2.choose, fun x => hg.2.choose_spec _⟩
  have : IsFiniteMeasure (μ.trim (commonFactor sys).le) := isFiniteMeasure_trim (commonFactor sys).le
  have : SigmaFinite (μ.trim (commonFactor sys).le) := inferInstance
  refine ae_eq_condExp_of_forall_setIntegral_eq (commonFactor sys).le hf2.integrable
    (fun _ _ _ => integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable
  intro s hs _
  rw [setIntegral_condExp (commonFactor sys).le hf1.integrable hs]
  obtain ⟨t, ⟨E, hEm, rfl⟩, hst⟩ := hle_ZW s hs
  have hs_m : MeasurableSet s := (commonFactor sys).le s hs
  have ht_m : MeasurableSet ((W i).proj ⁻¹' E) := (W i).measurable_proj hEm
  have h1 : (∫ x in s, f1 x ∂μ) = ∫ x in (W i).proj ⁻¹' E, f1 x ∂μ :=
    setIntegral_congr_set hst
  have h2 : (∫ x in s, f2 x ∂μ) = ∫ x in (W i).proj ⁻¹' E, f2 x ∂μ :=
    setIntegral_congr_set hst
  rw [h1, h2, ← integral_indicator ht_m, ← integral_indicator ht_m]
  have hG1_m : Measurable (fun z : (W i).Y × X =>
      E.indicator (fun _ => (1 : ℂ)) z.1 * (h z.2 * g z.1)) :=
    ((measurable_const.indicator hEm).comp measurable_fst).mul
      ((hh.1.comp measurable_snd).mul (hg.1.comp measurable_fst))
  have hG1_eq : ((W i).proj ⁻¹' E).indicator f1 = fun x =>
      E.indicator (fun _ => (1 : ℂ)) ((W i).proj x) * (h x * g ((W i).proj x)) := by
    ext x; by_cases hx : (W i).proj x ∈ E <;> simp [f1, hx]
  have hG1_i : Integrable (fun x =>
      E.indicator (fun _ => (1 : ℂ)) ((W i).proj x) * (h x * g ((W i).proj x))) μ := by
    rw [← hG1_eq]; exact hf1.integrable.indicator ht_m
  rw [hG1_eq, ← integral_on_fibers (W i).proj (W i).measurable_proj _ hG1_m.aestronglyMeasurable hG1_i]
  have hG2_eq : ((W i).proj ⁻¹' E).indicator f2 = fun x =>
      E.indicator (fun _ => (1 : ℂ)) ((W i).proj x) *
        ((∫ y, h y ∂((W i).fiberLaw ((W i).proj x))) * g ((W i).proj x)) := by
    ext x; by_cases hx : (W i).proj x ∈ E <;> simp [f2, hx]
  rw [hG2_eq]
  have hG2_map : (∫ w, E.indicator (fun _ => (1 : ℂ)) w *
        ((∫ y, h y ∂((W i).fiberLaw w)) * g w) ∂(μ.map (W i).proj)) =
      ∫ x, E.indicator (fun _ => (1 : ℂ)) ((W i).proj x) *
        ((∫ y, h y ∂((W i).fiberLaw ((W i).proj x))) * g ((W i).proj x)) ∂μ :=
    integral_map (W i).measurable_proj.aemeasurable
      ((measurable_const.indicator hEm).mul (hf2_ker.1.mul hg.1)).aestronglyMeasurable
  rw [← hG2_map]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [DirectionalFactor.fiberLaw]
  have hpull : (∫ x, E.indicator (fun _ => (1 : ℂ)) w * (h x * g w) ∂condDistrib id (W i).proj μ w) =
      E.indicator (fun _ => (1 : ℂ)) w * ((∫ x, h x ∂condDistrib id (W i).proj μ w) * g w) := by
    rw [integral_const_mul, integral_mul_const]
  exact hpull

private lemma prodPiSystem_properties
    {α β : Type} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
    (Pα : Set (Set α)) (Pβ : Set (Set β))
    (hα_c : Pα.Countable) (hβ_c : Pβ.Countable)
    (hα_pi : IsPiSystem Pα) (hβ_pi : IsPiSystem Pβ)
    (hα_u : Set.univ ∈ Pα) (hβ_u : Set.univ ∈ Pβ)
    (hα_g : mα = MeasurableSpace.generateFrom Pα)
    (hβ_g : mβ = MeasurableSpace.generateFrom Pβ) :
    let P := {s : Set (α × β) | ∃ E ∈ Pα, ∃ F ∈ Pβ, s = E ×ˢ F}
    P.Countable ∧ IsPiSystem P ∧ Set.univ ∈ P ∧
      (inferInstance : MeasurableSpace (α × β)) = MeasurableSpace.generateFrom P := by
  intro P
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsub : P ⊆ (fun p : Set α × Set β => p.1 ×ˢ p.2) '' (Pα ×ˢ Pβ) := by
      rintro s ⟨E, hE, F, hF, rfl⟩
      exact ⟨(E, F), ⟨hE, hF⟩, rfl⟩
    exact ((hα_c.prod hβ_c).image _).mono hsub
  · rintro _ ⟨E₁, hE₁, F₁, hF₁, rfl⟩ _ ⟨E₂, hE₂, F₂, hF₂, rfl⟩ hne
    rw [Set.prod_inter_prod] at hne ⊢
    obtain ⟨⟨a, b⟩, ha, hb⟩ := hne
    exact ⟨E₁ ∩ E₂, hα_pi E₁ hE₁ E₂ hE₂ ⟨a, ha⟩, F₁ ∩ F₂, hβ_pi F₁ hF₁ F₂ hF₂ ⟨b, hb⟩, rfl⟩
  · exact ⟨Set.univ, hα_u, Set.univ, hβ_u, by simp⟩
  · apply le_antisymm
    · change mα.comap Prod.fst ⊔ mβ.comap Prod.snd ≤ MeasurableSpace.generateFrom P
      refine sup_le ?_ ?_
      · rw [hα_g, MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨E, hE, rfl⟩
        have hpre : Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set β) := by ext ⟨a, b⟩; simp
        rw [hpre]
        exact MeasurableSpace.measurableSet_generateFrom ⟨E, hE, Set.univ, hβ_u, rfl⟩
      · rw [hβ_g, MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨F, hF, rfl⟩
        have hpre : Prod.snd ⁻¹' F = (Set.univ : Set α) ×ˢ F := by ext ⟨a, b⟩; simp
        rw [hpre]
        exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, hα_u, F, hF, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨E, hE, F, hF, rfl⟩
      have hEm : MeasurableSet E := hα_g.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
      have hFm : MeasurableSet F := hβ_g.symm ▸ MeasurableSpace.measurableSet_generateFrom hF
      exact hEm.prod hFm

private lemma ae_endpointProduct_of_disint
    {k : ℕ} (hk : 3 ≤ k)
    {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (Z : CommonFactorRealization sys)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (i j : Fin k)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    (A B : Ω → X) (hA : Measurable A) (hB : Measurable B)
    (hmapA : ν.map A = μ) (hmapB : ν.map B = μ)
    (hsq : IsRelIndepSquare (ν.map (fun ω => (A ω, B ω))) μ (commonFactor sys))
    (ψ : X → Z.Z) (hψ : Measurable ψ)
    (_hψ_comap : ∀ s : Set Z.Z, MeasurableSet s →
      MeasurableSet[(SubSigmaAlgebra.comap Z.proj Z.measurable_proj).ms] (ψ ⁻¹' s))
    (Φ : Ω → Z.Z) (hΦ : Measurable Φ)
    (hΦA : ∀ᵐ ω ∂ν, Φ ω = ψ (A ω))
    (hΦB : ∀ᵐ ω ∂ν, Φ ω = ψ (B ω))
    (qi : (W i).Y → Z.Z) (hqi : Measurable qi) (hfaci : ∀ᵐ x ∂μ, ψ x = qi ((W i).proj x))
    (qj : (W j).Y → Z.Z) (hqj : Measurable qj) (hfacj : ∀ᵐ x ∂μ, ψ x = qj ((W j).proj x)) :
    ∀ᵐ o ∂(μ.map ψ),
      EndpointProduct (condDistrib id Φ ν o) (condDistrib id ψ μ o) A B (W i).proj (W j).proj := by
  let θ := μ.map ψ
  let ρ := condDistrib id Φ ν
  let η := condDistrib id ψ μ
  let κi := condDistrib id (W i).proj μ
  let κj := condDistrib id (W j).proj μ
  obtain ⟨hmapΦ, hmapA_ae⟩ := ae_map_eq_condDistrib A hA hmapA ψ hψ Φ hΦ hΦA
  obtain ⟨_, hmapB_ae⟩ := ae_map_eq_condDistrib B hB hmapB ψ hψ Φ hΦ hΦB
  have hcdi_ae := ae_condDistrib_eq_of_factor (W i).proj (W i).measurable_proj ψ hψ qi hqi hfaci
  have hcdj_ae := ae_condDistrib_eq_of_factor (W j).proj (W j).measurable_proj ψ hψ qj hqj hfacj
  obtain ⟨bX, hbXc, hbXgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated X).isCountablyGenerated
  obtain ⟨bYi, hbYic, hbYigen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated (W i).Y).isCountablyGenerated
  obtain ⟨bYj, hbYjc, hbYjgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated (W j).Y).isCountablyGenerated
  let PX := piClosure bX
  let PYi := piClosure bYi
  let PYj := piClosure bYj
  have hPXc : PX.Countable := piClosure_countable hbXc
  have hPYic : PYi.Countable := piClosure_countable hbYic
  have hPYjc : PYj.Countable := piClosure_countable hbYjc
  have hPXgen : mX = MeasurableSpace.generateFrom PX :=
    hbXgen.trans (generateFrom_piClosure bX).symm
  have hPYigen : (W i).instMS = MeasurableSpace.generateFrom PYi :=
    hbYigen.trans (generateFrom_piClosure bYi).symm
  have hPYjgen : (W j).instMS = MeasurableSpace.generateFrom PYj :=
    hbYjgen.trans (generateFrom_piClosure bYj).symm
  have hPXm : ∀ E ∈ PX, MeasurableSet E := fun E hE =>
    hPXgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
  have hPYim : ∀ E ∈ PYi, MeasurableSet E := fun E hE =>
    hPYigen.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
  have hPYjm : ∀ E ∈ PYj, MeasurableSet E := fun E hE =>
    hPYjgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
  have : Countable PX := hPXc.to_subtype
  have : Countable PYi := hPYic.to_subtype
  have : Countable PYj := hPYjc.to_subtype
  have hquad : ∀ (EA EB : PX) (FA : PYi) (FB : PYj), ∀ᵐ o ∂θ,
      (∫ ω, EA.1.indicator (fun _ => (1 : ℂ)) (A ω) *
            EB.1.indicator (fun _ => (1 : ℂ)) (B ω) *
            (FA.1 ×ˢ FB.1).indicator (fun _ => (1 : ℂ)) ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o)) =
      ∫ ω, (∫ x, EA.1.indicator (fun _ => (1 : ℂ)) x ∂(κi ((W i).proj (A ω)))) *
           (∫ y, EB.1.indicator (fun _ => (1 : ℂ)) y ∂(κj ((W j).proj (B ω)))) *
           (FA.1 ×ˢ FB.1).indicator (fun _ => (1 : ℂ)) ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o) := by
    intro EA EB FA FB
    have hEAm : MeasurableSet EA.1 := hPXm EA.1 EA.2
    have hEBm : MeasurableSet EB.1 := hPXm EB.1 EB.2
    have hFAm : MeasurableSet FA.1 := hPYim FA.1 FA.2
    have hFBm : MeasurableSet FB.1 := hPYjm FB.1 FB.2
    let hA_f : X → ℂ := EA.1.indicator (fun _ => 1)
    let hB_f : X → ℂ := EB.1.indicator (fun _ => 1)
    let gA_f : (W i).Y → ℂ := FA.1.indicator (fun _ => 1)
    let gB_f : (W j).Y → ℂ := FB.1.indicator (fun _ => 1)
    have hhA_bm : IsBoundedMeasurable hA_f :=
      ⟨measurable_const.indicator hEAm, 1, fun x => by by_cases h : x ∈ EA.1 <;> simp [hA_f, h]⟩
    have hhB_bm : IsBoundedMeasurable hB_f :=
      ⟨measurable_const.indicator hEBm, 1, fun x => by by_cases h : x ∈ EB.1 <;> simp [hB_f, h]⟩
    have hgA_bm : IsBoundedMeasurable gA_f :=
      ⟨measurable_const.indicator hFAm, 1, fun w => by by_cases h : w ∈ FA.1 <;> simp [gA_f, h]⟩
    have hgB_bm : IsBoundedMeasurable gB_f :=
      ⟨measurable_const.indicator hFBm, 1, fun w => by by_cases h : w ∈ FB.1 <;> simp [gB_f, h]⟩
    let kA : (W i).Y → ℂ := fun w => ∫ x, hA_f x ∂(κi w)
    let kB : (W j).Y → ℂ := fun w => ∫ y, hB_f y ∂(κj w)
    have hkA_bm : IsBoundedMeasurable kA := by
      refine ⟨hhA_bm.1.stronglyMeasurable.integral_kernel.measurable, 1, fun w => ?_⟩
      have hb := norm_integral_le_of_norm_le_const (μ := κi w) (C := 1) (f := hA_f)
        (Eventually.of_forall fun x => by by_cases h : x ∈ EA.1 <;> simp [hA_f, h])
      simpa using hb
    have hkB_bm : IsBoundedMeasurable kB := by
      refine ⟨hhB_bm.1.stronglyMeasurable.integral_kernel.measurable, 1, fun w => ?_⟩
      have hb := norm_integral_le_of_norm_le_const (μ := κj w) (C := 1) (f := hB_f)
        (Eventually.of_forall fun x => by by_cases h : x ∈ EB.1 <;> simp [hB_f, h])
      simpa using hb
    have hprod_ind (wA : (W i).Y) (wB : (W j).Y) :
        (FA.1 ×ˢ FB.1).indicator (fun _ => (1 : ℂ)) (wA, wB) = gA_f wA * gB_f wB := by
      by_cases h1 : wA ∈ FA.1 <;> by_cases h2 : wB ∈ FB.1 <;> simp [gA_f, gB_f, h1, h2]
    let f1 : Z.Z → ℂ := fun o =>
      ∫ ω, hA_f (A ω) * hB_f (B ω) * (gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))) ∂(ρ o)
    let f2 : Z.Z → ℂ := fun o =>
      ∫ ω, kA ((W i).proj (A ω)) * kB ((W j).proj (B ω)) *
        (gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))) ∂(ρ o)
    have hf1_m : Measurable f1 :=
      (((hhA_bm.1.comp hA).mul (hhB_bm.1.comp hB)).mul
        (((hgA_bm.1.comp (W i).measurable_proj).comp hA).mul
          ((hgB_bm.1.comp (W j).measurable_proj).comp hB))).stronglyMeasurable.integral_kernel.measurable
    have hf2_m : Measurable f2 :=
      ((((hkA_bm.1.comp (W i).measurable_proj).comp hA).mul
          ((hkB_bm.1.comp (W j).measurable_proj).comp hB)).mul
        (((hgA_bm.1.comp (W i).measurable_proj).comp hA).mul
          ((hgB_bm.1.comp (W j).measurable_proj).comp hB))).stronglyMeasurable.integral_kernel.measurable
    have hprobθ : IsProbabilityMeasure θ :=
      (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
    have hf1_int : Integrable f1 θ := by
      refine (integrable_const (1 : ℝ)).mono' hf1_m.aestronglyMeasurable ?_
      filter_upwards with o
      have hb := norm_integral_le_of_norm_le_const (μ := ρ o) (C := 1)
        (f := fun ω => hA_f (A ω) * hB_f (B ω) * (gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))))
        (Eventually.of_forall fun ω => by
          by_cases h1 : A ω ∈ EA.1 <;> by_cases h2 : B ω ∈ EB.1 <;>
            by_cases h3 : (W i).proj (A ω) ∈ FA.1 <;> by_cases h4 : (W j).proj (B ω) ∈ FB.1 <;>
            simp [hA_f, hB_f, gA_f, gB_f, h1, h2, h3, h4])
      simpa using hb
    have hf2_int : Integrable f2 θ := by
      refine (integrable_const (1 : ℝ)).mono' hf2_m.aestronglyMeasurable ?_
      filter_upwards with o
      have hb := norm_integral_le_of_norm_le_const (μ := ρ o) (C := 1)
        (f := fun ω => kA ((W i).proj (A ω)) * kB ((W j).proj (B ω)) *
          (gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))))
        (Eventually.of_forall fun ω => by
          rw [norm_mul, norm_mul]
          have h1 : ‖kA ((W i).proj (A ω))‖ ≤ 1 := by
            have := norm_integral_le_of_norm_le_const (μ := κi ((W i).proj (A ω))) (C := 1)
              (f := hA_f) (Eventually.of_forall fun x => by by_cases h : x ∈ EA.1 <;> simp [hA_f, h])
            simpa using this
          have h2 : ‖kB ((W j).proj (B ω))‖ ≤ 1 := by
            have := norm_integral_le_of_norm_le_const (μ := κj ((W j).proj (B ω))) (C := 1)
              (f := hB_f) (Eventually.of_forall fun x => by by_cases h : x ∈ EB.1 <;> simp [hB_f, h])
            simpa using this
          have h3 : ‖gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))‖ ≤ 1 := by
            by_cases h3 : (W i).proj (A ω) ∈ FA.1 <;> by_cases h4 : (W j).proj (B ω) ∈ FB.1 <;>
              simp [gA_f, gB_f, h3, h4]
          have h12 : ‖kA ((W i).proj (A ω))‖ * ‖kB ((W j).proj (B ω))‖ ≤ 1 :=
            (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
          exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans (by norm_num))
      simpa using hb
    have hae_eq : f1 =ᵐ[θ] f2 := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun _ _ _ => hf1_int.integrableOn) (fun _ _ _ => hf2_int.integrableOn) ?_
      intro Bset hBset _
      let indB : X → ℂ := (ψ ⁻¹' Bset).indicator (fun _ => 1)
      have hindB_bm : IsBoundedMeasurable indB :=
        ⟨measurable_const.indicator (hψ hBset), 1, fun x => by
          by_cases h : ψ x ∈ Bset <;> simp [indB, h]⟩
      have hAB : Measurable (fun ω => (A ω, B ω)) := hA.prodMk hB
      let u1 : X → ℂ := fun x => (indB x * hA_f x) * gA_f ((W i).proj x)
      let v1 : X → ℂ := fun x => hB_f x * gB_f ((W j).proj x)
      let u2 : X → ℂ := fun x => (indB x * kA ((W i).proj x)) * gA_f ((W i).proj x)
      let v2 : X → ℂ := fun x => kB ((W j).proj x) * gB_f ((W j).proj x)
      have hu1_bm : IsBoundedMeasurable u1 :=
        bounded_mul_fun (bounded_mul_fun hindB_bm hhA_bm)
          ⟨hgA_bm.1.comp (W i).measurable_proj, 1, fun x => by
            by_cases h : (W i).proj x ∈ FA.1 <;> simp [gA_f, h]⟩
      have hv1_bm : IsBoundedMeasurable v1 :=
        bounded_mul_fun hhB_bm ⟨hgB_bm.1.comp (W j).measurable_proj, 1, fun x => by
          by_cases h : (W j).proj x ∈ FB.1 <;> simp [gB_f, h]⟩
      have hu2_bm : IsBoundedMeasurable u2 :=
        bounded_mul_fun (bounded_mul_fun hindB_bm
            ⟨hkA_bm.1.comp (W i).measurable_proj, hkA_bm.2.choose, fun x => hkA_bm.2.choose_spec _⟩)
          ⟨hgA_bm.1.comp (W i).measurable_proj, 1, fun x => by
            by_cases h : (W i).proj x ∈ FA.1 <;> simp [gA_f, h]⟩
      have hv2_bm : IsBoundedMeasurable v2 :=
        bounded_mul_fun ⟨hkB_bm.1.comp (W j).measurable_proj, hkB_bm.2.choose, fun x => hkB_bm.2.choose_spec _⟩
          ⟨hgB_bm.1.comp (W j).measurable_proj, 1, fun x => by
            by_cases h : (W j).proj x ∈ FB.1 <;> simp [gB_f, h]⟩
      have hL : (∫ o in Bset, f1 o ∂θ) = ∫ p : X × X, u1 p.1 * v1 p.2 ∂(ν.map (fun ω => (A ω, B ω))) := by
        dsimp only [θ]
        rw [← hmapΦ, ← integral_indicator hBset]
        have hstep : (∫ o, Bset.indicator f1 o ∂(ν.map Φ)) =
            ∫ o, ∫ ω, Bset.indicator (fun _ => (1 : ℂ)) o *
              (hA_f (A ω) * hB_f (B ω) * (gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))))
              ∂(ρ o) ∂(ν.map Φ) := by
          refine integral_congr_ae (Eventually.of_forall fun o => ?_)
          by_cases ho : o ∈ Bset
          · simp [ho, f1]
          · simp [ho]
        rw [hstep]
        have hGm : Measurable (fun z : Z.Z × Ω =>
            Bset.indicator (fun _ => (1 : ℂ)) z.1 *
              (hA_f (A z.2) * hB_f (B z.2) * (gA_f ((W i).proj (A z.2)) * gB_f ((W j).proj (B z.2))))) :=
          ((measurable_const.indicator hBset).comp measurable_fst).mul
            ((((hhA_bm.1.comp hA).mul (hhB_bm.1.comp hB)).mul
              (((hgA_bm.1.comp (W i).measurable_proj).comp hA).mul
                ((hgB_bm.1.comp (W j).measurable_proj).comp hB))).comp measurable_snd)
        have hGi : Integrable (fun ω =>
            Bset.indicator (fun _ => (1 : ℂ)) (Φ ω) *
              (hA_f (A ω) * hB_f (B ω) * (gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))))) ν := by
          refine (integrable_const (1 : ℝ)).mono'
            (hGm.comp (hΦ.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards with ω
          by_cases h0 : Φ ω ∈ Bset <;> by_cases h1 : A ω ∈ EA.1 <;> by_cases h2 : B ω ∈ EB.1 <;>
            by_cases h3 : (W i).proj (A ω) ∈ FA.1 <;> by_cases h4 : (W j).proj (B ω) ∈ FB.1 <;>
            simp [hA_f, hB_f, gA_f, gB_f, h0, h1, h2, h3, h4]
        have hmeas_uv : Measurable (fun p : X × X => u1 p.1 * v1 p.2) :=
          (hu1_bm.1.comp measurable_fst).mul (hv1_bm.1.comp measurable_snd)
        rw [integral_on_fibers Φ hΦ _ hGm.aestronglyMeasurable hGi,
          integral_map hAB.aemeasurable hmeas_uv.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [hΦA] with ω hω
        have hind_eq : Bset.indicator (fun _ => (1 : ℂ)) (Φ ω) = indB (A ω) := by
          rw [hω]; by_cases h : ψ (A ω) ∈ Bset <;> simp [indB, h]
        rw [hind_eq]
        dsimp only [u1, v1]; ring
      have hR : (∫ o in Bset, f2 o ∂θ) = ∫ p : X × X, u2 p.1 * v2 p.2 ∂(ν.map (fun ω => (A ω, B ω))) := by
        dsimp only [θ]
        rw [← hmapΦ, ← integral_indicator hBset]
        have hstep : (∫ o, Bset.indicator f2 o ∂(ν.map Φ)) =
            ∫ o, ∫ ω, Bset.indicator (fun _ => (1 : ℂ)) o *
              (kA ((W i).proj (A ω)) * kB ((W j).proj (B ω)) *
                (gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))))
              ∂(ρ o) ∂(ν.map Φ) := by
          refine integral_congr_ae (Eventually.of_forall fun o => ?_)
          by_cases ho : o ∈ Bset
          · simp [ho, f2]
          · simp [ho]
        rw [hstep]
        have hGm : Measurable (fun z : Z.Z × Ω =>
            Bset.indicator (fun _ => (1 : ℂ)) z.1 *
              (kA ((W i).proj (A z.2)) * kB ((W j).proj (B z.2)) *
                (gA_f ((W i).proj (A z.2)) * gB_f ((W j).proj (B z.2))))) :=
          ((measurable_const.indicator hBset).comp measurable_fst).mul
            (((((hkA_bm.1.comp (W i).measurable_proj).comp hA).mul
                ((hkB_bm.1.comp (W j).measurable_proj).comp hB)).mul
              (((hgA_bm.1.comp (W i).measurable_proj).comp hA).mul
                ((hgB_bm.1.comp (W j).measurable_proj).comp hB))).comp measurable_snd)
        have hGi : Integrable (fun ω =>
            Bset.indicator (fun _ => (1 : ℂ)) (Φ ω) *
              (kA ((W i).proj (A ω)) * kB ((W j).proj (B ω)) *
                (gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))))) ν := by
          obtain ⟨CA, hCA⟩ := hkA_bm.2
          obtain ⟨CB, hCB⟩ := hkB_bm.2
          have hCA' : 0 ≤ max 0 CA := le_max_left _ _
          have hCB' : 0 ≤ max 0 CB := le_max_left _ _
          refine (integrable_const (max 0 CA * max 0 CB)).mono'
            (hGm.comp (hΦ.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards with ω
          rw [norm_mul, norm_mul, norm_mul]
          have h0 : ‖Bset.indicator (fun _ => (1 : ℂ)) (Φ ω)‖ ≤ 1 := by
            by_cases h : Φ ω ∈ Bset <;> simp [h]
          have h1 : ‖kA ((W i).proj (A ω))‖ ≤ max 0 CA := (hCA _).trans (le_max_right _ _)
          have h2 : ‖kB ((W j).proj (B ω))‖ ≤ max 0 CB := (hCB _).trans (le_max_right _ _)
          have h3 : ‖gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))‖ ≤ 1 := by
            by_cases h3 : (W i).proj (A ω) ∈ FA.1 <;> by_cases h4 : (W j).proj (B ω) ∈ FB.1 <;>
              simp [gA_f, gB_f, h3, h4]
          have h12 : ‖kA ((W i).proj (A ω))‖ * ‖kB ((W j).proj (B ω))‖ ≤ max 0 CA * max 0 CB :=
            mul_le_mul h1 h2 (norm_nonneg _) hCA'
          have h123 : ‖kA ((W i).proj (A ω))‖ * ‖kB ((W j).proj (B ω))‖ *
              ‖gA_f ((W i).proj (A ω)) * gB_f ((W j).proj (B ω))‖ ≤ max 0 CA * max 0 CB :=
            (mul_le_mul h12 h3 (norm_nonneg _) (mul_nonneg hCA' hCB')).trans (by rw [mul_one])
          exact (mul_le_mul h0 h123 (by positivity) zero_le_one).trans (by rw [one_mul])
        have hmeas_uv : Measurable (fun p : X × X => u2 p.1 * v2 p.2) :=
          (hu2_bm.1.comp measurable_fst).mul (hv2_bm.1.comp measurable_snd)
        rw [integral_on_fibers Φ hΦ _ hGm.aestronglyMeasurable hGi,
          integral_map hAB.aemeasurable hmeas_uv.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [hΦA] with ω hω
        have hind_eq : Bset.indicator (fun _ => (1 : ℂ)) (Φ ω) = indB (A ω) := by
          rw [hω]; by_cases h : ψ (A ω) ∈ Bset <;> simp [indB, h]
        rw [hind_eq]
        dsimp only [u2, v2]; ring
      rw [hL, hR, hsq u1 v1 hu1_bm hv1_bm, hsq u2 v2 hu2_bm hv2_bm]
      have hg_qA : IsBoundedMeasurable (fun w : (W i).Y =>
          Bset.indicator (fun _ => (1 : ℂ)) (qi w) * gA_f w) :=
        bounded_mul_fun ⟨(measurable_const.indicator hBset).comp hqi, 1, fun w => by
          by_cases h : qi w ∈ Bset <;> simp [h]⟩ hgA_bm
      have hu1_ae : u1 =ᵐ[μ] fun x => hA_f x * (Bset.indicator (fun _ => (1 : ℂ)) (qi ((W i).proj x)) * gA_f ((W i).proj x)) := by
        filter_upwards [hfaci] with x hx
        have : indB x = Bset.indicator (fun _ => (1 : ℂ)) (qi ((W i).proj x)) := by
          dsimp only [indB]; rw [← hx]; by_cases h : ψ x ∈ Bset <;> simp [h]
        dsimp only [u1]; rw [this]; ring
      have hu2_ae : u2 =ᵐ[μ] fun x => kA ((W i).proj x) * (Bset.indicator (fun _ => (1 : ℂ)) (qi ((W i).proj x)) * gA_f ((W i).proj x)) := by
        filter_upwards [hfaci] with x hx
        have : indB x = Bset.indicator (fun _ => (1 : ℂ)) (qi ((W i).proj x)) := by
          dsimp only [indB]; rw [← hx]; by_cases h : ψ x ∈ Bset <;> simp [h]
        dsimp only [u2]; rw [this]; ring
      have hce_u : μ[u1 | (commonFactor sys).ms] =ᵐ[μ] μ[u2 | (commonFactor sys).ms] :=
        (condExp_congr_ae hu1_ae).trans
          ((condExp_commonFactor_congr_fiber hk sys W hW i hA_f hhA_bm _ hg_qA).trans
            (condExp_congr_ae hu2_ae.symm))
      have hce_v : μ[v1 | (commonFactor sys).ms] =ᵐ[μ] μ[v2 | (commonFactor sys).ms] :=
        condExp_commonFactor_congr_fiber hk sys W hW j hB_f hhB_bm gB_f hgB_bm
      apply integral_congr_ae
      filter_upwards [hce_u, hce_v] with x hx1 hx2
      rw [hx1, hx2]
    filter_upwards [hae_eq] with o ho
    simpa only [hprod_ind] using ho
  have hall : ∀ᵐ o ∂θ, ∀ (EA EB : PX) (FA : PYi) (FB : PYj),
      (∫ ω, EA.1.indicator (fun _ => (1 : ℂ)) (A ω) *
            EB.1.indicator (fun _ => (1 : ℂ)) (B ω) *
            (FA.1 ×ˢ FB.1).indicator (fun _ => (1 : ℂ)) ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o)) =
      ∫ ω, (∫ x, EA.1.indicator (fun _ => (1 : ℂ)) x ∂(κi ((W i).proj (A ω)))) *
           (∫ y, EB.1.indicator (fun _ => (1 : ℂ)) y ∂(κj ((W j).proj (B ω)))) *
           (FA.1 ×ˢ FB.1).indicator (fun _ => (1 : ℂ)) ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o) :=
    ae_all_iff.mpr fun EA => ae_all_iff.mpr fun EB =>
      ae_all_iff.mpr fun FA => ae_all_iff.mpr fun FB => hquad EA EB FA FB
  obtain ⟨hPprod_c, hPprod_pi, hPprod_u, hPprod_gen⟩ :=
    prodPiSystem_properties PYi PYj hPYic hPYjc (piClosure_isPiSystem bYi) (piClosure_isPiSystem bYj)
      (univ_mem_piClosure bYi) (univ_mem_piClosure bYj) hPYigen hPYjgen
  let Pprod : Set (Set ((W i).Y × (W j).Y)) :=
    {s | ∃ E ∈ PYi, ∃ F ∈ PYj, s = E ×ˢ F}
  filter_upwards [hall, hmapA_ae, hmapB_ae, hcdi_ae, hcdj_ae] with o ho hmapAo hmapBo hcdio hcdjo
  have hlhs_eq : ∀ (hA_f hB_f : X → ℂ) (g : (W i).Y × (W j).Y → ℂ),
      IsBoundedMeasurable hA_f → IsBoundedMeasurable hB_f → IsBoundedMeasurable g →
      (∫ ω, hA_f (A ω) * hB_f (B ω) * g ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o)) =
      ∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
           (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) *
           g ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o) := by
    -- Lift g first for fixed EA, EB ∈ PX
    have hstep_g : ∀ (EA EB : PX) (g : (W i).Y × (W j).Y → ℂ), IsBoundedMeasurable g →
        (∫ ω, EA.1.indicator (fun _ => (1 : ℂ)) (A ω) * EB.1.indicator (fun _ => (1 : ℂ)) (B ω) *
              g ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o)) =
        ∫ ω, (∫ x, EA.1.indicator (fun _ => (1 : ℂ)) x ∂(κi ((W i).proj (A ω)))) *
             (∫ y, EB.1.indicator (fun _ => (1 : ℂ)) y ∂(κj ((W j).proj (B ω)))) *
             g ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o) := by
      intro EA EB g hg
      let hA_f : X → ℂ := EA.1.indicator (fun _ => 1)
      let hB_f : X → ℂ := EB.1.indicator (fun _ => 1)
      have hhA_bm : IsBoundedMeasurable hA_f :=
        ⟨measurable_const.indicator (hPXm EA.1 EA.2), 1, fun x => by by_cases h : x ∈ EA.1 <;> simp [hA_f, h]⟩
      have hhB_bm : IsBoundedMeasurable hB_f :=
        ⟨measurable_const.indicator (hPXm EB.1 EB.2), 1, fun x => by by_cases h : x ∈ EB.1 <;> simp [hB_f, h]⟩
      let φ1 : Ω → ℂ := fun ω => hA_f (A ω) * hB_f (B ω)
      let φ2 : Ω → ℂ := fun ω => (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
        (∫ y, hB_f y ∂(κj ((W j).proj (B ω))))
      have hφ1_m : Measurable φ1 := (hhA_bm.1.comp hA).mul (hhB_bm.1.comp hB)
      have hφ2_m : Measurable φ2 :=
        ((hhA_bm.1.stronglyMeasurable.integral_kernel.measurable.comp (W i).measurable_proj).comp hA).mul
          ((hhB_bm.1.stronglyMeasurable.integral_kernel.measurable.comp (W j).measurable_proj).comp hB)
      have hφ1_b : ∀ ω, ‖φ1 ω‖ ≤ 1 := fun ω => by
        by_cases h1 : A ω ∈ EA.1 <;> by_cases h2 : B ω ∈ EB.1 <;> simp [φ1, hA_f, hB_f, h1, h2]
      have hφ2_b : ∀ ω, ‖φ2 ω‖ ≤ 1 := fun ω => by
        rw [norm_mul]
        have h1 : ‖∫ x, hA_f x ∂(κi ((W i).proj (A ω)))‖ ≤ 1 := by
          have := norm_integral_le_of_norm_le_const (μ := κi ((W i).proj (A ω))) (C := 1)
            (f := hA_f) (Eventually.of_forall fun x => by by_cases h : x ∈ EA.1 <;> simp [hA_f, h])
          simpa using this
        have h2 : ‖∫ y, hB_f y ∂(κj ((W j).proj (B ω)))‖ ≤ 1 := by
          have := norm_integral_le_of_norm_le_const (μ := κj ((W j).proj (B ω))) (C := 1)
            (f := hB_f) (Eventually.of_forall fun x => by by_cases h : x ∈ EB.1 <;> simp [hB_f, h])
          simpa using this
        exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
      let πAB : Ω → (W i).Y × (W j).Y := fun ω => ((W i).proj (A ω), (W j).proj (B ω))
      have hπAB : Measurable πAB :=
        ((W i).measurable_proj.comp hA).prodMk ((W j).measurable_proj.comp hB)
      let T : ((W i).Y × (W j).Y → ℂ) → ℂ := fun u =>
        (∫ ω, φ1 ω * u (πAB ω) ∂(ρ o)) - ∫ ω, φ2 ω * u (πAB ω) ∂(ρ o)
      have hint_u (φ : Ω → ℂ) (hφm : Measurable φ) (hφb : ∀ ω, ‖φ ω‖ ≤ 1)
          (u : (W i).Y × (W j).Y → ℂ) (hu : IsBoundedMeasurable u) :
          Integrable (fun ω => φ ω * u (πAB ω)) (ρ o) := by
        obtain ⟨hm, C, hC⟩ := hu
        refine (integrable_const (max 0 C)).mono' (hφm.mul (hm.comp hπAB)).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [norm_mul]
        exact (mul_le_mul (hφb ω) ((hC _).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one).trans
          (by rw [one_mul])
      have hT0 : T g = 0 := by
        apply eq_of_piSystem_bdd Pprod hPprod_gen hPprod_pi hPprod_u T
        · simp [T]
        · intro u₁ u₂ hu₁ hu₂
          dsimp only [T]
          simp_rw [mul_add]
          rw [integral_add (hint_u φ1 hφ1_m hφ1_b u₁ hu₁) (hint_u φ1 hφ1_m hφ1_b u₂ hu₂),
            integral_add (hint_u φ2 hφ2_m hφ2_b u₁ hu₁) (hint_u φ2 hφ2_m hφ2_b u₂ hu₂)]
          ring
        · intro c u hu
          dsimp only [T]
          have h1 (φ : Ω → ℂ) : (∫ ω, φ ω * (c * u (πAB ω)) ∂(ρ o)) =
              c * ∫ ω, φ ω * u (πAB ω) ∂(ρ o) := by
            have heq : (fun ω => φ ω * (c * u (πAB ω))) = fun ω => c * (φ ω * u (πAB ω)) := by
              ext ω; ring
            rw [heq, integral_const_mul]
          rw [h1 φ1, h1 φ2]; ring
        · intro fn u M hfn hu hM hpt
          have hlim_side (φ : Ω → ℂ) (hφm : Measurable φ) (hφb : ∀ ω, ‖φ ω‖ ≤ 1) :
              Tendsto (fun n => ∫ ω, φ ω * fn n (πAB ω) ∂(ρ o)) atTop
                (𝓝 (∫ ω, φ ω * u (πAB ω) ∂(ρ o))) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => max 0 M)
              (fun n => (hφm.mul ((hfn n).1.comp hπAB)).aestronglyMeasurable)
              (integrable_const _) ?_ ?_
            · intro n; filter_upwards with ω
              rw [norm_mul]
              exact (mul_le_mul (hφb ω) ((hM n _).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one).trans
                (by rw [one_mul])
            · filter_upwards with ω
              exact tendsto_const_nhds.mul (hpt (πAB ω))
          exact (hlim_side φ1 hφ1_m hφ1_b).sub (hlim_side φ2 hφ2_m hφ2_b)
        · rintro s ⟨FA, hFA, FB, hFB, rfl⟩
          exact sub_eq_zero.mpr (ho EA EB ⟨FA, hFA⟩ ⟨FB, hFB⟩)
        · exact hg
      exact sub_eq_zero.mp hT0
    -- Lift hB_f for fixed EA ∈ PX and g
    have hstep_B : ∀ (EA : PX) (hB_f : X → ℂ) (g : (W i).Y × (W j).Y → ℂ),
        IsBoundedMeasurable hB_f → IsBoundedMeasurable g →
        (∫ ω, EA.1.indicator (fun _ => (1 : ℂ)) (A ω) * hB_f (B ω) *
              g ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o)) =
        ∫ ω, (∫ x, EA.1.indicator (fun _ => (1 : ℂ)) x ∂(κi ((W i).proj (A ω)))) *
             (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) *
             g ((W i).proj (A ω), (W j).proj (B ω)) ∂(ρ o) := by
      intro EA hB_f g hhB hg
      obtain ⟨Cg, hCg⟩ := hg.2
      let hA_f : X → ℂ := EA.1.indicator (fun _ => 1)
      have hhA_bm : IsBoundedMeasurable hA_f :=
        ⟨measurable_const.indicator (hPXm EA.1 EA.2), 1, fun x => by by_cases h : x ∈ EA.1 <;> simp [hA_f, h]⟩
      let πAB : Ω → (W i).Y × (W j).Y := fun ω => ((W i).proj (A ω), (W j).proj (B ω))
      have hπAB : Measurable πAB :=
        ((W i).measurable_proj.comp hA).prodMk ((W j).measurable_proj.comp hB)
      let T : (X → ℂ) → ℂ := fun u =>
        (∫ ω, hA_f (A ω) * u (B ω) * g (πAB ω) ∂(ρ o)) -
        ∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) * (∫ y, u y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)
      have hT0 : T hB_f = 0 := by
        apply eq_of_piSystem_bdd PX hPXgen (piClosure_isPiSystem bX) (univ_mem_piClosure bX) T
        · simp [T]
        · intro u₁ u₂ hu₁ hu₂
          dsimp only [T]
          have hintL (u : X → ℂ) (hu : IsBoundedMeasurable u) :
              Integrable (fun ω => hA_f (A ω) * u (B ω) * g (πAB ω)) (ρ o) := by
            obtain ⟨hm, Cu, hCu⟩ := hu
            refine (integrable_const (max 0 Cu * max 0 Cg)).mono'
              (((hhA_bm.1.comp hA).mul (hm.comp hB)).mul (hg.1.comp hπAB)).aestronglyMeasurable ?_
            filter_upwards with ω
            rw [norm_mul, norm_mul]
            have h1 : ‖hA_f (A ω)‖ ≤ 1 := by by_cases h : A ω ∈ EA.1 <;> simp [hA_f, h]
            have h12 : ‖hA_f (A ω)‖ * ‖u (B ω)‖ ≤ max 0 Cu :=
              (mul_le_mul h1 ((hCu _).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one).trans
                (by rw [one_mul])
            exact mul_le_mul h12 ((hCg _).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
          have hintR (u : X → ℂ) (hu : IsBoundedMeasurable u) :
              Integrable (fun ω => (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                (∫ y, u y ∂(κj ((W j).proj (B ω)))) * g (πAB ω)) (ρ o) := by
            obtain ⟨hm, Cu, hCu⟩ := hu
            refine (integrable_const (max 0 Cu * max 0 Cg)).mono'
              ((((hhA_bm.1.stronglyMeasurable.integral_kernel.measurable.comp (W i).measurable_proj).comp hA).mul
                ((hm.stronglyMeasurable.integral_kernel.measurable.comp (W j).measurable_proj).comp hB)).mul
                (hg.1.comp hπAB)).aestronglyMeasurable ?_
            filter_upwards with ω
            rw [norm_mul, norm_mul]
            have h1 : ‖∫ x, hA_f x ∂(κi ((W i).proj (A ω)))‖ ≤ 1 := by
              have := norm_integral_le_of_norm_le_const (μ := κi ((W i).proj (A ω))) (C := 1)
                (f := hA_f) (Eventually.of_forall fun x => by by_cases h : x ∈ EA.1 <;> simp [hA_f, h])
              simpa using this
            have h2 : ‖∫ y, u y ∂(κj ((W j).proj (B ω)))‖ ≤ max 0 Cu := by
              have := norm_integral_le_of_norm_le_const (μ := κj ((W j).proj (B ω))) (C := max 0 Cu)
                (f := u) (Eventually.of_forall fun y => (hCu y).trans (le_max_right _ _))
              simpa using this
            have h12 : ‖∫ x, hA_f x ∂(κi ((W i).proj (A ω)))‖ *
                ‖∫ y, u y ∂(κj ((W j).proj (B ω)))‖ ≤ max 0 Cu :=
              (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
            exact mul_le_mul h12 ((hCg _).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
          have hL : (∫ ω, hA_f (A ω) * (u₁ (B ω) + u₂ (B ω)) * g (πAB ω) ∂(ρ o)) =
              (∫ ω, hA_f (A ω) * u₁ (B ω) * g (πAB ω) ∂(ρ o)) +
              ∫ ω, hA_f (A ω) * u₂ (B ω) * g (πAB ω) ∂(ρ o) := by
            have heq : (fun ω => hA_f (A ω) * (u₁ (B ω) + u₂ (B ω)) * g (πAB ω)) =
                fun ω => hA_f (A ω) * u₁ (B ω) * g (πAB ω) + hA_f (A ω) * u₂ (B ω) * g (πAB ω) := by
              ext ω; ring
            rw [heq]; exact integral_add (hintL u₁ hu₁) (hintL u₂ hu₂)
          have hR : (∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                (∫ y, (u₁ y + u₂ y) ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)) =
              (∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) * (∫ y, u₁ y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)) +
              ∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) * (∫ y, u₂ y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o) := by
            have heq : (fun ω => (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                  (∫ y, (u₁ y + u₂ y) ∂(κj ((W j).proj (B ω)))) * g (πAB ω)) =
                fun ω => (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) * (∫ y, u₁ y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) +
                  (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) * (∫ y, u₂ y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) := by
              ext ω; rw [integral_add hu₁.integrable hu₂.integrable]; ring
            rw [heq]; exact integral_add (hintR u₁ hu₁) (hintR u₂ hu₂)
          rw [hL, hR]; ring
        · intro c u hu
          dsimp only [T]
          have h1 : (∫ ω, hA_f (A ω) * (c * u (B ω)) * g (πAB ω) ∂(ρ o)) =
              c * ∫ ω, hA_f (A ω) * u (B ω) * g (πAB ω) ∂(ρ o) := by
            have heq : (fun ω => hA_f (A ω) * (c * u (B ω)) * g (πAB ω)) =
                fun ω => c * (hA_f (A ω) * u (B ω) * g (πAB ω)) := by ext ω; ring
            rw [heq, integral_const_mul]
          have h2 : (∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                (∫ y, c * u y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)) =
              c * ∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                (∫ y, u y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o) := by
            have heq : (fun ω => (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                  (∫ y, c * u y ∂(κj ((W j).proj (B ω)))) * g (πAB ω)) =
                fun ω => c * ((∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                  (∫ y, u y ∂(κj ((W j).proj (B ω)))) * g (πAB ω)) := by
              ext ω; rw [integral_const_mul]; ring
            rw [heq, integral_const_mul]
          rw [h1, h2]; ring
        · intro fn u M hfn hu hM hpt
          have hL : Tendsto (fun n => ∫ ω, hA_f (A ω) * fn n (B ω) * g (πAB ω) ∂(ρ o)) atTop
              (𝓝 (∫ ω, hA_f (A ω) * u (B ω) * g (πAB ω) ∂(ρ o))) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => max 0 M * max 0 Cg)
              (fun n => (((hhA_bm.1.comp hA).mul ((hfn n).1.comp hB)).mul (hg.1.comp hπAB)).aestronglyMeasurable)
              (integrable_const _) ?_ ?_
            · intro n; filter_upwards with ω
              rw [norm_mul, norm_mul]
              have h1 : ‖hA_f (A ω)‖ ≤ 1 := by by_cases h : A ω ∈ EA.1 <;> simp [hA_f, h]
              have h12 : ‖hA_f (A ω)‖ * ‖fn n (B ω)‖ ≤ max 0 M :=
                (mul_le_mul h1 ((hM n _).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one).trans
                  (by rw [one_mul])
              exact mul_le_mul h12 ((hCg _).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
            · filter_upwards with ω
              exact (tendsto_const_nhds.mul (hpt (B ω))).mul tendsto_const_nhds
          have hR : Tendsto (fun n => ∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                (∫ y, fn n y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)) atTop
              (𝓝 (∫ ω, (∫ x, hA_f x ∂(κi ((W i).proj (A ω)))) *
                (∫ y, u y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o))) := by
            refine tendsto_integral_of_dominated_convergence (fun _ => max 0 M * max 0 Cg)
              (fun n => ((((hhA_bm.1.stronglyMeasurable.integral_kernel.measurable.comp (W i).measurable_proj).comp hA).mul
                (((hfn n).1.stronglyMeasurable.integral_kernel.measurable.comp (W j).measurable_proj).comp hB)).mul
                (hg.1.comp hπAB)).aestronglyMeasurable)
              (integrable_const _) ?_ ?_
            · intro n; filter_upwards with ω
              rw [norm_mul, norm_mul]
              have h1 : ‖∫ x, hA_f x ∂(κi ((W i).proj (A ω)))‖ ≤ 1 := by
                have := norm_integral_le_of_norm_le_const (μ := κi ((W i).proj (A ω))) (C := 1)
                  (f := hA_f) (Eventually.of_forall fun x => by by_cases h : x ∈ EA.1 <;> simp [hA_f, h])
                simpa using this
              have h2 : ‖∫ y, fn n y ∂(κj ((W j).proj (B ω)))‖ ≤ max 0 M := by
                have := norm_integral_le_of_norm_le_const (μ := κj ((W j).proj (B ω))) (C := max 0 M)
                  (f := fn n) (Eventually.of_forall fun y => (hM n y).trans (le_max_right _ _))
                simpa using this
              have h12 : ‖∫ x, hA_f x ∂(κi ((W i).proj (A ω)))‖ *
                  ‖∫ y, fn n y ∂(κj ((W j).proj (B ω)))‖ ≤ max 0 M :=
                (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
              exact mul_le_mul h12 ((hCg _).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
            · filter_upwards with ω
              have hinner : Tendsto (fun n => ∫ y, fn n y ∂(κj ((W j).proj (B ω)))) atTop
                  (𝓝 (∫ y, u y ∂(κj ((W j).proj (B ω))))) :=
                tendsto_integral_of_dominated_convergence (fun _ => max 0 M)
                  (fun n => (hfn n).1.aestronglyMeasurable) (integrable_const _)
                  (fun n => Eventually.of_forall fun y => (hM n y).trans (le_max_right _ _))
                  (Eventually.of_forall hpt)
              exact (tendsto_const_nhds.mul hinner).mul tendsto_const_nhds
          exact hL.sub hR
        · intro EB hEB
          exact sub_eq_zero.mpr (hstep_g EA ⟨EB, hEB⟩ g hg)
        · exact hhB
      exact sub_eq_zero.mp hT0
    -- Finally lift hA_f for fixed hB_f and g
    intro hA_f hB_f g hhA hhB hg
    obtain ⟨CB, hCB⟩ := hhB.2
    obtain ⟨Cg, hCg⟩ := hg.2
    let πAB : Ω → (W i).Y × (W j).Y := fun ω => ((W i).proj (A ω), (W j).proj (B ω))
    have hπAB : Measurable πAB :=
      ((W i).measurable_proj.comp hA).prodMk ((W j).measurable_proj.comp hB)
    let T : (X → ℂ) → ℂ := fun u =>
      (∫ ω, u (A ω) * hB_f (B ω) * g (πAB ω) ∂(ρ o)) -
      ∫ ω, (∫ x, u x ∂(κi ((W i).proj (A ω)))) * (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)
    have hT0 : T hA_f = 0 := by
      apply eq_of_piSystem_bdd PX hPXgen (piClosure_isPiSystem bX) (univ_mem_piClosure bX) T
      · simp [T]
      · intro u₁ u₂ hu₁ hu₂
        dsimp only [T]
        have hintL (u : X → ℂ) (hu : IsBoundedMeasurable u) :
            Integrable (fun ω => u (A ω) * hB_f (B ω) * g (πAB ω)) (ρ o) := by
          obtain ⟨hm, Cu, hCu⟩ := hu
          refine (integrable_const (max 0 Cu * max 0 CB * max 0 Cg)).mono'
            (((hm.comp hA).mul (hhB.1.comp hB)).mul (hg.1.comp hπAB)).aestronglyMeasurable ?_
          filter_upwards with ω
          rw [norm_mul, norm_mul]
          have h12 := mul_le_mul ((hCu (A ω)).trans (le_max_right 0 Cu))
            ((hCB (B ω)).trans (le_max_right 0 CB)) (norm_nonneg _) (le_max_left 0 Cu)
          exact mul_le_mul h12 ((hCg (πAB ω)).trans (le_max_right 0 Cg)) (norm_nonneg _)
            (mul_nonneg (le_max_left 0 Cu) (le_max_left 0 CB))
        have hintR (u : X → ℂ) (hu : IsBoundedMeasurable u) :
            Integrable (fun ω => (∫ x, u x ∂(κi ((W i).proj (A ω)))) *
              (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω)) (ρ o) := by
          obtain ⟨hm, Cu, hCu⟩ := hu
          refine (integrable_const (max 0 Cu * max 0 CB * max 0 Cg)).mono'
            ((((hm.stronglyMeasurable.integral_kernel.measurable.comp (W i).measurable_proj).comp hA).mul
              ((hhB.1.stronglyMeasurable.integral_kernel.measurable.comp (W j).measurable_proj).comp hB)).mul
              (hg.1.comp hπAB)).aestronglyMeasurable ?_
          filter_upwards with ω
          rw [norm_mul, norm_mul]
          have h1 : ‖∫ x, u x ∂(κi ((W i).proj (A ω)))‖ ≤ max 0 Cu := by
            have := norm_integral_le_of_norm_le_const (μ := κi ((W i).proj (A ω))) (C := max 0 Cu)
              (f := u) (Eventually.of_forall fun x => (hCu x).trans (le_max_right _ _))
            simpa using this
          have h2 : ‖∫ y, hB_f y ∂(κj ((W j).proj (B ω)))‖ ≤ max 0 CB := by
            have := norm_integral_le_of_norm_le_const (μ := κj ((W j).proj (B ω))) (C := max 0 CB)
              (f := hB_f) (Eventually.of_forall fun y => (hCB y).trans (le_max_right _ _))
            simpa using this
          have h12 := mul_le_mul h1 h2 (norm_nonneg _) (le_max_left _ _)
          exact mul_le_mul h12 ((hCg _).trans (le_max_right _ _)) (norm_nonneg _)
            (mul_nonneg (le_max_left _ _) (le_max_left _ _))
        have hL : (∫ ω, (u₁ (A ω) + u₂ (A ω)) * hB_f (B ω) * g (πAB ω) ∂(ρ o)) =
            (∫ ω, u₁ (A ω) * hB_f (B ω) * g (πAB ω) ∂(ρ o)) +
            ∫ ω, u₂ (A ω) * hB_f (B ω) * g (πAB ω) ∂(ρ o) := by
          have heq : (fun ω => (u₁ (A ω) + u₂ (A ω)) * hB_f (B ω) * g (πAB ω)) =
              fun ω => u₁ (A ω) * hB_f (B ω) * g (πAB ω) + u₂ (A ω) * hB_f (B ω) * g (πAB ω) := by
            ext ω; ring
          rw [heq]; exact integral_add (hintL u₁ hu₁) (hintL u₂ hu₂)
        have hR : (∫ ω, (∫ x, (u₁ x + u₂ x) ∂(κi ((W i).proj (A ω)))) *
              (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)) =
            (∫ ω, (∫ x, u₁ x ∂(κi ((W i).proj (A ω)))) * (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)) +
            ∫ ω, (∫ x, u₂ x ∂(κi ((W i).proj (A ω)))) * (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o) := by
          have heq : (fun ω => (∫ x, (u₁ x + u₂ x) ∂(κi ((W i).proj (A ω)))) *
                (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω)) =
              fun ω => (∫ x, u₁ x ∂(κi ((W i).proj (A ω)))) * (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) +
                (∫ x, u₂ x ∂(κi ((W i).proj (A ω)))) * (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) := by
            ext ω; rw [integral_add hu₁.integrable hu₂.integrable]; ring
          rw [heq]; exact integral_add (hintR u₁ hu₁) (hintR u₂ hu₂)
        rw [hL, hR]; ring
      · intro c u hu
        dsimp only [T]
        have h1 : (∫ ω, c * u (A ω) * hB_f (B ω) * g (πAB ω) ∂(ρ o)) =
            c * ∫ ω, u (A ω) * hB_f (B ω) * g (πAB ω) ∂(ρ o) := by
          have heq : (fun ω => c * u (A ω) * hB_f (B ω) * g (πAB ω)) =
              fun ω => c * (u (A ω) * hB_f (B ω) * g (πAB ω)) := by ext ω; ring
          rw [heq, integral_const_mul]
        have h2 : (∫ ω, (∫ x, c * u x ∂(κi ((W i).proj (A ω)))) *
              (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)) =
            c * ∫ ω, (∫ x, u x ∂(κi ((W i).proj (A ω)))) *
              (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o) := by
          have heq : (fun ω => (∫ x, c * u x ∂(κi ((W i).proj (A ω)))) *
                (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω)) =
              fun ω => c * ((∫ x, u x ∂(κi ((W i).proj (A ω)))) *
                (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω)) := by
            ext ω; rw [integral_const_mul]; ring
          rw [heq, integral_const_mul]
        rw [h1, h2]; ring
      · intro fn u M hfn hu hM hpt
        have hL : Tendsto (fun n => ∫ ω, fn n (A ω) * hB_f (B ω) * g (πAB ω) ∂(ρ o)) atTop
            (𝓝 (∫ ω, u (A ω) * hB_f (B ω) * g (πAB ω) ∂(ρ o))) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => max 0 M * max 0 CB * max 0 Cg)
            (fun n => ((((hfn n).1.comp hA).mul (hhB.1.comp hB)).mul (hg.1.comp hπAB)).aestronglyMeasurable)
            (integrable_const _) ?_ ?_
          · intro n; filter_upwards with ω
            rw [norm_mul, norm_mul]
            have h12 := mul_le_mul ((hM n (A ω)).trans (le_max_right 0 M))
              ((hCB (B ω)).trans (le_max_right 0 CB)) (norm_nonneg _) (le_max_left 0 M)
            exact mul_le_mul h12 ((hCg (πAB ω)).trans (le_max_right 0 Cg)) (norm_nonneg _)
              (mul_nonneg (le_max_left 0 M) (le_max_left 0 CB))
          · filter_upwards with ω
            exact ((hpt (A ω)).mul tendsto_const_nhds).mul tendsto_const_nhds
        have hR : Tendsto (fun n => ∫ ω, (∫ x, fn n x ∂(κi ((W i).proj (A ω)))) *
              (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o)) atTop
            (𝓝 (∫ ω, (∫ x, u x ∂(κi ((W i).proj (A ω)))) *
              (∫ y, hB_f y ∂(κj ((W j).proj (B ω)))) * g (πAB ω) ∂(ρ o))) := by
          refine tendsto_integral_of_dominated_convergence (fun _ => max 0 M * max 0 CB * max 0 Cg)
            (fun n => (((((hfn n).1.stronglyMeasurable.integral_kernel.measurable.comp (W i).measurable_proj).comp hA).mul
              ((hhB.1.stronglyMeasurable.integral_kernel.measurable.comp (W j).measurable_proj).comp hB)).mul
              (hg.1.comp hπAB)).aestronglyMeasurable)
            (integrable_const _) ?_ ?_
          · intro n; filter_upwards with ω
            rw [norm_mul, norm_mul]
            have h1 : ‖∫ x, fn n x ∂(κi ((W i).proj (A ω)))‖ ≤ max 0 M := by
              have := norm_integral_le_of_norm_le_const (μ := κi ((W i).proj (A ω))) (C := max 0 M)
                (f := fn n) (Eventually.of_forall fun x => (hM n x).trans (le_max_right _ _))
              simpa using this
            have h2 : ‖∫ y, hB_f y ∂(κj ((W j).proj (B ω)))‖ ≤ max 0 CB := by
              have := norm_integral_le_of_norm_le_const (μ := κj ((W j).proj (B ω))) (C := max 0 CB)
                (f := hB_f) (Eventually.of_forall fun y => (hCB y).trans (le_max_right _ _))
              simpa using this
            have h12 := mul_le_mul h1 h2 (norm_nonneg _) (le_max_left _ _)
            exact mul_le_mul h12 ((hCg _).trans (le_max_right _ _)) (norm_nonneg _)
              (mul_nonneg (le_max_left _ _) (le_max_left _ _))
          · filter_upwards with ω
            have hinner : Tendsto (fun n => ∫ x, fn n x ∂(κi ((W i).proj (A ω)))) atTop
                (𝓝 (∫ x, u x ∂(κi ((W i).proj (A ω))))) :=
              tendsto_integral_of_dominated_convergence (fun _ => max 0 M)
                (fun n => (hfn n).1.aestronglyMeasurable) (integrable_const _)
                (fun n => Eventually.of_forall fun x => (hM n x).trans (le_max_right _ _))
                (Eventually.of_forall hpt)
            exact (hinner.mul tendsto_const_nhds).mul tendsto_const_nhds
        exact hL.sub hR
      · intro EA hEA
        exact sub_eq_zero.mpr (hstep_B ⟨EA, hEA⟩ hB_f g hhB hg)
      · exact hhA
    exact sub_eq_zero.mp hT0
  intro hA_f hB_f g hhA hhB hgm hgb
  rw [hlhs_eq hA_f hB_f g hhA hhB ⟨hgm, hgb⟩]
  have hmpi : MeasurePreserving ((W i).proj ∘ A) (ρ o) ((η o).map (W i).proj) :=
    ⟨(W i).measurable_proj.comp hA, by rw [← Measure.map_map (W i).measurable_proj hA, hmapAo]⟩
  have hmpj : MeasurePreserving ((W j).proj ∘ B) (ρ o) ((η o).map (W j).proj) :=
    ⟨(W j).measurable_proj.comp hB, by rw [← Measure.map_map (W j).measurable_proj hB, hmapBo]⟩
  apply integral_congr_ae
  filter_upwards [hmpi.quasiMeasurePreserving.ae hcdio, hmpj.quasiMeasurePreserving.ae hcdjo] with ω h1 h2
  exact congrArg₂ (fun ν₁ ν₂ => (∫ x, hA_f x ∂ν₁) * (∫ y, hB_f y ∂ν₂) *
    g ((W i).proj (A ω), (W j).proj (B ω))) h1.symm h2.symm

private lemma ae_endpointDensity_of_periodic
    {k : ℕ} {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (Z : CommonFactorRealization sys)
    (hper : IsPeriodicAE (μ.map Z.proj) Z.R)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (i j : Fin k)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    (A B : Ω → X) (hA : Measurable A) (hB : Measurable B)
    (hmapA : ν.map A = μ) (hmapB : ν.map B = μ)
    (hsq : IsRelIndepSquare (ν.map (fun ω => (A ω, B ω))) μ (commonFactor sys))
    (Φ : Ω → Z.Z) (hΦ : Measurable Φ)
    (hΦA : ∀ᵐ ω ∂ν, Φ ω = repFun Z.R (Z.proj (A ω))) :
    ∀ᵐ o ∂(μ.map (repFun Z.R ∘ Z.proj)),
      EndpointDensity (condDistrib id Φ ν o) A B (W i).proj (W j).proj := by
  let ψ : X → Z.Z := repFun Z.R ∘ Z.proj
  have hψ : Measurable ψ := (repFun_measurable Z.R).comp Z.measurable_proj
  let θ := μ.map ψ
  let ρ := condDistrib id Φ ν
  let η := condDistrib id ψ μ
  let κZ := condDistrib id Z.proj μ
  obtain ⟨hmapΦ, hmapA_ae⟩ := ae_map_eq_condDistrib A hA hmapA ψ hψ Φ hΦ hΦA
  have hZ_AB := ae_eq_Z_proj_AB sys Z A B hA hB hsq
  have hΦB : ∀ᵐ ω ∂ν, Φ ω = ψ (B ω) := by
    filter_upwards [hΦA, hZ_AB] with ω h1 h2
    exact h1.trans (congrArg (repFun Z.R) h2)
  obtain ⟨_, hmapB_ae⟩ := ae_map_eq_condDistrib B hB hmapB ψ hψ Φ hΦ hΦB
  have hper_X : ∀ᵐ x ∂μ, Z.proj x ∈ PerSet Z.R :=
    ae_of_ae_map Z.measurable_proj.aemeasurable hper
  have hψ_Si : ∀ᵐ x ∂μ, ψ (sys.S i x) = ψ x := by
    filter_upwards [hper_X, Z.semiconj i] with x hx hsemi
    dsimp only [ψ, Function.comp_apply]
    rw [hsemi, repFun_R_inv Z.R hx]
  have hSi_ae := ae_mp_of_ae_inv (ν := μ) (sys.S i) (sys.measurePreserving i) ψ hψ hψ_Si
  have hcdZ_ae := ae_condDistrib_eq_of_factor (μ := μ) Z.proj Z.measurable_proj ψ hψ
    (repFun Z.R) (repFun_measurable Z.R) (Eventually.of_forall fun _ => rfl)
  have hper_fib := ae_on_fibers ψ hψ hper_X
  have hsemi_fib := ae_on_fibers ψ hψ (Z.semiconj i)
  have hψ_self : ∀ᵐ o ∂θ, ∀ᵐ x ∂(η o), ψ x = o := by
    have hpair : ∀ᵐ z : Z.Z × X ∂(θ ⊗ₘ η), ψ z.2 = z.1 := by
      rw [disintegration_map_id ψ hψ]
      refine (ae_map_iff (hψ.prodMk measurable_id).aemeasurable ?_).mpr
        (Eventually.of_forall fun _ => rfl)
      exact measurableSet_eq_fun (hψ.comp measurable_snd) measurable_fst
    exact Measure.ae_ae_of_ae_compProd hpair
  have ho_per : ∀ᵐ o ∂θ, o ∈ PerSet Z.R := by
    filter_upwards [hper_fib, hψ_self] with o h1 h2
    have hne : ∃ x : X, Z.proj x ∈ PerSet Z.R ∧ ψ x = o := (h1.and h2).exists
    obtain ⟨x, hx, hxo⟩ := hne
    rw [← hxo]
    exact (repFun_orbit Z.R hx).1
  obtain ⟨bYi, hbYic, hbYigen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated (W i).Y).isCountablyGenerated
  obtain ⟨bYj, hbYjc, hbYjgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated (W j).Y).isCountablyGenerated
  let PYi := piClosure bYi
  let PYj := piClosure bYj
  have hPYic : PYi.Countable := piClosure_countable hbYic
  have hPYjc : PYj.Countable := piClosure_countable hbYjc
  have hPYigen : (W i).instMS = MeasurableSpace.generateFrom PYi :=
    hbYigen.trans (generateFrom_piClosure bYi).symm
  have hPYjgen : (W j).instMS = MeasurableSpace.generateFrom PYj :=
    hbYjgen.trans (generateFrom_piClosure bYj).symm
  have hPYim : ∀ E ∈ PYi, MeasurableSet E := fun E hE =>
    hPYigen.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
  have hPYjm : ∀ E ∈ PYj, MeasurableSet E := fun E hE =>
    hPYjgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
  have : Countable PYi := hPYic.to_subtype
  have : Countable PYj := hPYjc.to_subtype
  have hce_Z (u : X → ℂ) (hu : IsBoundedMeasurable u) :
      μ[u | (commonFactor sys).ms] =ᵐ[μ] fun x => ∫ y, u y ∂(κZ (Z.proj x)) := by
    let kZ : X → ℂ := fun x => ∫ y, u y ∂(κZ (Z.proj x))
    have hkZ_bm : IsBoundedMeasurable kZ := by
      obtain ⟨Cu, hCu⟩ := hu.2
      refine ⟨(hu.1.stronglyMeasurable.integral_kernel.measurable).comp Z.measurable_proj, max 0 Cu, fun x => ?_⟩
      have hb := norm_integral_le_of_norm_le_const (μ := κZ (Z.proj x)) (C := max 0 Cu) (f := u)
        (Eventually.of_forall fun y => (hCu y).trans (le_max_right _ _))
      simpa using hb
    have hce_comap : μ[u | (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).ms] =ᵐ[μ] kZ := by
      have : IsFiniteMeasure (μ.trim (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le) :=
        isFiniteMeasure_trim _
      have : SigmaFinite (μ.trim (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le) := inferInstance
      refine (ae_eq_condExp_of_forall_setIntegral_eq (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le
        hu.integrable (fun _ _ _ => hkZ_bm.integrable.integrableOn) ?_
        ((hu.1.stronglyMeasurable.integral_kernel.measurable).comp
          (comap_measurable Z.proj)).stronglyMeasurable.aestronglyMeasurable).symm
      rintro s ⟨E, hEm, rfl⟩ _
      rw [← integral_indicator (Z.measurable_proj hEm), ← integral_indicator (Z.measurable_proj hEm)]
      have hG_m : Measurable (fun z : Z.Z × X => E.indicator (fun _ => (1 : ℂ)) z.1 * u z.2) :=
        ((measurable_const.indicator hEm).comp measurable_fst).mul (hu.1.comp measurable_snd)
      have heq1 : (Z.proj ⁻¹' E).indicator u = fun x => E.indicator (fun _ => (1 : ℂ)) (Z.proj x) * u x := by
        ext x; by_cases h : Z.proj x ∈ E <;> simp [h]
      have heq2 : (Z.proj ⁻¹' E).indicator kZ =
          fun x => E.indicator (fun _ => (1 : ℂ)) (Z.proj x) * (∫ y, u y ∂(κZ (Z.proj x))) := by
        ext x; by_cases h : Z.proj x ∈ E <;> simp [kZ, h]
      rw [heq1, heq2, ← integral_on_fibers Z.proj Z.measurable_proj _ hG_m.aestronglyMeasurable
        (heq1 ▸ hu.integrable.indicator (Z.measurable_proj hEm))]
      have hmap : (∫ z, E.indicator (fun _ => (1 : ℂ)) z * (∫ y, u y ∂(κZ z)) ∂(μ.map Z.proj)) =
          ∫ x, E.indicator (fun _ => (1 : ℂ)) (Z.proj x) * (∫ y, u y ∂(κZ (Z.proj x))) ∂μ :=
        integral_map Z.measurable_proj.aemeasurable
          ((measurable_const.indicator hEm).mul hu.1.stronglyMeasurable.integral_kernel.measurable).aestronglyMeasurable
      rw [← hmap]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only; exact (integral_const_mul _ _).symm
    -- Now transfer from comap Z.proj to commonFactor sys via Z.comap_ae_eq
    have : IsFiniteMeasure (μ.trim (commonFactor sys).le) := isFiniteMeasure_trim _
    have : SigmaFinite (μ.trim (commonFactor sys).le) := inferInstance
    have : IsFiniteMeasure (μ.trim (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le) :=
      isFiniteMeasure_trim _
    have : SigmaFinite (μ.trim (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le) := inferInstance
    -- Show μ[u | commonFactor] =ᵐ[μ] μ[u | comap Z.proj]
    have hce_eq : μ[u | (commonFactor sys).ms] =ᵐ[μ]
        μ[u | (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).ms] := by
      have h1 : μ[u | (commonFactor sys).ms] =ᵐ[μ]
          μ[μ[u | (commonFactor sys).ms] | (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).ms] := by
        -- Since commonFactor ≤_ae comap Z.proj, any commonFactor-measurable function is ae-eq to a comap Z.proj-measurable one
        have hcf_meas := stronglyMeasurable_condExp (m := (commonFactor sys).ms) (μ := μ) (f := u)
        -- Use L2 projection equality via set integrals! Actually even simpler: compare integrals on both!
        refine ae_eq_condExp_of_forall_setIntegral_eq (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le
          integrable_condExp (fun _ _ _ => integrable_condExp.integrableOn) ?_ ?_
        · intro s hs _
          obtain ⟨t, htm, hst⟩ := Z.comap_ae_eq.1 s hs
          rw [setIntegral_congr_set hst, setIntegral_condExp (commonFactor sys).le hu.integrable htm,
            ← setIntegral_congr_set hst]
        · have hm_cf : Measurable (μ[u | (commonFactor sys).ms]) :=
            hcf_meas.measurable.mono (commonFactor sys).le le_rfl
          obtain ⟨g, hgm, hgae⟩ := exists_factor_map_of_aeLe
            (μ[u | (commonFactor sys).ms]) hm_cf
            Z.proj Z.measurable_proj (by
              rintro t ⟨U, hUm, rfl⟩
              exact Z.comap_ae_eq.2 _ (hcf_meas.measurable hUm))
          exact (hgm.comp (comap_measurable Z.proj)).stronglyMeasurable.aestronglyMeasurable.congr
            (hgae.mono fun _ h => h.symm)
      have h2 : μ[μ[u | (commonFactor sys).ms] | (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).ms] =ᵐ[μ]
          μ[u | (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).ms] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le
          hu.integrable (fun _ _ _ => integrable_condExp.integrableOn) ?_
          stronglyMeasurable_condExp.aestronglyMeasurable
        intro s hs _
        rw [setIntegral_condExp (SubSigmaAlgebra.comap Z.proj Z.measurable_proj).le integrable_condExp hs]
        obtain ⟨t, htm, hst⟩ := Z.comap_ae_eq.1 s hs
        rw [setIntegral_congr_set hst, setIntegral_condExp (commonFactor sys).le hu.integrable htm,
          ← setIntegral_congr_set hst]
      exact h1.trans h2
    exact hce_eq.trans hce_comap
  have hrect : ∀ (Ei : PYi) (Ej : PYj), ∀ᵐ o ∂θ,
      ((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))) (Ei.1 ×ˢ Ej.1) =
      ENNReal.ofReal (∫ x,
        (∫ y, (Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y)) ∂(κZ (Z.proj x))) *
        (∫ y, (Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y)) ∂(κZ (Z.proj x))) ∂(η o)) := by
    intro Ei Ej
    have hEim : MeasurableSet Ei.1 := hPYim Ei.1 Ei.2
    have hEjm : MeasurableSet Ej.1 := hPYjm Ej.1 Ej.2
    let uA : X → ℂ := fun x => Ei.1.indicator (fun _ => 1) ((W i).proj x)
    let uB : X → ℂ := fun x => Ej.1.indicator (fun _ => 1) ((W j).proj x)
    have huA_bm : IsBoundedMeasurable uA :=
      ⟨(measurable_const.indicator hEim).comp (W i).measurable_proj, 1, fun x => by
        by_cases h : (W i).proj x ∈ Ei.1 <;> simp [uA, h]⟩
    have huB_bm : IsBoundedMeasurable uB :=
      ⟨(measurable_const.indicator hEjm).comp (W j).measurable_proj, 1, fun x => by
        by_cases h : (W j).proj x ∈ Ej.1 <;> simp [uB, h]⟩
    let kA : Z.Z → ℂ := fun z => ∫ y, uA y ∂(κZ z)
    let kB : Z.Z → ℂ := fun z => ∫ y, uB y ∂(κZ z)
    have hkA_m : Measurable kA := huA_bm.1.stronglyMeasurable.integral_kernel.measurable
    have hkB_m : Measurable kB := huB_bm.1.stronglyMeasurable.integral_kernel.measurable
    have hkA_re (z : Z.Z) : kA z = ((∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ z) : ℝ) : ℂ) := by
      have hi : Integrable (fun y => Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y)) (κZ z) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((measurable_const.indicator hEim).comp (W i).measurable_proj).aestronglyMeasurable ?_
        filter_upwards with y; by_cases h : (W i).proj y ∈ Ei.1 <;> simp [h]
      dsimp only [kA, uA]
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hi]
      congr 1; ext y; by_cases h : (W i).proj y ∈ Ei.1 <;> simp [h]
    have hkB_re (z : Z.Z) : kB z = ((∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ z) : ℝ) : ℂ) := by
      have hi : Integrable (fun y => Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y)) (κZ z) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((measurable_const.indicator hEjm).comp (W j).measurable_proj).aestronglyMeasurable ?_
        filter_upwards with y; by_cases h : (W j).proj y ∈ Ej.1 <;> simp [h]
      dsimp only [kB, uB]
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hi]
      congr 1; ext y; by_cases h : (W j).proj y ∈ Ej.1 <;> simp [h]
    let f1 : Z.Z → ℂ := fun o => ∫ ω, uA (A ω) * uB (B ω) ∂(ρ o)
    let f2 : Z.Z → ℂ := fun o => ∫ x, kA (Z.proj x) * kB (Z.proj x) ∂(η o)
    have hf1_m : Measurable f1 :=
      ((huA_bm.1.comp hA).mul (huB_bm.1.comp hB)).stronglyMeasurable.integral_kernel.measurable
    have hf2_m : Measurable f2 :=
      ((hkA_m.comp Z.measurable_proj).mul (hkB_m.comp Z.measurable_proj)).stronglyMeasurable.integral_kernel.measurable
    have hprobθ : IsProbabilityMeasure θ :=
      (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
    have hf1_int : Integrable f1 θ := by
      refine (integrable_const (1 : ℝ)).mono' hf1_m.aestronglyMeasurable ?_
      filter_upwards with o
      have hb := norm_integral_le_of_norm_le_const (μ := ρ o) (C := 1)
        (f := fun ω => uA (A ω) * uB (B ω))
        (Eventually.of_forall fun ω => by
          by_cases h1 : (W i).proj (A ω) ∈ Ei.1 <;> by_cases h2 : (W j).proj (B ω) ∈ Ej.1 <;>
            simp [uA, uB, h1, h2])
      simpa using hb
    have hf2_int : Integrable f2 θ := by
      refine (integrable_const (1 : ℝ)).mono' hf2_m.aestronglyMeasurable ?_
      filter_upwards with o
      have hb := norm_integral_le_of_norm_le_const (μ := η o) (C := 1)
        (f := fun x => kA (Z.proj x) * kB (Z.proj x))
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          have h1 : ‖kA (Z.proj x)‖ ≤ 1 := by
            have := norm_integral_le_of_norm_le_const (μ := κZ (Z.proj x)) (C := 1) (f := uA)
              (Eventually.of_forall fun y => by by_cases h : (W i).proj y ∈ Ei.1 <;> simp [uA, h])
            simpa using this
          have h2 : ‖kB (Z.proj x)‖ ≤ 1 := by
            have := norm_integral_le_of_norm_le_const (μ := κZ (Z.proj x)) (C := 1) (f := uB)
              (Eventually.of_forall fun y => by by_cases h : (W j).proj y ∈ Ej.1 <;> simp [uB, h])
            simpa using this
          exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num))
      simpa using hb
    have hae_c : f1 =ᵐ[θ] f2 := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun _ _ _ => hf1_int.integrableOn) (fun _ _ _ => hf2_int.integrableOn) ?_
      intro Bset hBset _
      let indB : X → ℂ := (ψ ⁻¹' Bset).indicator (fun _ => 1)
      have hindB_bm : IsBoundedMeasurable indB :=
        ⟨measurable_const.indicator (hψ hBset), 1, fun x => by
          by_cases h : ψ x ∈ Bset <;> simp [indB, h]⟩
      have hAB : Measurable (fun ω => (A ω, B ω)) := hA.prodMk hB
      have hL : (∫ o in Bset, f1 o ∂θ) =
          ∫ p : X × X, (indB p.1 * uA p.1) * uB p.2 ∂(ν.map (fun ω => (A ω, B ω))) := by
        dsimp only [θ]
        rw [← hmapΦ, ← integral_indicator hBset]
        have hstep : (∫ o, Bset.indicator f1 o ∂(ν.map Φ)) =
            ∫ o, ∫ ω, Bset.indicator (fun _ => (1 : ℂ)) o * (uA (A ω) * uB (B ω)) ∂(ρ o) ∂(ν.map Φ) := by
          refine integral_congr_ae (Eventually.of_forall fun o => ?_)
          by_cases ho : o ∈ Bset <;> simp [ho, f1]
        rw [hstep]
        have hGm : Measurable (fun z : Z.Z × Ω =>
            Bset.indicator (fun _ => (1 : ℂ)) z.1 * (uA (A z.2) * uB (B z.2))) :=
          ((measurable_const.indicator hBset).comp measurable_fst).mul
            (((huA_bm.1.comp hA).mul (huB_bm.1.comp hB)).comp measurable_snd)
        have hGi : Integrable (fun ω =>
            Bset.indicator (fun _ => (1 : ℂ)) (Φ ω) * (uA (A ω) * uB (B ω))) ν := by
          refine (integrable_const (1 : ℝ)).mono'
            (hGm.comp (hΦ.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards with ω
          by_cases h0 : Φ ω ∈ Bset <;> by_cases h1 : (W i).proj (A ω) ∈ Ei.1 <;>
            by_cases h2 : (W j).proj (B ω) ∈ Ej.1 <;> simp [uA, uB, h0, h1, h2]
        have hmeas_uv : Measurable (fun p : X × X => (indB p.1 * uA p.1) * uB p.2) :=
          ((bounded_mul_fun hindB_bm huA_bm).1.comp measurable_fst).mul (huB_bm.1.comp measurable_snd)
        rw [integral_on_fibers Φ hΦ _ hGm.aestronglyMeasurable hGi,
          integral_map hAB.aemeasurable hmeas_uv.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards [hΦA] with ω hω
        have : Bset.indicator (fun _ => (1 : ℂ)) (Φ ω) = indB (A ω) := by
          dsimp only [indB, ψ]
          rw [hω]
          by_cases h : repFun Z.R (Z.proj (A ω)) ∈ Bset <;> simp [h]
        rw [this]; ring
      have hR : (∫ o in Bset, f2 o ∂θ) =
          ∫ x, indB x * kA (Z.proj x) * kB (Z.proj x) ∂μ := by
        rw [← integral_indicator hBset]
        have hstep : (∫ o, Bset.indicator f2 o ∂θ) =
            ∫ o, ∫ x, Bset.indicator (fun _ => (1 : ℂ)) o * (kA (Z.proj x) * kB (Z.proj x)) ∂(η o) ∂θ := by
          refine integral_congr_ae (Eventually.of_forall fun o => ?_)
          by_cases ho : o ∈ Bset <;> simp [ho, f2]
        rw [hstep]
        have hGm : Measurable (fun z : Z.Z × X =>
            Bset.indicator (fun _ => (1 : ℂ)) z.1 * (kA (Z.proj z.2) * kB (Z.proj z.2))) :=
          ((measurable_const.indicator hBset).comp measurable_fst).mul
            (((hkA_m.comp Z.measurable_proj).mul (hkB_m.comp Z.measurable_proj)).comp measurable_snd)
        have hGi : Integrable (fun x =>
            Bset.indicator (fun _ => (1 : ℂ)) (ψ x) * (kA (Z.proj x) * kB (Z.proj x))) μ := by
          refine (integrable_const (1 : ℝ)).mono'
            (hGm.comp (hψ.prodMk measurable_id)).aestronglyMeasurable ?_
          filter_upwards with x
          rw [norm_mul, norm_mul]
          have h0 : ‖Bset.indicator (fun _ => (1 : ℂ)) (ψ x)‖ ≤ 1 := by
            by_cases h : ψ x ∈ Bset <;> simp [h]
          have h1 : ‖kA (Z.proj x)‖ ≤ 1 := by
            have := norm_integral_le_of_norm_le_const (μ := κZ (Z.proj x)) (C := 1) (f := uA)
              (Eventually.of_forall fun y => by by_cases h : (W i).proj y ∈ Ei.1 <;> simp [uA, h])
            simpa using this
          have h2 : ‖kB (Z.proj x)‖ ≤ 1 := by
            have := norm_integral_le_of_norm_le_const (μ := κZ (Z.proj x)) (C := 1) (f := uB)
              (Eventually.of_forall fun y => by by_cases h : (W j).proj y ∈ Ej.1 <;> simp [uB, h])
            simpa using this
          have h12 : ‖kA (Z.proj x)‖ * ‖kB (Z.proj x)‖ ≤ 1 :=
            (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
          exact (mul_le_mul h0 h12 (by positivity) zero_le_one).trans (by norm_num)
        rw [integral_on_fibers ψ hψ _ hGm.aestronglyMeasurable hGi]
        apply integral_congr_ae
        filter_upwards with x
        have : Bset.indicator (fun _ => (1 : ℂ)) (ψ x) = indB x := by
          by_cases h : ψ x ∈ Bset <;> simp [indB, h]
        rw [this]; ring
      rw [hL, hR, hsq (fun x => indB x * uA x) uB (bounded_mul_fun hindB_bm huA_bm) huB_bm]
      have hce_uA := hce_Z (fun x => indB x * uA x) (bounded_mul_fun hindB_bm huA_bm)
      have hce_uB := hce_Z uB huB_bm
      have hpull_indB : ∀ᵐ x ∂μ, (∫ y, indB y * uA y ∂(κZ (Z.proj x))) = indB x * kA (Z.proj x) := by
        have hself : ∀ᵐ z ∂(μ.map Z.proj), ∀ᵐ y ∂(κZ z), Z.proj y = z := by
          have hpair : ∀ᵐ p : Z.Z × X ∂((μ.map Z.proj) ⊗ₘ κZ), Z.proj p.2 = p.1 := by
            rw [disintegration_map_id Z.proj Z.measurable_proj]
            refine (ae_map_iff (Z.measurable_proj.prodMk measurable_id).aemeasurable ?_).mpr
              (Eventually.of_forall fun _ => rfl)
            exact measurableSet_eq_fun (Z.measurable_proj.comp measurable_snd) measurable_fst
          exact Measure.ae_ae_of_ae_compProd hpair
        filter_upwards [ae_of_ae_map Z.measurable_proj.aemeasurable hself] with x hx
        have heq : (∫ y, indB y * uA y ∂(κZ (Z.proj x))) =
            ∫ y, indB x * uA y ∂(κZ (Z.proj x)) := by
          apply integral_congr_ae
          filter_upwards [hx] with y hy
          have : indB y = indB x := by
            dsimp only [indB, ψ]
            by_cases h : repFun Z.R (Z.proj x) ∈ Bset
            · have hy' : repFun Z.R (Z.proj y) ∈ Bset := hy.symm ▸ h
              simp [h, hy']
            · have hy' : repFun Z.R (Z.proj y) ∉ Bset := fun hc => h (hy ▸ hc)
              simp [h, hy']
          rw [this]
        rw [heq, integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hce_uA, hce_uB, hpull_indB] with x h1 h2 h3
      rw [h1, h2, h3]
    filter_upwards [hae_c] with o ho
    have hL_meas : (f1 o).re = (((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))) (Ei.1 ×ˢ Ej.1)).toReal := by
      have hmap_ab : Measurable (fun ω => ((W i).proj (A ω), (W j).proj (B ω))) :=
        ((W i).measurable_proj.comp hA).prodMk ((W j).measurable_proj.comp hB)
      rw [Measure.map_apply hmap_ab (hEim.prod hEjm)]
      have hpre : (fun ω => ((W i).proj (A ω), (W j).proj (B ω))) ⁻¹' (Ei.1 ×ˢ Ej.1) =
          ((W i).proj ∘ A ⁻¹' Ei.1) ∩ ((W j).proj ∘ B ⁻¹' Ej.1) := rfl
      rw [hpre]
      change (f1 o).re = (ρ o).real (((W i).proj ∘ A ⁻¹' Ei.1) ∩ ((W j).proj ∘ B ⁻¹' Ej.1))
      rw [← integral_indicator_one (((W i).measurable_proj.comp hA hEim).inter
        ((W j).measurable_proj.comp hB hEjm))]
      have hint_f1 : Integrable (fun ω => uA (A ω) * uB (B ω)) (ρ o) := by
        refine (integrable_const (1 : ℝ)).mono'
          ((huA_bm.1.comp hA).mul (huB_bm.1.comp hB)).aestronglyMeasurable ?_
        filter_upwards with ω
        by_cases h1 : (W i).proj (A ω) ∈ Ei.1 <;> by_cases h2 : (W j).proj (B ω) ∈ Ej.1 <;>
          simp [uA, uB, h1, h2]
      dsimp only [f1]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_f1]
      congr 1; ext ω
      by_cases h1 : (W i).proj (A ω) ∈ Ei.1 <;> by_cases h2 : (W j).proj (B ω) ∈ Ej.1 <;>
        simp [uA, uB, h1, h2]
    have hR_re : (f2 o).re = ∫ x,
        (∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ (Z.proj x))) *
        (∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ (Z.proj x))) ∂(η o) := by
      dsimp only [f2]
      have hint_r : Integrable (fun x =>
          (∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ (Z.proj x))) *
          (∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ (Z.proj x)))) (η o) := by
        have hm1 : Measurable (fun z : Z.Z => ∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ z)) :=
          ((measurable_const.indicator hEim).comp (W i).measurable_proj).stronglyMeasurable.integral_kernel.measurable
        have hm2 : Measurable (fun z : Z.Z => ∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ z)) :=
          ((measurable_const.indicator hEjm).comp (W j).measurable_proj).stronglyMeasurable.integral_kernel.measurable
        refine (integrable_const (1 : ℝ)).mono'
          ((hm1.comp Z.measurable_proj).mul (hm2.comp Z.measurable_proj)).aestronglyMeasurable ?_
        filter_upwards with x
        rw [norm_mul]
        have h1 : ‖∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ (Z.proj x))‖ ≤ 1 := by
          have := norm_integral_le_of_norm_le_const (μ := κZ (Z.proj x)) (C := 1)
            (f := fun y => Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y))
            (Eventually.of_forall fun y => by by_cases h : (W i).proj y ∈ Ei.1 <;> simp [h])
          simpa using this
        have h2 : ‖∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ (Z.proj x))‖ ≤ 1 := by
          have := norm_integral_le_of_norm_le_const (μ := κZ (Z.proj x)) (C := 1)
            (f := fun y => Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y))
            (Eventually.of_forall fun y => by by_cases h : (W j).proj y ∈ Ej.1 <;> simp [h])
          simpa using this
        exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
      have heq_c : (fun x => kA (Z.proj x) * kB (Z.proj x)) =
          fun x => Complex.ofRealCLM ((∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ (Z.proj x))) *
            (∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ (Z.proj x)))) := by
        ext x; rw [hkA_re, hkB_re]; simp
      rw [heq_c, Complex.ofRealCLM.integral_comp_comm hint_r]
      simp
    have hre_eq : (((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))) (Ei.1 ×ˢ Ej.1)).toReal =
        ∫ x, (∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ (Z.proj x))) *
          (∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ (Z.proj x))) ∂(η o) := by
      rw [← hL_meas, ← hR_re, ho]
    have hprob_ab : IsProbabilityMeasure ((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))) :=
      (Measure.isProbabilityMeasure_map_iff
        (((W i).measurable_proj.comp hA).prodMk ((W j).measurable_proj.comp hB)).aemeasurable).mpr inferInstance
    rw [← hre_eq, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hall_rect : ∀ᵐ o ∂θ, ∀ (Ei : PYi) (Ej : PYj),
      ((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))) (Ei.1 ×ˢ Ej.1) =
      ENNReal.ofReal (∫ x,
        (∫ y, (Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y)) ∂(κZ (Z.proj x))) *
        (∫ y, (Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y)) ∂(κZ (Z.proj x))) ∂(η o)) :=
    ae_all_iff.mpr fun Ei => ae_all_iff.mpr fun Ej => hrect Ei Ej
  filter_upwards [ho_per, hper_fib, hsemi_fib, hψ_self, hSi_ae, hmapA_ae, hmapB_ae,
    hcdZ_ae, hall_rect] with o hoper hperf hsemif hψf hSio hmapAo hmapBo hcdZo hrecto
  let q : ℕ := perFun Z.R o
  have hq_pos : 0 < q := perFun_pos Z.R o
  let zm : Fin q → Z.Z := fun m => Z.R^[m.1] o
  let Sm : Fin q → Set X := fun m => Z.proj ⁻¹' {zm m}
  have hSm_m (m : Fin q) : MeasurableSet (Sm m) := Z.measurable_proj (measurableSet_singleton _)
  have hzm_inj : Function.Injective zm := fun m₁ m₂ he =>
    Fin.ext (iterate_inj_lt_perFun Z.R hoper m₁.2 m₂.2 he)
  have hSm_disj : Pairwise (fun m₁ m₂ : Fin q => Disjoint (Sm m₁) (Sm m₂)) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    exact hne (hzm_inj (h1.symm.trans h2))
  have horbit_ae : ∀ᵐ x ∂(η o), ∃ m : Fin q, x ∈ Sm m := by
    filter_upwards [hperf, hψf] with x hx hxo
    have horb := repFun_orbit Z.R hx
    change repFun Z.R (Z.proj x) = o at hxo
    rw [hxo] at horb
    obtain ⟨m, hm⟩ := horb.2.2
    exact ⟨m, hm⟩
  have hsum_meas : (∑ m : Fin q, η o (Sm m)) = 1 := by
    have hunion : (⋃ m ∈ (Finset.univ : Finset (Fin q)), Sm m) =ᵐ[η o] (Set.univ : Set X) := by
      filter_upwards [horbit_ae] with x ⟨m, hm⟩
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_univ, iff_true]
      exact ⟨m, hm⟩
    rw [← measure_biUnion_finset (fun m₁ _ m₂ _ hne => hSm_disj hne) (fun m _ => hSm_m m),
      measure_congr hunion, measure_univ]
  have hshift_meas (m : Fin q) :
      η o (Sm ⟨(m.1 + 1) % q, Nat.mod_lt _ hq_pos⟩) = η o (Sm m) := by
    have hpre : sys.S i ⁻¹' (Sm ⟨(m.1 + 1) % q, Nat.mod_lt _ hq_pos⟩) =ᵐ[η o] Sm m := by
      filter_upwards [hsemif] with x hx
      simp only [Set.mem_preimage, Sm, Set.mem_singleton_iff, zm]
      rw [hx]
      have hstep : Z.R^[(m.1 + 1) % q] o = Z.R (Z.R^[m.1] o) := by
        rw [← iterate_mod_perFun Z.R hoper (m.1 + 1), Function.iterate_succ_apply']
      rw [hstep]
      exact Z.R.injective.eq_iff
    rw [← hSio.measure_preimage (hSm_m _).nullMeasurableSet, measure_congr hpre]
  have hconst_meas (m : Fin q) : η o (Sm m) = η o (Sm ⟨0, hq_pos⟩) := by
    rcases m with ⟨n, hn⟩
    induction n with
    | zero => rfl
    | succ n ih =>
        have hlt : n < q := Nat.lt_of_succ_lt hn
        have hmod : (n + 1) % q = n + 1 := Nat.mod_eq_of_lt hn
        have h1 := hshift_meas ⟨n, hlt⟩
        have hfin : (⟨(n + 1) % q, Nat.mod_lt _ hq_pos⟩ : Fin q) = ⟨n + 1, hn⟩ := Fin.ext hmod
        rw [hfin] at h1
        exact h1.trans (ih hlt)
  have hatom_meas (m : Fin q) : η o (Sm m) = (q : ℝ≥0∞)⁻¹ := by
    have hsum2 : (q : ℝ≥0∞) * η o (Sm ⟨0, hq_pos⟩) = 1 := by
      calc
        (q : ℝ≥0∞) * η o (Sm ⟨0, hq_pos⟩) = ∑ _m : Fin q, η o (Sm ⟨0, hq_pos⟩) := by
          simp
        _ = ∑ m : Fin q, η o (Sm m) := Finset.sum_congr rfl fun m _ => (hconst_meas m).symm
        _ = 1 := hsum_meas
    rw [hconst_meas m]
    have hq_ne0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hq_netop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
    calc
      η o (Sm ⟨0, hq_pos⟩) = (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * η o (Sm ⟨0, hq_pos⟩)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hq_ne0 hq_netop, one_mul]
      _ = (q : ℝ≥0∞)⁻¹ := by rw [hsum2, mul_one]
  -- Evaluate κZ at each atom zm m
  have hκZ_atom (m : Fin q) : κZ (zm m) = condDistrib id Z.proj (η o) (zm m) := by
    have hpos : ((η o).map Z.proj) {zm m} ≠ 0 := by
      rw [Measure.map_apply Z.measurable_proj (measurableSet_singleton _)]
      change η o (Sm m) ≠ 0
      rw [hatom_meas m]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top q)
    by_contra hne
    have hsub : {zm m} ⊆ {z : Z.Z | condDistrib id Z.proj (η o) z ≠ κZ z} := by
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact fun h => hne h.symm
    have hzero : ((η o).map Z.proj) {zm m} = 0 :=
      measure_mono_null hsub (ae_iff.mp hcdZo)
    exact hpos hzero
  have hcd_atom (m : Fin q) (U : Set X) (hUm : MeasurableSet U) :
      κZ (zm m) U = (q : ℝ≥0∞) * η o (Sm m ∩ U) := by
    rw [hκZ_atom m]
    have hdis := disintegration_map_id (μ := η o) Z.proj Z.measurable_proj
    have heval := congrArg (fun ν : Measure (Z.Z × X) => ν ({zm m} ×ˢ U)) hdis
    have hprodZ : Measurable (fun x : X => (Z.proj x, x)) := Z.measurable_proj.prodMk measurable_id
    rw [Measure.map_apply hprodZ ((measurableSet_singleton _).prod hUm)] at heval
    have hpre : (fun x : X => (Z.proj x, x)) ⁻¹' ({zm m} ×ˢ U) = Sm m ∩ U := rfl
    rw [hpre] at heval
    rw [Measure.compProd_apply ((measurableSet_singleton _).prod hUm)] at heval
    have hlint : (∫⁻ z, condDistrib id Z.proj (η o) z (Prod.mk z ⁻¹' ({zm m} ×ˢ U)) ∂((η o).map Z.proj)) =
        ((η o).map Z.proj) {zm m} * condDistrib id Z.proj (η o) (zm m) U := by
      have hfn : (fun z => condDistrib id Z.proj (η o) z (Prod.mk z ⁻¹' ({zm m} ×ˢ U))) =
          ({zm m} : Set Z.Z).indicator (fun _ => condDistrib id Z.proj (η o) (zm m) U) := by
        ext z
        by_cases hz : z = zm m
        · rw [hz]
          have h1 : Prod.mk (zm m) ⁻¹' ({zm m} ×ˢ U) = U := by ext x; simp
          simp [h1]
        · have h1 : Prod.mk z ⁻¹' ({zm m} ×ˢ U) = ∅ := by ext x; simp [hz]
          simp [hz, h1]
      rw [hfn, lintegral_indicator (measurableSet_singleton _), setLIntegral_const, mul_comm]
    rw [hlint, Measure.map_apply Z.measurable_proj (measurableSet_singleton _)] at heval
    change (η o (Sm m)) * condDistrib id Z.proj (η o) (zm m) U = η o (Sm m ∩ U) at heval
    rw [hatom_meas m] at heval
    have hq_ne0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hq_netop : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
    calc
      condDistrib id Z.proj (η o) (zm m) U
          = (q : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * condDistrib id Z.proj (η o) (zm m) U) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hq_ne0 hq_netop, one_mul]
      _ = (q : ℝ≥0∞) * η o (Sm m ∩ U) := by rw [heval]
  -- Define the measure decomposition αm, βm
  let αm : Fin q → Measure (W i).Y := fun m => ((η o).restrict (Sm m)).map (W i).proj
  let βm : Fin q → Measure (W j).Y := fun m => ((η o).restrict (Sm m)).map (W j).proj
  have hα_sum : Measure.sum αm = (ρ o).map ((W i).proj ∘ A) := by
    rw [← Measure.map_map (W i).measurable_proj hA, hmapAo]
    ext E hEm
    rw [Measure.sum_apply _ hEm, Measure.map_apply (W i).measurable_proj hEm]
    have hterms (m : Fin q) : αm m E = η o ((W i).proj ⁻¹' E ∩ Sm m) := by
      dsimp only [αm]
      rw [Measure.map_apply (W i).measurable_proj hEm, Measure.restrict_apply ((W i).measurable_proj hEm)]
    simp_rw [hterms]
    rw [tsum_fintype, ← measure_biUnion_finset
      (fun m₁ _ m₂ _ hne => (hSm_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun m _ => ((W i).measurable_proj hEm).inter (hSm_m m))]
    apply measure_congr
    filter_upwards [horbit_ae] with x ⟨m, hm⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨m, h, hm⟩⟩
  have hβ_sum : Measure.sum βm = (ρ o).map ((W j).proj ∘ B) := by
    rw [← Measure.map_map (W j).measurable_proj hB, hmapBo]
    ext F hFm
    rw [Measure.sum_apply _ hFm, Measure.map_apply (W j).measurable_proj hFm]
    have hterms (m : Fin q) : βm m F = η o ((W j).proj ⁻¹' F ∩ Sm m) := by
      dsimp only [βm]
      rw [Measure.map_apply (W j).measurable_proj hFm, Measure.restrict_apply ((W j).measurable_proj hFm)]
    simp_rw [hterms]
    rw [tsum_fintype, ← measure_biUnion_finset
      (fun m₁ _ m₂ _ hne => (hSm_disj hne).mono Set.inter_subset_right Set.inter_subset_right)
      (fun m _ => ((W j).measurable_proj hFm).inter (hSm_m m))]
    apply measure_congr
    filter_upwards [horbit_ae] with x ⟨m, hm⟩
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨m, h, hm⟩⟩
  let μ_diag : Measure ((W i).Y × (W j).Y) := (q : ℝ≥0∞) • Measure.sum (fun m : Fin q => (αm m).prod (βm m))
  have hmeq : (ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω))) = μ_diag := by
    have hprob_ab : IsProbabilityMeasure ((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))) :=
      (Measure.isProbabilityMeasure_map_iff
        (((W i).measurable_proj.comp hA).prodMk ((W j).measurable_proj.comp hB)).aemeasurable).mpr inferInstance
    have hrect_eq (Ei : PYi) (Ej : PYj) :
        ((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))) (Ei.1 ×ˢ Ej.1) =
          μ_diag (Ei.1 ×ˢ Ej.1) := by
      have hEim : MeasurableSet Ei.1 := hPYim Ei.1 Ei.2
      have hEjm : MeasurableSet Ej.1 := hPYjm Ej.1 Ej.2
      rw [hrecto Ei Ej]
      -- Compute the integral over η o as a finite sum over the q atoms Sm m
      let gX : X → ℝ := fun x =>
        (∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ (Z.proj x))) *
        (∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ (Z.proj x)))
      have hgX_val (m : Fin q) (x : X) (hx : x ∈ Sm m) :
          gX x = (q : ℝ) * (αm m Ei.1).toReal * ((q : ℝ) * (βm m Ej.1).toReal) := by
        have hzx : Z.proj x = zm m := hx
        dsimp only [gX]
        rw [hzx]
        have h1 : (∫ y, Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y) ∂(κZ (zm m))) =
            (q : ℝ) * (αm m Ei.1).toReal := by
          have heq : (fun y => Ei.1.indicator (fun _ => (1 : ℝ)) ((W i).proj y)) =
              ((W i).proj ⁻¹' Ei.1).indicator (1 : X → ℝ) := by
            ext y; by_cases h : (W i).proj y ∈ Ei.1 <;> simp [h]
          rw [heq, integral_indicator_one ((W i).measurable_proj hEim)]
          change (κZ (zm m) ((W i).proj ⁻¹' Ei.1)).toReal = _
          rw [hcd_atom m _ ((W i).measurable_proj hEim), ENNReal.toReal_mul, ENNReal.toReal_natCast]
          dsimp only [αm]
          rw [Measure.map_apply (W i).measurable_proj hEim,
            Measure.restrict_apply ((W i).measurable_proj hEim), Set.inter_comm]
        have h2 : (∫ y, Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y) ∂(κZ (zm m))) =
            (q : ℝ) * (βm m Ej.1).toReal := by
          have heq : (fun y => Ej.1.indicator (fun _ => (1 : ℝ)) ((W j).proj y)) =
              ((W j).proj ⁻¹' Ej.1).indicator (1 : X → ℝ) := by
            ext y; by_cases h : (W j).proj y ∈ Ej.1 <;> simp [h]
          rw [heq, integral_indicator_one ((W j).measurable_proj hEjm)]
          change (κZ (zm m) ((W j).proj ⁻¹' Ej.1)).toReal = _
          rw [hcd_atom m _ ((W j).measurable_proj hEjm), ENNReal.toReal_mul, ENNReal.toReal_natCast]
          dsimp only [βm]
          rw [Measure.map_apply (W j).measurable_proj hEjm,
            Measure.restrict_apply ((W j).measurable_proj hEjm), Set.inter_comm]
        rw [h1, h2]
      have hgX_sum : (∫ x, gX x ∂(η o)) =
          (q : ℝ) * ∑ m : Fin q, (αm m Ei.1).toReal * (βm m Ej.1).toReal := by
        have hae_sum : gX =ᵐ[η o] fun x =>
            ∑ m : Fin q, (Sm m).indicator (fun _ => (q : ℝ) * (αm m Ei.1).toReal * ((q : ℝ) * (βm m Ej.1).toReal)) x := by
          filter_upwards [horbit_ae] with x ⟨m, hm⟩
          rw [Finset.sum_eq_single m]
          · rw [Set.indicator_of_mem hm, hgX_val m x hm]
          · intro m' _ hm'
            have hnot : x ∉ Sm m' := Set.disjoint_left.mp (hSm_disj hm'.symm) hm
            simp [hnot]
          · intro hnot; exact (hnot (Finset.mem_univ m)).elim
        rw [integral_congr_ae hae_sum, integral_finsetSum _ fun m _ =>
          (integrable_const _).indicator (hSm_m m)]
        have hterm (m : Fin q) :
            (∫ x, (Sm m).indicator (fun _ => (q : ℝ) * (αm m Ei.1).toReal * ((q : ℝ) * (βm m Ej.1).toReal)) x ∂(η o)) =
            (q : ℝ) * ((αm m Ei.1).toReal * (βm m Ej.1).toReal) := by
          rw [integral_indicator (hSm_m m), setIntegral_const, smul_eq_mul]
          change (η o (Sm m)).toReal * ((q : ℝ) * (αm m Ei.1).toReal * ((q : ℝ) * (βm m Ej.1).toReal)) = _
          rw [hatom_meas m, ENNReal.toReal_inv, ENNReal.toReal_natCast]
          have hq_ne : (q : ℝ) ≠ 0 := by positivity
          field_simp [hq_ne]
        simp_rw [hterm, Finset.mul_sum]
      rw [hgX_sum]
      dsimp only [μ_diag]
      rw [smul_apply, Measure.sum_apply _ (hEim.prod hEjm), smul_eq_mul, tsum_fintype]
      have hprod_term (m : Fin q) : ((αm m).prod (βm m)) (Ei.1 ×ˢ Ej.1) = αm m Ei.1 * βm m Ej.1 :=
        Measure.prod_prod _ _
      simp_rw [hprod_term]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg q), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun m _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have hα_fin : αm m Ei.1 ≠ ⊤ := measure_ne_top _ _
      have hβ_fin : βm m Ej.1 ≠ ⊤ := measure_ne_top _ _
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hα_fin, ENNReal.ofReal_toReal hβ_fin]
    -- Lift rectangle equality from PYi × PYj to all measurable rectangles, then Measure.ext_prod
    apply Measure.ext_prod
    intro E F hEm hFm
    have hfixE : ∀ E' ∈ PYi, ∀ F' : Set (W j).Y, MeasurableSet F' →
        ((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))) (E' ×ˢ F') = μ_diag (E' ×ˢ F') := by
      intro E' hE'
      let ν₁ : Measure (W j).Y := (((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))).restrict (E' ×ˢ Set.univ)).map Prod.snd
      let ν₂ : Measure (W j).Y := (μ_diag.restrict (E' ×ˢ Set.univ)).map Prod.snd
      have heq_ν : ν₁ = ν₂ := by
        apply Measure.ext_of_generateFrom_of_iUnion PYj (fun _ => Set.univ) hPYjgen
          (piClosure_isPiSystem bYj) (Set.iUnion_const Set.univ) (fun _ => univ_mem_piClosure bYj)
          (fun _ => measure_ne_top _ _)
        intro F' hF'
        have hF'm : MeasurableSet F' := hPYjm F' hF'
        simp only [ν₁, ν₂, Measure.map_apply measurable_snd hF'm,
          Measure.restrict_apply (measurable_snd hF'm)]
        have hinter : (Prod.snd ⁻¹' F') ∩ (E' ×ˢ Set.univ) = E' ×ˢ F' := by
          ext ⟨a, b⟩; simp [and_comm]
        rw [hinter]
        exact hrect_eq ⟨E', hE'⟩ ⟨F', hF'⟩
      intro F' hF'
      have h := congrArg (fun m : Measure (W j).Y => m F') heq_ν
      simp only [ν₁, ν₂, Measure.map_apply measurable_snd hF',
        Measure.restrict_apply (measurable_snd hF')] at h
      have hinter : (Prod.snd ⁻¹' F') ∩ (E' ×ˢ Set.univ) = E' ×ˢ F' := by
        ext ⟨a, b⟩; simp [and_comm]
      rwa [hinter] at h
    let ν₁ : Measure (W i).Y := (((ρ o).map (fun ω => ((W i).proj (A ω), (W j).proj (B ω)))).restrict (Set.univ ×ˢ F)).map Prod.fst
    let ν₂ : Measure (W i).Y := (μ_diag.restrict (Set.univ ×ˢ F)).map Prod.fst
    have heq_ν : ν₁ = ν₂ := by
      apply Measure.ext_of_generateFrom_of_iUnion PYi (fun _ => Set.univ) hPYigen
        (piClosure_isPiSystem bYi) (Set.iUnion_const Set.univ) (fun _ => univ_mem_piClosure bYi)
        (fun _ => measure_ne_top _ _)
      intro E' hE'
      have hE'm : MeasurableSet E' := hPYim E' hE'
      simp only [ν₁, ν₂, Measure.map_apply measurable_fst hE'm,
        Measure.restrict_apply (measurable_fst hE'm)]
      have hinter : (Prod.fst ⁻¹' E') ∩ (Set.univ ×ˢ F) = E' ×ˢ F := by
        ext ⟨a, b⟩; simp
      rw [hinter]
      exact hfixE E' hE' F hFm
    have h := congrArg (fun m : Measure (W i).Y => m E) heq_ν
    simp only [ν₁, ν₂, Measure.map_apply measurable_fst hEm,
      Measure.restrict_apply (measurable_fst hEm)] at h
    have hinter : (Prod.fst ⁻¹' E) ∩ (Set.univ ×ˢ F) = E ×ˢ F := by
      ext ⟨a, b⟩; simp
    rwa [hinter] at h
  refine ⟨(q : ℝ), Nat.cast_nonneg q, fun s hs => ?_⟩
  rw [hmeq, ENNReal.ofReal_natCast, ← hα_sum, ← hβ_sum]
  dsimp only [μ_diag]
  rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hs, tsum_fintype]
  have hprod_sum : ((Measure.sum αm).prod (Measure.sum βm)) s =
      ∑ m : Fin q, ∑ n : Fin q, ((αm m).prod (βm n)) s := by
    have h1 : (Measure.sum αm).prod (Measure.sum βm) =
        Measure.sum fun m : Fin q => Measure.sum fun n : Fin q => (αm m).prod (βm n) := by
      apply Measure.ext_prod
      intro E F hEm hFm
      rw [Measure.prod_prod, Measure.sum_apply _ hEm, Measure.sum_apply _ hFm,
        Measure.sum_apply _ (hEm.prod hFm), tsum_fintype, tsum_fintype, tsum_fintype]
      simp_rw [Measure.sum_apply _ (hEm.prod hFm), tsum_fintype, Measure.prod_prod,
        Finset.sum_mul, Finset.mul_sum]
    rw [h1, Measure.sum_apply _ hs, tsum_fintype]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Measure.sum_apply _ hs, tsum_fintype]
  rw [hprod_sum]
  gcongr
  exact Finset.single_le_sum (f := fun n : Fin q => ((αm _).prod (βm n)) s)
    (fun _ _ => zero_le) (Finset.mem_univ _)

/-! ### Relative weak mixing and sublinear word approximation on periodic fibers -/

private lemma relIndepSquare_isProb
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (η : Measure X) [IsProbabilityMeasure η] (π : X → Y) (hπ : Measurable π) :
    IsProbabilityMeasure (relIndepSquare η π) := by
  unfold relIndepSquare
  have : IsProbabilityMeasure (η.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  infer_instance

private lemma relIndepSquare_measurePreserving
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (η : Measure X) [IsProbabilityMeasure η]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S η η)
    (π : X → Y) (T : Y ≃ᵐ Y) (hπ : Measurable π) (hsemi : ∀ x, π (S x) = T (π x)) :
    MeasurePreserving (Prod.map S S) (relIndepSquare η π) (relIndepSquare η π) := by
  have hT_mp : MeasurePreserving T (η.map π) (η.map π) := by
    refine ⟨T.measurable, ?_⟩
    rw [Measure.map_map T.measurable hπ]
    have hcomp : T ∘ π = π ∘ S := funext fun x => (hsemi x).symm
    rw [hcomp, ← Measure.map_map hπ S.measurable, hS.map_eq]
  let κ := condDistrib id π η
  let κ' : Kernel Y X := (κ.map S).comap T.symm T.symm.measurable
  have hκ_inv : ∀ᵐ w ∂(η.map π), κ w = (κ (T.symm w)).map S := by
    have hcomp : η.map (fun x => (π x, x)) = (η.map π) ⊗ₘ κ' := by
      ext V hV
      rw [Measure.compProd_apply hV]
      have hterm (w : Y) :
          κ' w (Prod.mk w ⁻¹' V) = κ (T.symm w) (S ⁻¹' (Prod.mk w ⁻¹' V)) := by
        dsimp only [κ']
        rw [Kernel.comap_apply, Kernel.map_apply _ S.measurable,
          Measure.map_apply S.measurable (measurable_prodMk_left hV)]
      simp_rw [hterm]
      have hmeas_g : Measurable (fun w : Y => κ (T.symm w) (S ⁻¹' (Prod.mk w ⁻¹' V))) := by
        have h1 : Measurable (fun w : Y => κ' w (Prod.mk w ⁻¹' V)) :=
          Kernel.measurable_kernel_prodMk_left hV
        simpa only [hterm] using h1
      have hT_lint : (∫⁻ w, κ (T.symm w) (S ⁻¹' (Prod.mk w ⁻¹' V)) ∂(η.map π)) =
          ∫⁻ w, κ w (S ⁻¹' (Prod.mk (T w) ⁻¹' V)) ∂(η.map π) := by
        conv_lhs => rw [← hT_mp.map_eq]
        rw [lintegral_map hmeas_g T.measurable]
        refine lintegral_congr fun w => ?_
        simp
      rw [hT_lint]
      have hpre_eq (w : Y) : S ⁻¹' (Prod.mk (T w) ⁻¹' V) =
          Prod.mk w ⁻¹' ((Prod.map T S) ⁻¹' V) := by
        ext x; simp
      simp_rw [hpre_eq]
      have hprod_π : Measurable (fun x : X => (π x, x)) := hπ.prodMk measurable_id
      rw [← Measure.compProd_apply ((T.measurable.prodMap S.measurable) hV),
        disintegration_map_id π hπ,
        Measure.map_apply hprod_π ((T.measurable.prodMap S.measurable) hV),
        Measure.map_apply hprod_π hV]
      have hpre2 : (fun x => (π x, x)) ⁻¹' ((Prod.map T S) ⁻¹' V) =
          S ⁻¹' ((fun x => (π x, x)) ⁻¹' V) := by
        ext x; simp [hsemi x]
      rw [hpre2, hS.measure_preimage (hprod_π hV).nullMeasurableSet]
    have hae := (condDistrib_ae_eq_iff_measure_eq_compProd hπ.aemeasurable
      measurable_id.aemeasurable κ').mpr hcomp
    filter_upwards [hae] with w hw
    simpa [κ', Kernel.comap_apply, Kernel.map_apply _ S.measurable] using hw
  have hκ_shift : ∀ᵐ w ∂(η.map π), (κ w).map S = κ (T w) := by
    filter_upwards [hT_mp.quasiMeasurePreserving.ae hκ_inv] with w hw
    simpa using hw.symm
  refine ⟨S.measurable.prodMap S.measurable, ?_⟩
  ext U hU
  rw [Measure.map_apply (S.measurable.prodMap S.measurable) hU]
  unfold relIndepSquare
  rw [Measure.bind_apply ((S.measurable.prodMap S.measurable) hU) (Kernel.aemeasurable _),
    Measure.bind_apply hU (Kernel.aemeasurable _)]
  have h1 : (∫⁻ w, (κ.prod κ) w ((Prod.map S S) ⁻¹' U) ∂(η.map π)) =
      ∫⁻ w, (κ.prod κ) (T w) U ∂(η.map π) := by
    apply lintegral_congr_ae
    filter_upwards [hκ_shift] with w hw
    rw [Kernel.prod_apply, Kernel.prod_apply,
      ← Measure.map_apply (S.measurable.prodMap S.measurable) hU,
      ← Measure.map_prod_map _ _ S.measurable S.measurable, hw]
  rw [h1, ← lintegral_map (Kernel.measurable_coe _ hU) T.measurable, hT_mp.map_eq]

private lemma relIndepSquare_congr_kernel
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (η : Measure X) [IsProbabilityMeasure η]
    (π : X → Y) (_hπ : Measurable π)
    (κ : Kernel Y X) [IsMarkovKernel κ]
    (hκ : condDistrib id π η =ᵐ[η.map π] κ) :
    relIndepSquare η π = (κ.prod κ) ∘ₘ (η.map π) := by
  unfold relIndepSquare
  ext U hU
  rw [Measure.bind_apply hU (Kernel.aemeasurable _), Measure.bind_apply hU (Kernel.aemeasurable _)]
  apply lintegral_congr_ae
  filter_upwards [hκ] with w hw
  rw [Kernel.prod_apply, Kernel.prod_apply, hw]

private lemma summable_ae_tendsto_zero
    {Z : Type} [MeasurableSpace Z] {θ : Measure Z} [IsProbabilityMeasure θ]
    (f : ℕ → Z → ℝ) (hfm : ∀ n, Measurable (f n)) (hfnn : ∀ n o, 0 ≤ f n o)
    (hbound : ∀ n, (∫ o, f n o ∂θ) ≤ (1 / 2 : ℝ) ^ n)
    (hfint : ∀ n, Integrable (f n) θ) :
    ∀ᵐ o ∂θ, Tendsto (fun n => f n o) atTop (𝓝 0) := by
  have hlint_le (n : ℕ) : (∫⁻ o, ENNReal.ofReal (f n o) ∂θ) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfint n) (Eventually.of_forall (hfnn n))]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have htsum_lt : (∫⁻ o, ∑' n : ℕ, ENNReal.ofReal (f n o) ∂θ) < ⊤ := by
    rw [lintegral_tsum fun n => (hfm n).ennreal_ofReal.aemeasurable]
    have hle : (∑' n : ℕ, ∫⁻ o, ENNReal.ofReal (f n o) ∂θ) ≤
        ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := tsum_le_tsum hlint_le
    refine lt_of_le_of_lt hle ?_
    have hsum : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have htsum_m : Measurable (fun o => ∑' n : ℕ, ENNReal.ofReal (f n o)) := by
    have heq : (fun o => ∑' n : ℕ, ENNReal.ofReal (f n o)) =
        fun o => ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (f n o) := by
      ext o; exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => (hfm n).ennreal_ofReal
  have hfin : ∀ᵐ o ∂θ, (∑' n : ℕ, ENNReal.ofReal (f n o)) ≠ ⊤ :=
    (ae_lt_top htsum_m htsum_lt.ne).mono fun _ h => h.ne
  filter_upwards [hfin] with o ho
  have hsum_r : Summable (fun n => f n o) := by
    have h1 := ENNReal.tsum_coe_ne_top_iff_summable (f := fun n => Real.toNNReal (f n o))
    have h2 : (∑' n : ℕ, (Real.toNNReal (f n o) : ℝ≥0∞)) ≠ ⊤ := by
      simpa only [ENNReal.ofReal] using ho
    have h3 : Summable (fun n => Real.toNNReal (f n o)) := h1.mp h2
    have h4 : Summable (fun n => (Real.toNNReal (f n o) : ℝ)) := NNReal.summable_coe.mpr h3
    refine h4.congr fun n => ?_
    exact Real.coe_toNNReal (f n o) (hfnn n o)
  exact hsum_r.tendsto_atTop_zero

private lemma ae_relWeakMixing_of_disint
    {X Y Z : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [mY : MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (T : Y ≃ᵐ Y) (hπ : Measurable π) (hsemi : ∀ x, π (S x) = T (π x))
    (hmix : IsRelWeakMixing μ S π)
    (ψ : X → Z) (hψ : Measurable ψ)
    (hψ_S : ∀ᵐ x ∂μ, ψ (S x) = ψ x)
    (q : Y → Z) (hq : Measurable q) (hfac : ∀ᵐ x ∂μ, ψ x = q (π x)) :
    ∀ᵐ o ∂(μ.map ψ), IsRelWeakMixing (condDistrib id ψ μ o) S π := by
  let θ := μ.map ψ
  let η := condDistrib id ψ μ
  let κ := condDistrib id π μ
  have hprobθ : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
  have hS_ae := ae_mp_of_ae_inv (ν := μ) S hS ψ hψ hψ_S
  have hcd_ae := ae_condDistrib_eq_of_factor π hπ ψ hψ q hq hfac
  let σ : Measure (X × X) := relIndepSquare μ π
  have hprobσ : IsProbabilityMeasure σ := relIndepSquare_isProb μ π hπ
  have hmpσ : MeasurePreserving (Prod.map S S) σ σ :=
    relIndepSquare_measurePreserving μ S hS π T hπ hsemi
  let mBase : SubSigmaAlgebra (X × X) := SubSigmaAlgebra.comap (fun p : X × X => π p.1) (hπ.comp measurable_fst)
  -- Disintegration of σ over θ
  have hint_disint (F : X × X → ℝ) (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ p, ‖F p‖ ≤ C) :
      (∫ o, ∫ p, F p ∂((κ.prod κ) ∘ₘ ((η o).map π)) ∂θ) = ∫ p, F p ∂σ := by
    obtain ⟨C, hC⟩ := hFb
    let gY : Y → ℝ := fun w => ∫ p, F p ∂((κ.prod κ) w)
    have hgY_m : Measurable gY := hFm.stronglyMeasurable.integral_kernel.measurable
    have hgY_b (w : Y) : ‖gY w‖ ≤ max 0 C := by
      have hb := norm_integral_le_of_norm_le_const (μ := (κ.prod κ) w) (C := max 0 C) (f := F)
        (Eventually.of_forall fun p => (hC p).trans (le_max_right _ _))
      simpa using hb
    have hF_int (ν : Measure (X × X)) [IsProbabilityMeasure ν] : Integrable F ν :=
      (integrable_const (max 0 C)).mono' hFm.aestronglyMeasurable
        (Eventually.of_forall fun p => (hC p).trans (le_max_right _ _))
    have hbind_eq (νY : Measure Y) [IsProbabilityMeasure νY] :
        (∫ p, F p ∂((κ.prod κ) ∘ₘ νY)) = ∫ w, gY w ∂νY := by
      have hcomp_int : Integrable (fun z : Y × (X × X) => F z.2) (νY ⊗ₘ (κ.prod κ)) :=
        (integrable_const (max 0 C)).mono' (hFm.comp measurable_snd).aestronglyMeasurable
          (Eventually.of_forall fun z => (hC z.2).trans (le_max_right _ _))
      have hsnd : (νY ⊗ₘ (κ.prod κ)).map Prod.snd = (κ.prod κ) ∘ₘ νY :=
        Measure.snd_compProd νY (κ.prod κ)
      rw [← hsnd, integral_map measurable_snd.aemeasurable hFm.aestronglyMeasurable,
        Measure.integral_compProd hcomp_int]
    have hprob_o (o : Z) : IsProbabilityMeasure ((η o).map π) :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
    have hprob_π : IsProbabilityMeasure (μ.map π) :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
    have hstep (o : Z) : (∫ p, F p ∂((κ.prod κ) ∘ₘ ((η o).map π))) = ∫ x, gY (π x) ∂(η o) := by
      rw [hbind_eq ((η o).map π), integral_map hπ.aemeasurable hgY_m.aestronglyMeasurable]
    simp_rw [hstep]
    have hGm : Measurable (fun z : Z × X => gY (π z.2)) := (hgY_m.comp hπ).comp measurable_snd
    have hGi : Integrable (fun x => gY (π x)) μ :=
      (integrable_const (max 0 C)).mono' (hgY_m.comp hπ).aestronglyMeasurable
        (Eventually.of_forall fun x => hgY_b (π x))
    rw [integral_on_fibers ψ hψ _ hGm.aestronglyMeasurable hGi,
      ← integral_map hπ.aemeasurable hgY_m.aestronglyMeasurable]
    exact (hbind_eq (μ.map π)).symm
  -- Countable π-system on X
  obtain ⟨bX, hbXc, hbXgen⟩ :=
    (inferInstance : MeasurableSpace.CountablyGenerated X).isCountablyGenerated
  let PX := piClosure bX
  have hPXc : PX.Countable := piClosure_countable hbXc
  have hPXgen : mX = MeasurableSpace.generateFrom PX :=
    hbXgen.trans (generateFrom_piClosure bX).symm
  have hPXm : ∀ E ∈ PX, MeasurableSet E := fun E hE =>
    hPXgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hE
  have : Countable PX := hPXc.to_subtype
  -- For each pair (E1, E2) ∈ PX × PX, von Neumann MET on σ gives a base-measurable limit G
  have hpair_base : ∀ (E₁ E₂ : PX), ∃ (G : X × X → ℂ) (Nseq : ℕ → ℕ),
      Measurable[mBase.ms] G ∧ (∃ CG : ℝ, ∀ p, ‖G p‖ ≤ CG) ∧
      (∀ r : ℕ, r + 1 ≤ Nseq r) ∧
      ∀ᵐ o ∂θ, Tendsto (fun r =>
        ∫ p : X × X,
          ‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r),
              (E₁.1 ×ˢ E₂.1).indicator (fun _ => (1 : ℂ)) (S^[m] p.1, S^[m] p.2)) - G p‖ ^ 2
          ∂((κ.prod κ) ∘ₘ ((η o).map π))) atTop (𝓝 0) := by
    intro E₁ E₂
    have hE₁m : MeasurableSet E₁.1 := hPXm E₁.1 E₁.2
    have hE₂m : MeasurableSet E₂.1 := hPXm E₂.1 E₂.2
    let hfun : X × X → ℂ := (E₁.1 ×ˢ E₂.1).indicator (fun _ => 1)
    have hhfun_bm : IsBoundedMeasurable hfun :=
      ⟨measurable_const.indicator (hE₁m.prod hE₂m), 1, fun p => by
        by_cases h : p ∈ E₁.1 ×ˢ E₂.1 <;> simp [hfun, h]⟩
    let Vσ : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ :=
      (Lp.compMeasurePreservingₗ ℂ (Prod.map S S) hmpσ).mkContinuous 1 fun u => by
        rw [one_mul]; exact (Lp.norm_compMeasurePreserving u hmpσ).le
    have hVσ_norm : ‖Vσ‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    let hLp : Lp ℂ 2 σ := hhfun_bm.memLp_two.toLp hfun
    let Pinv : Lp ℂ 2 σ := ((Vσ.eqLocus (1 : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ)).orthogonalProjectionOnto hLp : Lp ℂ 2 σ)
    have hMET := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection Vσ hVσ_norm hLp
    have hPinv_fix : Vσ Pinv = Pinv := by
      exact ((Vσ.eqLocus (1 : Lp ℂ 2 σ →L[ℂ] Lp ℂ 2 σ)).orthogonalProjectionOnto hLp).2
    have hPinv_inv : ∀ᵐ p ∂σ, Pinv (S p.1, S p.2) = Pinv p := by
      have h1 := Lp.coeFn_compMeasurePreserving Pinv hmpσ
      have h2 : (Vσ Pinv : X × X → ℂ) =ᵐ[σ] Pinv := by rw [hPinv_fix]
      filter_upwards [h1, h2] with p hp1 hp2
      exact hp1.symm.trans hp2
    have hPinv_base : Pinv ∈ lpMeas ℂ ℂ mBase.ms 2 σ := hmix Pinv hPinv_inv
    have hPinv_sm : AEStronglyMeasurable[mBase.ms] (Pinv : X × X → ℂ) σ :=
      mem_lpMeas_iff_aestronglyMeasurable.mp hPinv_base
    let G0 : X × X → ℂ := hPinv_sm.mk (Pinv : X × X → ℂ)
    have hG0_m : Measurable[mBase.ms] G0 := hPinv_sm.stronglyMeasurable_mk.measurable
    have hG0_ae : (Pinv : X × X → ℂ) =ᵐ[σ] G0 := hPinv_sm.ae_eq_mk
    let clip : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then z else z / (‖z‖ : ℂ)
    have hclip_m : Measurable clip := by
      refine Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
        measurable_id (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))
    have hclip_b (z : ℂ) : ‖clip z‖ ≤ 1 := by
      dsimp only [clip]
      split_ifs with hz
      · exact hz
      · have hpos : 0 < ‖z‖ := lt_trans zero_lt_one (not_le.mp hz)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
    let G : X × X → ℂ := clip ∘ G0
    have hG_m : Measurable[mBase.ms] G := hclip_m.comp hG0_m
    have hG_b : ∃ CG : ℝ, ∀ p, ‖G p‖ ≤ CG := ⟨1, fun p => hclip_b (G0 p)⟩
    -- Prove A_N hfun → G in L²(σ), wait: first prove ‖Pinv p‖ ≤ 1 a.e. so G =ᵐ[σ] Pinv!
    have hBirk_ae (N : ℕ) : ((birkhoffAverage ℂ Vσ _root_.id N hLp : Lp ℂ 2 σ) : X × X → ℂ) =ᵐ[σ]
        fun p => (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2) := by
      unfold birkhoffAverage
      have hiter : ∀ m : ℕ, ((Vσ^[m] hLp : Lp ℂ 2 σ) : X × X → ℂ) =ᵐ[σ]
          fun p => hfun (S^[m] p.1, S^[m] p.2) := by
        intro m
        induction m with
        | zero => exact hhfun_bm.memLp_two.coeFn_toLp
        | succ m ih =>
            rw [Function.iterate_succ_apply']
            have h1 := Lp.coeFn_compMeasurePreserving (Vσ^[m] hLp) hmpσ
            have h2 := hmpσ.quasiMeasurePreserving.ae ih
            filter_upwards [h1, h2] with p hp1 hp2
            change (Lp.compMeasurePreserving (Prod.map S S) hmpσ (Vσ^[m] hLp)) p =
              hfun (S^[m + 1] p.1, S^[m + 1] p.2)
            rw [hp1]
            change (Vσ^[m] hLp) (Prod.map S S p) = _
            rw [hp2, Prod.map_fst, Prod.map_snd, Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hsum : ((∑ m ∈ Finset.range N, Vσ^[m] hLp : Lp ℂ 2 σ) : X × X → ℂ) =ᵐ[σ]
          fun p => ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2) := by
        induction N with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 σ
        | succ N ih =>
            rw [Finset.sum_range_succ]
            filter_upwards [Lp.coeFn_add (∑ m ∈ Finset.range N, Vσ^[m] hLp) (Vσ^[N] hLp),
              ih, hiter N] with p h1 h2 h3
            rw [h1, Pi.add_apply, h2, h3, Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_smul ((N : ℂ)⁻¹) (∑ m ∈ Finset.range N, Vσ^[m] hLp), hsum] with p h1 h2
      change (((N : ℂ)⁻¹ • ∑ m ∈ Finset.range N, Vσ^[m] hLp : Lp ℂ 2 σ) p) = _
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have hPinv_le1 : ∀ᵐ p ∂σ, ‖Pinv p‖ ≤ 1 := by
      -- Since ‖birkhoffAverage ... N - Pinv‖_{L²} → 0, ∫_{‖Pinv‖ > 1} (‖Pinv‖ - 1)^2 = 0
      have hnorm_sq : Tendsto (fun N : ℕ => ∫ p, ‖((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
            hfun (S^[m] p.1, S^[m] p.2)) - Pinv p‖ ^ 2 ∂σ) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => ‖(birkhoffAverage ℂ Vσ _root_.id N hLp : Lp ℂ 2 σ) - Pinv‖ ^ 2) atTop (𝓝 0) := by
          have := (tendsto_iff_norm_sub_tendsto_zero.mp hMET).pow 2
          simpa only [zero_pow (by norm_num : 2 ≠ 0)] using this
        refine h1.congr fun N => ?_
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (birkhoffAverage ℂ Vσ _root_.id N hLp) Pinv, hBirk_ae N] with p hsub hb
        rw [hsub, Pi.sub_apply, hb]
      have hge (N : ℕ) : (∫ p, (max 0 (‖Pinv p‖ - 1)) ^ 2 ∂σ) ≤
          ∫ p, ‖((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2)) - Pinv p‖ ^ 2 ∂σ := by
        have hi1 : Integrable (fun p => (max 0 (‖Pinv p‖ - 1)) ^ 2) σ := by
          have hintP : Integrable (fun p => ‖Pinv p‖ ^ 2) σ :=
            (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Pinv)).mp (Lp.memLp Pinv)
          refine hintP.mono' ((measurable_const.sup
            (((Lp.stronglyMeasurable Pinv).norm.sub stronglyMeasurable_const).measurable)).pow_const 2).aestronglyMeasurable ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hle : max 0 (‖Pinv p‖ - 1) ≤ ‖Pinv p‖ := max_le (norm_nonneg _) (by linarith)
          exact pow_le_pow_left₀ (le_max_left _ _) hle 2
        have hi2 : Integrable (fun p => ‖((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N,
            hfun (S^[m] p.1, S^[m] p.2)) - Pinv p‖ ^ 2) σ := by
          have hdiff := Lp.memLp ((birkhoffAverage ℂ Vσ _root_.id N hLp : Lp ℂ 2 σ) - Pinv)
          have hae : (((birkhoffAverage ℂ Vσ _root_.id N hLp : Lp ℂ 2 σ) - Pinv : Lp ℂ 2 σ) : X × X → ℂ) =ᵐ[σ]
              fun p => ((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2)) - Pinv p := by
            filter_upwards [Lp.coeFn_sub (birkhoffAverage ℂ Vσ _root_.id N hLp) Pinv, hBirk_ae N] with p h1 h2
            rw [h1, Pi.sub_apply, h2]
          exact (memLp_two_iff_integrable_sq_norm (hdiff.ae_eq hae).aestronglyMeasurable).mp (hdiff.ae_eq hae)
        apply integral_mono hi1 hi2
        intro p
        have hAb : ‖(N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2)‖ ≤ 1 := by
          by_cases hN : N = 0
          · subst hN; simp
          · rw [norm_mul, norm_inv, Complex.norm_natCast]
            have hsum : ‖∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2)‖ ≤ (N : ℝ) := by
              calc
                _ ≤ ∑ m ∈ Finset.range N, ‖hfun (S^[m] p.1, S^[m] p.2)‖ := norm_sum_le _ _
                _ ≤ ∑ _m ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                    by_cases h : (S^[m] p.1, S^[m] p.2) ∈ E₁.1 ×ˢ E₂.1 <;> simp [hfun, h]
                _ = (N : ℝ) := by simp
            have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
            rw [inv_mul_le_iff₀ hNpos, mul_one]
            exact hsum
        have htri : max 0 (‖Pinv p‖ - 1) ≤
            ‖((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2)) - Pinv p‖ := by
          refine max_le (norm_nonneg _) ?_
          have h1 := norm_sub_norm_le (Pinv p) ((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2))
          rw [norm_sub_rev] at h1
          linarith
        exact pow_le_pow_left₀ (le_max_left _ _) htri 2
      have hzero : (∫ p, (max 0 (‖Pinv p‖ - 1)) ^ 2 ∂σ) = 0 :=
        le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_sq hge)
          (integral_nonneg fun _ => sq_nonneg _)
      have hi1 : Integrable (fun p => (max 0 (‖Pinv p‖ - 1)) ^ 2) σ := by
        have hintP : Integrable (fun p => ‖Pinv p‖ ^ 2) σ :=
          (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable Pinv)).mp (Lp.memLp Pinv)
        refine hintP.mono' ((measurable_const.sup
          (((Lp.stronglyMeasurable Pinv).norm.sub stronglyMeasurable_const).measurable)).pow_const 2).aestronglyMeasurable ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (le_max_left _ _) (max_le (norm_nonneg _) (by linarith)) 2
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hi1).mp hzero
      filter_upwards [hae0] with p hp
      have h0 : max 0 (‖Pinv p‖ - 1) = 0 := sq_eq_zero_iff.mp hp
      have h1 : ‖Pinv p‖ - 1 ≤ 0 := le_trans (le_max_right _ _) h0.le
      linarith
    have hG_ae : (Pinv : X × X → ℂ) =ᵐ[σ] G := by
      filter_upwards [hG0_ae, hPinv_le1] with p h1 h2
      dsimp only [G, Function.comp_apply, clip]
      rw [← h1]
      simp only [h2, ↓reduceIte]
    have hconv_σ : Tendsto (fun N : ℕ => ∫ p : X × X,
        ‖((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ^ 2 ∂σ)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ‖(birkhoffAverage ℂ Vσ _root_.id N hLp : Lp ℂ 2 σ) - Pinv‖ ^ 2) atTop (𝓝 0) := by
        have := (tendsto_iff_norm_sub_tendsto_zero.mp hMET).pow 2
        simpa only [zero_pow (by norm_num : 2 ≠ 0)] using this
      refine h1.congr fun N => ?_
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (birkhoffAverage ℂ Vσ _root_.id N hLp) Pinv, hBirk_ae N, hG_ae] with p hsub hb hg
      rw [hsub, Pi.sub_apply, hb, hg]
    -- Choose Nseq r ≥ r + 1 with ∫ ‖A_{Nseq r} - G‖^2 dσ ≤ (1/2)^r
    have hex_N (r : ℕ) : ∃ N : ℕ, r + 1 ≤ N ∧
        (∫ p : X × X, ‖((N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ^ 2 ∂σ) ≤
          (1 / 2 : ℝ) ^ r := by
      have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ r := by positivity
      have hev := (hconv_σ.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop (r + 1))
      obtain ⟨N, hN1, hN2⟩ := hev.exists
      exact ⟨N, hN2, hN1.le⟩
    choose Nseq hNge hNle using hex_N
    have hNpos (r : ℕ) : 0 < Nseq r := Nat.lt_of_lt_of_le (Nat.succ_pos r) (hNge r)
    let errFn : ℕ → Z → ℝ := fun r o =>
      ∫ p : X × X, ‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r),
        hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ^ 2 ∂((κ.prod κ) ∘ₘ ((η o).map π))
    have hGm_full : Measurable G := hG_m.mono mBase.le le_rfl
    have herr_m (r : ℕ) : Measurable (errFn r) := by
      let F : X × X → ℝ := fun p =>
        ‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ^ 2
      have hFm : Measurable F := by
        have hsum : Measurable (fun p : X × X => ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) :=
          Finset.measurable_sum _ fun m _ =>
            hhfun_bm.1.comp ((S.measurable.iterate m).comp measurable_fst |>.prodMk
              ((S.measurable.iterate m).comp measurable_snd))
        exact (((measurable_const.mul hsum).sub hGm_full).norm).pow_const 2
      have hFb (p : X × X) : ‖F p‖ ≤ 4 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖(Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)‖ ≤ 1 := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hs : ‖∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)‖ ≤ (Nseq r : ℝ) := by
            calc
              _ ≤ ∑ m ∈ Finset.range (Nseq r), ‖hfun (S^[m] p.1, S^[m] p.2)‖ := norm_sum_le _ _
              _ ≤ ∑ _m ∈ Finset.range (Nseq r), (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                  by_cases h : (S^[m] p.1, S^[m] p.2) ∈ E₁.1 ×ˢ E₂.1 <;> simp [hfun, h]
              _ = (Nseq r : ℝ) := by simp
          have hNp : (0 : ℝ) < Nseq r := Nat.cast_pos.mpr (hNpos r)
          rw [inv_mul_le_iff₀ hNp, mul_one]; exact hs
        have h2 : ‖G p‖ ≤ 1 := hclip_b (G0 p)
        have h3 : ‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        have := pow_le_pow_left₀ (norm_nonneg _) h3 2
        linarith
      have heq : errFn r = fun o => ∫ x, (∫ p, F p ∂((κ.prod κ) (π x))) ∂(η o) := by
        ext o
        have hprob_o : IsProbabilityMeasure ((η o).map π) :=
          (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
        have hcomp_int : Integrable (fun z : Y × (X × X) => F z.2) (((η o).map π) ⊗ₘ (κ.prod κ)) :=
          (integrable_const (4 : ℝ)).mono' (hFm.comp measurable_snd).aestronglyMeasurable
            (Eventually.of_forall fun z => hFb z.2)
        have hsnd : (((η o).map π) ⊗ₘ (κ.prod κ)).map Prod.snd = (κ.prod κ) ∘ₘ ((η o).map π) :=
          Measure.snd_compProd ((η o).map π) (κ.prod κ)
        dsimp only [errFn]
        rw [← hsnd, integral_map measurable_snd.aemeasurable hFm.aestronglyMeasurable,
          Measure.integral_compProd hcomp_int,
          integral_map hπ.aemeasurable hFm.stronglyMeasurable.integral_kernel.measurable.aestronglyMeasurable]
      rw [heq]
      exact (hFm.stronglyMeasurable.integral_kernel.measurable.comp hπ).stronglyMeasurable.integral_kernel.measurable
    have herr_int (r : ℕ) : Integrable (errFn r) θ := by
      refine (integrable_const (4 : ℝ)).mono' (herr_m r).aestronglyMeasurable ?_
      filter_upwards with o
      have hprob_o : IsProbabilityMeasure ((η o).map π) :=
        (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
      have hprob_bind : IsProbabilityMeasure ((κ.prod κ) ∘ₘ ((η o).map π)) := inferInstance
      have hb := norm_integral_le_of_norm_le_const (μ := (κ.prod κ) ∘ₘ ((η o).map π)) (C := 4)
        (f := fun p => ‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ^ 2)
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : ‖(Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)‖ ≤ 1 := by
            rw [norm_mul, norm_inv, Complex.norm_natCast]
            have hs : ‖∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)‖ ≤ (Nseq r : ℝ) := by
              calc
                _ ≤ ∑ m ∈ Finset.range (Nseq r), ‖hfun (S^[m] p.1, S^[m] p.2)‖ := norm_sum_le _ _
                _ ≤ ∑ _m ∈ Finset.range (Nseq r), (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                    by_cases h : (S^[m] p.1, S^[m] p.2) ∈ E₁.1 ×ˢ E₂.1 <;> simp [hfun, h]
                _ = (Nseq r : ℝ) := by simp
            have hNp : (0 : ℝ) < Nseq r := Nat.cast_pos.mpr (hNpos r)
            rw [inv_mul_le_iff₀ hNp, mul_one]; exact hs
          have h2 : ‖G p‖ ≤ 1 := hclip_b (G0 p)
          have h3 : ‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by linarith)
          have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
          norm_num at h4; exact h4)
      simpa [errFn] using hb
    have herr_bd (r : ℕ) : (∫ o, errFn r o ∂θ) ≤ (1 / 2 : ℝ) ^ r := by
      have hFm : Measurable (fun p : X × X =>
          ‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ^ 2) := by
        have hsum : Measurable (fun p : X × X => ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) :=
          Finset.measurable_sum _ fun m _ =>
            hhfun_bm.1.comp ((S.measurable.iterate m).comp measurable_fst |>.prodMk
              ((S.measurable.iterate m).comp measurable_snd))
        exact (((measurable_const.mul hsum).sub hGm_full).norm).pow_const 2
      have hFb : ∃ C : ℝ, ∀ p : X × X,
          ‖‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ^ 2‖ ≤ C := by
        refine ⟨4, fun p => ?_⟩
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖(Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)‖ ≤ 1 := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hs : ‖∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)‖ ≤ (Nseq r : ℝ) := by
            calc
              _ ≤ ∑ m ∈ Finset.range (Nseq r), ‖hfun (S^[m] p.1, S^[m] p.2)‖ := norm_sum_le _ _
              _ ≤ ∑ _m ∈ Finset.range (Nseq r), (1 : ℝ) := Finset.sum_le_sum fun m _ => by
                  by_cases h : (S^[m] p.1, S^[m] p.2) ∈ E₁.1 ×ˢ E₂.1 <;> simp [hfun, h]
              _ = (Nseq r : ℝ) := by simp
          have hNp : (0 : ℝ) < Nseq r := Nat.cast_pos.mpr (hNpos r)
          rw [inv_mul_le_iff₀ hNp, mul_one]; exact hs
        have h2 : ‖G p‖ ≤ 1 := hclip_b (G0 p)
        have h3 : ‖((Nseq r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq r), hfun (S^[m] p.1, S^[m] p.2)) - G p‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        norm_num at h4; exact h4
      rw [hint_disint _ hFm hFb]
      exact hNle r
    exact ⟨G, Nseq, hG_m, hG_b, hNge,
      summable_ae_tendsto_zero errFn herr_m (fun r o => integral_nonneg fun _ => sq_nonneg _)
        herr_bd herr_int⟩
  choose Gfam Nseq hGm hGb hNpos hpair_ae using hpair_base
  have hall_ae : ∀ᵐ o ∂θ, ∀ (E₁ E₂ : PX), Tendsto (fun r =>
      ∫ p : X × X,
        ‖((Nseq E₁ E₂ r : ℂ)⁻¹ * ∑ m ∈ Finset.range (Nseq E₁ E₂ r),
            (E₁.1 ×ˢ E₂.1).indicator (fun _ => (1 : ℂ)) (S^[m] p.1, S^[m] p.2)) - Gfam E₁ E₂ p‖ ^ 2
        ∂((κ.prod κ) ∘ₘ ((η o).map π))) atTop (𝓝 0) :=
    ae_all_iff.mpr fun E₁ => ae_all_iff.mpr fun E₂ => hpair_ae E₁ E₂
  obtain ⟨hPprod_c, hPprod_pi, hPprod_u, hPprod_gen⟩ :=
    prodPiSystem_properties PX PX hPXc hPXc (piClosure_isPiSystem bX) (piClosure_isPiSystem bX)
      (univ_mem_piClosure bX) (univ_mem_piClosure bX) hPXgen hPXgen
  let Pprod : Set (Set (X × X)) := {s | ∃ E ∈ PX, ∃ F ∈ PX, s = E ×ˢ F}
  filter_upwards [hS_ae, hcd_ae, hall_ae] with o hSo hcdo hallo
  let σo : Measure (X × X) := relIndepSquare (η o) π
  have hprobσo : IsProbabilityMeasure σo := relIndepSquare_isProb (η o) π hπ
  have hσo_eq : σo = (κ.prod κ) ∘ₘ ((η o).map π) := relIndepSquare_congr_kernel (η o) π hπ κ hcdo
  have hmpσo : MeasurePreserving (Prod.map S S) σo σo :=
    relIndepSquare_measurePreserving (η o) S hSo π T hπ hsemi
  let Vo : Lp ℂ 2 σo →L[ℂ] Lp ℂ 2 σo :=
    (Lp.compMeasurePreservingₗ ℂ (Prod.map S S) hmpσo).mkContinuous 1 fun u => by
      rw [one_mul]; exact (Lp.norm_compMeasurePreserving u hmpσo).le
  have hVo_norm : ‖Vo‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let Pproj : Lp ℂ 2 σo →L[ℂ] Lp ℂ 2 σo :=
    (Vo.eqLocus (1 : Lp ℂ 2 σo →L[ℂ] Lp ℂ 2 σo)).subtypeL.comp
      (Vo.eqLocus (1 : Lp ℂ 2 σo →L[ℂ] Lp ℂ 2 σo)).orthogonalProjectionOnto
  -- Step 1: Pproj maps every rectangle indicator to lpMeas mBase.ms
  have hrect_mem (E₁ E₂ : PX) :
      let hfun : X × X → ℂ := (E₁.1 ×ˢ E₂.1).indicator (fun _ => 1)
      let hh : IsBoundedMeasurable hfun :=
        ⟨measurable_const.indicator ((hPXm E₁.1 E₁.2).prod (hPXm E₂.1 E₂.2)), 1,
          fun p => by by_cases h : p ∈ E₁.1 ×ˢ E₂.1 <;> simp [hfun, h]⟩
      Pproj (hh.memLp_two.toLp hfun) ∈ lpMeas ℂ ℂ mBase.ms 2 σo := by
    intro hfun hh
    let hLp : Lp ℂ 2 σo := hh.memLp_two.toLp hfun
    let G := Gfam E₁ E₂
    have hG_bm : IsBoundedMeasurable G := ⟨(hGm E₁ E₂).mono mBase.le le_rfl, hGb E₁ E₂⟩
    let GLp : Lp ℂ 2 σo := hG_bm.memLp_two.toLp G
    have hGLp_base : GLp ∈ lpMeas ℂ ℂ mBase.ms 2 σo := by
      rw [mem_lpMeas_iff_aestronglyMeasurable]
      exact (hGm E₁ E₂).stronglyMeasurable.aestronglyMeasurable.congr hG_bm.memLp_two.coeFn_toLp.symm
    have hMETo := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection Vo hVo_norm hLp
    -- Subsequence Nseq E₁ E₂ r converges both to Pproj hLp and to GLp!
    have hBirk_ae (N : ℕ) : ((birkhoffAverage ℂ Vo _root_.id N hLp : Lp ℂ 2 σo) : X × X → ℂ) =ᵐ[σo]
        fun p => (N : ℂ)⁻¹ * ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2) := by
      unfold birkhoffAverage
      have hiter : ∀ m : ℕ, ((Vo^[m] hLp : Lp ℂ 2 σo) : X × X → ℂ) =ᵐ[σo]
          fun p => hfun (S^[m] p.1, S^[m] p.2) := by
        intro m
        induction m with
        | zero => exact hh.memLp_two.coeFn_toLp
        | succ m ih =>
            rw [Function.iterate_succ_apply']
            have h1 := Lp.coeFn_compMeasurePreserving (Vo^[m] hLp) hmpσo
            have h2 := hmpσo.quasiMeasurePreserving.ae ih
            filter_upwards [h1, h2] with p hp1 hp2
            change (Lp.compMeasurePreserving (Prod.map S S) hmpσo (Vo^[m] hLp)) p =
              hfun (S^[m + 1] p.1, S^[m + 1] p.2)
            rw [hp1]
            change (Vo^[m] hLp) (Prod.map S S p) = _
            rw [hp2, Prod.map_fst, Prod.map_snd, Function.iterate_succ_apply, Function.iterate_succ_apply]
      have hsum : ((∑ m ∈ Finset.range N, Vo^[m] hLp : Lp ℂ 2 σo) : X × X → ℂ) =ᵐ[σo]
          fun p => ∑ m ∈ Finset.range N, hfun (S^[m] p.1, S^[m] p.2) := by
        induction N with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 σo
        | succ N ih =>
            rw [Finset.sum_range_succ]
            filter_upwards [Lp.coeFn_add (∑ m ∈ Finset.range N, Vo^[m] hLp) (Vo^[N] hLp),
              ih, hiter N] with p h1 h2 h3
            rw [h1, Pi.add_apply, h2, h3, Finset.sum_range_succ]
      filter_upwards [Lp.coeFn_smul ((N : ℂ)⁻¹) (∑ m ∈ Finset.range N, Vo^[m] hLp), hsum] with p h1 h2
      change (((N : ℂ)⁻¹ • ∑ m ∈ Finset.range N, Vo^[m] hLp : Lp ℂ 2 σo) p) = _
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    have htoG : Tendsto (fun r => birkhoffAverage ℂ Vo _root_.id (Nseq E₁ E₂ r) hLp) atTop (𝓝 GLp) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun r => ‖(birkhoffAverage ℂ Vo _root_.id (Nseq E₁ E₂ r) hLp : Lp ℂ 2 σo) - GLp‖ ^ 2) atTop (𝓝 0) := by
        have ht := hallo E₁ E₂
        rw [← hσo_eq] at ht
        refine ht.congr fun r => ?_
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        simp_rw [real_inner_self_eq_norm_sq]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub (birkhoffAverage ℂ Vo _root_.id (Nseq E₁ E₂ r) hLp) GLp,
          hBirk_ae (Nseq E₁ E₂ r), hG_bm.memLp_two.coeFn_toLp] with p h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    have hPeqG : Pproj hLp = GLp :=
      tendsto_nhds_unique (hMETo.comp (tendsto_atTop_mono (fun r => by
        have := hNpos E₁ E₂ r; dsimp only [id]; omega) tendsto_id)) htoG
    rwa [hPeqG]
  -- Step 2: The span of rectangle indicators is dense in Lp ℂ 2 σo
  let gens : Set (Lp ℂ 2 σo) :=
    {u | ∃ (E₁ E₂ : PX), (u : X × X → ℂ) =ᵐ[σo] (E₁.1 ×ˢ E₂.1).indicator (fun _ => 1)}
  let M : Submodule ℂ (Lp ℂ 2 σo) := Submodule.span ℂ gens
  have hM_dense : M.topologicalClosure = ⊤ := by
    have horth_bot : Mᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have hrect0 : ∀ s ∈ Pprod, (∫ p in s, (u : X × X → ℂ) p ∂σo) = ∫ _ in s, (0 : ℂ) ∂σo := by
        rintro s ⟨E₁, hE₁, E₂, hE₂, rfl⟩
        have hh : IsBoundedMeasurable ((E₁ ×ˢ E₂).indicator (fun _ => (1 : ℂ))) :=
          ⟨measurable_const.indicator ((hPXm E₁ hE₁).prod (hPXm E₂ hE₂)), 1,
            fun p => by by_cases h : p ∈ E₁ ×ˢ E₂ <;> simp [h]⟩
        let v : Lp ℂ 2 σo := hh.memLp_two.toLp ((E₁ ×ˢ E₂).indicator (fun _ => (1 : ℂ)))
        have hv : v ∈ M := Submodule.subset_span ⟨⟨E₁, hE₁⟩, ⟨E₂, hE₂⟩, hh.memLp_two.coeFn_toLp⟩
        have h0 : inner ℂ v u = 0 := hu v hv
        have hint_eq : (∫ p in E₁ ×ˢ E₂, (u : X × X → ℂ) p ∂σo) = inner ℂ v u := by
          rw [L2.inner_def, ← integral_indicator ((hPXm E₁ hE₁).prod (hPXm E₂ hE₂))]
          apply integral_congr_ae
          filter_upwards [hh.memLp_two.coeFn_toLp] with p hp
          change (E₁ ×ˢ E₂).indicator (fun p => u p) p = u p * starRingEnd ℂ (v p)
          rw [hp]
          by_cases h : p ∈ E₁ ×ˢ E₂ <;> simp [h]
        rw [hint_eq, h0, integral_zero]
      have hset0 := setIntegral_eq_of_piSystem ⟨Prod.instMeasurableSpace, le_rfl⟩ Pprod hPprod_gen
        hPprod_pi hPprod_u ((Lp.memLp u).integrable one_le_two) (integrable_const 0) hrect0
      have hae0 : (u : X × X → ℂ) =ᵐ[σo] 0 :=
        ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
          (fun _ _ _ => ((Lp.memLp u).integrable one_le_two).integrableOn)
          (fun _ _ _ => (integrable_const 0).integrableOn)
          fun s hs _ => hset0 s hs
      exact Lp.ext (hae0.trans (Lp.coeFn_zero ..).symm)
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth_bot]
    exact Submodule.bot_orthogonal_eq_top
  -- Step 3: Pproj maps all of Lp ℂ 2 σo into lpMeas mBase.ms
  have hP_sub : ∀ u : Lp ℂ 2 σo, Pproj u ∈ lpMeas ℂ ℂ mBase.ms 2 σo := by
    have hlp_closed : IsClosed (lpMeas ℂ ℂ mBase.ms 2 σo : Set (Lp ℂ 2 σo)) := by
      have heq : (lpMeas ℂ ℂ mBase.ms 2 σo : Set (Lp ℂ 2 σo)) =
          {u : Lp ℂ 2 σo | ((condExpL2 ℂ ℂ mBase.le u : lpMeas ℂ ℂ mBase.ms 2 σo) : Lp ℂ 2 σo) = u} := by
        ext u
        constructor
        · intro hu
          have hsm : AEStronglyMeasurable[mBase.ms] (u : X × X → ℂ) σo :=
            mem_lpMeas_iff_aestronglyMeasurable.mp hu
          have hce : σo[(u : X × X → ℂ) | mBase.ms] =ᵐ[σo] u :=
            condExp_of_aestronglyMeasurable' mBase.le hsm ((Lp.memLp u).integrable one_le_two)
          exact Lp.ext ((projection_spec mBase u).1.trans hce)
        · intro hu
          rw [← hu]
          exact (condExpL2 ℂ ℂ mBase.le u).2
      rw [heq]
      exact isClosed_eq (((lpMeas ℂ ℂ mBase.ms 2 σo).subtypeL.comp (condExpL2 ℂ ℂ mBase.le)).continuous)
        continuous_id
    have hclosed : IsClosed {u : Lp ℂ 2 σo | Pproj u ∈ lpMeas ℂ ℂ mBase.ms 2 σo} :=
      hlp_closed.preimage Pproj.continuous
    have hgens : gens ⊆ {u : Lp ℂ 2 σo | Pproj u ∈ lpMeas ℂ ℂ mBase.ms 2 σo} := by
      rintro u ⟨E₁, E₂, hu⟩
      have hh : IsBoundedMeasurable ((E₁.1 ×ˢ E₂.1).indicator (fun _ => (1 : ℂ))) :=
        ⟨measurable_const.indicator ((hPXm E₁.1 E₁.2).prod (hPXm E₂.1 E₂.2)), 1,
          fun p => by by_cases h : p ∈ E₁.1 ×ˢ E₂.1 <;> simp [h]⟩
      have heq : u = hh.memLp_two.toLp ((E₁.1 ×ˢ E₂.1).indicator (fun _ => 1)) :=
        Lp.ext (hu.trans hh.memLp_two.coeFn_toLp.symm)
      rw [heq]
      exact hrect_mem E₁ E₂
    have hspan : (M : Set (Lp ℂ 2 σo)) ⊆ {u : Lp ℂ 2 σo | Pproj u ∈ lpMeas ℂ ℂ mBase.ms 2 σo} := by
      intro u hu
      change u ∈ Submodule.span ℂ gens at hu
      induction hu using Submodule.span_induction with
      | mem x hx => exact hgens hx
      | zero => simp [map_zero]
      | add x y _ _ hx hy =>
          change Pproj (x + y) ∈ lpMeas ℂ ℂ mBase.ms 2 σo
          rw [Pproj.map_add]
          exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
          change Pproj (c • x) ∈ lpMeas ℂ ℂ mBase.ms 2 σo
          rw [Pproj.map_smul]
          exact Submodule.smul_mem _ c hx
    intro u
    have hmem : u ∈ M.topologicalClosure := by rw [hM_dense]; trivial
    exact closure_minimal hspan hclosed hmem
  -- Conclude IsRelWeakMixing (η o) S π
  intro f hfinv
  have hV_fix : Vo f = f := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f hmpσo, hfinv] with p h1 h2
    exact h1.trans h2
  have hPfix : Pproj f = f :=
    congrArg Subtype.val
      ((Vo.eqLocus (1 : Lp ℂ 2 σo →L[ℂ] Lp ℂ 2 σo)).orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨f, hV_fix⟩)
  rw [← hPfix]
  exact hP_sub f

private lemma ae_sublinearWordApprox_of_disint
    {X Y Z : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (T : Y ≃ᵐ Y) (hπ : Measurable π) (hsemi : ∀ x, π (S x) = T (π x))
    (ψ : X → Z) (hψ : Measurable ψ) (hψ_S : ∀ᵐ x ∂μ, ψ (S x) = ψ x)
    (p : X → ℂ) (P : Lp ℂ 2 μ) (hp : IsBoundedMeasurable p) (hP : (P : X → ℂ) =ᵐ[μ] p)
    (hword : HasSublinearWordApprox μ S π P) :
    ∀ᵐ o ∂(μ.map ψ),
      HasSublinearWordApprox (condDistrib id ψ μ o) S π
        (hp.memLp_two (μ := condDistrib id ψ μ o) |>.toLp p) := by
  let θ := μ.map ψ
  let η := condDistrib id ψ μ
  have hprobθ : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
  have hS_ae := ae_mp_of_ae_inv (ν := μ) S hS ψ hψ hψ_S
  obtain ⟨r, Pmat, hr, hPmeas, hPprop, herr_P⟩ := hword
  obtain ⟨Cp, hCp⟩ := hp.2
  have hCp0 : 0 ≤ max 0 Cp := le_max_left _ _
  -- Replace P by p in herr_P
  have herr_p : Tendsto (fun H : ℕ =>
      (H : ℝ)⁻¹ * ∫ x : X,
        ‖orbitWord S p H x - WithLp.toLp 2 ((Pmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
    refine herr_P.congr fun H => ?_
    congr 1
    apply integral_congr_ae
    have hall : ∀ᵐ x ∂μ, ∀ j : Fin H, P (S^[j.1] x) = p (S^[j.1] x) :=
      ae_all_iff.mpr fun j => (hS.iterate j.1).quasiMeasurePreserving.ae hP
    filter_upwards [hall] with x hx
    have hword_eq : orbitWord S P H x = orbitWord S p H x := by
      apply PiLp.ext; intro j; exact hx j
    rw [hword_eq]
  -- Pick strictly increasing Hseq with Hseq m ≥ m + 1 and err_p (Hseq m) ≤ (1/2)^m
  have hex_H (m : ℕ) : ∃ H : ℕ, m + 1 ≤ H ∧
      ((H : ℝ)⁻¹ * ∫ x : X,
        ‖orbitWord S p H x - WithLp.toLp 2 ((Pmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2 ∂μ) ≤
        (1 / 2 : ℝ) ^ m := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
    have hev := (herr_p.eventually (gt_mem_nhds hpos)).and (eventually_ge_atTop (m + 1))
    obtain ⟨H, h1, h2⟩ := hev.exists
    exact ⟨H, h2, h1.le⟩
  choose Hseq hHge hHle using hex_H
  have hHpos (m : ℕ) : 0 < Hseq m := Nat.lt_of_lt_of_le (Nat.succ_pos m) (hHge m)
  have hH_tendsto : Tendsto Hseq atTop atTop :=
    tendsto_atTop_mono hHge (tendsto_add_atTop_nat 1)
  -- Define fiber error at Hseq m
  let wordErr (H : ℕ) (x : X) : ℝ :=
    ‖orbitWord S p H x - WithLp.toLp 2 ((Pmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2
  have hwordErr_m (H : ℕ) : Measurable (wordErr H) := by
    have hcoord (j : Fin H) : Measurable (fun x =>
        (orbitWord S p H x - WithLp.toLp 2 ((Pmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp j) := by
      have h1 : Measurable (fun x => p (S^[j.1] x)) := hp.1.comp (S.measurable.iterate j.1)
      have h2 : Measurable (fun x => ∑ l : Fin H, Pmat H (π x) j l * p (S^[l.1] x)) :=
        Finset.measurable_sum _ fun l _ =>
          ((hPmeas H j l).comp hπ).mul (hp.1.comp (S.measurable.iterate l.1))
      have heq : (fun x => (orbitWord S p H x - WithLp.toLp 2 ((Pmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp j) =
          fun x => p (S^[j.1] x) - ∑ l : Fin H, Pmat H (π x) j l * p (S^[l.1] x) := by
        ext x; rfl
      rw [heq]
      exact h1.sub h2
    have hsum : (fun x => wordErr H x) = fun x =>
        ∑ j : Fin H, ‖(orbitWord S p H x - WithLp.toLp 2 ((Pmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp j‖ ^ 2 := by
      ext x; dsimp only [wordErr]; rw [EuclideanSpace.norm_sq_eq]
    change Measurable (fun x => wordErr H x)
    rw [hsum]
    exact Finset.measurable_sum _ fun j _ => (hcoord j).norm.pow_const 2
  have hwordErr_le (H : ℕ) (x : X) : wordErr H x ≤ (H : ℝ) * (max 0 Cp) ^ 2 := by
    let v := orbitWord S p H x
    let Q := Pmat H (π x)
    have hQ := hPprop H (π x)
    let Pv : EuclideanSpace ℂ (Fin H) := WithLp.toLp 2 (Q.mulVec v.ofLp)
    have horth : inner ℂ (v - Pv) Pv = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      have hPv : Pv.ofLp = Q.mulVec v.ofLp := rfl
      rw [hPv, dotProduct_comm]
      have hsub : star (v - Pv).ofLp = star v.ofLp - star (Q.mulVec v.ofLp) := by
        ext j; simp [Pv]
      rw [hsub, sub_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hQ.1.eq, hQ.2.1, sub_self]
    have hpyth : ‖v - Pv‖ ^ 2 + ‖Pv‖ ^ 2 = ‖v‖ ^ 2 := by
      have := norm_add_sq (𝕜 := ℂ) (v - Pv) Pv
      rw [sub_add_cancel, horth, map_zero, mul_zero, add_zero] at this
      exact this.symm
    have hv_le : ‖v‖ ^ 2 ≤ (H : ℝ) * (max 0 Cp) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        _ = ∑ j : Fin H, ‖p (S^[j.1] x)‖ ^ 2 := rfl
        _ ≤ ∑ _j : Fin H, (max 0 Cp) ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) ((hCp _).trans (le_max_right _ _)) 2
        _ = (H : ℝ) * (max 0 Cp) ^ 2 := by simp
    dsimp only [wordErr]
    nlinarith [sq_nonneg ‖Pv‖]
  let errFib : ℕ → Z → ℝ := fun m o => (Hseq m : ℝ)⁻¹ * ∫ x, wordErr (Hseq m) x ∂(η o)
  have herrFib_m (m : ℕ) : Measurable (errFib m) :=
    measurable_const.mul (hwordErr_m (Hseq m)).stronglyMeasurable.integral_kernel.measurable
  have herrFib_int (m : ℕ) : Integrable (errFib m) θ := by
    refine (integrable_const ((max 0 Cp) ^ 2)).mono' (herrFib_m m).aestronglyMeasurable ?_
    filter_upwards with o
    dsimp only [errFib]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))]
    have hle : (∫ x, wordErr (Hseq m) x ∂(η o)) ≤ (Hseq m : ℝ) * (max 0 Cp) ^ 2 := by
      calc
        _ ≤ ∫ _x : X, (Hseq m : ℝ) * (max 0 Cp) ^ 2 ∂(η o) :=
            integral_mono ((integrable_const _).mono' (hwordErr_m (Hseq m)).aestronglyMeasurable
              (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hwordErr_le (Hseq m) x))
              (integrable_const _) (hwordErr_le (Hseq m))
        _ = (Hseq m : ℝ) * (max 0 Cp) ^ 2 := by simp
    have hHp : (0 : ℝ) < Hseq m := Nat.cast_pos.mpr (hHpos m)
    rw [inv_mul_le_iff₀ hHp]
    exact hle
  have herrFib_bd (m : ℕ) : (∫ o, errFib m o ∂θ) ≤ (1 / 2 : ℝ) ^ m := by
    have hGi : Integrable (wordErr (Hseq m)) μ :=
      (integrable_const _).mono' (hwordErr_m (Hseq m)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hwordErr_le (Hseq m) x)
    have hdis : (∫ o, errFib m o ∂θ) = (Hseq m : ℝ)⁻¹ * ∫ x, wordErr (Hseq m) x ∂μ := by
      dsimp only [errFib]
      rw [integral_const_mul]
      congr 1
      exact integral_on_fibers ψ hψ (fun z : Z × X => wordErr (Hseq m) z.2)
        ((hwordErr_m (Hseq m)).comp measurable_snd).aestronglyMeasurable hGi
    rw [hdis]
    exact hHle m
  have herrFib_ae := summable_ae_tendsto_zero errFib herrFib_m
    (fun m o => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    herrFib_bd herrFib_int
  -- Build the slow block index idx : ℕ → ℕ
  let idxSet (H : ℕ) : Finset ℕ := (Finset.range (H + 1)).filter (fun m => Hseq m * Hseq m ≤ H)
  let idx (H : ℕ) : ℕ :=
    if h : (idxSet H).Nonempty then (idxSet H).max' h else 0
  have hidx_top : Tendsto idx atTop atTop := by
    refine tendsto_atTop.mpr fun M => ?_
    filter_upwards [eventually_ge_atTop (max M (Hseq M * Hseq M))] with H hH
    have hMmem : M ∈ idxSet H := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), le_trans (le_max_right _ _) hH⟩
    have hne : (idxSet H).Nonempty := ⟨M, hMmem⟩
    simp only [idx, hne, ↓reduceDIte]
    exact Finset.le_max' _ _ hMmem
  have hidx_sq : ∀ᶠ H in atTop, Hseq (idx H) * Hseq (idx H) ≤ H := by
    filter_upwards [eventually_ge_atTop (Hseq 0 * Hseq 0)] with H hH
    have h0mem : 0 ∈ idxSet H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hH⟩
    have hne : (idxSet H).Nonempty := ⟨0, h0mem⟩
    simp only [idx, hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  -- Define block-diagonal projections Qmat H w and rank r' H
  let r' : ℕ → ℕ := fun H => (H / Hseq (idx H)) * r (Hseq (idx H))
  let Qmat (H : ℕ) (w : Y) : Matrix (Fin H) (Fin H) ℂ :=
    Matrix.of fun a b =>
      let L := Hseq (idx H)
      let q := H / L
      if h : a.1 / L = b.1 / L ∧ a.1 / L < q then
        Pmat L (T^[(a.1 / L) * L] w) ⟨a.1 % L, Nat.mod_lt _ (hHpos (idx H))⟩
          ⟨b.1 % L, Nat.mod_lt _ (hHpos (idx H))⟩
      else 0
  have hr'_lim : Tendsto (fun H : ℕ => (r' H : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun H => by positivity) (fun H => ?_) (hr.comp (hH_tendsto.comp hidx_top))
    by_cases hH0 : H = 0
    · subst hH0; simp [r']; positivity
    · dsimp only [r', Function.comp_apply]
      set L := Hseq (idx H)
      have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (hHpos (idx H))
      have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hH0)
      have hdiv : ((H / L : ℕ) : ℝ) * (L : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self H L
      push_cast
      rw [div_le_div_iff₀ hHp hLp]
      nlinarith [Nat.cast_nonneg (α := ℝ) (r L)]
  have hQ_meas (H : ℕ) (a b : Fin H) : Measurable (fun w : Y => Qmat H w a b) := by
    dsimp only [Qmat, Matrix.of_apply]
    split_ifs
    · exact (hPmeas (Hseq (idx H)) _ _).comp (T.measurable.iterate _)
    · exact measurable_const
  have hQ_prop (H : ℕ) (w : Y) :
      (Qmat H w).IsHermitian ∧ Qmat H w * Qmat H w = Qmat H w ∧ ((Qmat H w).trace).re ≤ (r' H : ℝ) := by
    set L := Hseq (idx H)
    have hLp : 0 < L := hHpos (idx H)
    set q := H / L
    refine ⟨?_, ?_, ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Qmat, Matrix.of_apply, RCLike.star_def]
      by_cases h : a.1 / L = b.1 / L ∧ a.1 / L < q
      · have h' : b.1 / L = a.1 / L ∧ b.1 / L < q := ⟨h.1.symm, h.1 ▸ h.2⟩
        rw [dite_eq_left_iff.mpr fun hn => (hn h).elim,
          dite_eq_left_iff.mpr fun hn => (hn h').elim, h.1]
        have hHrm := (hPprop L (T^[(b.1 / L) * L] w)).1
        have := congrFun (congrFun hHrm ⟨a.1 % L, Nat.mod_lt _ hLp⟩) ⟨b.1 % L, Nat.mod_lt _ hLp⟩
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using this
      · have h' : ¬(b.1 / L = a.1 / L ∧ b.1 / L < q) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h1 ▸ h2⟩
        rw [dite_eq_right_iff.mpr fun hc => (h hc).elim,
          dite_eq_right_iff.mpr fun hc => (h' hc).elim, map_zero]
    · ext a b
      simp only [Matrix.mul_apply, Qmat, Matrix.of_apply]
      by_cases hab : a.1 / L = b.1 / L ∧ a.1 / L < q
      · rw [dite_eq_left_iff.mpr fun hn => (hn hab).elim]
        set blk := a.1 / L
        have hblk_lt : blk < q := hab.2
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin H => c.1 / L = blk)]
        have hzero : (∑ c ∈ Finset.univ.filter (fun c : Fin H => ¬ c.1 / L = blk),
            (if h : a.1 / L = c.1 / L ∧ a.1 / L < q then
              Pmat L (T^[(a.1 / L) * L] w) ⟨a.1 % L, Nat.mod_lt _ hLp⟩ ⟨c.1 % L, Nat.mod_lt _ hLp⟩
             else 0) *
            (if h : c.1 / L = b.1 / L ∧ c.1 / L < q then
              Pmat L (T^[(c.1 / L) * L] w) ⟨c.1 % L, Nat.mod_lt _ hLp⟩ ⟨b.1 % L, Nat.mod_lt _ hLp⟩
             else 0)) = 0 := by
          refine Finset.sum_eq_zero fun c hc => ?_
          have hne : c.1 / L ≠ blk := (Finset.mem_filter.mp hc).2
          have hn1 : ¬(a.1 / L = c.1 / L ∧ a.1 / L < q) := fun h => hne h.1.symm
          rw [dite_eq_right_iff.mpr fun hc => (hn1 hc).elim, zero_mul]
        rw [hzero, add_zero]
        have hbound (k : Fin L) : blk * L + k.1 < H := by
          have h1 : (blk + 1) * L ≤ q * L := Nat.mul_le_mul_right L hblk_lt
          have h2 : q * L ≤ H := Nat.div_mul_le_self H L
          nlinarith [k.2]
        have hbij :
            (∑ c ∈ Finset.univ.filter (fun c : Fin H => c.1 / L = blk),
              (if h : a.1 / L = c.1 / L ∧ a.1 / L < q then
                Pmat L (T^[(a.1 / L) * L] w) ⟨a.1 % L, Nat.mod_lt _ hLp⟩ ⟨c.1 % L, Nat.mod_lt _ hLp⟩
               else 0) *
              (if h : c.1 / L = b.1 / L ∧ c.1 / L < q then
                Pmat L (T^[(c.1 / L) * L] w) ⟨c.1 % L, Nat.mod_lt _ hLp⟩ ⟨b.1 % L, Nat.mod_lt _ hLp⟩
               else 0)) =
            ∑ k : Fin L,
              Pmat L (T^[blk * L] w) ⟨a.1 % L, Nat.mod_lt _ hLp⟩ k *
              Pmat L (T^[blk * L] w) k ⟨b.1 % L, Nat.mod_lt _ hLp⟩ := by
          refine Finset.sum_nbij' (fun c : Fin H => ⟨c.1 % L, Nat.mod_lt _ hLp⟩)
            (fun k : Fin L => ⟨blk * L + k.1, hbound k⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only
            rw [mul_comm blk L, Nat.mul_add_div hLp, Nat.div_eq_of_lt k.2, add_zero]
          · intro c hc
            have hdiv : c.1 / L = blk := (Finset.mem_filter.mp hc).2
            apply Fin.ext; dsimp only
            rw [← hdiv, mul_comm, Nat.div_add_mod]
          · intro k _
            apply Fin.ext; dsimp only
            rw [mul_comm blk L, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
          · intro c hc
            have hdiv : c.1 / L = blk := (Finset.mem_filter.mp hc).2
            have h1 : a.1 / L = c.1 / L ∧ a.1 / L < q := ⟨hdiv.symm, hblk_lt⟩
            have h2 : c.1 / L = b.1 / L ∧ c.1 / L < q := ⟨hdiv.trans hab.1, hdiv.symm ▸ hblk_lt⟩
            rw [dite_eq_left_iff.mpr fun hn => (hn h1).elim,
              dite_eq_left_iff.mpr fun hn => (hn h2).elim, hdiv]
        rw [hbij]
        have hidem := (hPprop L (T^[blk * L] w)).2.1
        have := congrFun (congrFun hidem ⟨a.1 % L, Nat.mod_lt _ hLp⟩) ⟨b.1 % L, Nat.mod_lt _ hLp⟩
        simpa [Matrix.mul_apply] using this
      · rw [dite_eq_right_iff.mpr fun hc => (hab hc).elim]
        refine Finset.sum_eq_zero fun c _ => ?_
        by_cases h1 : a.1 / L = c.1 / L ∧ a.1 / L < q
        · have h2 : ¬(c.1 / L = b.1 / L ∧ c.1 / L < q) := fun h2 =>
            hab ⟨h1.1.trans h2.1, h1.2⟩
          rw [dite_eq_right_iff.mpr fun hc => (h2 hc).elim, mul_zero]
        · rw [dite_eq_right_iff.mpr fun hc => (h1 hc).elim, zero_mul]
    · have htrace : ((Qmat H w).trace).re = ∑ a : Fin H, (Qmat H w a a).re := by
        simp [Matrix.trace, Matrix.diag, Complex.re_sum]
      rw [htrace]
      have hQ_eq (a b : Fin H) : Qmat H w a b =
          if h : a.1 / L = b.1 / L ∧ a.1 / L < q then
            Pmat L (T^[(a.1 / L) * L] w) ⟨a.1 % L, Nat.mod_lt _ hLp⟩ ⟨b.1 % L, Nat.mod_lt _ hLp⟩
          else 0 := rfl
      have hbound (blk : Fin q) (k : Fin L) : blk.1 * L + k.1 < H := by
        have h1 : (blk.1 + 1) * L ≤ q * L := Nat.mul_le_mul_right L blk.2
        have h2 : q * L ≤ H := Nat.div_mul_le_self H L
        nlinarith [k.2]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin H => a.1 / L < q)]
      have hzero : (∑ a ∈ Finset.univ.filter (fun a : Fin H => ¬ a.1 / L < q),
          (Qmat H w a a).re) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        have hn : ¬(a.1 / L = a.1 / L ∧ a.1 / L < q) := fun h => (Finset.mem_filter.mp ha).2 h.2
        rw [hQ_eq a a, dite_eq_right_iff.mpr fun h => (hn h).elim, Complex.zero_re]
      rw [hzero, add_zero]
      have hbij : (∑ a ∈ Finset.univ.filter (fun a : Fin H => a.1 / L < q),
          (Qmat H w a a).re) =
          ∑ p : Fin q × Fin L,
            (Pmat L (T^[p.1.1 * L] w) p.2 p.2).re := by
        by_cases hq0 : q = 0
        · have hempty : Finset.univ.filter (fun a : Fin H => a.1 / L < q) = ∅ := by
            ext a; simp [hq0]
          have : IsEmpty (Fin q × Fin L) := ⟨fun p => by have := p.1.2; omega⟩
          rw [hempty, Finset.sum_empty, Fintype.sum_empty]
        · have hq : 0 < q := Nat.pos_of_ne_zero hq0
          refine Finset.sum_nbij' (fun a : Fin H =>
              (⟨min (a.1 / L) (q - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hq zero_lt_one)⟩,
               ⟨a.1 % L, Nat.mod_lt _ hLp⟩))
            (fun p : Fin q × Fin L => ⟨p.1.1 * L + p.2.1, hbound p.1 p.2⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only
            rw [mul_comm p.1.1 L, Nat.mul_add_div hLp, Nat.div_eq_of_lt p.2.2, add_zero]
            exact p.1.2
          · intro a ha
            have hlt : a.1 / L < q := (Finset.mem_filter.mp ha).2
            apply Fin.ext; dsimp only
            rw [min_eq_left (Nat.le_sub_one_of_lt hlt), mul_comm, Nat.div_add_mod]
          · intro p _
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [mul_comm p.1.1 L, Nat.mul_add_div hLp, Nat.div_eq_of_lt p.2.2, add_zero,
                min_eq_left (Nat.le_sub_one_of_lt p.1.2)]
            · apply Fin.ext; dsimp only
              rw [mul_comm p.1.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
          · intro a ha
            have hlt : a.1 / L < q := (Finset.mem_filter.mp ha).2
            have hcond : a.1 / L = a.1 / L ∧ a.1 / L < q := ⟨rfl, hlt⟩
            rw [hQ_eq a a, dite_eq_left_iff.mpr fun h => (h hcond).elim]
            exact congrArg (fun m => (Pmat L (T^[m * L] w) ⟨a.1 % L, Nat.mod_lt _ hLp⟩
              ⟨a.1 % L, Nat.mod_lt _ hLp⟩).re) (min_eq_left (Nat.le_sub_one_of_lt hlt)).symm
      rw [hbij, Fintype.sum_prod_type]
      calc
        _ = ∑ blk : Fin q, ((Pmat L (T^[blk.1 * L] w)).trace).re := by
          refine Finset.sum_congr rfl fun blk _ => ?_
          simp [Matrix.trace, Matrix.diag, Complex.re_sum]
        _ ≤ ∑ _blk : Fin q, (r L : ℝ) := Finset.sum_le_sum fun blk _ => (hPprop L _).2.2
        _ = (r' H : ℝ) := by
          dsimp only [r', q, L]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  -- Now verify the error limit for θ-a.e. o!
  filter_upwards [hS_ae, herrFib_ae] with o hSo herro
  refine ⟨r', Qmat, hr'_lim, hQ_meas, hQ_prop, ?_⟩
  let Qo : Lp ℂ 2 (η o) := hp.memLp_two.toLp p
  have hQo : (Qo : X → ℂ) =ᵐ[η o] p := hp.memLp_two.coeFn_toLp
  have hcongr (H : ℕ) :
      (∫ x : X, ‖orbitWord S Qo H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S Qo H x).ofLp)‖ ^ 2 ∂(η o)) =
      ∫ x : X, ‖orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2 ∂(η o) := by
    apply integral_congr_ae
    have hall : ∀ᵐ x ∂(η o), ∀ j : Fin H, Qo (S^[j.1] x) = p (S^[j.1] x) :=
      ae_all_iff.mpr fun j => (hSo.iterate j.1).quasiMeasurePreserving.ae hQo
    filter_upwards [hall] with x hx
    have heq : orbitWord S Qo H x = orbitWord S p H x := by
      apply PiLp.ext; intro j; exact hx j
    rw [heq]
  change Tendsto (fun H : ℕ =>
      (H : ℝ)⁻¹ * ∫ x : X,
        ‖orbitWord S Qo H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S Qo H x).ofLp)‖ ^ 2 ∂(η o))
      atTop (𝓝 0)
  simp_rw [hcongr]
  -- Pointwise block decomposition of ‖v_H - Qmat H v_H‖^2
  have hpoint (H : ℕ) (x : X) :
      ‖orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2 ≤
      (∑ blk : Fin (H / Hseq (idx H)), wordErr (Hseq (idx H)) (S^[blk.1 * Hseq (idx H)] x)) +
        (Hseq (idx H) : ℝ) * (max 0 Cp) ^ 2 := by
    set L := Hseq (idx H)
    have hLp : 0 < L := hHpos (idx H)
    set q := H / L
    rw [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin H => a.1 / L < q)]
    have hbound (blk : Fin q) (k : Fin L) : blk.1 * L + k.1 < H := by
      have h1 : (blk.1 + 1) * L ≤ q * L := Nat.mul_le_mul_right L blk.2
      have h2 : q * L ≤ H := Nat.div_mul_le_self H L
      nlinarith [k.2]
    have hsemi_iter (n : ℕ) (y : X) : π (S^[n] y) = T^[n] (π y) :=
      (show Function.Semiconj π S T from hsemi).iterate_right n y
    -- Tail part: a.1 / L ≥ q has at most L elements, Qmat row is 0
    have htail :
        (∑ a ∈ Finset.univ.filter (fun a : Fin H => ¬ a.1 / L < q),
          ‖(orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp a‖ ^ 2) ≤
        (L : ℝ) * (max 0 Cp) ^ 2 := by
      have hcard : (Finset.univ.filter (fun a : Fin H => ¬ a.1 / L < q)).card ≤ L := by
        have hsub : (Finset.univ.filter (fun a : Fin H => ¬ a.1 / L < q)).image Fin.val ⊆
            Finset.Ico (q * L) H := by
          intro n hn
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
          have hge : q ≤ a.1 / L := not_lt.mp (Finset.mem_filter.mp ha).2
          have hmul : q * L ≤ (a.1 / L) * L := Nat.mul_le_mul_right L hge
          have hle : (a.1 / L) * L ≤ a.1 := Nat.div_mul_le_self a.1 L
          exact Finset.mem_Ico.mpr ⟨hmul.trans hle, a.2⟩
        have hc1 : (Finset.univ.filter (fun a : Fin H => ¬ a.1 / L < q)).card =
            ((Finset.univ.filter (fun a : Fin H => ¬ a.1 / L < q)).image Fin.val).card :=
          (Finset.card_image_of_injective _ Fin.val_injective).symm
        rw [hc1]
        have hc2 := Finset.card_le_card hsub
        rw [Nat.card_Ico] at hc2
        have hrem : H - q * L < L := by
          have := Nat.mod_lt H hLp
          have hdm := Nat.div_add_mod H L
          have hcomm : q * L = L * q := mul_comm q L
          dsimp only [q] at *; omega
        omega
      calc
        _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin H => ¬ a.1 / L < q), (max 0 Cp) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hge : ¬ a.1 / L < q := (Finset.mem_filter.mp ha).2
          have hQ_eq (b : Fin H) : Qmat H (π x) a b =
              if h : a.1 / L = b.1 / L ∧ a.1 / L < q then
                Pmat L (T^[(a.1 / L) * L] (π x)) ⟨a.1 % L, Nat.mod_lt _ hLp⟩ ⟨b.1 % L, Nat.mod_lt _ hLp⟩
              else 0 := rfl
          have hrow0 : ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp) a = 0 := by
            simp only [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun b _ => ?_
            have hn : ¬(a.1 / L = b.1 / L ∧ a.1 / L < q) := fun h => hge h.2
            rw [hQ_eq b, dite_eq_right_iff.mpr fun h => (hn h).elim, zero_mul]
          have hval : (orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp a =
              p (S^[a.1] x) := by
            change p (S^[a.1] x) - ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp) a = p (S^[a.1] x)
            rw [hrow0, sub_zero]
          rw [hval]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hCp _).trans (le_max_right _ _)) 2
        _ = ((Finset.univ.filter (fun a : Fin H => ¬ a.1 / L < q)).card : ℝ) * (max 0 Cp) ^ 2 := by
          simp
        _ ≤ (L : ℝ) * (max 0 Cp) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)
    -- Head part equals ∑ blk, wordErr L (S^[blk * L] x)
    have hhead :
        (∑ a ∈ Finset.univ.filter (fun a : Fin H => a.1 / L < q),
          ‖(orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp a‖ ^ 2) =
        ∑ blk : Fin q, wordErr L (S^[blk.1 * L] x) := by
      have hterm (blk : Fin q) (k : Fin L) :
          (orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp
              ⟨blk.1 * L + k.1, hbound blk k⟩ =
          (orbitWord S p L (S^[blk.1 * L] x) -
            WithLp.toLp 2 ((Pmat L (π (S^[blk.1 * L] x))).mulVec (orbitWord S p L (S^[blk.1 * L] x)).ofLp)).ofLp k := by
        change p (S^[blk.1 * L + k.1] x) -
            (∑ b : Fin H, Qmat H (π x) ⟨blk.1 * L + k.1, hbound blk k⟩ b * p (S^[b.1] x)) =
          p (S^[k.1] (S^[blk.1 * L] x)) -
            (∑ l : Fin L, Pmat L (π (S^[blk.1 * L] x)) k l * p (S^[l.1] (S^[blk.1 * L] x)))
        have hiter1 : S^[blk.1 * L + k.1] x = S^[k.1] (S^[blk.1 * L] x) := by
          rw [Nat.add_comm, Function.iterate_add_apply]
        rw [hiter1]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin H => b.1 / L = blk.1)]
        have hdiv_a : (blk.1 * L + k.1) / L = blk.1 := by
          rw [mul_comm blk.1 L, Nat.mul_add_div hLp, Nat.div_eq_of_lt k.2, add_zero]
        have hmod_a : (blk.1 * L + k.1) % L = k.1 := by
          rw [mul_comm blk.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
        have hQ_eq (b : Fin H) : Qmat H (π x) ⟨blk.1 * L + k.1, hbound blk k⟩ b =
            if h : (blk.1 * L + k.1) / L = b.1 / L ∧ (blk.1 * L + k.1) / L < q then
              Pmat L (T^[((blk.1 * L + k.1) / L) * L] (π x))
                ⟨(blk.1 * L + k.1) % L, Nat.mod_lt _ hLp⟩ ⟨b.1 % L, Nat.mod_lt _ hLp⟩
            else 0 := rfl
        have hz : (∑ b ∈ Finset.univ.filter (fun b : Fin H => ¬ b.1 / L = blk.1),
            Qmat H (π x) ⟨blk.1 * L + k.1, hbound blk k⟩ b * p (S^[b.1] x)) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hne : b.1 / L ≠ blk.1 := (Finset.mem_filter.mp hb).2
          have hn : ¬((blk.1 * L + k.1) / L = b.1 / L ∧ (blk.1 * L + k.1) / L < q) := by
            rw [hdiv_a]; exact fun h => hne h.1.symm
          rw [hQ_eq b, dite_eq_right_iff.mpr fun h => (hn h).elim, zero_mul]
        rw [hz, add_zero]
        refine Finset.sum_nbij' (fun b : Fin H => ⟨b.1 % L, Nat.mod_lt _ hLp⟩)
          (fun l : Fin L => ⟨blk.1 * L + l.1, hbound blk l⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro l _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          dsimp only; rw [mul_comm blk.1 L, Nat.mul_add_div hLp, Nat.div_eq_of_lt l.2, add_zero]
        · intro b hb
          have hd : b.1 / L = blk.1 := (Finset.mem_filter.mp hb).2
          apply Fin.ext; dsimp only; rw [← hd, mul_comm, Nat.div_add_mod]
        · intro l _
          apply Fin.ext; dsimp only; rw [mul_comm blk.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt l.2]
        · intro b hb
          have hd : b.1 / L = blk.1 := (Finset.mem_filter.mp hb).2
          have hcond : (blk.1 * L + k.1) / L = b.1 / L ∧ (blk.1 * L + k.1) / L < q := by
            rw [hdiv_a]; exact ⟨hd.symm, blk.2⟩
          rw [hQ_eq b, dite_eq_left_iff.mpr fun h => (h hcond).elim, hdiv_a, ← hsemi_iter (blk.1 * L) x]
          have hfin_a : (⟨(blk.1 * L + k.1) % L, Nat.mod_lt _ hLp⟩ : Fin L) = k := Fin.ext hmod_a
          rw [hfin_a]
          have hb_eq : b.1 = blk.1 * L + b.1 % L := by rw [← hd, mul_comm, Nat.div_add_mod]
          have hiter2 : S^[b.1] x = S^[b.1 % L] (S^[blk.1 * L] x) := by
            conv_lhs => rw [hb_eq]
            rw [Nat.add_comm, Function.iterate_add_apply]
          rw [hiter2]
      have hbij :
          (∑ a ∈ Finset.univ.filter (fun a : Fin H => a.1 / L < q),
            ‖(orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp a‖ ^ 2) =
          ∑ z : Fin q × Fin L,
            ‖(orbitWord S p L (S^[z.1.1 * L] x) -
              WithLp.toLp 2 ((Pmat L (π (S^[z.1.1 * L] x))).mulVec (orbitWord S p L (S^[z.1.1 * L] x)).ofLp)).ofLp z.2‖ ^ 2 := by
        by_cases hq0 : q = 0
        · have hempty : Finset.univ.filter (fun a : Fin H => a.1 / L < q) = ∅ := by
            ext a; simp [hq0]
          have : IsEmpty (Fin q × Fin L) := ⟨fun z => by have := z.1.2; omega⟩
          rw [hempty, Finset.sum_empty, Fintype.sum_empty]
        · have hq : 0 < q := Nat.pos_of_ne_zero hq0
          refine Finset.sum_nbij' (fun a : Fin H =>
              (⟨min (a.1 / L) (q - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hq zero_lt_one)⟩,
               ⟨a.1 % L, Nat.mod_lt _ hLp⟩))
            (fun z : Fin q × Fin L => ⟨z.1.1 * L + z.2.1, hbound z.1 z.2⟩) ?_ ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro z _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp only; rw [mul_comm z.1.1 L, Nat.mul_add_div hLp, Nat.div_eq_of_lt z.2.2, add_zero]; exact z.1.2
          · intro a ha
            have hlt : a.1 / L < q := (Finset.mem_filter.mp ha).2
            apply Fin.ext; dsimp only
            rw [min_eq_left (Nat.le_sub_one_of_lt hlt), mul_comm, Nat.div_add_mod]
          · intro z _
            apply Prod.ext
            · apply Fin.ext; dsimp only
              rw [mul_comm z.1.1 L, Nat.mul_add_div hLp, Nat.div_eq_of_lt z.2.2, add_zero,
                min_eq_left (Nat.le_sub_one_of_lt z.1.2)]
            · apply Fin.ext; dsimp only
              rw [mul_comm z.1.1 L, Nat.mul_add_mod, Nat.mod_eq_of_lt z.2.2]
          · intro a ha
            have hlt : a.1 / L < q := (Finset.mem_filter.mp ha).2
            set blk : Fin q := ⟨min (a.1 / L) (q - 1),
              lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hq zero_lt_one)⟩
            set k : Fin L := ⟨a.1 % L, Nat.mod_lt _ hLp⟩
            have ha_eq : a = ⟨blk.1 * L + k.1, hbound blk k⟩ := by
              apply Fin.ext; dsimp only [blk, k]
              rw [min_eq_left (Nat.le_sub_one_of_lt hlt), mul_comm, Nat.div_add_mod]
            conv_lhs => rw [ha_eq]
            rw [hterm blk k]
      rw [hbij, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun blk _ => ?_
      dsimp only [wordErr]
      rw [EuclideanSpace.norm_sq_eq]
    rw [hhead]
    exact add_le_add le_rfl htail
  -- Integrate hpoint against η o and squeeze to 0!
  have hupper : ∀ᶠ (H : ℕ) in atTop,
      ((H : ℝ)⁻¹ * ∫ x : X,
        ‖orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2 ∂(η o)) ≤
      errFib (idx H) o + ((Hseq (idx H) : ℝ) / (H : ℝ)) * (max 0 Cp) ^ 2 := by
    filter_upwards [eventually_gt_atTop 0] with H hH
    set L := Hseq (idx H)
    set q := H / L
    have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hLp : (0 : ℝ) < L := Nat.cast_pos.mpr (hHpos (idx H))
    have hi_lhs : Integrable (fun x : X =>
        ‖orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2) (η o) := by
      have hm : Measurable (fun x : X =>
          ‖orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2) := by
        have hcoord (j : Fin H) : Measurable (fun x =>
            (orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp j) := by
          have h1 : Measurable (fun x => p (S^[j.1] x)) := hp.1.comp (S.measurable.iterate j.1)
          have h2 : Measurable (fun x => ∑ l : Fin H, Qmat H (π x) j l * p (S^[l.1] x)) :=
            Finset.measurable_sum _ fun l _ =>
              ((hQ_meas H j l).comp hπ).mul (hp.1.comp (S.measurable.iterate l.1))
          have heq : (fun x => (orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp j) =
              fun x => p (S^[j.1] x) - ∑ l : Fin H, Qmat H (π x) j l * p (S^[l.1] x) := by
            ext x; rfl
          rw [heq]
          exact h1.sub h2
        have hsum : (fun x =>
            ‖orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2) =
            fun x => ∑ j : Fin H, ‖(orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)).ofLp j‖ ^ 2 := by
          ext x; rw [EuclideanSpace.norm_sq_eq]
        rw [hsum]
        exact Finset.measurable_sum _ fun j _ => (hcoord j).norm.pow_const 2
      refine (integrable_const ((q : ℝ) * ((L : ℝ) * (max 0 Cp) ^ 2) + (L : ℝ) * (max 0 Cp) ^ 2)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine (hpoint H x).trans (add_le_add ?_ le_rfl)
      calc
        _ ≤ ∑ _blk : Fin q, (L : ℝ) * (max 0 Cp) ^ 2 := Finset.sum_le_sum fun blk _ => hwordErr_le L _
        _ = (q : ℝ) * ((L : ℝ) * (max 0 Cp) ^ 2) := by simp
    have hi_blk (blk : Fin q) : Integrable (fun x => wordErr L (S^[blk.1 * L] x)) (η o) := by
      have hm := (hwordErr_m L).comp (S.measurable.iterate (blk.1 * L))
      refine (integrable_const ((L : ℝ) * (max 0 Cp) ^ 2)).mono' hm.aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hwordErr_le L _
    have hint_blk (blk : Fin q) :
        (∫ x, wordErr L (S^[blk.1 * L] x) ∂(η o)) = ∫ x, wordErr L x ∂(η o) := by
      have hmp := hSo.iterate (blk.1 * L)
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable (hwordErr_m L).aestronglyMeasurable).symm
    have hi_rhs : Integrable (fun x =>
        (∑ blk : Fin q, wordErr L (S^[blk.1 * L] x)) + (L : ℝ) * (max 0 Cp) ^ 2) (η o) :=
      (integrable_finsetSum _ fun blk _ => hi_blk blk).add (integrable_const _)
    have hint_le := integral_mono hi_lhs hi_rhs (hpoint H)
    rw [integral_add (integrable_finsetSum _ fun blk _ => hi_blk blk) (integrable_const _),
      integral_finsetSum _ fun blk _ => hi_blk blk] at hint_le
    simp_rw [hint_blk] at hint_le
    have hconst : (∫ _x : X, (L : ℝ) * (max 0 Cp) ^ 2 ∂(η o)) = (L : ℝ) * (max 0 Cp) ^ 2 := by simp
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hint_le
    have hqL : (q : ℝ) * (L : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.div_mul_le_self H L
    have hint_nn : 0 ≤ ∫ x, wordErr L x ∂(η o) := integral_nonneg fun _ => sq_nonneg _
    have h1 : (H : ℝ)⁻¹ * ((q : ℝ) * ∫ x, wordErr L x ∂(η o)) ≤ errFib (idx H) o := by
      dsimp only [errFib]
      rw [inv_mul_le_iff₀ hHp]
      have h2 : (q : ℝ) * (∫ x, wordErr L x ∂(η o)) ≤ (H : ℝ) * ((L : ℝ)⁻¹ * ∫ x, wordErr L x ∂(η o)) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hint_nn
        rw [le_mul_inv_iff₀ hLp]
        exact hqL
      exact h2
    calc
      (H : ℝ)⁻¹ * ∫ x, ‖orbitWord S p H x - WithLp.toLp 2 ((Qmat H (π x)).mulVec (orbitWord S p H x).ofLp)‖ ^ 2 ∂(η o)
          ≤ (H : ℝ)⁻¹ * ((q : ℝ) * (∫ x, wordErr L x ∂(η o)) + (L : ℝ) * (max 0 Cp) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (H : ℝ)⁻¹ * ((q : ℝ) * ∫ x, wordErr L x ∂(η o)) + ((L : ℝ) / (H : ℝ)) * (max 0 Cp) ^ 2 := by
            ring
      _ ≤ errFib (idx H) o + ((L : ℝ) / (H : ℝ)) * (max 0 Cp) ^ 2 := add_le_add h1 le_rfl
  have hLdivH : Tendsto (fun H : ℕ => (Hseq (idx H) : ℝ) / (H : ℝ)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun H : ℕ => ((Hseq (idx H) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (hH_tendsto.comp hidx_top))
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ hinv
    filter_upwards [hidx_sq, eventually_gt_atTop 0] with H hsq hH
    have hHp : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hLp : (0 : ℝ) < Hseq (idx H) := Nat.cast_pos.mpr (hHpos (idx H))
    rw [div_le_iff₀ hHp, le_inv_mul_iff₀ hLp]
    have hsq' : (Hseq (idx H) : ℝ) * (Hseq (idx H) : ℝ) ≤ (H : ℝ) := by exact_mod_cast hsq
    nlinarith
  have hlim_up : Tendsto (fun H : ℕ => errFib (idx H) o + ((Hseq (idx H) : ℝ) / (H : ℝ)) * (max 0 Cp) ^ 2)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, add_zero] using
      (herro.comp hidx_top).add (hLdivH.mul_const ((max 0 Cp) ^ 2))
  exact squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    hupper hlim_up

private lemma periodic_component
    {k : ℕ} (hk : 3 ≤ k)
    {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (Z : CommonFactorRealization sys)
    (hper : IsPeriodicAE (μ.map Z.proj) Z.R)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (i j : Fin k)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (U : Ω ≃ᵐ Ω) (A B : Ω → X) (mC : SubSigmaAlgebra Ω) (L : Ω → ℂ)
    (hU : MeasurePreserving U ν ν)
    (hA : Measurable A) (hB : Measurable B)
    (hUA : ∀ ω, A (U ω) = sys.S i (A ω))
    (_hUB : ∀ ω, B (U ω) = sys.S j (B ω))
    (hmapA : ν.map A = μ) (hmapB : ν.map B = μ)
    (hinv : ∀ s, MeasurableSet[mC.ms] s →
      MeasurableSet[mC.ms] (U ⁻¹' s) ∧ MeasurableSet[mC.ms] (U.symm ⁻¹' s))
    (hleA : MeasurableSpace.comap ((W i).proj ∘ A) (W i).instMS ≤ mC.ms)
    (hleB : MeasurableSpace.comap ((W j).proj ∘ B) (W j).instMS ≤ mC.ms)
    (hsq : IsRelIndepSquare (ν.map (fun ω => (A ω, B ω))) μ (commonFactor sys))
    (hmA : EndpointMarginal ν μ A (W i).proj mC)
    (hmB : EndpointMarginal ν μ B (W j).proj mC)
    (hL : Measurable[mC.ms ⊔ MeasurableSpace.comap B mX] L)
    (hLb : ∃ C : ℝ, ∀ ω, ‖L ω‖ ≤ C)
    (p : X → ℂ) (P : Lp ℂ 2 μ)
    (hp : IsBoundedMeasurable p)
    (hP : (P : X → ℂ) =ᵐ[μ] p)
    (hcent : μ[p | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (hword : HasSublinearWordApprox μ (sys.S i) (W i).proj P)
    (hnz : (∫ ω, barFun p (A ω) * L ω ∂ν) ≠ 0) :
    ∃ (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
      (η : Measure X) (_ : IsProbabilityMeasure η)
      (mD : SubSigmaAlgebra Ω) (Q : Lp ℂ 2 η),
      MeasurePreserving U ρ ρ ∧
      MeasurePreserving (sys.S i) η η ∧
      MeasurePreserving (sys.S j) η η ∧
      ρ.map A = η ∧ ρ.map B = η ∧
      (∀ s, MeasurableSet[mD.ms] s →
        MeasurableSet[mD.ms] (U ⁻¹' s) ∧ MeasurableSet[mD.ms] (U.symm ⁻¹' s)) ∧
      MeasurableSpace.comap ((W i).proj ∘ A) (W i).instMS ≤ mD.ms ∧
      MeasurableSpace.comap ((W j).proj ∘ B) (W j).instMS ≤ mD.ms ∧
      EndpointMarginal ρ η A (W i).proj mD ∧
      EndpointMarginal ρ η B (W j).proj mD ∧
      EndpointProduct ρ η A B (W i).proj (W j).proj ∧
      EndpointDensity ρ A B (W i).proj (W j).proj ∧
      IsRelWeakMixing η (sys.S j) (W j).proj ∧
      Measurable[mD.ms ⊔ MeasurableSpace.comap B mX] L ∧
      (Q : X → ℂ) =ᵐ[η] p ∧
      HasSublinearWordApprox η (sys.S i) (W i).proj Q ∧
      (∀ᵐ ω ∂ρ, (∫ x, barFun p x ∂(condDistrib id (W i).proj η
        ((W i).proj (A ω)))) = 0) ∧
      (∫ ω, barFun p (A ω) * L ω ∂ρ) ≠ 0 := by
  -- 1. Build countably generated U-invariant mD ≤ mC
  obtain ⟨mD, Pset, hmDC, hPc, hPpi, hPuniv, hPgen, hinvD, hleAD, hleBD, hLD⟩ :=
    exists_cg_inv_subsigma U A B (W i).proj (W j).proj mC hinv hleA hleB L hL
  -- 2. Define orbit-invariant maps ψ : X → Z.Z and Φ : Ω → Z.Z
  let ψ : X → Z.Z := repFun Z.R ∘ Z.proj
  have hψ : Measurable ψ := (repFun_measurable Z.R).comp Z.measurable_proj
  let Φ : Ω → Z.Z := ψ ∘ A
  have hΦ : Measurable Φ := hψ.comp hA
  let θ := μ.map ψ
  let ρK := condDistrib id Φ ν
  let ηK := condDistrib id ψ μ
  have hper_X : ∀ᵐ x ∂μ, Z.proj x ∈ PerSet Z.R :=
    ae_of_ae_map Z.measurable_proj.aemeasurable hper
  have hψ_Si : ∀ᵐ x ∂μ, ψ (sys.S i x) = ψ x := by
    filter_upwards [hper_X, Z.semiconj i] with x hx hsemi
    dsimp only [ψ, Function.comp_apply]
    rw [hsemi, repFun_R_inv Z.R hx]
  have hψ_Sj : ∀ᵐ x ∂μ, ψ (sys.S j x) = ψ x := by
    filter_upwards [hper_X, Z.semiconj j] with x hx hsemi
    dsimp only [ψ, Function.comp_apply]
    rw [hsemi, repFun_R_inv Z.R hx]
  have hA_mp : MeasurePreserving A ν μ := ⟨hA, hmapA⟩
  have hΦ_U : ∀ᵐ ω ∂ν, Φ (U ω) = Φ ω := by
    filter_upwards [hA_mp.quasiMeasurePreserving.ae hψ_Si] with ω hω
    dsimp only [Φ, Function.comp_apply]
    rw [hUA ω]
    exact hω
  have hZ_AB := ae_eq_Z_proj_AB sys Z A B hA hB hsq
  have hΦA : ∀ᵐ ω ∂ν, Φ ω = ψ (A ω) := Eventually.of_forall fun _ => rfl
  have hΦB : ∀ᵐ ω ∂ν, Φ ω = ψ (B ω) := by
    filter_upwards [hZ_AB] with ω hω
    exact congrArg (repFun Z.R) hω
  -- 3. Factor maps qi : (W i).Y → Z.Z and qj : (W j).Y → Z.Z
  have hψ_comap : ∀ s : Set Z.Z, MeasurableSet s →
      MeasurableSet[(SubSigmaAlgebra.comap Z.proj Z.measurable_proj).ms] (ψ ⁻¹' s) :=
    fun s hs => ⟨repFun Z.R ⁻¹' s, repFun_measurable Z.R hs, rfl⟩
  have hex_fac (l : Fin k) : ∃ ql : (W l).Y → Z.Z, Measurable ql ∧ ∀ᵐ x ∂μ, ψ x = ql ((W l).proj x) := by
    obtain ⟨l', hll'⟩ : ∃ l' : Fin k, l ≠ l' := by
      by_cases h0 : l = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [h0]; intro he; have := congrArg Fin.val he; simp at this
      · exact ⟨⟨0, by omega⟩, h0⟩
    refine exists_factor_map_of_aeLe ψ hψ (W l).proj (W l).measurable_proj ?_
    rintro s ⟨E, hEm, rfl⟩
    obtain ⟨t, htm, hst⟩ := Z.comap_ae_eq.1 _ (hψ_comap E hEm)
    have hsub : (commonFactor sys).ms ≤ (pairInvFactor sys l l').ms :=
      inf_le_left.trans (iInf_le_of_le l (iInf_le_of_le l' (iInf_le _ hll')))
    obtain ⟨u, hum, htu⟩ := hW.contains_pairInv l l' hll' t (hsub t htm)
    exact ⟨u, hum, hst.trans htu⟩
  obtain ⟨qi, hqi, hfaci⟩ := hex_fac i
  obtain ⟨qj, hqj, hfacj⟩ := hex_fac j
  -- 4. Collect all θ-a.e. fiber properties
  obtain ⟨hmapΦ, hmapA_ae⟩ := ae_map_eq_condDistrib A hA hmapA ψ hψ Φ hΦ hΦA
  obtain ⟨_, hmapB_ae⟩ := ae_map_eq_condDistrib B hB hmapB ψ hψ Φ hΦ hΦB
  have hU_ae : ∀ᵐ o ∂θ, MeasurePreserving U (ρK o) (ρK o) := by
    dsimp only [θ]
    rw [← hmapΦ]
    exact ae_mp_of_ae_inv (ν := ν) U hU Φ hΦ hΦ_U
  have hSi_ae := ae_mp_of_ae_inv (ν := μ) (sys.S i) (sys.measurePreserving i) ψ hψ hψ_Si
  have hSj_ae := ae_mp_of_ae_inv (ν := μ) (sys.S j) (sys.measurePreserving j) ψ hψ hψ_Sj
  have hmA_ae := ae_endpointMarginal_of_disint A hA hmapA (W i).proj (W i).measurable_proj
    ψ hψ Φ hΦ hΦA qi hqi hfaci mC mD hmDC Pset hPc hPpi hPuniv hPgen hleAD hmA
  have hmB_ae := ae_endpointMarginal_of_disint B hB hmapB (W j).proj (W j).measurable_proj
    ψ hψ Φ hΦ hΦB qj hqj hfacj mC mD hmDC Pset hPc hPpi hPuniv hPgen hleBD hmB
  have hprod_ae := ae_endpointProduct_of_disint hk sys Z W hW i j A B hA hB hmapA hmapB
    hsq ψ hψ hψ_comap Φ hΦ hΦA hΦB qi hqi hfaci qj hqj hfacj
  have hdens_ae := ae_endpointDensity_of_periodic sys Z hper W i j A B hA hB hmapA hmapB
    hsq Φ hΦ hΦA
  have hmix_ae := ae_relWeakMixing_of_disint (sys.S j) (sys.measurePreserving j)
    (W j).proj (W j).T (W j).measurable_proj (W j).semiconj (hW.relWeakMixing j)
    ψ hψ hψ_Sj qj hqj hfacj
  have hword_ae := ae_sublinearWordApprox_of_disint (sys.S i) (sys.measurePreserving i)
    (W i).proj (W i).T (W i).measurable_proj (W i).semiconj ψ hψ hψ_Si p P hp hP hword
  have hcdi_ae := ae_condDistrib_eq_of_factor (W i).proj (W i).measurable_proj ψ hψ qi hqi hfaci
  -- 5. Centering of barFun p on fibers of ηK o
  have hcent_bar_μ : ∀ᵐ x ∂μ, (∫ y, barFun p y ∂(condDistrib id (W i).proj μ ((W i).proj x))) = 0 := by
    have hce_bar : μ[barFun p | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 := by
      -- Since μ[p | W_i] = 0, its conjugate is 0!
      have : IsFiniteMeasure (μ.trim (W i).sigmaAlgebra.le) := isFiniteMeasure_trim _
      have : SigmaFinite (μ.trim (W i).sigmaAlgebra.le) := inferInstance
      refine (ae_eq_condExp_of_forall_setIntegral_eq (W i).sigmaAlgebra.le (bounded_bar hp).integrable
        (fun _ _ _ => (integrable_const 0).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable).symm
      intro s hs _
      have hbar_int : (∫ x in s, barFun p x ∂μ) = starRingEnd ℂ (∫ x in s, p x ∂μ) := by
        dsimp only [barFun]; exact integral_conj
      rw [hbar_int, ← setIntegral_condExp (W i).sigmaAlgebra.le hp.integrable hs]
      have hz : (∫ x in s, μ[p | (W i).sigmaAlgebra.ms] x ∂μ) = 0 := by
        rw [setIntegral_congr_ae ((W i).sigmaAlgebra.le s hs)
          (hcent.mono fun x hx _ => hx)]
        simp
      rw [hz, map_zero, integral_zero]
    -- Relate μ[barFun p | W_i] to ∫ y, barFun p y ∂κ_i (π_i x)
    let kbar : X → ℂ := fun x => ∫ y, barFun p y ∂(condDistrib id (W i).proj μ ((W i).proj x))
    have hkbar_bm : IsBoundedMeasurable kbar := by
      obtain ⟨Cp, hCp⟩ := (bounded_bar hp).2
      refine ⟨((bounded_bar hp).1.stronglyMeasurable.integral_kernel.measurable).comp (W i).measurable_proj,
        max 0 Cp, fun x => ?_⟩
      have hb := norm_integral_le_of_norm_le_const (μ := condDistrib id (W i).proj μ ((W i).proj x))
        (C := max 0 Cp) (f := barFun p)
        (Eventually.of_forall fun y => (hCp y).trans (le_max_right _ _))
      simpa using hb
    have hce_eq : μ[barFun p | (W i).sigmaAlgebra.ms] =ᵐ[μ] kbar := by
      have : IsFiniteMeasure (μ.trim (W i).sigmaAlgebra.le) := isFiniteMeasure_trim _
      have : SigmaFinite (μ.trim (W i).sigmaAlgebra.le) := inferInstance
      refine (ae_eq_condExp_of_forall_setIntegral_eq (W i).sigmaAlgebra.le (bounded_bar hp).integrable
        (fun _ _ _ => hkbar_bm.integrable.integrableOn) ?_
        (((bounded_bar hp).1.stronglyMeasurable.integral_kernel.measurable).comp
          (comap_measurable (W i).proj)).stronglyMeasurable.aestronglyMeasurable).symm
      rintro s ⟨E, hEm, rfl⟩ _
      rw [← integral_indicator ((W i).measurable_proj hEm), ← integral_indicator ((W i).measurable_proj hEm)]
      have hG_m : Measurable (fun z : (W i).Y × X => E.indicator (fun _ => (1 : ℂ)) z.1 * barFun p z.2) :=
        ((measurable_const.indicator hEm).comp measurable_fst).mul ((bounded_bar hp).1.comp measurable_snd)
      have heq1 : ((W i).proj ⁻¹' E).indicator (barFun p) =
          fun x => E.indicator (fun _ => (1 : ℂ)) ((W i).proj x) * barFun p x := by
        ext x; by_cases h : (W i).proj x ∈ E <;> simp [h]
      have heq2 : ((W i).proj ⁻¹' E).indicator kbar =
          fun x => E.indicator (fun _ => (1 : ℂ)) ((W i).proj x) *
            (∫ y, barFun p y ∂(condDistrib id (W i).proj μ ((W i).proj x))) := by
        ext x; by_cases h : (W i).proj x ∈ E <;> simp [kbar, h]
      rw [heq1, heq2, ← integral_on_fibers (W i).proj (W i).measurable_proj _ hG_m.aestronglyMeasurable
        (heq1 ▸ (bounded_bar hp).integrable.indicator ((W i).measurable_proj hEm))]
      have hmap : (∫ w, E.indicator (fun _ => (1 : ℂ)) w * (∫ y, barFun p y ∂(condDistrib id (W i).proj μ w)) ∂(μ.map (W i).proj)) =
          ∫ x, E.indicator (fun _ => (1 : ℂ)) ((W i).proj x) *
            (∫ y, barFun p y ∂(condDistrib id (W i).proj μ ((W i).proj x))) ∂μ :=
        integral_map (W i).measurable_proj.aemeasurable
          ((measurable_const.indicator hEm).mul (bounded_bar hp).1.stronglyMeasurable.integral_kernel.measurable).aestronglyMeasurable
      rw [← hmap]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only; exact (integral_const_mul _ _).symm
    filter_upwards [hce_eq, hce_bar] with x h1 h2
    exact h1.symm.trans h2
  have hcent_ae : ∀ᵐ o ∂θ, ∀ᵐ ω ∂(ρK o),
      (∫ x, barFun p x ∂(condDistrib id (W i).proj (ηK o) ((W i).proj (A ω)))) = 0 := by
    have hfib := ae_on_fibers ψ hψ hcent_bar_μ
    filter_upwards [hmapA_ae, hcdi_ae, hfib] with o hmapAo hcdio hfo
    have hA_o : MeasurePreserving A (ρK o) (ηK o) := ⟨hA, hmapAo⟩
    have hπA_o : MeasurePreserving ((W i).proj ∘ A) (ρK o) ((ηK o).map (W i).proj) :=
      ⟨(W i).measurable_proj.comp hA, by rw [← Measure.map_map (W i).measurable_proj hA, hmapAo]⟩
    filter_upwards [hA_o.quasiMeasurePreserving.ae hfo, hπA_o.quasiMeasurePreserving.ae hcdio] with ω h1 h2
    rw [show (condDistrib id (W i).proj (ηK o)) ((W i).proj (A ω)) =
        (condDistrib id (W i).proj μ) ((W i).proj (A ω)) from h2]
    exact h1
  -- 6. Combine all θ-a.e. conditions and pick an o with nonzero correlation!
  have hgood : ∀ᵐ o ∂θ,
      MeasurePreserving U (ρK o) (ρK o) ∧
      MeasurePreserving (sys.S i) (ηK o) (ηK o) ∧
      MeasurePreserving (sys.S j) (ηK o) (ηK o) ∧
      (ρK o).map A = ηK o ∧ (ρK o).map B = ηK o ∧
      EndpointMarginal (ρK o) (ηK o) A (W i).proj mD ∧
      EndpointMarginal (ρK o) (ηK o) B (W j).proj mD ∧
      EndpointProduct (ρK o) (ηK o) A B (W i).proj (W j).proj ∧
      EndpointDensity (ρK o) A B (W i).proj (W j).proj ∧
      IsRelWeakMixing (ηK o) (sys.S j) (W j).proj ∧
      HasSublinearWordApprox (ηK o) (sys.S i) (W i).proj (hp.memLp_two (μ := ηK o) |>.toLp p) ∧
      (∀ᵐ ω ∂(ρK o), (∫ x, barFun p x ∂(condDistrib id (W i).proj (ηK o) ((W i).proj (A ω)))) = 0) := by
    filter_upwards [hU_ae, hSi_ae, hSj_ae, hmapA_ae, hmapB_ae, hmA_ae, hmB_ae,
      hprod_ae, hdens_ae, hmix_ae, hword_ae, hcent_ae]
      with o h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hex_o : ∃ o : Z.Z,
      (MeasurePreserving U (ρK o) (ρK o) ∧
      MeasurePreserving (sys.S i) (ηK o) (ηK o) ∧
      MeasurePreserving (sys.S j) (ηK o) (ηK o) ∧
      (ρK o).map A = ηK o ∧ (ρK o).map B = ηK o ∧
      EndpointMarginal (ρK o) (ηK o) A (W i).proj mD ∧
      EndpointMarginal (ρK o) (ηK o) B (W j).proj mD ∧
      EndpointProduct (ρK o) (ηK o) A B (W i).proj (W j).proj ∧
      EndpointDensity (ρK o) A B (W i).proj (W j).proj ∧
      IsRelWeakMixing (ηK o) (sys.S j) (W j).proj ∧
      HasSublinearWordApprox (ηK o) (sys.S i) (W i).proj (hp.memLp_two (μ := ηK o) |>.toLp p) ∧
      (∀ᵐ ω ∂(ρK o), (∫ x, barFun p x ∂(condDistrib id (W i).proj (ηK o) ((W i).proj (A ω)))) = 0)) ∧
      (∫ ω, barFun p (A ω) * L ω ∂(ρK o)) ≠ 0 := by
    by_contra hno
    push Not at hno
    have hzero_ae : ∀ᵐ o ∂(ν.map Φ), (∫ ω, barFun p (A ω) * L ω ∂(ρK o)) = 0 := by
      rw [hmapΦ]
      filter_upwards [hgood] with o ho
      exact hno o ho
    have hL_full : Measurable L := hL.mono (sup_le mC.le hB.comap_le) le_rfl
    obtain ⟨Cp, hCp⟩ := (bounded_bar hp).2
    obtain ⟨CL, hCL⟩ := hLb
    have hFL_int : Integrable (fun ω => barFun p (A ω) * L ω) ν := by
      refine (integrable_const (max 0 Cp * max 0 CL)).mono'
        (((bounded_bar hp).1.comp hA).mul hL_full).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [norm_mul]
      exact mul_le_mul ((hCp _).trans (le_max_right _ _)) ((hCL _).trans (le_max_right _ _))
        (norm_nonneg _) (le_max_left _ _)
    have hdis := integral_on_fibers Φ hΦ (fun z : Z.Z × Ω => barFun p (A z.2) * L z.2)
      ((((bounded_bar hp).1.comp hA).mul hL_full).comp measurable_snd).aestronglyMeasurable hFL_int
    apply hnz
    rw [← hdis]
    calc
      _ = ∫ _o : Z.Z, (0 : ℂ) ∂(ν.map Φ) := integral_congr_ae hzero_ae
      _ = 0 := integral_zero _ _
  obtain ⟨o, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, h13⟩ := hex_o
  exact ⟨ρK o, inferInstance, ηK o, inferInstance, mD, hp.memLp_two.toLp p,
    h1, h2, h3, h4, h5, hinvD, hleAD, hleBD, h6, h7, h8, h9, h10, hLD,
    hp.memLp_two.coeFn_toLp, h11, h12, h13⟩

private lemma component_contradiction
    {k : ℕ}
    {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hGHWXZ : GHWXZSpectralLemmaInput)
    (i j : Fin k)
    {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (η : Measure X) [IsProbabilityMeasure η]
    (U : Ω ≃ᵐ Ω) (A B : Ω → X) (mD : SubSigmaAlgebra Ω) (L : Ω → ℂ)
    (hA : Measurable A) (hB : Measurable B)
    (hUA : ∀ ω, A (U ω) = sys.S i (A ω))
    (hUB : ∀ ω, B (U ω) = sys.S j (B ω))
    (hU : MeasurePreserving U ρ ρ)
    (hSi : MeasurePreserving (sys.S i) η η)
    (hSj : MeasurePreserving (sys.S j) η η)
    (hmapA : ρ.map A = η) (hmapB : ρ.map B = η)
    (hinv : ∀ s, MeasurableSet[mD.ms] s →
      MeasurableSet[mD.ms] (U ⁻¹' s) ∧ MeasurableSet[mD.ms] (U.symm ⁻¹' s))
    (hleA : MeasurableSpace.comap ((W i).proj ∘ A) (W i).instMS ≤ mD.ms)
    (hleB : MeasurableSpace.comap ((W j).proj ∘ B) (W j).instMS ≤ mD.ms)
    (hmA : EndpointMarginal ρ η A (W i).proj mD)
    (hmB : EndpointMarginal ρ η B (W j).proj mD)
    (hprod : EndpointProduct ρ η A B (W i).proj (W j).proj)
    (hdens : EndpointDensity ρ A B (W i).proj (W j).proj)
    (hmix : IsRelWeakMixing η (sys.S j) (W j).proj)
    (hL : Measurable[mD.ms ⊔ MeasurableSpace.comap B mX] L)
    (hLb : ∃ C : ℝ, ∀ ω, ‖L ω‖ ≤ C)
    (p : X → ℂ) (Q : Lp ℂ 2 η)
    (hp : IsBoundedMeasurable p)
    (hQ : (Q : X → ℂ) =ᵐ[η] p)
    (hword : HasSublinearWordApprox η (sys.S i) (W i).proj Q)
    (hcent : ∀ᵐ ω ∂ρ, (∫ x, barFun p x ∂(condDistrib id (W i).proj η
      ((W i).proj (A ω)))) = 0)
    (hnz : (∫ ω, barFun p (A ω) * L ω ∂ρ) ≠ 0) : False := by
  have hD : Q ∈ besselOrthSubspace η (sys.S i) (W i).proj :=
    (proposition_3_word_distance η (sys.S i) hSi (W i).proj (W i).T
      (W i).measurable_proj (W i).semiconj Q).2.mpr hword
  obtain ⟨V, hV, hVB⟩ :=
    hGHWXZ ρ η η U (sys.S i) (sys.S j) (W i).T (W j).T
      A B (W i).proj (W j).proj mD
      hU hSi hSj hA hB (W i).measurable_proj (W j).measurable_proj
      hUA hUB (W i).semiconj (W j).semiconj hmapA hmapB
      hinv hleA hleB hmA hmB hprod hdens hmix L hL hLb
  have hinner : inner ℂ Q V = 0 := by
    have h : inner ℂ V Q = 0 := hD V hVB
    rw [← inner_conj_symm, h, map_zero]
  have hleft : (∫ x, barFun p x * V x ∂η) = 0 := by
    rw [← hinner, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ] with x hx
    change starRingEnd ℂ (p x) * V x = V x * starRingEnd ℂ (Q x)
    rw [hx, mul_comm]
  have hright :
      (∫ ω, (∫ x, barFun p x ∂(condDistrib id (W i).proj η
        ((W i).proj (A ω)))) * L ω ∂ρ) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℂ) ∂ρ := by
        apply integral_congr_ae
        filter_upwards [hcent] with ω hω
        rw [hω, zero_mul]
      _ = 0 := integral_zero _ _
  have he := hV (barFun p) (bounded_bar hp)
  rw [hleft, hright, sub_zero] at he
  exact hnz he.symm

private lemma orthogonal_path_contradiction
    {k : ℕ} (hk : 3 ≤ k)
    {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (Z : CommonFactorRealization sys)
    (hper : IsPeriodicAE (μ.map Z.proj) Z.R)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (hGHWXZ : GHWXZSpectralLemmaInput)
    (lam : SelectedJoining sys W) (hpair : lam.HasPairMarginals)
    (a : Fin k → X → ℂ) (ha : ∀ l, IsBoundedMeasurable (a l))
    (hnz : (∫ y : Fin k → X, ∏ l, a l (y l) ∂lam.law) ≠ 0)
    (i : Fin k) (p : X → ℂ) (P : Lp ℂ 2 μ)
    (hp : IsBoundedMeasurable p) (he : a i = barFun p)
    (hP : (P : X → ℂ) =ᵐ[μ] p)
    (hcent : μ[p | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (hD : P ∈ besselOrthSubspace μ (sys.S i) (W i).proj) : False := by
  let z : Fin k := ⟨0, by omega⟩
  let c : Fin k ≃ Fin k := Equiv.swap z i
  let j : Fin k := c ⟨k - 1, by omega⟩
  have hc : c ⟨0, by omega⟩ = i := Equiv.swap_apply_left z i
  have hpath := lemma_6_path_coupling hk sys W lam hpair a ha hnz c
  dsimp only at hpath
  rw [hc] at hpath
  obtain ⟨Ω, mΩ, hSB, hNE, ν, hν, U, A, B, mC, L,
    hU, hA, hB, hUA, hUB, hmapA, hmapB, hinv, hleA, hleB,
    hsq, hmA, hmB, hL, hLb, hcorr⟩ := hpath
  rw [he] at hcorr
  have hword :=
    (proposition_3_word_distance μ (sys.S i) (sys.measurePreserving i)
      (W i).proj (W i).T (W i).measurable_proj (W i).semiconj P).2.mp hD
  obtain ⟨ρ, hρ, η, hη, mD, Q, hU', hSi, hSj, hmapA', hmapB',
    hinv', hleA', hleB', hmA', hmB', hprod, hdens, hmix, hL',
    hQ, hword', hcent', hcorr'⟩ :=
    periodic_component hk sys Z hper W hW i j ν U A B mC L
      hU hA hB hUA hUB hmapA hmapB hinv hleA hleB hsq hmA hmB
      hL hLb p P hp hP hcent hword hcorr
  exact component_contradiction sys W hGHWXZ i j ρ η U A B mD L
    hA hB hUA hUB hU' hSi hSj hmapA' hmapB' hinv' hleA' hleB'
    hmA' hmB' hprod hdens hmix hL' hLb p Q hp hQ hword' hcent' hcorr'

/-- **Theorem 2 (`thm:main`, §§1, 5)**:
Directional-factor conditional Bessel orthogonality criterion for pointwise convergence of
commuting ergodic averages at length `k ≥ 3` assuming `P(k - 1)`. -/
theorem theorem_2_main_bessel_orth
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (Z : CommonFactorRealization sys)
    (hper : IsPeriodicAE (μ.map Z.proj) Z.R)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (hGHWXZ : GHWXZSpectralLemmaInput)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (i₀ : Fin k)
    (horth : ∀ u ∈ boundedBesselSubspace μ (sys.S i₀) (W i₀).proj,
      inner ℂ ((hf i₀).centeredToLp (W i₀).sigmaAlgebra) u = 0) :
    ConvergesAE sys f := by
  by_contra hnot
  obtain ⟨g, lam, hg, hge, hcent, hpair, hnz⟩ :=
    exists_selected_joining_of_not_convergesAE hk sys hPk W hW f hf hnot
  have horth' : ∀ u ∈ boundedBesselSubspace μ (sys.S i₀) (W i₀).proj,
      inner ℂ ((hg i₀).memLp_two.toLp (g i₀)) u = 0 := by
    intro u hu
    rw [centered_rep (hf i₀) (hg i₀) (W i₀).sigmaAlgebra (hge i₀)]
    exact horth u hu
  obtain ⟨j, hij⟩ : ∃ j : Fin k, i₀ ≠ j := by
    by_cases h : i₀ = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [h]
      intro he
      have := congrArg Fin.val he
      simp at this
    · exact ⟨⟨0, by omega⟩, h⟩
  obtain ⟨a, p, P, ha, hp, he, hP, hCp, hD, hna⟩ :=
    exists_orthogonal_replacement hk sys W lam i₀ j hij g hg
      (hcent i₀) horth' hnz
  exact orthogonal_path_contradiction hk sys Z hper W hW hGHWXZ
    lam hpair a ha hna j p P hp he hP hCp hD

private noncomputable def circlePolynomial (s : Finset ℤ) (d : ℤ → ℂ)
    (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ n ∈ s, d n * AddCircle.fourier n t

private lemma fourier_span_representation
    (P : C(AddCircle (1 : ℝ), ℂ))
    (hP : P ∈ Submodule.span ℂ
      (Set.range (fun n : ℤ => (AddCircle.fourier n :
        C(AddCircle (1 : ℝ), ℂ))))) :
    ∃ (s : Finset ℤ) (d : ℤ → ℂ),
      ∀ t : AddCircle (1 : ℝ), P t = circlePolynomial s d t := by
  induction hP using Submodule.span_induction with
  | mem Q hQ =>
      obtain ⟨n, rfl⟩ := hQ
      exact ⟨{n}, fun _ => 1, fun t => by simp [circlePolynomial]⟩
  | zero =>
      exact ⟨∅, fun _ => 0, fun t => by simp [circlePolynomial]⟩
  | add P Q _ _ hP hQ =>
      obtain ⟨s, d, hd⟩ := hP
      obtain ⟨r, e, he⟩ := hQ
      refine ⟨s ∪ r, fun n => (if n ∈ s then d n else 0) +
        (if n ∈ r then e n else 0), ?_⟩
      intro t
      have hs :
          (∑ n ∈ s ∪ r, (if n ∈ s then d n else 0) *
            (AddCircle.fourier n t : ℂ)) =
          circlePolynomial s d t := by
        unfold circlePolynomial
        rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := s) (s₂ := r))
          (f := fun n => (if n ∈ s then d n else 0) * (AddCircle.fourier n t : ℂ))
          (by intro n _ hn; simp [hn])]
        apply Finset.sum_congr rfl
        intro n hn
        simp [hn]
      have hr :
          (∑ n ∈ s ∪ r, (if n ∈ r then e n else 0) *
            (AddCircle.fourier n t : ℂ)) =
          circlePolynomial r e t := by
        unfold circlePolynomial
        rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := r))
          (f := fun n => (if n ∈ r then e n else 0) * (AddCircle.fourier n t : ℂ))
          (by intro n _ hn; simp [hn])]
        apply Finset.sum_congr rfl
        intro n hn
        simp [hn]
      change P t + Q t = _
      rw [hd, he]
      unfold circlePolynomial
      simp only [add_mul, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) hs.symm hr.symm
  | smul c P _ hP =>
      obtain ⟨s, d, hd⟩ := hP
      refine ⟨s, fun n => c * d n, ?_⟩
      intro t
      change c * P t = _
      rw [hd]
      simp only [circlePolynomial, Finset.mul_sum, mul_assoc]

private lemma complex_lp_norm_sq
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F : Lp ℂ 2 μ) :
    ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private lemma complex_lp_norm_sq_of_ae
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (F : Lp ℂ 2 μ) (f : X → ℂ) (he : (F : X → ℂ) =ᵐ[μ] f) :
    ‖F‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [complex_lp_norm_sq]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

private noncomputable def circleToLp
    (ρ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ρ] :
    C(AddCircle (1 : ℝ), ℂ) →L[ℂ] Lp ℂ 2 ρ :=
  ContinuousMap.toLp 2 ρ ℂ

private lemma circleToLp_ae
    (ρ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ρ]
    (P : C(AddCircle (1 : ℝ), ℂ)) :
    (circleToLp ρ P : AddCircle (1 : ℝ) → ℂ) =ᵐ[ρ] P := by
  exact ContinuousMap.coeFn_toLp ρ P

private lemma fourier_l2_density
    (ρ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ρ]
    (f : AddCircle (1 : ℝ) → ℂ) (hf : IsBoundedMeasurable f)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : C(AddCircle (1 : ℝ), ℂ),
      P ∈ Submodule.span ℂ
        (Set.range (fun n : ℤ => (AddCircle.fourier n :
          C(AddCircle (1 : ℝ), ℂ)))) ∧
      Integrable (fun t => ‖P t - f t‖ ^ 2) ρ ∧
      (∫ t, ‖P t - f t‖ ^ 2 ∂ρ) ≤ δ ^ 2 := by
  let T := circleToLp ρ
  let F : Lp ℂ 2 ρ := hf.memLp_two.toLp f
  let D := Submodule.span ℂ
    (Set.range (fun n : ℤ => (AddCircle.fourier n :
      C(AddCircle (1 : ℝ), ℂ))))
  have hd : DenseRange T := by
    unfold T circleToLp
    apply ContinuousMap.toLp_denseRange
    norm_num
  have hD : D.topologicalClosure = ⊤ :=
    AddCircle.span_fourier_closure_eq_top
  have hr : Set.range T ⊆ closure (T '' (D : Set C(AddCircle (1 : ℝ), ℂ))) := by
    rintro _ ⟨P, rfl⟩
    apply image_closure_subset_closure_image T.continuous
    refine ⟨P, ?_, rfl⟩
    change P ∈ D.topologicalClosure
    rw [hD]
    exact Submodule.mem_top
  have hF := closure_minimal hr isClosed_closure (hd F)
  obtain ⟨_, ⟨P, hP, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hF δ hδ
  have he : ((T P - F : Lp ℂ 2 ρ) : AddCircle (1 : ℝ) → ℂ) =ᵐ[ρ]
      fun t => P t - f t := by
    have hf' : (F : AddCircle (1 : ℝ) → ℂ) =ᵐ[ρ] f :=
      hf.memLp_two.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (T P) F, circleToLp_ae ρ P, hf'] with t ht hp ht'
    rw [ht, Pi.sub_apply, ht']
    exact congrArg (fun z => z - f t) hp
  refine ⟨P, hP, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm
      ((P.continuous.measurable.sub hf.1).aestronglyMeasurable)).mp
      ((Lp.memLp (T P - F)).ae_eq he)
  · rw [← complex_lp_norm_sq_of_ae (T P - F) _ he]
    rw [dist_comm, dist_eq_norm] at hdist
    exact pow_le_pow_left₀ (norm_nonneg _) hdist.le 2

private lemma singular_polynomial_approximation
    (σ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure σ]
    (hs : σ.MutuallySingular AddCircle.haarAddCircle)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s : Finset ℤ) (d : ℤ → ℂ),
      (∫ t, ‖circlePolynomial s d t - 1‖ ^ 2 ∂σ) ≤ δ ^ 2 ∧
      (∫ t, ‖circlePolynomial s d t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ δ ^ 2 := by
  obtain ⟨E, hE, hH, hσ⟩ := hs.symm
  let f : AddCircle (1 : ℝ) → ℂ := E.indicator (fun _ => 1)
  have hf : IsBoundedMeasurable f := by
    refine ⟨measurable_const.indicator hE, 1, ?_⟩
    intro t
    by_cases ht : t ∈ E
    · simp [f, ht]
    · simp [f, ht]
  have hfσ : ∀ᵐ t ∂σ, f t = 1 := by
    have hmem : ∀ᵐ t ∂σ, t ∈ E := by
      rw [ae_iff]
      exact hσ
    filter_upwards [hmem] with t ht
    simp [f, ht]
  have hfH : ∀ᵐ t ∂AddCircle.haarAddCircle, f t = 0 := by
    have hmem : ∀ᵐ t ∂AddCircle.haarAddCircle, t ∉ E := by
      rw [ae_iff]
      simpa using hH
    filter_upwards [hmem] with t ht
    simp [f, ht]
  obtain ⟨P, hP, hi, hδ'⟩ :=
    fourier_l2_density (σ + AddCircle.haarAddCircle) f hf δ hδ
  obtain ⟨s, d, hd⟩ := fourier_span_representation P hP
  rw [integrable_add_measure] at hi
  rw [integral_add_measure hi.1 hi.2] at hδ'
  have hσeq : (∫ t, ‖P t - f t‖ ^ 2 ∂σ) =
      ∫ t, ‖circlePolynomial s d t - 1‖ ^ 2 ∂σ := by
    apply integral_congr_ae
    filter_upwards [hfσ] with t ht
    rw [hd, ht]
  have hHeq : (∫ t, ‖P t - f t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ t, ‖circlePolynomial s d t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hfH] with t ht
    rw [hd, ht, sub_zero]
  rw [hσeq, hHeq] at hδ'
  have hnσ : 0 ≤ ∫ t, ‖circlePolynomial s d t - 1‖ ^ 2 ∂σ :=
    integral_nonneg fun _ => sq_nonneg _
  have hnH : 0 ≤ ∫ t, ‖circlePolynomial s d t‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_nonneg fun _ => sq_nonneg _
  exact ⟨s, d, by linarith, by linarith⟩

private lemma signed_power_preserving
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ) (n : ℤ) :
    MeasurePreserving (zpowMap S n) μ μ := by
  have hi : MeasurePreserving S.symm μ μ := by
    refine ⟨S.symm.measurable, ?_⟩
    calc
      μ.map S.symm = (μ.map S).map S.symm :=
        congrArg (fun ν : Measure X => ν.map S.symm) hS.map_eq.symm
      _ = μ := by
        rw [Measure.map_map S.symm.measurable S.measurable]
        have he : S.symm ∘ S = id := funext fun x => S.symm_apply_apply x
        rw [he, Measure.map_id]
  cases n with
  | ofNat m =>
      have he : ⇑(zpowMap S (Int.ofNat m)) = S^[m] := by
        change ⇑((S.toEquiv : Equiv.Perm X) ^ (m : ℤ)) = S^[m]
        simp [Equiv.Perm.coe_pow]
      rw [he]
      exact hS.iterate m
  | negSucc m =>
      have he : ⇑(zpowMap S (Int.negSucc m)) = S.symm^[m + 1] := by
        change ⇑((S.toEquiv : Equiv.Perm X) ^ (Int.negSucc m)) = S.symm^[m + 1]
        simp [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
      rw [he]
      exact hi.iterate (m + 1)

private lemma signed_power_sub_apply
    {X : Type} [MeasurableSpace X]
    (S : X ≃ᵐ X) (n m : ℤ) (x : X) :
    zpowMap S (n - m) (zpowMap S m x) = zpowMap S n x := by
  have he (a : ℤ) :
      (zpowMap S a).toEquiv = (S.toEquiv : Equiv.Perm X) ^ a := by
    cases a <;> rfl
  change (zpowMap S (n - m)).toEquiv ((zpowMap S m).toEquiv x) =
    (zpowMap S n).toEquiv x
  rw [he, he, he, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]

private noncomputable def shiftLp
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (F : Lp ℂ 2 μ) (n : ℤ) : Lp ℂ 2 μ :=
  ((Lp.memLp F).comp_measurePreserving (signed_power_preserving S hS n)).toLp
    (fun x => F (zpowMap S n x))

private lemma shiftLp_ae
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (F : Lp ℂ 2 μ) (n : ℤ) :
    (shiftLp S hS F n : X → ℂ) =ᵐ[μ] fun x => F (zpowMap S n x) :=
  MemLp.coeFn_toLp _

private lemma shiftLp_zero
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (F : Lp ℂ 2 μ) :
    shiftLp S hS F 0 = F := by
  apply Lp.ext
  filter_upwards [shiftLp_ae S hS F 0] with x hx
  have hz : zpowMap S 0 x = x := by
    change (((S.toEquiv : Equiv.Perm X) ^ ((0 : ℕ) : ℤ)) x) = x
    simp
  rw [hx, hz]

private lemma shiftLp_inner
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (F G : Lp ℂ 2 μ) (m n : ℤ) :
    inner ℂ (shiftLp S hS F m) (shiftLp S hS G n) =
      ∫ x, G (zpowMap S (n - m) x) * starRingEnd ℂ (F x) ∂μ := by
  let H : X → ℂ := fun x => G (zpowMap S (n - m) x) * starRingEnd ℂ (F x)
  have hH : Measurable H :=
    ((Lp.stronglyMeasurable G).measurable.comp (zpowMap S (n - m)).measurable).mul
      (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable F).measurable)
  have hm := signed_power_preserving S hS m
  calc
    _ = ∫ x, H (zpowMap S m x) ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [shiftLp_ae S hS F m, shiftLp_ae S hS G n] with x hx hy
      change shiftLp S hS G n x * starRingEnd ℂ (shiftLp S hS F m x) =
        G (zpowMap S (n - m) (zpowMap S m x)) * starRingEnd ℂ (F (zpowMap S m x))
      rw [hx, hy, signed_power_sub_apply]
    _ = ∫ x, H x ∂μ.map (zpowMap S m) :=
      (integral_map hm.measurable.aemeasurable hH.aestronglyMeasurable).symm
    _ = _ := by rw [hm.map_eq]

private lemma shiftLp_adjoint
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (F G : Lp ℂ 2 μ) (n : ℤ) :
    inner ℂ (shiftLp S hS F n) G = inner ℂ F (shiftLp S hS G (-n)) := by
  have h₁ := shiftLp_inner S hS F G n 0
  have h₂ := shiftLp_inner S hS F G 0 (-n)
  rw [shiftLp_zero, zero_sub] at h₁
  rw [shiftLp_zero, sub_zero] at h₂
  exact h₁.trans h₂.symm

private lemma lp_sum_ae
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (v : ℤ → Lp ℂ 2 μ) (g : ℤ → X → ℂ)
    (hv : ∀ n, (v n : X → ℂ) =ᵐ[μ] g n)
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ((∑ n ∈ s, d n • v n : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
      fun x => ∑ n ∈ s, d n * g n x := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ..
  | @insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      filter_upwards [Lp.coeFn_add (d n • v n) (∑ m ∈ s, d m • v m),
        Lp.coeFn_smul (d n) (v n), hv n, ih] with x hx hs hvn ht
      rw [hx, Pi.add_apply, hs, Pi.smul_apply, hvn, ht]
      rfl

private lemma complex_inner_self_cast
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x : E) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

private lemma gram_distance
    {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℤ → E) (w : ℤ → H)
    (h : ∀ m n, inner ℂ (v m) (v n) = inner ℂ (w m) (w n))
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ‖v 0 - ∑ n ∈ s, d n • v n‖ ^ 2 =
      ‖w 0 - ∑ n ∈ s, d n • w n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← complex_inner_self_cast, ← complex_inner_self_cast]
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, h]

private lemma orthonormal_sum_norm_sq
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℤ → E) (hv : Orthonormal ℂ v)
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ‖∑ n ∈ s, d n • v n‖ ^ 2 = ∑ n ∈ s, ‖d n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← complex_inner_self_cast, Complex.ofReal_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [complex_inner_self_cast, norm_smul, hv.1 i, mul_one]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, hv.2 hji.symm, mul_zero, mul_zero]

private lemma polynomial_sum_ae
    (ρ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ρ]
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ((∑ n ∈ s, d n • circleToLp ρ (AddCircle.fourier n) :
      Lp ℂ 2 ρ) : AddCircle (1 : ℝ) → ℂ) =ᵐ[ρ] circlePolynomial s d := by
  exact lp_sum_ae (fun n => circleToLp ρ (AddCircle.fourier n))
    (fun n t => AddCircle.fourier n t)
    (fun n => circleToLp_ae ρ (AddCircle.fourier n)) s d

private lemma polynomial_parseval
    (s : Finset ℤ) (d : ℤ → ℂ) :
    (∫ t, ‖circlePolynomial s d t‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∑ n ∈ s, ‖d n‖ ^ 2 := by
  let ρ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
  let v : ℤ → Lp ℂ 2 ρ := AddCircle.fourierLp 2
  have hv : Orthonormal ℂ v := AddCircle.orthonormal_fourier
  have hv_eq : ∀ n : ℤ, v n = circleToLp ρ (AddCircle.fourier n) := by
    intro n
    apply Lp.ext
    exact (AddCircle.coeFn_fourierLp 2 n).trans (circleToLp_ae ρ (AddCircle.fourier n)).symm
  have hsum : (∑ n ∈ s, d n • v n) = ∑ n ∈ s, d n • circleToLp ρ (AddCircle.fourier n) := by
    refine Finset.sum_congr rfl fun n _ => by rw [hv_eq n]
  rw [← complex_lp_norm_sq_of_ae _ _ (polynomial_sum_ae ρ s d), ← hsum]
  exact orthonormal_sum_norm_sq v hv s d

private lemma spectral_gram
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (F : Lp ℂ 2 μ)
    (σ : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure σ]
    (hσ : IsSpectralMeasure μ S F σ) (m n : ℤ) :
    inner ℂ (shiftLp S hS F m) (shiftLp S hS F n) =
      inner ℂ (circleToLp σ (AddCircle.fourier m))
        (circleToLp σ (AddCircle.fourier n)) := by
  rw [shiftLp_inner, ← hσ.2 (n - m), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [circleToLp_ae σ (AddCircle.fourier m),
    circleToLp_ae σ (AddCircle.fourier n)] with t hm hn
  change AddCircle.fourier (n - m) t =
    circleToLp σ (AddCircle.fourier n) t *
      starRingEnd ℂ (circleToLp σ (AddCircle.fourier m) t)
  rw [hm, hn]
  simp [sub_eq_add_neg]

private lemma spectral_approx_norm
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (F : Lp ℂ 2 μ)
    (σ : Measure (AddCircle (1 : ℝ)))
    (hσ : IsSpectralMeasure μ S F σ)
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ‖F - ∑ n ∈ s, d n • shiftLp S hS F n‖ ^ 2 =
      ∫ t, ‖circlePolynomial s d t - 1‖ ^ 2 ∂σ := by
  let _ : IsFiniteMeasure σ := hσ.1
  let w : ℤ → Lp ℂ 2 σ := fun n => circleToLp σ (AddCircle.fourier n)
  have h := gram_distance (shiftLp S hS F) w (spectral_gram S hS F σ hσ) s d
  rw [shiftLp_zero] at h
  refine h.trans ?_
  rw [complex_lp_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (w 0) (∑ n ∈ s, d n • w n),
    circleToLp_ae σ (AddCircle.fourier 0), polynomial_sum_ae σ s d] with t ht hz hp
  rw [ht, Pi.sub_apply]
  dsimp only [w]
  rw [hz, hp, norm_sub_rev]
  simp

private lemma bessel_sum_norm
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (hπ : Measurable π)
    (u : Lp ℂ 2 μ) (b : ℝ) (hu : u ∈ condBesselBall μ S π b)
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ‖∑ n ∈ s, d n • shiftLp S hS u n‖ ^ 2 ≤
      b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 := by
  let V : Lp ℂ 2 μ := ∑ n ∈ s, d n • shiftLp S hS u n
  have hV : (V : X → ℂ) =ᵐ[μ]
      fun x => ∑ n ∈ s, d n * u (zpowMap S n x) :=
    lp_sum_ae (shiftLp S hS u) (fun n x => u (zpowMap S n x))
      (shiftLp_ae S hS u) s d
  let C := b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2
  have hC : 0 ≤ C := by
    unfold C
    positivity
  let G : Y → ℝ := fun w => ∫ x, ‖V x‖ ^ 2 ∂condDistrib id π μ w
  have hle : ∀ᵐ w ∂μ.map π, G w ≤ C := by
    filter_upwards [hu.2.2, ae_on_fibers π hπ hV] with w hw he
    refine le_trans (le_of_eq ?_) (hw s d).2
    unfold G
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have he : (∫ w, G w ∂μ.map π) = ∫ x, ‖V x‖ ^ 2 ∂μ := by
    apply integral_on_fibers π hπ (fun z : Y × X => ‖V z.2‖ ^ 2)
    · exact (((Lp.stronglyMeasurable V).measurable.comp measurable_snd).norm.pow_const
        2).aestronglyMeasurable
    · exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable V)).mp (Lp.memLp V)
  change ‖V‖ ^ 2 ≤ C
  rw [complex_lp_norm_sq, ← he]
  by_cases hi : Integrable G (μ.map π)
  · have : IsProbabilityMeasure (μ.map π) :=
      (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
    calc
      _ ≤ ∫ _ : Y, C ∂μ.map π := integral_mono_ae hi (integrable_const C) hle
      _ = C := by simp
  · rw [integral_undef hi]
    exact hC

private lemma adjoint_sum_norm
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (hπ : Measurable π)
    (u : Lp ℂ 2 μ) (b : ℝ) (hu : u ∈ condBesselBall μ S π b)
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ‖∑ n ∈ s, starRingEnd ℂ (d n) • shiftLp S hS u (-n)‖ ^ 2 ≤
      b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 := by
  have hinj : Set.InjOn (fun n : ℤ => -n) (↑s : Set ℤ) := by
    intro x _ y _ h
    exact neg_injective h
  have h := bessel_sum_norm S hS π hπ u b hu (s.image fun n => -n)
    (fun n => starRingEnd ℂ (d (-n)))
  rw [Finset.sum_image hinj, Finset.sum_image hinj] at h
  simpa using h

private lemma spectral_polynomial_estimates
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (hπ : Measurable π)
    (F u : Lp ℂ 2 μ)
    (σ : Measure (AddCircle (1 : ℝ))) (hσ : IsSpectralMeasure μ S F σ)
    (b : ℝ) (hu : u ∈ condBesselBall μ S π b)
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ∃ A B : Lp ℂ 2 μ,
      ‖F - A‖ ^ 2 = (∫ t, ‖circlePolynomial s d t - 1‖ ^ 2 ∂σ) ∧
      ‖B‖ ^ 2 ≤ b ^ 2 *
        (∫ t, ‖circlePolynomial s d t‖ ^ 2 ∂AddCircle.haarAddCircle) ∧
      inner ℂ A u = inner ℂ F B := by
  refine ⟨∑ n ∈ s, d n • shiftLp S hS F n,
    ∑ n ∈ s, starRingEnd ℂ (d n) • shiftLp S hS u (-n),
    spectral_approx_norm S hS F σ hσ s d, ?_, ?_⟩
  · rw [polynomial_parseval]
    exact adjoint_sum_norm S hS π hπ u b hu s d
  · rw [sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [inner_smul_left, inner_smul_right, shiftLp_adjoint]

private lemma singular_orth_ball
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (hπ : Measurable π)
    (F : Lp ℂ 2 μ) (hsing : HasSingularSpectralMeasure μ S F)
    (b : ℝ) (u : Lp ℂ 2 μ) (hu : u ∈ condBesselBall μ S π b) :
    inner ℂ F u = 0 := by
  obtain ⟨σ, hσ, hs⟩ := hsing
  let _ : IsFiniteMeasure σ := hσ.1
  have hb : 0 ≤ b := hu.1
  by_contra hn
  have hn' : 0 < ‖inner ℂ F u‖ := norm_pos_iff.mpr hn
  let C : ℝ := ‖u‖ + ‖F‖ * b + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  let δ : ℝ := ‖inner ℂ F u‖ / C
  have hδ : 0 < δ := div_pos hn' hC
  have hδC : δ * C = ‖inner ℂ F u‖ := div_mul_cancel₀ _ hC.ne'
  obtain ⟨s, d, h1, h2⟩ := singular_polynomial_approximation σ hs δ hδ
  obtain ⟨A, B, hA, hB, hadj⟩ :=
    spectral_polynomial_estimates S hS π hπ F u σ hσ b hu s d
  have hA' : ‖F - A‖ ≤ δ := by
    have hsq : ‖F - A‖ ^ 2 ≤ δ ^ 2 := hA.le.trans h1
    nlinarith [norm_nonneg (F - A)]
  have hB' : ‖B‖ ≤ b * δ := by
    have hsq : ‖B‖ ^ 2 ≤ (b * δ) ^ 2 := by
      rw [mul_pow]
      exact hB.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    nlinarith [norm_nonneg B, mul_nonneg hb hδ.le]
  have he : inner ℂ F u = inner ℂ (F - A) u + inner ℂ F B := by
    rw [inner_sub_left, ← hadj, sub_add_cancel]
  have hbound : ‖inner ℂ F u‖ ≤ δ * (‖u‖ + ‖F‖ * b) := by
    calc
      ‖inner ℂ F u‖ = ‖inner ℂ (F - A) u + inner ℂ F B‖ := congrArg norm he
      _ ≤ ‖inner ℂ (F - A) u‖ + ‖inner ℂ F B‖ := norm_add_le _ _
      _ ≤ ‖F - A‖ * ‖u‖ + ‖F‖ * ‖B‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ δ * ‖u‖ + ‖F‖ * (b * δ) :=
        add_le_add (mul_le_mul_of_nonneg_right hA' (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hB' (norm_nonneg _))
      _ = δ * (‖u‖ + ‖F‖ * b) := by ring
  dsimp [C] at hδC
  linarith [show δ * (‖u‖ + ‖F‖ * b + 1) =
    δ * (‖u‖ + ‖F‖ * b) + δ by ring]

private lemma singular_centered_orth
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (T : Y ≃ᵐ Y) (hπ : Measurable π)
    (hsemi : ∀ x, π (S x) = T (π x))
    (f : X → ℂ) (hf : IsBoundedMeasurable f)
    (hsing : HasSingularSpectralMeasure μ S (hf.memLp_two.toLp f)) :
    ∀ u ∈ boundedBesselSubspace μ S π,
      inner ℂ (hf.centeredToLp (SubSigmaAlgebra.comap π hπ)) u = 0 := by
  apply orth_closed_span
  intro u hu
  have hB : u ∈ besselSubspace μ S π := bounded_bessel_mem hu
  have hzero := besselSubspace_orth_base μ S hS π T hπ hsemi u hB
  rw [centered_inner_of_condExp_zero hf (SubSigmaAlgebra.comap π hπ) u hzero]
  obtain ⟨_, b, hb⟩ := hu
  exact singular_orth_ball S hS π hπ (hf.memLp_two.toLp f) hsing b u hb

/-- **Theorem 1 (`thm:singular`, §1)**:
Spectral singularity criterion for pointwise convergence of commuting ergodic averages at
length `k ≥ 3` assuming `P(k - 1)` (unconditional at `k = 3` by Guo–Xiao–Zhang Theorem 1.1). -/
theorem theorem_1_singular_spectrum
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (Z : CommonFactorRealization sys)
    (hper : IsPeriodicAE (μ.map Z.proj) Z.R)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (hGHWXZ : GHWXZSpectralLemmaInput)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (i₀ : Fin k)
    (hsing : HasSingularSpectralMeasure μ (sys.S i₀) ((hf i₀).memLp_two.toLp (f i₀))) :
    ConvergesAE sys f := by
  apply theorem_2_main_bessel_orth hk sys hPk Z hper W hW hGHWXZ f hf i₀
  exact singular_centered_orth (sys.S i₀) (sys.measurePreserving i₀)
    (W i₀).proj (W i₀).T (W i₀).measurable_proj (W i₀).semiconj
    (f i₀) (hf i₀) hsing

end SpectralErgodicAverages
