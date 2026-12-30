-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GaussianCocycles.Defs
public import GaussianCocycles.Infra.ErgodicTools
public import GaussianCocycles.Infra.Gaussian
public import GaussianCocycles.Infra.MovingPhase
public import GaussianCocycles.Proofs.Lemma2

/-!
# Proof of Theorem 1 (`thm:gaussian`)

Implements the complete proof of Theorem 1 (both standalone `Z × Ω` and relatively independent
products `Z × G × Ω` with all companion `Affine` families: Theorems 1, 6, 7 and Corollaries 5, 8,
including all torus group automorphism cocycles):
1. Base enlargement: constructs `Z' = Z × (Fin k → Ω)` with invertible
   probability-preserving map `R'(z, ω_1, ..., ω_k) = (R z, τ_{1,z} ω_1, ..., τ_{k,z} ω_k)`
   and factor projection `π = Prod.fst : Z' → Z`.
2. `theorem_1_product_exp_tests`: proves almost-everywhere convergence for product exponential
   tests `g_i(z, x) exp(i W(v_i)(ω))` from `hGXZ` and lifted convergence `hLift` on `Z' × X`,
   combining Lemma 2, moving-phase Taylor approximation of `C_n(z)`, conditional dominated
   convergence, Gaussian regression (`eq:gaussian-regression`), and equality in law transfer.
3. `theorem_1_product_of_lifted_convergence`: extends to all bounded measurable inputs on
   `Z × X × Ω` by multilinearity, density of Gaussian exponential tests (`gaussian_exp_dense_L1_product`),
   and one-slot `L¹` approximation (`weightedAvg_one_slot_L1_approx`).
4. Deduces all 7 Theorem 1 statements (`theorem_1_gaussian_proof` and the 6 product statements).
-/

@[expose] public section

namespace GaussianCocycles

open MeasureTheory Filter Topology Complex

section EnlargedBase

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν]
  {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {GF : IsonormalGaussianField H Ω ρ} {k : ℕ}

/-- The enlarged base transformation
`R'(z, ω_1, ..., ω_k) = (R z, τ_{1,z} ω_1, ..., τ_{k,z} ω_k)` on `Z × (Fin k → Ω)`. -/
def enlargedBaseEquiv
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) :
    (Z × (Fin k → Ω)) ≃ᵐ (Z × (Fin k → Ω)) where
  toFun p := (R p.1, fun i => F.τ i p.1 (p.2 i))
  invFun p := (R.symm p.1, fun i => (F.τ i (R.symm p.1)).symm (p.2 i))
  left_inv p := by
    ext
    · exact R.symm_apply_apply p.1
    · simp only [R.symm_apply_apply, MeasurableEquiv.symm_apply_apply]
  right_inv p := by
    ext
    · exact R.apply_symm_apply p.1
    · simp only [MeasurableEquiv.apply_symm_apply]
  measurable_toFun := by
    refine Measurable.prodMk (R.measurable.comp measurable_fst) ?_
    rw [measurable_pi_iff]
    intro i
    have hpair : Measurable (fun p : Z × (Fin k → Ω) => (p.1, p.2 i)) :=
      Measurable.prodMk measurable_fst ((measurable_pi_apply i).comp measurable_snd)
    exact (F.measurable_τ i).comp hpair
  measurable_invFun := by
    refine Measurable.prodMk (R.symm.measurable.comp measurable_fst) ?_
    rw [measurable_pi_iff]
    intro i
    have hpair : Measurable (fun p : Z × (Fin k → Ω) => (R.symm p.1, p.2 i)) :=
      Measurable.prodMk (R.symm.measurable.comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd)
    exact (F.measurable_τ_symm i).comp hpair

/-- The enlarged base map `R'` preserves the product probability measure `ν × ρ^k`. -/
theorem enlargedBase_measurePreserving
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) :
    MeasurePreserving (enlargedBaseEquiv F)
      (ν.prod (Measure.pi (fun _ : Fin k => ρ)))
      (ν.prod (Measure.pi (fun _ : Fin k => ρ))) := by
  change MeasurePreserving (fun p : Z × (Fin k → Ω) => (R p.1, fun i => F.τ i p.1 (p.2 i)))
    (ν.prod (Measure.pi (fun _ : Fin k => ρ)))
    (ν.prod (Measure.pi (fun _ : Fin k => ρ)))
  exact measurePreserving_skew
    (ν := ν) (m := Measure.pi (fun _ : Fin k => ρ))
    (τ := fun (z : Z) (ωs : Fin k → Ω) (i : Fin k) => F.τ i z (ωs i))
    hR
    (by
      rw [measurable_pi_iff]
      intro i
      have hpair : Measurable (fun p : Z × (Fin k → Ω) => (p.1, p.2 i)) :=
        Measurable.prodMk measurable_fst ((measurable_pi_apply i).comp measurable_snd)
      exact (F.measurable_τ i).comp hpair)
    (fun z =>
      MeasureTheory.measurePreserving_pi (fun _ : Fin k => ρ) (fun _ : Fin k => ρ)
        (fun i => F.mp_τ i z))

lemma enlargedBase_intertwines
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) (p : Z × (Fin k → Ω)) :
    Prod.fst (enlargedBaseEquiv F p) = R (Prod.fst p) := rfl

lemma enlargedBase_fst_measurePreserving
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) :
    MeasurePreserving (Prod.fst : Z × (Fin k → Ω) → Z)
      (ν.prod (Measure.pi (fun _ : Fin k => ρ))) ν :=
  MeasureTheory.measurePreserving_fst

end EnlargedBase

section MasterTheorem

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν]
  {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
  {X : Type} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {GF : IsonormalGaussianField H Ω ρ} {k : ℕ}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

private def HasAverage (b : ℕ → ℂ) : Prop :=
  ∃ L : ℂ, Tendsto (fun N : ℕ =>
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n) atTop (𝓝 L)

private lemma hasAverage_congr {b c : ℕ → ℂ} (hb : HasAverage b)
    (h : ∀ n, b n = c n) : HasAverage c := by
  rw [← funext h]
  exact hb

private lemma hasAverage_add {b c : ℕ → ℂ}
    (hb : HasAverage b) (hc : HasAverage c) :
    HasAverage (fun n => b n + c n) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨C, hC⟩ := hc
  refine ⟨B + C, (hB.add hC).congr fun N => ?_⟩
  simp only [Finset.sum_add_distrib, mul_add]

private lemma hasAverage_sum {ι : Type*} (s : Finset ι)
    (b : ι → ℕ → ℂ) (h : ∀ i ∈ s, HasAverage (b i)) :
    HasAverage (fun n => ∑ i ∈ s, b i n) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, ?_⟩
    simp
  | cons i s hi ih =>
    have h₁ := h i (Finset.mem_cons_self i s)
    have h₂ := ih (fun j hj => h j (Finset.mem_cons_of_mem hj))
    simpa only [Finset.sum_cons] using hasAverage_add h₁ h₂

private lemma ae_hasAverage_sum {Y ι : Type*} [MeasurableSpace Y]
    {μ : Measure Y} [Fintype ι] (b : ι → ℕ → Y → ℂ)
    (h : ∀ i, ∀ᵐ y ∂μ, HasAverage (fun n => b i n y)) :
    ∀ᵐ y ∂μ, HasAverage (fun n => ∑ i, b i n y) := by
  filter_upwards [ae_all_iff.2 h] with y hy
  exact hasAverage_sum Finset.univ (fun i n => b i n y) (fun i _ => hy i)

private lemma measurableSet_hasAverage {Y : Type*} [MeasurableSpace Y]
    (b : ℕ → Y → ℂ) (hb : ∀ n, Measurable (b n)) :
    MeasurableSet {y | HasAverage (fun n => b n y)} := by
  let a : ℕ → Y → ℂ := fun N y =>
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n y
  have ha : ∀ N, Measurable (a N) := by
    intro N
    exact measurable_const.mul (Finset.measurable_sum _ fun n _ => hb n)
  have he :
      {y | HasAverage (fun n => b n y)} =
        ⋂ l : ℕ, ⋃ N : ℕ, ⋂ i : {i : ℕ // N ≤ i}, ⋂ j : {j : ℕ // N ≤ j},
          {y | dist (a i.val y) (a j.val y) < 1 / ((l : ℝ) + 1)} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨L, hL⟩ l
      have hc : CauchySeq (fun N => a N y) := hL.cauchySeq
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc
        (1 / ((l : ℝ) + 1)) (by positivity)
      exact ⟨N, fun i j => hN i.val i.property j.val j.property⟩
    · intro h
      have hc : CauchySeq (fun N => a N y) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨l, hl⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h l
        exact ⟨N, fun i hi j hj => (hN ⟨i, hi⟩ ⟨j, hj⟩).trans hl⟩
      exact cauchySeq_tendsto_of_complete hc
  rw [he]
  exact MeasurableSet.iInter fun l => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_lt ((ha i.val).dist (ha j.val)) measurable_const

private lemma ae_hasAverage_prod {Y W : Type*}
    [MeasurableSpace Y] [MeasurableSpace W]
    {μ : Measure Y} {σ : Measure W} [SFinite σ]
    (b : ℕ → Y × W → ℂ) (hb : ∀ n, Measurable (b n))
    (h : ∀ᵐ y ∂μ, ∀ᵐ w ∂σ, HasAverage (fun n => b n (y, w))) :
    ∀ᵐ p ∂μ.prod σ, HasAverage (fun n => b n p) := by
  have hs := measurableSet_hasAverage b hb
  rw [ae_iff]
  change (μ.prod σ) {p | HasAverage (fun n => b n p)}ᶜ = 0
  rw [Measure.prod_apply hs.compl]
  have hz :
      (fun y => σ (Prod.mk y ⁻¹' {p | HasAverage (fun n => b n p)}ᶜ)) =ᵐ[μ]
        (fun _ => 0) := by
    filter_upwards [h] with y hy
    exact ae_iff.mp hy
  rw [lintegral_congr_ae hz, lintegral_zero]

private lemma iter_factor {Y W : Type*} (π : Y → W) (T : Y → Y) (S : W → W)
    (h : ∀ y, π (T y) = S (π y)) (n : ℕ) (y : Y) :
    π (T^[n] y) = S^[n] (π y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', h, ih, Function.iterate_succ_apply']

private lemma bm_comp {Y W : Type*} [MeasurableSpace Y] [MeasurableSpace W]
    {f : W → ℂ} {p : Y → W} (hf : IsBoundedMeasurable f) (hp : Measurable p) :
    IsBoundedMeasurable (fun y => f (p y)) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨hf.1.comp hp, C, fun y => hC (p y)⟩

private lemma bm_mul {Y : Type*} [MeasurableSpace Y]
    {f g : Y → ℂ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun y => f y * g y) := by
  obtain ⟨C, hC⟩ := hf.2
  obtain ⟨D, hD⟩ := hg.2
  refine ⟨hf.1.mul hg.1, max C 0 * max D 0, fun y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hC y).trans (le_max_left _ _))
    ((hD y).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private lemma bm_sum {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    (f : ι → Y → ℂ) (hf : ∀ i, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable (fun y => ∑ i, f i y) := by
  choose C hC using fun i => (hf i).2
  refine ⟨Finset.measurable_sum _ fun i _ => (hf i).1,
    ∑ i, C i, fun y => ?_⟩
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hC i y)

private noncomputable def wave (r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (r : ℂ))

private lemma norm_wave (r : ℝ) : ‖wave r‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

private lemma measurable_wave : Measurable wave := by
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul Complex.continuous_ofReal.measurable)

private lemma bm_wave {Y : Type*} [MeasurableSpace Y]
    {f : Y → ℝ} (hf : Measurable f) :
    IsBoundedMeasurable (fun y => wave (f y)) :=
  ⟨measurable_wave.comp hf, 1, fun y => (norm_wave _).le⟩

private lemma bm_test (GF : IsonormalGaussianField H Ω ρ)
    {g : Z × X → ℂ} (hg : IsBoundedMeasurable g) (v : H) :
    IsBoundedMeasurable (fun ζ : Z × X × Ω =>
      g (ζ.1, ζ.2.1) * Complex.exp (Complex.I * ((GF.W v ζ.2.2 : ℝ) : ℂ))) := by
  exact bm_mul
    (bm_comp hg (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (bm_wave ((GF.measurable_W v).comp (measurable_snd.comp measurable_snd)))

private lemma mp_relativeProduct
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) (i : Fin k) :
    MeasurePreserving (relIndepProductMap A F i)
      (ν.prod (m.prod ρ)) (ν.prod (m.prod ρ)) := by
  exact measurePreserving_skew
    (ν := ν) (m := m.prod ρ)
    (τ := fun z p => (A.L i z p.1, F.τ i z p.2))
    hR
    (((A.measurable_L i).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((F.measurable_τ i).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    (fun z => (A.mp_L i z).prod (F.mp_τ i z))

private lemma approx_finset_sum {Y ι : Type*} [MeasurableSpace Y]
    {S : Y → Y} {μ : Measure Y} (s : Finset ι) (b : ι → ℕ → Y → ℂ)
    (h : ∀ i ∈ s, IsCesaroMovingPhaseApprox S μ (b i)) :
    IsCesaroMovingPhaseApprox S μ (fun n y => ∑ i ∈ s, b i n y) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using isCesaroMovingPhaseApprox_const S μ 0
  | cons i s hi ih =>
    have h₁ := h i (Finset.mem_cons_self i s)
    have h₂ := ih (fun j hj => h j (Finset.mem_cons_of_mem hj))
    simpa only [Finset.sum_cons] using isCesaroMovingPhaseApprox_add h₁ h₂

private lemma pair_covariance
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (v w : H) (n : ℕ) (z : Z) :
    (∫ ω, GF.W v (((F.T i)^[n] (z, ω)).2) *
      GF.W w (((F.T j)^[n] (z, ω)).2) ∂ρ) =
      inner ℝ (cocycleVec F i v n z) (cocycleVec F j w n z) := by
  rw [← GF.cov_eq]
  apply integral_congr_ae
  filter_upwards [cocycleVec_pullback_W F i v n z,
    cocycleVec_pullback_W F j w n z] with ω hi hj
  exact congrArg₂ (· * ·) hi hj

private lemma pair_approx
    (hGXZ : GXZTheorem1_1)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (hij : i ≠ j) (v w : H) :
    IsCesaroMovingPhaseApprox R ν (fun n z =>
      ((inner ℝ (cocycleVec F i v n z) (cocycleVec F j w n z) : ℝ) : ℂ)) := by
  obtain ⟨b, α, hb, hα, hbound, hlim⟩ :=
    lemma_2_gaussian_pairs_proof hGXZ F i j hij v w
  let P : ℕ → FiniteMovingPhaseSum Z := fun l =>
    { len := l
      coeff := fun a => b a.val
      freq := fun a => α a.val
      bounded_coeff := fun a => by
        refine ⟨hb a.val, ‖v‖ * ‖w‖, fun y => ?_⟩
        exact (Finset.single_le_sum (f := fun r => ‖b r y‖)
          (fun r _ => norm_nonneg _) (Finset.mem_range.mpr a.isLt)).trans (hbound l y)
      measurable_freq := fun a => hα a.val }
  apply isCesaroMovingPhaseApprox_of_limsup_tendsto_zero (P := P)
  · refine ⟨‖v‖ * ‖w‖, fun n z => ?_⟩
    simpa [cocycleVec_norm] using
      (norm_inner_le_norm (𝕜 := ℝ) (cocycleVec F i v n z) (cocycleVec F j w n z))
  · filter_upwards [hlim] with z hz
    have he : ∀ l n, (P l).eval R n z =
        ∑ a ∈ Finset.range l, b a (R^[n] z) * eCircle ((n : ℤ) • α a (R^[n] z)) := by
      intro l n
      change (∑ a : Fin l, b a.val (R^[n] z) *
        eCircle ((n : ℤ) • α a.val (R^[n] z))) = _
      rw [← Fin.sum_univ_eq_sum_range]
    simp only [cesaroL1Limsup, he]
    simp_rw [pair_covariance F i j v w] at hz
    exact hz

private noncomputable def correction (u : Fin k → H) : ℂ :=
  ((Real.exp ((((k : ℝ) - 1) / 2) * (∑ i, ‖u i‖ ^ 2) -
    ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
      inner ℝ (u i) (u j)) : ℝ) : ℂ)

private lemma correction_approx
    (hGXZ : GXZTheorem1_1)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) (v : Fin k → H) :
    IsCesaroMovingPhaseApprox R ν (fun n z =>
      correction (fun i => cocycleVec F i (v i) n z)) ∧
    ∃ K : ℝ, ∀ n z, ‖correction (fun i => cocycleVec F i (v i) n z)‖ ≤ K := by
  let u := fun (i : Fin k) (n : ℕ) (z : Z) => cocycleVec F i (v i) n z
  let b : ℝ := (((k : ℝ) - 1) / 2) * ∑ i, ‖v i‖ ^ 2
  let s : ℕ → Z → ℝ := fun n z =>
    ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
      inner ℝ (u i n z) (u j n z)
  let M : ℝ := ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => i < j),
    ‖v i‖ * ‖v j‖
  have hs : IsCesaroMovingPhaseApprox R ν (fun n z => (s n z : ℂ)) := by
    simp only [s, Complex.ofReal_sum]
    apply approx_finset_sum
    intro i _
    apply approx_finset_sum
    intro j hj
    exact pair_approx hGXZ F i j (ne_of_lt (Finset.mem_filter.mp hj).2) (v i) (v j)
  have hsbound : ∀ n z, ‖s n z‖ ≤ M := by
    intro n z
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    simpa only [u, cocycleVec_norm] using
      (norm_inner_le_norm (𝕜 := ℝ) (u i n z) (u j n z))
  let E : ℕ → Z → ℂ := fun n z => (b : ℂ) - (s n z : ℂ)
  have hE : IsCesaroMovingPhaseApprox R ν E := by
    simpa only [E, neg_one_mul, sub_eq_add_neg] using
      isCesaroMovingPhaseApprox_add (isCesaroMovingPhaseApprox_const R ν (b : ℂ))
        (isCesaroMovingPhaseApprox_const_mul (-1) hs)
  have hEbound : ∀ n z, ‖E n z‖ ≤ ‖b‖ + M := by
    intro n z
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · simp
    · simpa using hsbound n z
  have heq : ∀ n z, correction (fun i => cocycleVec F i (v i) n z) =
      Complex.exp (E n z) := by
    intro n z
    simp only [correction, cocycleVec_norm, Complex.ofReal_exp, Complex.ofReal_sub,
      E, b, s, u]
  constructor
  · simp_rw [heq]
    exact isCesaroMovingPhaseApprox_exp ⟨_, hEbound⟩ hE
  · refine ⟨Real.exp (‖b‖ + M), fun n z => ?_⟩
    rw [heq, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hEbound n z))

private noncomputable def baseWeight
    (A : FiberSkewFamily Z ν R hR X m k)
    (θ : Z → CircleT) (g : Fin k → Z × X → ℂ) (n : ℕ) (p : Z × X) : ℂ :=
  eCircle ((n : ℤ) • θ (R^[n] p.1)) * ∏ i, g i ((A.S i)^[n] p)

private lemma baseWeight_bound
    (A : FiberSkewFamily Z ν R hR X m k)
    (θ : Z → CircleT) (g : Fin k → Z × X → ℂ)
    (hg : ∀ i, IsBoundedMeasurable (g i)) :
    ∃ K : ℝ, ∀ n p, ‖baseWeight A θ g n p‖ ≤ K := by
  choose C hC using fun i => (hg i).2
  refine ⟨∏ i, max (C i) 0, fun n p => ?_⟩
  rw [baseWeight, norm_mul, norm_eCircle, one_mul]
  have hp : ∀ s : Finset (Fin k),
      ‖∏ i ∈ s, g i ((A.S i)^[n] p)‖ ≤ ∏ i ∈ s, max (C i) 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.prod_cons, Finset.prod_cons, norm_mul]
      exact mul_le_mul ((hC i _).trans (le_max_left _ _)) ih
        (norm_nonneg _) (le_max_right _ _)
  exact hp Finset.univ

private noncomputable def independentWave
    (GF : IsonormalGaussianField H Ω ρ) (v : Fin k → H) (w : Fin k → Ω) : ℂ :=
  wave (Real.sqrt (k : ℝ) * ∑ i, GF.W (v i) (w i))

private lemma independentWave_bm
    (GF : IsonormalGaussianField H Ω ρ) (v : Fin k → H) :
    IsBoundedMeasurable (independentWave GF v) := by
  apply bm_wave
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (GF.measurable_W (v i)).comp (measurable_pi_apply i))

private lemma lifted_phase_term
    (hk : 1 ≤ k)
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (hLift :
      let Z' := Z × (Fin k → Ω)
      let ν' := ν.prod (Measure.pi (fun _ : Fin k => ρ))
      let R' := enlargedBaseEquiv F
      let hR' := enlargedBase_measurePreserving F
      let A' := A.pullback R' hR' Prod.fst (enlargedBase_fst_measurePreserving F)
        (enlargedBase_intertwines F)
      ∀ (θ' : Z' → CircleT), Measurable θ' →
      ∀ (h : Fin k → Z' × X → ℂ), (∀ i, IsBoundedMeasurable (h i)) →
        WeightedAvgAEConverges (ν'.prod m) R' A'.S Prod.fst θ' h)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (g : Fin k → Z × X → ℂ) (hg : ∀ i, IsBoundedMeasurable (g i))
    (D : Z × (Fin k → Ω) → ℂ) (hD : IsBoundedMeasurable D)
    (b : Z → ℂ) (hb : IsBoundedMeasurable b)
    (α : Z → CircleT) (hα : Measurable α) :
    ∀ᵐ q ∂(ν.prod (Measure.pi (fun _ : Fin k => ρ))).prod m,
      HasAverage (fun n =>
        (b (R^[n] q.1.1) * eCircle ((n : ℤ) • α (R^[n] q.1.1))) *
          (baseWeight A θ g n (q.1.1, q.2) * D ((enlargedBaseEquiv F)^[n] q.1))) := by
  classical
  let Z' := Z × (Fin k → Ω)
  let R' := enlargedBaseEquiv F
  let A' := A.pullback R' (enlargedBase_measurePreserving F) Prod.fst
    (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F)
  let r : Fin k := ⟨0, hk⟩
  let π : Z' × X → Z × X := fun q => (q.1.1, q.2)
  let B : Z' → ℂ := fun p => b p.1 * D p
  let θ' : Z' → CircleT := fun p => θ p.1 + α p.1
  let f : Fin k → Z' × X → ℂ := fun i q =>
    (if i = r then B q.1 else 1) * g i (π q)
  have hπ : Measurable π :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hB : IsBoundedMeasurable B := bm_mul (bm_comp hb measurable_fst) hD
  have hf : ∀ i, IsBoundedMeasurable (f i) := by
    intro i
    apply bm_mul
    · by_cases hi : i = r
      · simpa only [if_pos hi] using
          (bm_comp hB (measurable_fst : Measurable (Prod.fst : Z' × X → Z')))
      · simp only [if_neg hi]
        exact ⟨measurable_const, 1, fun _ => by simp⟩
    · exact bm_comp (hg i) hπ
  have hθ' : Measurable θ' :=
    (hθ.comp measurable_fst).add (hα.comp measurable_fst)
  have hmain := hLift θ' hθ' f hf
  have hbase (n : ℕ) (p : Z') : (R'^[n] p).1 = R^[n] p.1 :=
    iter_factor Prod.fst R' R (enlargedBase_intertwines F) n p
  have hfst (i : Fin k) (n : ℕ) (q : Z' × X) :
      ((A'.S i)^[n] q).1 = R'^[n] q.1 :=
    iter_factor Prod.fst (A'.S i) R' (fun _ => rfl) n q
  have hfac (i : Fin k) (n : ℕ) (q : Z' × X) :
      π ((A'.S i)^[n] q) = (A.S i)^[n] (π q) :=
    iter_factor π (A'.S i) (A.S i) (fun _ => rfl) n q
  filter_upwards [hmain] with q hq
  obtain ⟨L, hL⟩ := hq
  refine ⟨L, hL.congr fun N => ?_⟩
  unfold weightedAvg
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hprod : (∏ i, f i ((A'.S i)^[n] q)) =
      B (R'^[n] q.1) * ∏ i, g i ((A.S i)^[n] (π q)) := by
    simp only [f, hfst, hfac, Finset.prod_mul_distrib]
    have hone : (∏ i : Fin k, if i = r then B (R'^[n] q.1) else 1) =
        B (R'^[n] q.1) := by
      rw [Finset.prod_eq_single r]
      · simp
      · intro i _ hi
        exact if_neg hi
      · simp
    rw [hone]
  rw [hprod]
  change eCircle ((n : ℤ) • θ' (R'^[n] q.1)) *
    (B (R'^[n] q.1) * ∏ i, g i ((A.S i)^[n] (π q))) = _
  simp only [θ', B, hbase, eCircle_zsmul_add, baseWeight, π, R']
  ring

private lemma lifted_corrected_average
    (hk : 1 ≤ k)
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (hLift :
      let Z' := Z × (Fin k → Ω)
      let ν' := ν.prod (Measure.pi (fun _ : Fin k => ρ))
      let R' := enlargedBaseEquiv F
      let hR' := enlargedBase_measurePreserving F
      let A' := A.pullback R' hR' Prod.fst (enlargedBase_fst_measurePreserving F)
        (enlargedBase_intertwines F)
      ∀ (θ' : Z' → CircleT), Measurable θ' →
      ∀ (h : Fin k → Z' × X → ℂ), (∀ i, IsBoundedMeasurable (h i)) →
        WeightedAvgAEConverges (ν'.prod m) R' A'.S Prod.fst θ' h)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (g : Fin k → Z × X → ℂ) (hg : ∀ i, IsBoundedMeasurable (g i))
    (v : Fin k → H) (C : ℕ → Z → ℂ) (hC : IsCesaroMovingPhaseApprox R ν C) :
    ∀ᵐ q ∂(ν.prod (Measure.pi (fun _ : Fin k => ρ))).prod m,
      HasAverage (fun n => C n q.1.1 *
        (baseWeight A θ g n (q.1.1, q.2) *
          independentWave GF v (((enlargedBaseEquiv F)^[n] q.1).2))) := by
  let W := Fin k → Ω
  let Y := (Z × W) × X
  let σ : Measure W := Measure.pi (fun _ : Fin k => ρ)
  let μ := (ν.prod σ).prod m
  let D : Z × W → ℂ := fun p => independentWave GF v p.2
  let B : ℕ → Y → ℂ := fun n q =>
    baseWeight A θ g n (q.1.1, q.2) * D ((enlargedBaseEquiv F)^[n] q.1)
  have hD : IsBoundedMeasurable D :=
    bm_comp (independentWave_bm GF v) measurable_snd
  have hB : ∃ K : ℝ, ∀ n q, ‖B n q‖ ≤ K := by
    obtain ⟨K, hK⟩ := baseWeight_bound A θ g hg
    refine ⟨K, fun n q => ?_⟩
    simp only [B, D, independentWave, norm_mul, norm_wave, mul_one]
    exact hK n _
  have hmp : MeasurePreserving (fun q : Y => q.1.1) μ ν :=
    (enlargedBase_fst_measurePreserving F).comp
      (MeasureTheory.measurePreserving_fst :
        MeasurePreserving (Prod.fst : Y → Z × W) μ (ν.prod σ))
  obtain ⟨P, hP⟩ := hC
  refine ae_converges_of_cesaro_approx (R := R) (C := C) (P := P)
    (H := B) hmp hP hB ?_
  intro l
  let b : Fin (P l).len → ℕ → Y → ℂ := fun a n q =>
    ((P l).coeff a (R^[n] q.1.1) *
      eCircle ((n : ℤ) • (P l).freq a (R^[n] q.1.1))) * B n q
  have hb : ∀ a, ∀ᵐ q ∂μ, HasAverage (fun n => b a n q) := by
    intro a
    exact lifted_phase_term hk A F hLift θ hθ g hg D hD
      ((P l).coeff a) ((P l).bounded_coeff a)
      ((P l).freq a) ((P l).measurable_freq a)
  filter_upwards [ae_hasAverage_sum b hb] with q hq
  apply hasAverage_congr hq
  intro n
  simp only [b, FiniteMovingPhaseSum.eval, Finset.sum_mul]

private lemma coordinate_mp (ρ : Measure Ω) [IsProbabilityMeasure ρ] (i : Fin k) :
    MeasurePreserving (fun w : Fin k → Ω => w i)
      (Measure.pi (fun _ : Fin k => ρ)) ρ := by
  classical
  refine ⟨measurable_pi_apply i, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  let t : Fin k → Set Ω := fun j => if j = i then s else Set.univ
  have he : (fun w : Fin k → Ω => w i) ⁻¹' s = Set.univ.pi t := by
    ext w
    constructor
    · intro hw j _
      by_cases hj : j = i
      · subst j
        simpa [t] using hw
      · simp [t, hj]
    · intro hw
      simpa [t] using hw i (Set.mem_univ i)
  rw [he, Measure.pi_pi, Finset.prod_eq_single i]
  · simp [t]
  · intro j _ hj
    simp [t, hj]
  · simp

private lemma independentWave_pullback
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (v : Fin k → H) (n : ℕ) (z : Z) :
    (fun w : Fin k → Ω =>
      independentWave GF v (((enlargedBaseEquiv F)^[n] (z, w)).2)) =ᵐ[
        Measure.pi (fun _ : Fin k => ρ)]
      independentWave GF (fun i => cocycleVec F i (v i) n z) := by
  have hi (i : Fin k) :
      ∀ᵐ w ∂Measure.pi (fun _ : Fin k => ρ),
        GF.W (v i) ((((enlargedBaseEquiv F)^[n] (z, w)).2) i) =
          GF.W (cocycleVec F i (v i) n z) (w i) := by
    have h := (coordinate_mp ρ i).quasiMeasurePreserving.ae
      (cocycleVec_pullback_W F i (v i) n z)
    filter_upwards [h] with w hw
    have he := iter_factor (fun p : Z × (Fin k → Ω) => (p.1, p.2 i))
      (enlargedBaseEquiv F) (F.T i) (fun _ => rfl) n (z, w)
    have he' : (((enlargedBaseEquiv F)^[n] (z, w)).2) i =
        ((F.T i)^[n] (z, w i)).2 := congrArg Prod.snd he
    rw [he']
    exact hw
  filter_upwards [ae_all_iff.2 hi] with w hw
  unfold independentWave
  congr 2
  exact Finset.sum_congr rfl fun i _ => hw i

private lemma exchange_lifted_coordinates
    {Y W V : Type} [MeasurableSpace Y] [MeasurableSpace W] [MeasurableSpace V]
    (μ : Measure Y) (σ : Measure W) (τ : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] :
    MeasurePreserving (fun p : Y × V × W => ((p.1, p.2.2), p.2.1))
      (μ.prod (τ.prod σ)) ((μ.prod σ).prod τ) := by
  let f : Y × V × W → (Y × W) × V := fun p => ((p.1, p.2.2), p.2.1)
  have hf : Measurable f :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  change MeasurePreserving f (μ.prod (τ.prod σ)) ((μ.prod σ).prod τ)
  refine ⟨hf, ?_⟩
  haveI : IsFiniteMeasure ((μ.prod (τ.prod σ)).map f) :=
    Measure.isFiniteMeasure_map _ _
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hf (hs.prod ht), Measure.prod_apply (hf (hs.prod ht)),
    Measure.prod_apply hs]
  have hsec (y : Y) :
      Prod.mk y ⁻¹' (f ⁻¹' (s ×ˢ t)) = t ×ˢ (Prod.mk y ⁻¹' s) := by
    apply Set.ext
    intro p
    change ((y, p.2) ∈ s ∧ p.1 ∈ t) ↔ (p.1 ∈ t ∧ (y, p.2) ∈ s)
    exact and_comm
  simp only [hsec, Measure.prod_prod]
  rw [lintegral_const_mul', mul_comm]
  exact measure_ne_top τ t

private lemma mWStar_le (GF : IsonormalGaussianField H Ω ρ) (k : ℕ) :
    mWStar GF k ≤ (inferInstance : MeasurableSpace (Fin k → Ω)) := by
  unfold mWStar
  refine iSup_le fun v => ?_
  apply measurable_iff_comap_le.mp
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (GF.measurable_W v).comp (measurable_pi_apply i))

private lemma condExp_linear_sum
    {Y ι : Type*} [mY : MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] (M : MeasurableSpace Y)
    (s : Finset ι) (c : ι → ℂ) (D : ι → Y → ℂ)
    (hD : ∀ i, Integrable (D i) μ) :
    Integrable (fun y => ∑ i ∈ s, c i * D i y) μ ∧
      μ[(fun y => ∑ i ∈ s, c i * D i y) | M] =ᵐ[μ]
        (fun y => ∑ i ∈ s, c i * (μ[D i | M]) y) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    constructor
    · exact integrable_zero _ _ _
    · change μ[(0 : Y → ℂ) | M] =ᵐ[μ] (0 : Y → ℂ)
      simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    have h₁ : Integrable (fun y => c i * D i y) μ :=
      (hD i).const_mul (c i)
    have h₂ := ih.1
    refine ⟨h₁.add h₂, ?_⟩
    have hsmul :
        μ[(fun y => c i * D i y) | M] =ᵐ[μ]
          (fun y => c i * (μ[D i | M]) y) := by
      change μ[c i • D i | M] =ᵐ[μ] c i • μ[D i | M]
      apply condExp_smul
    have hadd :
        μ[((fun y => c i * D i y) + (fun y => ∑ j ∈ s, c j * D j y)) | M] =ᵐ[μ]
          μ[(fun y => c i * D i y) | M] +
            μ[(fun y => ∑ j ∈ s, c j * D j y) | M] := by
      apply condExp_add <;> assumption
    filter_upwards [hadd, hsmul, ih.2] with y ha hb hc
    exact ha.trans (congrArg₂ (· + ·) hb hc)

private lemma average_norm_bound {b : ℕ → ℂ} {K : ℝ}
    (h : ∀ n, ‖b n‖ ≤ K) (N : ℕ) :
    ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n‖ ≤ K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h 0)
  by_cases hn : N = 0
  · subst N
    simpa using hK
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, K := by
      exact mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => h n))
        (by positivity)
    _ = K := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
      simp [← mul_assoc, hn]

private lemma projected_average
    {Y : Type} {M : MeasurableSpace Y} [mY : MeasurableSpace Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] (hM : M ≤ mY)
    (D : ℕ → Y → ℂ) (hD : ∀ n, Measurable[mY] (D n))
    (hDnorm : ∀ n y, ‖D n y‖ = 1)
    (c : ℕ → ℂ) (hC : ∃ K : ℝ, ∀ n, ‖c n‖ ≤ K)
    (hconv : ∀ᵐ y ∂μ, HasAverage (fun n => c n * D n y)) :
    ∀ᵐ y ∂μ, HasAverage (fun n => c n * (μ[D n | M]) y) := by
  classical
  let A : ℕ → Y → ℂ := fun N y =>
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, c n * D n y
  let L : Y → ℂ := fun y =>
    if h : HasAverage (fun n => c n * D n y) then Classical.choose h else 0
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun N => A N y) atTop (𝓝 (L y)) := by
    filter_upwards [hconv] with y hy
    simp only [L, dif_pos hy]
    exact Classical.choose_spec hy
  have hameas : ∀ N, @AEStronglyMeasurable Y ℂ _ mY mY (A N) μ := by
    intro N
    have hm : Measurable[mY] (A N) :=
      measurable_const.mul (Finset.measurable_sum _ fun n _ =>
        measurable_const.mul (hD n))
    exact hm.aestronglyMeasurable
  obtain ⟨K, hK⟩ := hC
  have hab : ∀ N, ∀ᵐ y ∂μ, ‖A N y‖ ≤ K := by
    intro N
    filter_upwards with y
    apply average_norm_bound (b := fun n => c n * D n y)
    intro n
    rw [norm_mul, hDnorm, mul_one]
    exact hK n
  have hproj := condExp_ae_tendsto_of_bdd_ae_tendsto hM hameas hab hlim
  have hDint : ∀ n, Integrable (D n) μ := by
    intro n
    refine (integrable_const (μ := μ) (1 : ℝ)).mono'
      (hD n).aestronglyMeasurable ?_
    filter_upwards with y
    exact (hDnorm n y).le
  have he : ∀ N : ℕ, ∀ᵐ y ∂μ,
      (μ[A N | M]) y =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, c n * (μ[D n | M]) y := by
    intro N
    let d : ℕ → ℂ := fun n => (N : ℂ)⁻¹ * c n
    have hh := (condExp_linear_sum M (Finset.Icc 1 N) d D hDint).2
    have heq : A N = fun y => ∑ n ∈ Finset.Icc 1 N, d n * D n y := by
      funext y
      simp only [A, d, Finset.mul_sum, mul_assoc]
    rw [heq]
    filter_upwards [hh] with y hy
    rw [hy]
    simp only [d, Finset.mul_sum, mul_assoc]
  filter_upwards [hproj, ae_all_iff.2 he] with y hy hey
  exact ⟨(μ[L | M]) y, hy.congr fun N => hey N⟩

private lemma regression_average
    (GF : IsonormalGaussianField H Ω ρ) (hk : 1 ≤ k)
    (u : ℕ → Fin k → H) (a : ℕ → ℂ)
    (hb : ∃ K : ℝ, ∀ n, ‖a n * correction (u n)‖ ≤ K)
    (hconv : ∀ᵐ w ∂Measure.pi (fun _ : Fin k => ρ),
      HasAverage (fun n => correction (u n) * (a n * independentWave GF (u n) w))) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin k => ρ),
      HasAverage (fun n => a n * wave (WStar GF k (∑ i, u n i) w)) := by
  let σ := Measure.pi (fun _ : Fin k => ρ)
  let D : ℕ → (Fin k → Ω) → ℂ := fun n => independentWave GF (u n)
  let c : ℕ → ℂ := fun n => a n * correction (u n)
  have h₁ : ∀ᵐ w ∂σ, HasAverage (fun n => c n * D n w) := by
    filter_upwards [hconv] with w hw
    apply hasAverage_congr hw
    intro n
    unfold c D
    ring
  have h₂ := projected_average (μ := σ) (mWStar_le GF k) D
    (fun n => (independentWave_bm GF (u n)).1)
    (fun n w => norm_wave _) c hb h₁
  have hreg : ∀ n, ∀ᵐ w ∂σ,
      correction (u n) * (σ[D n | mWStar GF k]) w =
        wave (WStar GF k (∑ i, u n i) w) := by
    intro n
    exact gaussian_regression_fiber GF hk (u n)
  filter_upwards [h₂, ae_all_iff.2 hreg] with w hw hregw
  apply hasAverage_congr hw
  intro n
  change a n * correction (u n) * (σ[D n | mWStar GF k]) w = _
  rw [mul_assoc, hregw n]

private lemma transfer_fixed_average
    (GF : IsonormalGaussianField H Ω ρ) (hk : 1 ≤ k)
    (u : ℕ → H) (a : ℕ → ℂ)
    (h : ∀ᵐ w ∂Measure.pi (fun _ : Fin k => ρ),
      HasAverage (fun n => a n * wave (WStar GF k (u n) w))) :
    ∀ᵐ ω ∂ρ, HasAverage (fun n => a n * wave (GF.W (u n) ω)) := by
  let δ : Measure Unit := Measure.dirac ()
  haveI : IsProbabilityMeasure δ := inferInstance
  let σ := Measure.pi (fun _ : Fin k => ρ)
  have hp : MeasurePreserving
      (fun p : Unit × Unit × (Fin k → Ω) => p.2.2) (δ.prod (δ.prod σ)) σ :=
    (MeasureTheory.measurePreserving_snd :
      MeasurePreserving (Prod.snd : Unit × (Fin k → Ω) → Fin k → Ω)
        (δ.prod σ) σ).comp
      (MeasureTheory.measurePreserving_snd :
        MeasurePreserving (Prod.snd : Unit × Unit × (Fin k → Ω) → Unit × (Fin k → Ω))
          (δ.prod (δ.prod σ)) (δ.prod σ))
  have hWStar_meas : ∀ n : ℕ, Measurable (fun p : Unit × (Fin k → Ω) => WStar GF k (u n) p.2) := fun n => by
    unfold WStar
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
      (GF.measurable_W (u n)).comp ((measurable_pi_apply i).comp measurable_snd))
  have ht := gaussian_W_star_transfer (ν := δ) (m := δ) GF hk
    (fun n _ => u n)
    (fun n p => GF.W (u n) p.2) (fun n => (GF.measurable_W (u n)).comp measurable_snd)
    (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)
    (fun n p => WStar GF k (u n) p.2) hWStar_meas
    (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)
    (fun n _ => a n) (fun _ => measurable_const)
    (hp.quasiMeasurePreserving.ae h)
  have ht' := Measure.ae_ae_of_ae_prod ht
  obtain ⟨p, hp'⟩ := ht'.exists
  have ht'' := Measure.ae_ae_of_ae_prod hp'
  obtain ⟨q, hq⟩ := ht''.exists
  exact hq

private lemma wave_sum (GF : IsonormalGaussianField H Ω ρ)
    (u : Fin k → H) (ω : Ω) :
    wave (GF.W (∑ i, u i) ω) = ∏ i, wave (GF.W (u i) ω) := by
  have hz : GF.W 0 ω = 0 := by
    simpa using GF.map_smul 0 (0 : H) ω
  have h : ∀ s : Finset (Fin k),
      wave (GF.W (∑ i ∈ s, u i) ω) = ∏ i ∈ s, wave (GF.W (u i) ω) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [hz, wave]
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.prod_cons, GF.map_add, ← ih]
      simp only [wave, Complex.ofReal_add, mul_add, Complex.exp_add]
  exact h Finset.univ

private lemma fiber_exp_convergence
    (hk : 1 ≤ k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (v : Fin k → H) (z : Z) (a : ℕ → ℂ)
    (ha : ∃ K : ℝ, ∀ n, ‖a n‖ ≤ K)
    (hc : ∃ K : ℝ, ∀ n, ‖correction (fun i => cocycleVec F i (v i) n z)‖ ≤ K)
    (h : ∀ᵐ w ∂Measure.pi (fun _ : Fin k => ρ),
      HasAverage (fun n => correction (fun i => cocycleVec F i (v i) n z) *
        (a n * independentWave GF v (((enlargedBaseEquiv F)^[n] (z, w)).2)))) :
    ∀ᵐ ω ∂ρ, HasAverage (fun n => a n *
      ∏ i, wave (GF.W (v i) (((F.T i)^[n] (z, ω)).2))) := by
  let u : ℕ → Fin k → H := fun n i => cocycleVec F i (v i) n z
  have h₁ : ∀ᵐ w ∂Measure.pi (fun _ : Fin k => ρ),
      HasAverage (fun n => correction (u n) * (a n * independentWave GF (u n) w)) := by
    filter_upwards [h, ae_all_iff.2 (fun n => independentWave_pullback F v n z)]
      with w hw he
    apply hasAverage_congr hw
    intro n
    exact congrArg (fun t => correction (u n) * (a n * t)) (he n)
  have hb : ∃ K : ℝ, ∀ n, ‖a n * correction (u n)‖ ≤ K := by
    obtain ⟨B, hB⟩ := ha
    obtain ⟨C, hC⟩ := hc
    refine ⟨max B 0 * max C 0, fun n => ?_⟩
    rw [norm_mul]
    exact mul_le_mul ((hB n).trans (le_max_left _ _))
      ((hC n).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have h₂ := regression_average GF hk u a hb h₁
  have h₃ := transfer_fixed_average GF hk (fun n => ∑ i, u n i) a h₂
  have he : ∀ n, ∀ᵐ ω ∂ρ, ∀ i : Fin k,
      GF.W (v i) (((F.T i)^[n] (z, ω)).2) = GF.W (u n i) ω :=
    fun n => ae_all_iff.2 fun i => cocycleVec_pullback_W F i (v i) n z
  filter_upwards [h₃, ae_all_iff.2 he] with ω hω heω
  apply hasAverage_congr hω
  intro n
  rw [wave_sum]
  congr 1
  exact Finset.prod_congr rfl fun i _ => congrArg wave (heω n i).symm

private noncomputable def productSummand
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (g : Fin k → Z × X → ℂ) (v : Fin k → H)
    (n : ℕ) (ζ : Z × X × Ω) : ℂ :=
  baseWeight A θ g n (ζ.1, ζ.2.1) *
    ∏ i, wave (GF.W (v i) (((F.T i)^[n] (ζ.1, ζ.2.2)).2))

private lemma productSummand_measurable
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (g : Fin k → Z × X → ℂ) (hg : ∀ i, IsBoundedMeasurable (g i))
    (v : Fin k → H) (n : ℕ) :
    Measurable (productSummand A F θ g v n) := by
  have hS (i : Fin k) : Measurable (A.S i) :=
    (R.measurable.comp measurable_fst).prodMk (A.measurable_L i)
  have hπ : Measurable (fun ζ : Z × X × Ω => (ζ.1, ζ.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hπ' : Measurable (fun ζ : Z × X × Ω => (ζ.1, ζ.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hphase : Measurable (fun t : CircleT => (n : ℤ) • t) :=
    (show Continuous (fun t : CircleT => (n : ℤ) • t) by fun_prop).measurable
  have hbase : Measurable (baseWeight A θ g n) := by
    exact (measurable_eCircle.comp (hphase.comp
      (hθ.comp ((R.measurable.iterate n).comp measurable_fst)))).mul
      (Finset.measurable_prod _ fun i _ => (hg i).1.comp ((hS i).iterate n))
  exact (hbase.comp hπ).mul (Finset.measurable_prod _ fun i _ =>
    measurable_wave.comp ((GF.measurable_W (v i)).comp
      (measurable_snd.comp (((F.measurePreserving_T i).measurable.iterate n).comp hπ'))))

private lemma productSummand_eq
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (g : Fin k → Z × X → ℂ) (v : Fin k → H)
    (n : ℕ) (ζ : Z × X × Ω) :
    productSummand A F θ g v n ζ =
      eCircle ((n : ℤ) • θ (R^[n] ζ.1)) *
        ∏ i : Fin k, (fun p : Z × X × Ω =>
          g i (p.1, p.2.1) * Complex.exp (Complex.I * ((GF.W (v i) p.2.2 : ℝ) : ℂ)))
            ((relIndepProductMap A F i)^[n] ζ) := by
  let π : Z × X × Ω → Z × X := fun p => (p.1, p.2.1)
  let π' : Z × X × Ω → Z × Ω := fun p => (p.1, p.2.2)
  have he (i : Fin k) :
      π ((relIndepProductMap A F i)^[n] ζ) = (A.S i)^[n] (π ζ) :=
    iter_factor π (relIndepProductMap A F i) (A.S i) (fun _ => rfl) n ζ
  have he' (i : Fin k) :
      π' ((relIndepProductMap A F i)^[n] ζ) = (F.T i)^[n] (π' ζ) :=
    iter_factor π' (relIndepProductMap A F i) (F.T i) (fun _ => rfl) n ζ
  unfold productSummand baseWeight
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change g i ((A.S i)^[n] (π ζ)) *
      wave (GF.W (v i) (((F.T i)^[n] (π' ζ)).2)) =
    g i (π ((relIndepProductMap A F i)^[n] ζ)) *
      wave (GF.W (v i) (π' ((relIndepProductMap A F i)^[n] ζ)).2)
  rw [he, he']

/-- **Core Theorem 1 step (exponential product tests)**:
Given `hGXZ` and lifted weighted multiple ergodic convergence `hLift` on the enlarged base
`Z' = Z × (Fin k → Ω)` with fiber `X`, the weighted averages on `Z × X × Ω` converge a.e.
for product exponential tests `f_i(z, x, ω) = g_i(z, x) * exp(i W(v_i)(ω))`. -/
theorem theorem_1_product_exp_tests
    (hGXZ : GXZTheorem1_1) (hk : 1 ≤ k)
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (hLift :
      let Z' := Z × (Fin k → Ω)
      let ν' := ν.prod (Measure.pi (fun _ : Fin k => ρ))
      let R' := enlargedBaseEquiv F
      let hR' := enlargedBase_measurePreserving F
      let A' := A.pullback R' hR' Prod.fst (enlargedBase_fst_measurePreserving F)
        (enlargedBase_intertwines F)
      ∀ (θ' : Z' → CircleT), Measurable θ' →
      ∀ (h : Fin k → Z' × X → ℂ), (∀ i, IsBoundedMeasurable (h i)) →
        WeightedAvgAEConverges (ν'.prod m) R' A'.S Prod.fst θ' h)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (g : Fin k → Z × X → ℂ) (hg : ∀ i : Fin k, IsBoundedMeasurable (g i))
    (v : Fin k → H) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (relIndepProductMap A F) Prod.fst θ
      (fun i ζ => g i (ζ.1, ζ.2.1) * Complex.exp (Complex.I * ((GF.W (v i) ζ.2.2 : ℝ) : ℂ))) := by
  let σ := Measure.pi (fun _ : Fin k => ρ)
  let C : ℕ → Z → ℂ := fun n z => correction (fun i => cocycleVec F i (v i) n z)
  obtain ⟨hC, K, hK⟩ := correction_approx hGXZ F v
  obtain ⟨B, hB⟩ := baseWeight_bound A θ g hg
  have hlifted := lifted_corrected_average hk A F hLift θ hθ g hg v C hC
  have hrot := (exchange_lifted_coordinates ν σ m).quasiMeasurePreserving.ae hlifted
  have hz := Measure.ae_ae_of_ae_prod hrot
  have hm := productSummand_measurable A F θ hθ g hg v
  have hmain : ∀ᵐ ζ ∂ν.prod (m.prod ρ),
      HasAverage (fun n => productSummand A F θ g v n ζ) := by
    apply ae_hasAverage_prod (productSummand A F θ g v) hm
    filter_upwards [hz] with z hzw
    have hx := Measure.ae_ae_of_ae_prod hzw
    apply ae_hasAverage_prod
      (fun n p => productSummand A F θ g v n (z, p))
      (fun n => (hm n).comp (measurable_const.prodMk measurable_id))
    filter_upwards [hx] with x hxw
    exact fiber_exp_convergence hk F v z (fun n => baseWeight A θ g n (z, x))
      ⟨B, fun n => hB n (z, x)⟩ ⟨K, fun n => hK n z⟩ hxw
  filter_upwards [hmain] with ζ hζ
  obtain ⟨L, hL⟩ := hζ
  refine ⟨L, hL.congr fun N => ?_⟩
  unfold weightedAvg
  congr 1
  exact Finset.sum_congr rfl fun n _ => productSummand_eq A F θ g v n ζ

private lemma weightedAvg_slot_sum
    {Y W : Type} [MeasurableSpace Y] {μ : Measure Y}
    {S : W → W} {T : Fin k → Y → Y} {base : Y → W}
    {θ : W → CircleT} (f : Fin k → Y → ℂ) (r : Fin k)
    {l : ℕ} (d : Fin l → Y → ℂ)
    (h : ∀ j, WeightedAvgAEConverges μ S T base θ (Function.update f r (d j))) :
    WeightedAvgAEConverges μ S T base θ
      (Function.update f r (fun y => ∑ j, d j y)) := by
  classical
  let b : Fin l → ℕ → Y → ℂ := fun j n y =>
    eCircle ((n : ℤ) • θ (S^[n] (base y))) *
      ∏ i, Function.update f r (d j) i ((T i)^[n] y)
  have hb : ∀ j, ∀ᵐ y ∂μ, HasAverage (fun n => b j n y) := fun j => h j
  filter_upwards [ae_hasAverage_sum b hb] with y hy
  obtain ⟨L, hL⟩ := hy
  refine ⟨L, hL.congr fun N => ?_⟩
  unfold weightedAvg
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have isolate (d' : Y → ℂ) :
      (∏ i, Function.update f r d' i ((T i)^[n] y)) =
        d' ((T r)^[n] y) *
          ∏ i ∈ Finset.univ.erase r, f i ((T i)^[n] y) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  simp only [b, isolate, Finset.sum_mul, Finset.mul_sum]

private lemma extend_by_density
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT)
    (hpure : ∀ (g : Fin k → Z × X → ℂ), (∀ i, IsBoundedMeasurable (g i)) →
      ∀ v : Fin k → H,
        WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (relIndepProductMap A F)
          Prod.fst θ (fun i ζ => g i (ζ.1, ζ.2.1) *
            Complex.exp (Complex.I * ((GF.W (v i) ζ.2.2 : ℝ) : ℂ))))
    (s : Finset (Fin k))
    (f : Fin k → Z × X × Ω → ℂ) (hf : ∀ i, IsBoundedMeasurable (f i))
    (hs : ∀ i ∉ s, ∃ (g : Z × X → ℂ) (v : H), IsBoundedMeasurable g ∧
      f i = fun ζ => g (ζ.1, ζ.2.1) *
        Complex.exp (Complex.I * ((GF.W v ζ.2.2 : ℝ) : ℂ))) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (relIndepProductMap A F)
      Prod.fst θ f := by
  classical
  induction s using Finset.cons_induction generalizing f with
  | empty =>
    have hrep : ∀ i, ∃ (g : Z × X → ℂ) (v : H), IsBoundedMeasurable g ∧
        f i = fun ζ => g (ζ.1, ζ.2.1) *
          Complex.exp (Complex.I * ((GF.W v ζ.2.2 : ℝ) : ℂ)) :=
      fun i => hs i (Finset.notMem_empty i)
    choose g v hg he using hrep
    have heq : f = fun i ζ => g i (ζ.1, ζ.2.1) *
        Complex.exp (Complex.I * ((GF.W (v i) ζ.2.2 : ℝ) : ℂ)) :=
      funext he
    rw [heq]
    exact hpure g hg v
  | cons r s hr ih =>
    refine weightedAvg_one_slot_L1_approx (mp_relativeProduct A F) hf r ?_
    intro ε hε
    obtain ⟨l, g, v, hg, herr⟩ :=
      gaussian_exp_dense_L1_product (ν := ν) (m := m) GF (f r) (hf r) ε hε
    let d : Fin l → Z × X × Ω → ℂ := fun j ζ =>
      g j (ζ.1, ζ.2.1) * Complex.exp (Complex.I * ((GF.W (v j) ζ.2.2 : ℝ) : ℂ))
    have hd : ∀ j, IsBoundedMeasurable (d j) :=
      fun j => bm_test GF (hg j) (v j)
    refine ⟨fun ζ => ∑ j, d j ζ, bm_sum d hd, herr, ?_⟩
    apply weightedAvg_slot_sum f r d
    intro j
    apply ih (Function.update f r (d j))
    · intro i
      by_cases hi : i = r
      · subst i
        rw [Function.update_self]
        exact hd j
      · rw [Function.update_of_ne hi]
        exact hf i
    · intro i hi
      by_cases hir : i = r
      · subst i
        rw [Function.update_self]
        exact ⟨g j, v j, hg j, rfl⟩
      · rw [Function.update_of_ne hir]
        apply hs i
        simp only [Finset.mem_cons, hir, hi, or_self, not_false_eq_true]

/-- **Master Transfer Theorem**: given `hGXZ` and lifted weighted multiple ergodic convergence
`hLift` on `(Z × (Fin k → Ω)) × X`, the weighted multiple ergodic averages for the relatively
independent product `(z, x, ω) ↦ (R z, L_i(z)(x), τ_{i,z}(ω))` converge `(ν × m × ρ)`-a.e. for
ALL bounded measurable inputs `f_1, ..., f_k : Z × X × Ω → ℂ`. -/
theorem theorem_1_product_of_lifted_convergence
    (hGXZ : GXZTheorem1_1) (hk : 1 ≤ k)
    (A : FiberSkewFamily Z ν R hR X m k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (hLift :
      let Z' := Z × (Fin k → Ω)
      let ν' := ν.prod (Measure.pi (fun _ : Fin k => ρ))
      let R' := enlargedBaseEquiv F
      let hR' := enlargedBase_measurePreserving F
      let A' := A.pullback R' hR' Prod.fst (enlargedBase_fst_measurePreserving F)
        (enlargedBase_intertwines F)
      ∀ (θ' : Z' → CircleT), Measurable θ' →
      ∀ (h : Fin k → Z' × X → ℂ), (∀ i, IsBoundedMeasurable (h i)) →
        WeightedAvgAEConverges (ν'.prod m) R' A'.S Prod.fst θ' h)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × X × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (relIndepProductMap A F) Prod.fst θ f := by
  refine extend_by_density A F θ
    (fun g hg v => theorem_1_product_exp_tests hGXZ hk A F hLift θ hθ g hg v)
    Finset.univ f hf ?_
  intro i hi
  exact (hi (Finset.mem_univ i)).elim

end MasterTheorem

section PaperDeductions

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν]
  {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {GF : IsonormalGaussianField H Ω ρ} {k : ℕ}

/-- Convert a `CompactAffineFamily` to a `FiberSkewFamily`. -/
def CompactAffineFamily.toFiberSkew
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m]
    (A : CompactAffineFamily Z ν R hR G m k) :
    FiberSkewFamily Z ν R hR G m k where
  L := A.fiberEquiv
  measurable_L i :=
    ((A.measurable_trans i).comp measurable_fst).mul (A.measurable_lin i)
  measurable_L_symm i := by
    have h1 : Measurable (fun p : Z × G => (A.trans i p.1)⁻¹ * p.2) :=
      ((A.measurable_trans i).comp measurable_fst).inv.mul measurable_snd
    exact (A.measurable_lin_symm i).comp (measurable_fst.prodMk h1)
  mp_L i z :=
    (MeasureTheory.measurePreserving_mul_left m (A.trans i z)).comp
      (measurePreserving_continuousMulEquiv_haar (A.lin i z))
  comm i j z x := A.comm i j z x

/-- Convert a `CompactAbelianAffineFamily` to a `FiberSkewFamily`. -/
def CompactAbelianAffineFamily.toFiberSkew
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m]
    (A : CompactAbelianAffineFamily Z ν R hR G m k) :
    FiberSkewFamily Z ν R hR G m k where
  L := A.fiberEquiv
  measurable_L i :=
    ((A.measurable_trans i).comp measurable_fst).add (A.measurable_lin i)
  measurable_L_symm i := by
    have h1 : Measurable (fun p : Z × G => -A.trans i p.1 + p.2) :=
      ((A.measurable_trans i).comp measurable_fst).neg.add measurable_snd
    exact (A.measurable_lin_symm i).comp (measurable_fst.prodMk h1)
  mp_L i z :=
    (MeasureTheory.measurePreserving_add_left m (A.trans i z)).comp
      (measurePreserving_continuousAddEquiv_haar (A.lin i z))
  comm i j z x := A.comm i j z x

/-- Proof of Theorem 1, Part 1 (`theorem_1_gaussian`) from `GXZTheorem1_1` alone (taking the
trivial fiber `X = Unit` and using `singleMap_movingPhase_ae_converges hGXZ` on the enlarged base). -/
theorem theorem_1_gaussian_proof
    (hGXZ : GXZTheorem1_1) (hk : 1 ≤ k)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod ρ) R F.T Prod.fst θ f := by
  let mUnit : Measure Unit := Measure.dirac ()
  haveI : IsProbabilityMeasure mUnit := inferInstance
  let AUnit : FiberSkewFamily Z ν R hR Unit mUnit k :=
    { L := fun _ _ => MeasurableEquiv.refl Unit
      measurable_L := fun _ => measurable_snd
      measurable_L_symm := fun _ => measurable_snd
      mp_L := fun _ _ => MeasurePreserving.id _
      comm := fun _ _ _ _ => rfl }
  have hLift :
      let Z' := Z × (Fin k → Ω)
      let ν' := ν.prod (Measure.pi (fun _ : Fin k => ρ))
      let R' := enlargedBaseEquiv F
      let hR' := enlargedBase_measurePreserving F
      let A' := AUnit.pullback R' hR' Prod.fst (enlargedBase_fst_measurePreserving F)
        (enlargedBase_intertwines F)
      ∀ (θ' : Z' → CircleT), Measurable θ' →
      ∀ (h : Fin k → Z' × Unit → ℂ), (∀ i, IsBoundedMeasurable (h i)) →
        WeightedAvgAEConverges (ν'.prod mUnit) R' A'.S Prod.fst θ' h := by
    intro Z' ν' R' hR' A' θ' hθ' h hh
    let Fprod : Z' → ℂ := fun z' => ∏ i : Fin k, h i (z', ())
    have hFprod : IsBoundedMeasurable Fprod := by
      refine ⟨Finset.measurable_prod _ fun i _ =>
        (hh i).1.comp (measurable_id.prodMk measurable_const), ?_⟩
      choose Cs hCs using fun i : Fin k => (hh i).2
      have hprod_le : ∀ (s : Finset (Fin k)) (z' : Z'),
          ‖∏ i ∈ s, h i (z', ())‖ ≤ ∏ i ∈ s, max (Cs i) 0 := by
        intro s z'
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons, norm_mul]
          exact mul_le_mul ((hCs a _).trans (le_max_left _ _)) ih (norm_nonneg _) (le_max_right _ _)
      exact ⟨∏ i : Fin k, max (Cs i) 0, fun z' => hprod_le Finset.univ z'⟩
    have h1 := singleMap_movingPhase_ae_converges hGXZ R' hR' θ' hθ' Fprod hFprod
    have hproj : MeasurePreserving (Prod.fst : Z' × Unit → Z') (ν'.prod mUnit) ν' :=
      MeasureTheory.measurePreserving_fst
    filter_upwards [hproj.quasiMeasurePreserving.ae h1] with ζ hζ
    rcases hζ with ⟨L, hL⟩
    refine ⟨L, hL.congr fun N => ?_⟩
    simp only [weightedAvg, Fprod]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hiter : ∀ (i : Fin k) (n : ℕ), ((A'.S i)^[n] ζ) = (R'^[n] ζ.1, ()) := by
      intro i n
      induction n with
      | zero =>
        rcases ζ with ⟨z', ⟨⟩⟩
        rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        rfl
    simp_rw [hiter]
  let fLift : Fin k → Z × Unit × Ω → ℂ := fun i ζ => f i (ζ.1, ζ.2.2)
  have hfLift : ∀ i : Fin k, IsBoundedMeasurable (fLift i) := fun i =>
    ⟨(hf i).1.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)),
      let ⟨C, hC⟩ := (hf i).2; ⟨C, fun ζ => hC (ζ.1, ζ.2.2)⟩⟩
  have hmain := theorem_1_product_of_lifted_convergence hGXZ hk AUnit F hLift θ hθ fLift hfLift
  let emb : Z × Ω → Z × Unit × Ω := fun p => (p.1, (), p.2)
  have hemb_mp : MeasurePreserving emb (ν.prod ρ) (ν.prod (mUnit.prod ρ)) := by
    have h1 : MeasurePreserving (fun ω : Ω => ((), ω)) ρ (mUnit.prod ρ) := by
      have hm1 : Measurable (fun ω : Ω => ((), ω)) := measurable_const.prodMk measurable_id
      refine ⟨hm1, ?_⟩
      haveI : IsFiniteMeasure (ρ.map (fun ω : Ω => ((), ω))) := Measure.isFiniteMeasure_map _ _
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply hm1 (hs.prod ht)]
      by_cases h0 : () ∈ s
      · have hpre : (fun ω : Ω => ((), ω)) ⁻¹' (s ×ˢ t) = t := by ext ω; simp [h0]
        rw [hpre, Measure.dirac_apply' _ hs, Set.indicator_of_mem h0, Pi.one_apply, one_mul]
      · have hpre : (fun ω : Ω => ((), ω)) ⁻¹' (s ×ˢ t) = ∅ := by ext ω; simp [h0]
        rw [hpre, Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0, zero_mul, measure_empty]
    exact (MeasurePreserving.id ν).prod h1
  filter_upwards [hemb_mp.quasiMeasurePreserving.ae hmain] with p hp
  rcases hp with ⟨L, hL⟩
  refine ⟨L, hL.congr fun N => ?_⟩
  simp only [weightedAvg, fLift, emb]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have hiter : ∀ (i : Fin k) (n : ℕ),
      ((relIndepProductMap AUnit F i)^[n] (p.1, (), p.2)) =
        (((F.T i)^[n] p).1, (), ((F.T i)^[n] p).2) := by
    intro i n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      rfl
  simp_rw [hiter]

/-- Proof of Theorem 1, Part 2 (`Affine` Theorem 1). -/
theorem theorem_1_product_affine_thm1_proof
    (hGXZ : GXZTheorem1_1) (hAff1 : AffineThm1Statement)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m]
    (hk : 1 ≤ k)
    (A : CompactAffineFamily Z ν R hR G m k) (hA : IsAffineThm1 A)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f := by
  have hLift := fun θ' hθ' h hh =>
    hAff1 (Z × (Fin k → Ω)) (ν.prod (Measure.pi (fun _ : Fin k => ρ)))
      (enlargedBaseEquiv F) (enlargedBase_measurePreserving F) G m k hk
      (A.pullback (enlargedBaseEquiv F) (enlargedBase_measurePreserving F)
        Prod.fst (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F))
      (isAffineThm1_pullback (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F) hA)
      θ' hθ' h hh
  exact theorem_1_product_of_lifted_convergence hGXZ hk A.toFiberSkew F hLift θ hθ f hf

/-- Proof of Theorem 1, Part 2 (`Affine` Corollary 5). -/
theorem theorem_1_product_affine_cor5_proof
    (hGXZ : GXZTheorem1_1) (hCor5 : AffineCor5Statement)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m]
    (hk : 1 ≤ k)
    (A : FiberSkewFamily Z ν R hR G m k) (hA : Nonempty (IsAffineCor5 A))
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (relIndepProductMap A F) Prod.fst θ f := by
  rcases hA with ⟨hA⟩
  have hLift := fun θ' hθ' h hh =>
    hCor5 (Z × (Fin k → Ω)) (ν.prod (Measure.pi (fun _ : Fin k => ρ)))
      (enlargedBaseEquiv F) (enlargedBase_measurePreserving F) G m k hk
      (A.pullback (enlargedBaseEquiv F) (enlargedBase_measurePreserving F)
        Prod.fst (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F))
      ⟨isAffineCor5_pullback (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F) hA⟩
      θ' hθ' h hh
  exact theorem_1_product_of_lifted_convergence hGXZ hk A F hLift θ hθ f hf

/-- Proof of Theorem 1, Part 2 (`Affine` Theorem 6). -/
theorem theorem_1_product_affine_thm6_proof
    (hGXZ : GXZTheorem1_1) (hAff6 : AffineThm6Statement)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsHaarMeasure m]
    (hk : 1 ≤ k)
    (A : CompactAffineFamily Z ν R hR G m k) (hA : Nonempty (IsAffineThm6 hk A))
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f := by
  rcases hA with ⟨hA⟩
  have hLift := fun θ' hθ' h hh =>
    hAff6 (Z × (Fin k → Ω)) (ν.prod (Measure.pi (fun _ : Fin k => ρ)))
      (enlargedBaseEquiv F) (enlargedBase_measurePreserving F) G m k hk
      (A.pullback (enlargedBaseEquiv F) (enlargedBase_measurePreserving F)
        Prod.fst (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F))
      ⟨isAffineThm6_pullback (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F) hA⟩
      θ' hθ' h hh
  exact theorem_1_product_of_lifted_convergence hGXZ hk A.toFiberSkew F hLift θ hθ f hf

/-- Proof of Theorem 1, Part 2 (`Affine` Theorem 7). -/
theorem theorem_1_product_affine_thm7_proof
    (hGXZ : GXZTheorem1_1) (hAff7 : AffineThm7Statement)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m]
    (hk : 1 ≤ k)
    (A : CompactAbelianAffineFamily Z ν R hR G m k) (hA : IsAffineThm7 hk A)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f := by
  have hLift := fun θ' hθ' h hh =>
    hAff7 (Z × (Fin k → Ω)) (ν.prod (Measure.pi (fun _ : Fin k => ρ)))
      (enlargedBaseEquiv F) (enlargedBase_measurePreserving F) G m k hk
      (A.pullback (enlargedBaseEquiv F) (enlargedBase_measurePreserving F)
        Prod.fst (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F))
      (isAffineThm7_pullback (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F) hA)
      θ' hθ' h hh
  exact theorem_1_product_of_lifted_convergence hGXZ hk A.toFiberSkew F hLift θ hθ f hf

/-- Proof of Theorem 1, Part 2 (`Affine` Corollary 8). -/
theorem theorem_1_product_affine_cor8_proof
    (hGXZ : GXZTheorem1_1) (hCor8 : AffineCor8Statement)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [TopologicalSpace.MetrizableSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {m : Measure G} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m]
    (hk : 1 ≤ k)
    (A : CompactAbelianAffineFamily Z ν R hR G m k) (hA : IsAffineCor8 A)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × G × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f := by
  have hLift := fun θ' hθ' h hh =>
    hCor8 (Z × (Fin k → Ω)) (ν.prod (Measure.pi (fun _ : Fin k => ρ)))
      (enlargedBaseEquiv F) (enlargedBase_measurePreserving F) G m k hk
      (A.pullback (enlargedBaseEquiv F) (enlargedBase_measurePreserving F)
        Prod.fst (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F))
      (isAffineCor8_pullback (enlargedBase_fst_measurePreserving F) (enlargedBase_intertwines F) hA)
      θ' hθ' h hh
  exact theorem_1_product_of_lifted_convergence hGXZ hk A.toFiberSkew F hLift θ hθ f hf

/-- Proof of Theorem 1, Part 2 (Torus group automorphism cocycles). -/
theorem theorem_1_product_torus_aut_proof
    (hGXZ : GXZTheorem1_1) (hCor8 : AffineCor8Statement)
    (d : ℕ)
    {m : Measure (Fin d → CircleT)} [IsProbabilityMeasure m] [Measure.IsAddHaarMeasure m]
    (hk : 1 ≤ k)
    (A : CompactAbelianAffineFamily Z ν R hR (Fin d → CircleT) m k)
    (hAut : ∀ (i : Fin k) (z : Z), A.trans i z = 0)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (f : Fin k → Z × (Fin d → CircleT) × Ω → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    WeightedAvgAEConverges (ν.prod (m.prod ρ)) R (A.productMap F) Prod.fst θ f := by
  have hdual := dualGroup_torus_torsionFree_finiteRank d
  exact theorem_1_product_affine_cor8_proof hGXZ hCor8 hk A ⟨hdual.1, hdual.2, Or.inl hAut⟩ F θ hθ f hf

end PaperDeductions

end GaussianCocycles
