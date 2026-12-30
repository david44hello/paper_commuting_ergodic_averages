-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs

@[expose] public section

/-!
# Section 4: Transfer between coordinates (Lemma 4 & Proposition 5)

Proves from first principles (zero external axioms or hypotheses):
1. `B_i ⊥ L²(W_i)` and stability of `B_i, D_i` under conjugation.
2. **Lemma 4 (`lem:wordtransfer`)**: The coordinate transfer operator `T` maps `K_b(i)` to `K_b(j)`,
   maps `D_i` to `D_j`, preserves centering over the respective bases, and maps functions of fiber
   `L²`-norm `≤ 1` a.s. into functions with `|Tu| ≤ 1` a.e.
3. **Proposition 5 (`prop:wordtransfer`)**: A nonzero centered bounded product integral yields
   a modulus-`≤ 1` centered tuple with all inputs in `K_1` or all inputs in `D_i`; if one input
   already belongs to `B_i` or `D_i`, the corresponding alternative is obtained.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology InnerProductSpace ComplexConjugate

namespace SpectralErgodicAverages

private lemma extend_inner_zero
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : Set E) (v : E)
    (h : ∀ x ∈ A, inner ℂ x v = 0) :
    ∀ x ∈ (Submodule.span ℂ A).topologicalClosure, inner ℂ x v = 0 := by
  have hs : (↑(Submodule.span ℂ A) : Set E) ⊆
      {x : E | inner ℂ x v = 0} := by
    intro x hx
    change inner ℂ x v = 0
    change x ∈ Submodule.span ℂ A at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hc : IsClosed {x : E | inner ℂ x v = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  intro x hx
  exact closure_minimal hs hc hx

private lemma orth_of_balls
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} {π : X → Y} {v : Lp ℂ 2 μ}
    (h : ∀ (b : ℝ) (u : Lp ℂ 2 μ), u ∈ condBesselBall μ S π b →
      inner ℂ u v = 0) :
    v ∈ besselOrthSubspace μ S π := by
  intro u hu
  apply extend_inner_zero (condBesselAllSet μ S π) v _ u hu
  intro w hw
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hw
  exact h b w hb

private lemma ball_subset_bessel
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} {π : X → Y} {b : ℝ} {u : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBall μ S π b) :
    u ∈ besselSubspace μ S π := by
  apply subset_closure
  exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨b, hu⟩)

private lemma inner_integral
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ℂ 2 μ) :
    inner ℂ u v = ∫ x, conj (u x) * v x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp [RCLike.inner_apply, mul_comm]

private lemma memLp_conjugate
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => conj (f x)) 2 μ := by
  refine hf.norm.mono' ?_ ?_
  · exact Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
  · exact Eventually.of_forall fun x => by simp

private lemma zpowMap_nat_apply
    {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℕ) (x : X) :
    zpowMap S (n : ℤ) x = S^[n] x := by
  change ((S.toEquiv : Equiv.Perm X) ^ (n : ℤ)) x = _
  simp [Equiv.Perm.coe_pow]

private lemma zpowMap_zero_apply
    {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X) (x : X) :
    zpowMap S 0 x = x := by
  simpa using zpowMap_nat_apply S 0 x

private lemma zpowMap_add_apply
    {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X) (m n : ℤ) (x : X) :
    zpowMap S m (zpowMap S n x) = zpowMap S (m + n) x := by
  have h1 : ∀ k : ℤ, ∀ y : X, zpowMap S k y = ((S.toEquiv : Equiv.Perm X) ^ k) y := by
    intro k y
    cases k <;> rfl
  rw [h1, h1, h1, ← Equiv.Perm.mul_apply, ← zpow_add]

private lemma zpowMap_neg_cancel
    {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℤ) (x : X) :
    zpowMap S (-n) (zpowMap S n x) = x := by
  rw [zpowMap_add_apply, neg_add_cancel, zpowMap_zero_apply]

private lemma preserving_zpowMap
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
        simp [Function.comp_def]
  cases n with
  | ofNat n =>
    have he : ⇑(zpowMap S (Int.ofNat n)) = S^[n] :=
      funext (zpowMap_nat_apply S n)
    rw [he]
    exact hS.iterate n
  | negSucc n =>
    have he : ⇑(zpowMap S (Int.negSucc n)) = S.symm^[n + 1] := by
      change ⇑((S.toEquiv : Equiv.Perm X) ^ (Int.negSucc n)) = _
      simp [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    rw [he]
    exact hi.iterate (n + 1)

private lemma integral_pullback
    {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y}
    (hp : MeasurePreserving p μ ν)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Y → E} (hf : StronglyMeasurable f) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  calc
    _ = ∫ y, f y ∂μ.map p :=
      (integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [hp.map_eq]

private lemma integrable_sq_norm
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma memLp_two_of_sq_norm
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hfm : AEStronglyMeasurable f μ)
    (hf : Integrable (fun x => ‖f x‖ ^ 2) μ) :
    MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq_norm hfm).mpr hf

private lemma integrable_comp_mp
    {X Y E : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E]
    {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT : MeasurePreserving T μ ν) {f : Y → E} (hf : Integrable f ν) :
    Integrable (fun x => f (T x)) μ :=
  memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving hT)

private lemma stronglyMeasurable_finset_sum
    {ι X E : Type} [MeasurableSpace X] [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) (f : ι → X → E) (hf : ∀ i ∈ s, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (stronglyMeasurable_const (b := (0 : E)))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma compProd_snd_props
    {α β E : Type} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [SFinite μ] {κ : Kernel α β} [IsSFiniteKernel κ]
    {f : β → E} (hfm : StronglyMeasurable f)
    (hf : Integrable (fun p : α × β => f p.2) (μ ⊗ₘ κ)) :
    (∀ᵐ a ∂μ, Integrable f (κ a)) ∧
    Integrable (fun a => ∫ b, f b ∂(κ a)) μ := by
  have h := (Measure.integrable_compProd_iff hf.aestronglyMeasurable).mp hf
  refine ⟨h.1, h.2.mono' hfm.integral_kernel.aestronglyMeasurable ?_⟩
  exact Eventually.of_forall fun a => norm_integral_le_integral_norm f

private lemma condDistrib_snd_props
    {X Y E : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π : X → Y) (hπ : Measurable π)
    {f : X → E} (hfm : StronglyMeasurable f) (hf : Integrable f μ) :
    (∀ᵐ w ∂(μ.map π), Integrable f (condDistrib id π μ w)) ∧
    Integrable (fun w => ∫ x, f x ∂(condDistrib id π μ w)) (μ.map π) ∧
    (∫ w, ∫ x, f x ∂(condDistrib id π μ w) ∂(μ.map π)) = ∫ x, f x ∂μ := by
  have hdist : (μ.map π) ⊗ₘ condDistrib id π μ = μ.map (fun x => (π x, id x)) :=
    compProd_map_condDistrib hπ.aemeasurable aemeasurable_id
  have hmap : Measurable (fun x : X => (π x, id x)) := hπ.prodMk measurable_id
  have hprod : Integrable (fun p : Y × X => f p.2) ((μ.map π) ⊗ₘ condDistrib id π μ) := by
    rw [hdist]
    exact (integrable_map_measure (g := fun p : Y × X => f p.2)
      (hfm.comp_measurable measurable_snd).aestronglyMeasurable hmap.aemeasurable).mpr hf
  have hcp := compProd_snd_props hfm hprod
  refine ⟨hcp.1, hcp.2, ?_⟩
  rw [← Measure.integral_compProd hprod, hdist,
    integral_map hmap.aemeasurable (f := fun p : Y × X => f p.2)
      (hfm.comp_measurable measurable_snd).aestronglyMeasurable]
  rfl

private lemma integrable_mul_of_memLp
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => f x * g x) μ :=
  hf.integrable_mul hg

private lemma sq_integral_le
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hi := (hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm
  have h2 : Integrable (fun x => ‖f x‖ ^ 2) μ := integrable_sq_norm hf
  let r := ∫ x, ‖f x‖ ∂μ
  have hle : ∀ x, 2 * r * ‖f x‖ ≤ ‖f x‖ ^ 2 + r ^ 2 := by
    intro x
    nlinarith [sq_nonneg (‖f x‖ - r)]
  have h := integral_mono (hi.const_mul (2 * r))
    (h2.add (integrable_const (r ^ 2))) hle
  change (∫ x, 2 * r * ‖f x‖ ∂μ) ≤
    ∫ x, ‖f x‖ ^ 2 + r ^ 2 ∂μ at h
  rw [integral_const_mul, integral_add h2 (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  have hn : ‖∫ x, f x ∂μ‖ ≤ r := norm_integral_le_integral_norm _
  have hr2 : r ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := by
    change 2 * r * r ≤ _ + r ^ 2 at h
    nlinarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hr2

private lemma centered_of_setIntegral_zero
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (m : SubSigmaAlgebra X) {f : X → ℂ} (hf : Integrable f μ)
    (hz : ∀ s : Set X, MeasurableSet[m.ms] s → (∫ x in s, f x ∂μ) = 0) :
    μ[f | m.ms] =ᵐ[μ] 0 := by
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq m.le hf ?_ ?_ ?_
  · intro s _ _
    exact (integrable_zero _ _ _).integrableOn
  · intro s hs _
    simp [hz s hs]
  · exact aestronglyMeasurable_zero

private lemma setIntegral_zero_of_centered
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (m : SubSigmaAlgebra X) {f : X → ℂ} (hf : Integrable f μ)
    (hz : μ[f | m.ms] =ᵐ[μ] 0)
    (s : Set X) (hs : MeasurableSet[m.ms] s) :
    (∫ x in s, f x ∂μ) = 0 := by
  rw [← setIntegral_condExp m.le hf hs]
  calc
    _ = ∫ _ in s, (0 : ℂ) ∂μ := integral_congr_ae (ae_restrict_of_ae hz)
    _ = 0 := by simp

private lemma ae_eq_of_forall_setIntegral_eq_full
    {X : Type} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ s : Set X, MeasurableSet s → (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ) :
    f =ᵐ[μ] g := by
  have h1 : f =ᵐ[μ] μ[g | mX] :=
    ae_eq_condExp_of_forall_setIntegral_eq le_rfl hg
      (fun _ _ _ => hf.integrableOn) (fun s hs _ => h s hs) hf.aestronglyMeasurable
  have h2 : g =ᵐ[μ] μ[g | mX] :=
    ae_eq_condExp_of_forall_setIntegral_eq le_rfl hg
      (fun _ _ _ => hg.integrableOn) (fun _ _ _ => rfl) hg.aestronglyMeasurable
  exact h1.trans h2.symm

private lemma ae_le_of_forall_setIntegral_le
    {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    {φ : Y → ℝ} (hφ : Integrable φ ν) (C : ℝ)
    (h : ∀ E : Set Y, MeasurableSet E → (∫ w in E, φ w ∂ν) ≤ C * ν.real E) :
    ∀ᵐ w ∂ν, φ w ≤ C := by
  let φ' := hφ.aestronglyMeasurable.mk φ
  have hφ'm : Measurable φ' := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hφ'ae : φ =ᵐ[ν] φ' := hφ.aestronglyMeasurable.ae_eq_mk
  have hφ'int : Integrable φ' ν := hφ.congr hφ'ae
  let E' : Set Y := {w | C < φ' w}
  have hE' : MeasurableSet E' := measurableSet_lt measurable_const hφ'm
  have hle : (∫ w in E', φ' w ∂ν) ≤ C * ν.real E' := by
    rw [← integral_congr_ae (ae_restrict_of_ae hφ'ae)]
    exact h E' hE'
  have hsub : (∫ w in E', (φ' w - C) ∂ν) ≤ 0 := by
    rw [integral_sub hφ'int.integrableOn (integrable_const C).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (ν.real E')]
    linarith
  have hnonneg : ∀ᵐ w ∂(ν.restrict E'), 0 ≤ φ' w - C := by
    rw [ae_restrict_iff' hE']
    exact Eventually.of_forall fun w hw => sub_nonneg.mpr (le_of_lt hw)
  have hzero : (∫ w in E', (φ' w - C) ∂ν) = 0 :=
    le_antisymm hsub (integral_nonneg_of_ae hnonneg)
  have hae0 : ∀ᵐ w ∂(ν.restrict E'), φ' w - C = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg
      (hφ'int.integrableOn.sub (integrable_const C).integrableOn)).mp hzero
  rw [ae_restrict_iff' hE'] at hae0
  filter_upwards [hφ'ae, hae0] with w hwe h0
  rw [hwe]
  by_contra hlt
  push Not at hlt
  have hz : φ' w - C = 0 := h0 hlt
  linarith

private lemma condExp_eq_fiber_integral
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (π : X → Y) (hπ : Measurable π)
    {f : X → ℂ} (hf_m : StronglyMeasurable f) (hf_i : Integrable f μ) :
    μ[f | (SubSigmaAlgebra.comap π hπ).ms] =ᵐ[μ]
      fun x => ∫ z, f z ∂(condDistrib id π μ (π x)) := by
  let h : Y → ℂ := fun w => ∫ z, f z ∂(condDistrib id π μ w)
  have hh_sm : StronglyMeasurable h := hf_m.integral_kernel
  have hdist : (μ.map π) ⊗ₘ condDistrib id π μ = μ.map (fun x => (π x, id x)) :=
    compProd_map_condDistrib hπ.aemeasurable aemeasurable_id
  have hF_int : Integrable (fun z : Y × X => f z.2) ((μ.map π) ⊗ₘ condDistrib id π μ) := by
    rw [hdist]
    exact (integrable_map_measure (g := fun z : Y × X => f z.2)
      (hf_m.comp_measurable measurable_snd).aestronglyMeasurable
      (hπ.prodMk measurable_id).aemeasurable).mpr hf_i
  have hcp := condDistrib_snd_props π hπ hf_m hf_i
  have hh_int : Integrable h (μ.map π) := hcp.2.1
  have hcomp_int : Integrable (fun x => h (π x)) μ :=
    (integrable_map_measure (g := h) hh_sm.aestronglyMeasurable hπ.aemeasurable).mp hh_int
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hπ.comap_le hf_i
    (fun _ _ _ => hcomp_int.integrableOn) ?_
    (hh_sm.comp_measurable (comap_measurable π)).aestronglyMeasurable
  rintro _ ⟨s, hs, rfl⟩ _
  let F : Y × X → ℂ := fun z => s.indicator (fun _ => (1 : ℂ)) z.1 * f z.2
  have hF_m : StronglyMeasurable F :=
    ((stronglyMeasurable_const.indicator hs).comp_measurable measurable_fst).mul
      (hf_m.comp_measurable measurable_snd)
  have hFs_int : Integrable F ((μ.map π) ⊗ₘ condDistrib id π μ) := by
    refine hF_int.norm.mono' hF_m.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    dsimp [F]
    rw [norm_mul]
    by_cases hz : z.1 ∈ s
    · simp [hz]
    · simp [hz]
  have hLHS : (∫ x in π ⁻¹' s, f x ∂μ) = ∫ z, F z ∂(μ.map (fun x => (π x, id x))) := by
    rw [integral_map (hπ.prodMk measurable_id).aemeasurable hF_m.aestronglyMeasurable,
      ← integral_indicator (hπ hs)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : π x ∈ s <;> simp [F, Set.indicator, hx]
  have hRHS : (∫ x in π ⁻¹' s, h (π x) ∂μ) =
      ∫ w, ∫ y, F (w, y) ∂(condDistrib id π μ w) ∂(μ.map π) := by
    rw [← integral_indicator (hπ hs)]
    have h1 : (∫ w, s.indicator (fun _ => (1 : ℂ)) w * h w ∂(μ.map π)) =
        ∫ x, (π ⁻¹' s).indicator (fun x => h (π x)) x ∂μ := by
      rw [integral_map hπ.aemeasurable
        (f := fun w => s.indicator (fun _ => (1 : ℂ)) w * h w)
        ((stronglyMeasurable_const.indicator hs).mul hh_sm).aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : π x ∈ s <;> simp [Set.indicator, hx]
    rw [← h1]
    apply integral_congr_ae
    filter_upwards with w
    simp only [F, h, integral_const_mul]
  rw [hRHS, ← Measure.integral_compProd hFs_int, hdist, ← hLHS]

private lemma centered_conjugate
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (m : SubSigmaAlgebra X) {u v : Lp ℂ 2 μ}
    (hu : μ[(u : X → ℂ) | m.ms] =ᵐ[μ] 0)
    (hv : (v : X → ℂ) =ᵐ[μ] fun x => conj (u x)) :
    μ[(v : X → ℂ) | m.ms] =ᵐ[μ] 0 := by
  apply centered_of_setIntegral_zero m ((Lp.memLp v).integrable (by norm_num))
  intro s hs
  calc
    _ = ∫ x in s, conj (u x) ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hv)
    _ = 0 := by
      rw [integral_conj, setIntegral_zero_of_centered m
        ((Lp.memLp u).integrable (by norm_num)) hu s hs, map_zero]

private lemma ball_setIntegral_zero
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (T : Y ≃ᵐ Y) (hπ : Measurable π)
    (hsemi : ∀ x : X, π (S x) = T (π x))
    {b : ℝ} {u : Lp ℂ 2 μ} (hu : u ∈ condBesselBall μ S π b)
    (s : Set X) (hs : MeasurableSet[(SubSigmaAlgebra.comap π hπ).ms] s) :
    (∫ x in s, u x ∂μ) = 0 := by
  classical
  let m := SubSigmaAlgebra.comap π hπ
  have hs' : MeasurableSet s := m.le s hs
  have hshift : ∀ n : ℕ, MeasurableSet[m.ms] ((S^[n]) ⁻¹' s) := by
    intro n
    obtain ⟨t, ht, rfl⟩ := hs
    have he : ∀ x : X, π (S^[n] x) = T^[n] (π x) := by
      intro x
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hsemi, ih]
    refine ⟨(T^[n]) ⁻¹' t, ht.preimage (T.measurable.iterate n), ?_⟩
    ext x
    simp only [Set.mem_preimage, he]
  let f : ℕ → X → ℂ := fun n x => u (S^[n] x)
  have hfm : ∀ n, StronglyMeasurable (f n) :=
    fun n => (Lp.stronglyMeasurable u).comp_measurable (S.measurable.iterate n)
  have hfi : ∀ n, Integrable (f n) μ := by
    intro n
    exact integrable_comp_mp (hS.iterate n) ((Lp.memLp u).integrable (by norm_num))
  let A : ℕ → X → ℂ := fun n =>
    ((S^[n]) ⁻¹' s).indicator (μ[f n | m.ms])
  have hAi : ∀ n, Integrable (A n) μ := by
    intro n
    exact integrable_condExp.indicator (m.le _ (hshift n))
  let I : ℂ := ∫ x in s, u x ∂μ
  have hA : ∀ n, (∫ x, A n x ∂μ) = I := by
    intro n
    dsimp only [A]
    rw [integral_indicator (m.le _ (hshift n)),
      setIntegral_condExp m.le (hfi n) (hshift n)]
    rw [← integral_indicator (m.le _ (hshift n))]
    have he : ((S^[n]) ⁻¹' s).indicator (f n) =
        fun x => s.indicator (u : X → ℂ) (S^[n] x) := by
      ext x
      by_cases hx : S^[n] x ∈ s <;> simp [Set.indicator, f, hx]
    rw [he, integral_pullback (hS.iterate n)
      ((Lp.stronglyMeasurable u).indicator hs'), integral_indicator hs']
  have hce : ∀ᵐ x ∂μ, ∀ n : ℕ,
      μ[f n | m.ms] x = ∫ z, f n z ∂(condDistrib id π μ (π x)) := by
    rw [ae_all_iff]
    intro n
    exact condExp_eq_fiber_integral π hπ (hfm n) (hfi n)
  have hball : ∀ᵐ x ∂μ, ∀ (s : Finset ℤ) (d : ℤ → ℂ),
      MemLp (fun z => ∑ n ∈ s, d n * u (zpowMap S n z)) 2
        (condDistrib id π μ (π x)) ∧
      (∫ z, ‖∑ n ∈ s, d n * u (zpowMap S n z)‖ ^ 2
        ∂(condDistrib id π μ (π x))) ≤ b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 :=
    ae_of_ae_map hπ.aemeasurable hu.2.2
  have hN : ∀ N : ℕ, ‖(N : ℂ) * I‖ ^ 2 ≤ b ^ 2 * (N : ℝ) := by
    intro N
    let e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
    let B : X → ℂ := fun x => ∑ n ∈ Finset.range N, A n x
    have hBi : Integrable B μ :=
      integrable_finsetSum _ fun n _ => hAi n
    have hbound : ∀ᵐ x ∂μ, ‖B x‖ ^ 2 ≤ b ^ 2 * (N : ℝ) := by
      filter_upwards [hce, hball] with x hx hb
      let ν := condDistrib id π μ (π x)
      let d : ℤ → ℂ := fun n => if S^[n.toNat] x ∈ s then 1 else 0
      have hd : ∀ n : ℕ, d (e n) = if S^[n] x ∈ s then 1 else 0 := by
        intro n
        change (if S^[((n : ℤ)).toNat] x ∈ s then (1 : ℂ) else 0) = _
        simp
      have hfn : ∀ n : ℕ, Integrable (f n) ν := by
        intro n
        have hh := (hb {(n : ℤ)} (fun _ => 1)).1
        have hh' : MemLp (f n) 2 ν := by
          simpa [ν, f, zpowMap_nat_apply] using hh
        exact hh'.integrable (by norm_num)
      let G : X → ℂ := fun z =>
        ∑ n ∈ (Finset.range N).map e, d n * u (zpowMap S n z)
      have hG : G = fun z => ∑ n ∈ Finset.range N, d (e n) * f n z := by
        ext z
        dsimp only [G]
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro n _
        change d (e n) * u (zpowMap S (n : ℤ) z) = d (e n) * f n z
        rw [zpowMap_nat_apply]
      have heq : B x = ∫ z, G z ∂ν := by
        rw [hG, integral_finsetSum _ (fun n _ => (hfn n).const_mul (d (e n)))]
        apply Finset.sum_congr rfl
        intro n _
        rw [integral_const_mul, hd]
        by_cases hxs : S^[n] x ∈ s <;>
          simp [A, hxs, hx n, ν]
      have hsum : (∑ n ∈ (Finset.range N).map e, ‖d n‖ ^ 2) ≤ (N : ℝ) := by
        rw [Finset.sum_map]
        calc
          _ ≤ ∑ _n ∈ Finset.range N, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro n _
            rw [hd]
            split <;> simp
          _ = _ := by simp
      have hh := hb ((Finset.range N).map e) d
      rw [heq]
      exact (sq_integral_le hh.1).trans
        (hh.2.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg b)))
    have hconst : 0 ≤ b ^ 2 * (N : ℝ) := by positivity
    have hnorm : ∀ᵐ x ∂μ, ‖B x‖ ≤ Real.sqrt (b ^ 2 * (N : ℝ)) := by
      filter_upwards [hbound] with x hx
      exact (Real.le_sqrt (norm_nonneg _) hconst).mpr hx
    have hi : ‖∫ x, B x ∂μ‖ ≤ Real.sqrt (b ^ 2 * (N : ℝ)) := by
      apply (norm_integral_le_integral_norm _).trans
      simpa using integral_mono_ae hBi.norm
        (integrable_const (Real.sqrt (b ^ 2 * (N : ℝ)))) hnorm
    have hI : (∫ x, B x ∂μ) = (N : ℂ) * I := by
      dsimp only [B]
      rw [integral_finsetSum _ (fun n _ => hAi n)]
      simp [hA, nsmul_eq_mul]
    rw [hI] at hi
    exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq
      (Real.sq_sqrt hconst)
  change I = 0
  by_contra hI
  have hp : 0 < ‖I‖ ^ 2 := pow_pos (norm_pos_iff.mpr hI) 2
  obtain ⟨N, hN'⟩ := exists_nat_gt (b ^ 2 / ‖I‖ ^ 2)
  have hpos : 0 < (N : ℝ) :=
    lt_of_le_of_lt (div_nonneg (sq_nonneg b) hp.le) hN'
  have hlarge := (div_lt_iff₀ hp).mp hN'
  have hsmall := hN N
  rw [norm_mul, Complex.norm_natCast, mul_pow] at hsmall
  nlinarith [mul_lt_mul_of_pos_left hlarge hpos]

/-- Every conditional Bessel vector in `B` is orthogonal to `L²(W)` (§4 opening). -/
theorem besselSubspace_orth_base
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (T : Y ≃ᵐ Y) (hπ : Measurable π) (hsemi : ∀ x : X, π (S x) = T (π x))
    (u : Lp ℂ 2 μ) (hu : u ∈ besselSubspace μ S π) :
    μ[(u : X → ℂ) | (SubSigmaAlgebra.comap π hπ).ms] =ᵐ[μ] 0 := by
  classical
  let m := SubSigmaAlgebra.comap π hπ
  apply centered_of_setIntegral_zero m ((Lp.memLp u).integrable (by norm_num))
  intro s hs
  have hsm := m.le s hs
  let a : X → ℂ := s.indicator (fun _ => 1)
  have ha : IsBoundedMeasurable a := by
    refine ⟨measurable_const.indicator hsm, 1, ?_⟩
    intro x
    by_cases hx : x ∈ s <;> simp [a, hx]
  let v : Lp ℂ 2 μ := ha.memLp_two.toLp a
  have hv : (v : X → ℂ) =ᵐ[μ] a := ha.memLp_two.coeFn_toLp
  have he : ∀ w : Lp ℂ 2 μ, inner ℂ v w = ∫ x in s, w x ∂μ := by
    intro w
    rw [inner_integral, ← integral_indicator hsm]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
    by_cases hxs : x ∈ s <;> simp [a, hxs]
  have hvorth : v ∈ besselOrthSubspace μ S π := by
    apply orth_of_balls
    intro b w hw
    apply inner_eq_zero_symm.mp
    rw [he]
    exact ball_setIntegral_zero S hS π T hπ hsemi hw s hs
  rw [← he]
  exact inner_eq_zero_symm.mp (hvorth u hu)

private lemma fiber_ae_clean
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {π : X → Y} (hπ : Measurable π) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ w ∂μ.map π, ∀ᵐ x ∂condDistrib id π μ w, p x := by
  obtain ⟨N, hNp, hNm, hN0⟩ := exists_measurable_superset_of_null hp
  have hdist : (μ.map π) ⊗ₘ condDistrib id π μ = μ.map (fun x => (π x, id x)) :=
    compProd_map_condDistrib hπ.aemeasurable aemeasurable_id
  have hzero : ∫⁻ w, condDistrib id π μ w N ∂(μ.map π) = 0 := by
    have h1 := Measure.lintegral_compProd (μ := μ.map π) (κ := condDistrib id π μ)
      (f := fun z : Y × X => (Set.univ ×ˢ N).indicator (fun _ => (1 : ℝ≥0∞)) z)
      (measurable_const.indicator (MeasurableSet.univ.prod hNm))
    have hL : (∫⁻ z, (Set.univ ×ˢ N).indicator (fun _ => (1 : ℝ≥0∞)) z
        ∂((μ.map π) ⊗ₘ condDistrib id π μ)) = 0 := by
      rw [hdist, lintegral_map (measurable_const.indicator (MeasurableSet.univ.prod hNm))
        (hπ.prodMk measurable_id)]
      have heq : (fun x : X => (Set.univ ×ˢ N).indicator (fun _ => (1 : ℝ≥0∞)) (π x, id x)) =
          N.indicator (1 : X → ℝ≥0∞) := by
        funext x
        by_cases hx : x ∈ N <;> simp [hx]
      rw [heq, lintegral_indicator_one hNm, hN0]
    rw [hL] at h1
    have hR : ∀ w : Y, (∫⁻ x, (Set.univ ×ˢ N).indicator (fun _ => (1 : ℝ≥0∞)) (w, x)
        ∂condDistrib id π μ w) = condDistrib id π μ w N := by
      intro w
      have heq : (fun x : X => (Set.univ ×ˢ N).indicator (fun _ => (1 : ℝ≥0∞)) (w, x)) =
          N.indicator (1 : X → ℝ≥0∞) := by
        funext x
        by_cases hx : x ∈ N <;> simp [hx]
      rw [heq, lintegral_indicator_one hNm]
    simp_rw [hR] at h1
    exact h1.symm
  have h_ae0 : ∀ᵐ w ∂(μ.map π), condDistrib id π μ w N = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_coe _ hNm)).mp hzero
  filter_upwards [h_ae0] with w hw
  rw [ae_iff]
  exact measure_mono_null hNp hw

private lemma fiber_orbit_ae
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} (hS : MeasurePreserving S μ μ)
    {π : X → Y} (hπ : Measurable π) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ w ∂μ.map π, ∀ᵐ x ∂condDistrib id π μ w,
      ∀ n : ℤ, p (zpowMap S n x) := by
  apply fiber_ae_clean hπ
  rw [ae_all_iff]
  intro n
  exact (preserving_zpowMap S hS n).quasiMeasurePreserving.ae hp

private lemma ball_conjugate
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} (hS : MeasurePreserving S μ μ)
    {π : X → Y} (hπ : Measurable π)
    {b : ℝ} {u v : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBall μ S π b)
    (hv : (v : X → ℂ) =ᵐ[μ] fun x => conj (u x)) :
    v ∈ condBesselBall μ S π b := by
  refine ⟨hu.1, Lp.memLp v, ?_⟩
  filter_upwards [hu.2.2, fiber_orbit_ae hS hπ hv] with w hw hwe
  intro s d
  obtain ⟨hm, hb⟩ := hw s (fun n => conj (d n))
  have he :
      (fun x => conj (∑ n ∈ s, conj (d n) * u (zpowMap S n x))) =ᵐ[
        condDistrib id π μ w]
      (fun x => ∑ n ∈ s, d n * v (zpowMap S n x)) := by
    filter_upwards [hwe] with x hx
    simp only [map_sum, map_mul]
    apply Finset.sum_congr rfl
    intro n _
    simp [hx n]
  refine ⟨(memLp_conjugate hm).ae_eq he, ?_⟩
  calc
    _ = ∫ x, ‖∑ n ∈ s, conj (d n) * u (zpowMap S n x)‖ ^ 2
        ∂condDistrib id π μ w := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [← hx, Complex.norm_conj]
    _ ≤ _ := by simpa using hb

/-- The orthogonal complement `D = Bᗮ` is stable under complex conjugation (§4 opening). -/
theorem besselOrthSubspace_conj
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (hπ : Measurable π)
    (u v : Lp ℂ 2 μ) (hu : u ∈ besselOrthSubspace μ S π)
    (hconj : (v : X → ℂ) =ᵐ[μ] fun x => starRingEnd ℂ (u x)) :
    v ∈ besselOrthSubspace μ S π := by
  apply orth_of_balls
  intro b w hw
  let p : Lp ℂ 2 μ := (memLp_conjugate (Lp.memLp w)).toLp
    (fun x => conj (w x))
  have hp : (p : X → ℂ) =ᵐ[μ] fun x => conj (w x) :=
    (memLp_conjugate (Lp.memLp w)).coeFn_toLp
  have hpb := ball_conjugate hS hπ hw hp
  have hzero := hu p (ball_subset_bessel hpb)
  calc
    inner ℂ w v = conj (inner ℂ p u) := by
      rw [inner_integral, inner_integral, ← integral_conj]
      apply integral_congr_ae
      filter_upwards [hp, hconj] with x hx hy
      simp [hx, hy]
    _ = 0 := by rw [hzero, map_zero]

private lemma ball_unit_fiber
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} {π : X → Y} {u : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBall μ S π 1) :
    ∀ᵐ w ∂μ.map π, (∫ x, ‖u x‖ ^ 2 ∂condDistrib id π μ w) ≤ 1 := by
  filter_upwards [hu.2.2] with w hw
  simpa [zpowMap_zero_apply] using (hw {0} (fun _ => 1)).2

private lemma unit_fiber_of_bounded
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {π : X → Y} (hπ : Measurable π) {u : Lp ℂ 2 μ}
    (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ 1) :
    ∀ᵐ w ∂μ.map π, (∫ x, ‖u x‖ ^ 2 ∂condDistrib id π μ w) ≤ 1 := by
  filter_upwards [fiber_ae_clean hπ hu] with w hw
  have hle : ∀ᵐ x ∂condDistrib id π μ w, ‖u x‖ ^ 2 ≤ (1 : ℝ) := by
    filter_upwards [hw] with x hx
    simpa using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h := integral_mono_of_nonneg
    (Eventually.of_forall fun x => sq_nonneg ‖u x‖)
    (integrable_const (μ := condDistrib id π μ w) (1 : ℝ)) hle
  simpa using h

private lemma ball_rescale
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} (hS : MeasurePreserving S μ μ)
    {π : X → Y} (hπ : Measurable π)
    {b : ℝ} {u : Lp ℂ 2 μ} (hu : u ∈ condBesselBall μ S π b) :
    ∃ c : ℂ, c ≠ 0 ∧ c • u ∈ condBesselBall μ S π 1 := by
  let r := max 1 b
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℂ := (r : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by exact_mod_cast hr.ne')
  have hbc : b * ‖c‖ ≤ 1 := by
    simp only [c, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [← div_eq_mul_inv]
    exact (div_le_one hr).mpr (le_max_right _ _)
  refine ⟨c, hc, zero_le_one, Lp.memLp _, ?_⟩
  have he : ((c • u : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => c * u x :=
    Lp.coeFn_smul c u
  filter_upwards [hu.2.2, fiber_orbit_ae hS hπ he] with w hw hwe
  intro s d
  obtain ⟨hm, hb⟩ := hw s (fun n => d n * c)
  have heq :
      (fun x => ∑ n ∈ s, d n * c * u (zpowMap S n x)) =ᵐ[
        condDistrib id π μ w]
      (fun x => ∑ n ∈ s, d n * (c • u : Lp ℂ 2 μ) (zpowMap S n x)) := by
    filter_upwards [hwe] with x hx
    apply Finset.sum_congr rfl
    intro n _
    rw [hx n, mul_assoc]
  refine ⟨hm.ae_eq heq, ?_⟩
  calc
    _ = ∫ x, ‖∑ n ∈ s, d n * c * u (zpowMap S n x)‖ ^ 2
        ∂condDistrib id π μ w := by
      apply integral_congr_ae
      filter_upwards [heq] with x hx
      rw [hx]
    _ ≤ b ^ 2 * ∑ n ∈ s, ‖d n * c‖ ^ 2 := hb
    _ = (b * ‖c‖) ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 := by
      simp only [norm_mul, mul_pow, ← Finset.sum_mul]
      ring
    _ ≤ 1 ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg hu.1 (norm_nonneg _)) hbc 2)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)

section Transfer

variable {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {sys : CommutingSystem k X μ}
  {W : ∀ i : Fin k, DirectionalFactor sys i}

private noncomputable def otherProduct
    (i j : Fin k) (a : Fin k → X → ℂ) (y : Fin k → X) : ℂ :=
  ∏ ℓ ∈ (Finset.univ.erase i).erase j, a ℓ (y ℓ)

omit [StandardBorelSpace X] [Nonempty X] in
private lemma otherProduct_measurable
    {i j : Fin k} {a : Fin k → X → ℂ} (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ)) :
    Measurable (otherProduct i j a) := by
  unfold otherProduct
  exact Finset.measurable_prod _ fun ℓ _ => (ha ℓ).1.comp (measurable_pi_apply ℓ)

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
private lemma otherProduct_bound
    {i j : Fin k} {a : Fin k → X → ℂ}
    (ha : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    (y : Fin k → X) :
    ‖otherProduct i j a y‖ ≤ 1 := by
  unfold otherProduct
  rw [norm_prod]
  have hle : ∀ t : Finset (Fin k),
      (∀ ℓ ∈ t, ‖a ℓ (y ℓ)‖ ≤ 1) → (∏ ℓ ∈ t, ‖a ℓ (y ℓ)‖) ≤ 1 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert c t hc ih =>
      rw [Finset.prod_insert hc]
      have h1 := ht c (Finset.mem_insert_self _ _)
      have h2 := ih fun ℓ hℓ => ht ℓ (Finset.mem_insert_of_mem hℓ)
      nlinarith [norm_nonneg (a c (y c)), Finset.prod_nonneg (s := t) (f := fun ℓ => ‖a ℓ (y ℓ)‖) fun _ _ => norm_nonneg _]
  refine hle _ fun ℓ hℓ => ?_
  obtain ⟨hℓj, hℓ'⟩ := Finset.mem_erase.mp hℓ
  exact ha ℓ (Finset.mem_erase.mp hℓ').1 hℓj _

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
private lemma otherProduct_swap
    (i j : Fin k) (a : Fin k → X → ℂ) (y : Fin k → X) :
    otherProduct i j a y = otherProduct j i a y := by
  unfold otherProduct
  rw [Finset.erase_right_comm]

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
private lemma otherProduct_conjugate
    (i j : Fin k) (a : Fin k → X → ℂ) (y : Fin k → X) :
    otherProduct j i (fun ℓ x => conj (a ℓ x)) y =
      conj (otherProduct i j a y) := by
  rw [otherProduct_swap]
  simp [otherProduct]

private lemma marginal_preserving (lam : SelectedJoining sys W) (i : Fin k) :
    MeasurePreserving (fun y : Fin k → X => y i) lam.law μ :=
  ⟨measurable_pi_apply i, lam.marginal i⟩

private noncomputable def pairing
    (lam : SelectedJoining sys W) (i j : Fin k) (a : Fin k → X → ℂ)
    (u h : X → ℂ) : ℂ :=
  ∫ y, h (y j) * (u (y i) * otherProduct i j a y) ∂lam.law

private lemma pairing_swap
    (lam : SelectedJoining sys W) (i j : Fin k) (a : Fin k → X → ℂ)
    (u h : X → ℂ) :
    pairing lam i j a u h = pairing lam j i a h u := by
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [otherProduct_swap i j]
    ring

private lemma pairing_congr
    (lam : SelectedJoining sys W) (i j : Fin k)
    {a a' : Fin k → X → ℂ}
    (ha : ∀ ℓ, ℓ ≠ i → ℓ ≠ j → a ℓ = a' ℓ)
    {u u' h h' : X → ℂ} (hu : u =ᵐ[μ] u') (hh : h =ᵐ[μ] h') :
    pairing lam i j a u h = pairing lam i j a' u' h' := by
  apply integral_congr_ae
  filter_upwards [(marginal_preserving lam i).quasiMeasurePreserving.ae hu,
    (marginal_preserving lam j).quasiMeasurePreserving.ae hh] with y hy hz
  have he : otherProduct i j a y = otherProduct i j a' y := by
    unfold otherProduct
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    obtain ⟨hℓj, hℓ'⟩ := Finset.mem_erase.mp hℓ
    rw [ha ℓ (Finset.mem_erase.mp hℓ').1 hℓj]
  rw [hy, hz, he]

private lemma pairing_tuple
    (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    (a : Fin k → X → ℂ) :
    pairing lam i j a (a i) (a j) =
      ∫ y, ∏ ℓ, a ℓ (y ℓ) ∂lam.law := by
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr
    ⟨hij.symm, Finset.mem_univ _⟩
  have hi := Finset.mul_prod_erase Finset.univ
    (fun ℓ => a ℓ (y ℓ)) (Finset.mem_univ i)
  have he := Finset.mul_prod_erase (Finset.univ.erase i)
    (fun ℓ => a ℓ (y ℓ)) hj
  unfold otherProduct
  rw [← hi, ← he]
  ring

private noncomputable def shiftArray
    (sys : CommutingSystem k X μ) (n : ℤ) (y : Fin k → X) : Fin k → X :=
  fun ℓ => zpowMap (sys.S ℓ) n (y ℓ)

private def shiftEquiv (sys : CommutingSystem k X μ) : (Fin k → X) ≃ᵐ (Fin k → X) where
  toFun y ℓ := sys.S ℓ (y ℓ)
  invFun y ℓ := (sys.S ℓ).symm (y ℓ)
  left_inv y := by funext ℓ; simp
  right_inv y := by funext ℓ; simp
  measurable_toFun := Measurable.of_eval fun ℓ => (sys.S ℓ).measurable.comp (measurable_pi_apply ℓ)
  measurable_invFun := Measurable.of_eval fun ℓ => (sys.S ℓ).symm.measurable.comp (measurable_pi_apply ℓ)

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma zpowMap_shiftEquiv (n : ℤ) (y : Fin k → X) :
    zpowMap (shiftEquiv sys) n y = shiftArray sys n y := by
  have hiter_pos : ∀ (m : ℕ) (y : Fin k → X) (ℓ : Fin k),
      ((shiftEquiv sys)^[m] y) ℓ = (sys.S ℓ)^[m] (y ℓ) := by
    intro m
    induction m with
    | zero => intro y ℓ; rfl
    | succ m ih =>
      intro y ℓ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (sys.S ℓ) (ih y ℓ)
  have hiter_neg : ∀ (m : ℕ) (y : Fin k → X) (ℓ : Fin k),
      ((shiftEquiv sys).symm^[m] y) ℓ = (sys.S ℓ).symm^[m] (y ℓ) := by
    intro m
    induction m with
    | zero => intro y ℓ; rfl
    | succ m ih =>
      intro y ℓ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (sys.S ℓ).symm (ih y ℓ)
  cases n with
  | ofNat m =>
    funext ℓ
    change (zpowMap (shiftEquiv sys) (m : ℤ) y) ℓ = zpowMap (sys.S ℓ) (m : ℤ) (y ℓ)
    rw [zpowMap_nat_apply, zpowMap_nat_apply, hiter_pos]
  | negSucc m =>
    funext ℓ
    have h1 : zpowMap (shiftEquiv sys) (Int.negSucc m) y = (shiftEquiv sys).symm^[m + 1] y := by
      change ((shiftEquiv sys).toEquiv ^ (Int.negSucc m)) y = _
      simp [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    have h2 : zpowMap (sys.S ℓ) (Int.negSucc m) (y ℓ) = (sys.S ℓ).symm^[m + 1] (y ℓ) := by
      change ((sys.S ℓ).toEquiv ^ (Int.negSucc m)) (y ℓ) = _
      simp [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    dsimp only [shiftArray]
    rw [h1, h2, hiter_neg]

private lemma preserving_shiftArray (lam : SelectedJoining sys W) (n : ℤ) :
    MeasurePreserving (shiftArray sys n) lam.law lam.law := by
  have heq : shiftArray sys n = ⇑(zpowMap (shiftEquiv sys) n) :=
    funext fun y => (zpowMap_shiftEquiv n y).symm
  rw [heq]
  exact preserving_zpowMap (shiftEquiv sys) lam.invariant n

private noncomputable def wordSumFun
    (sys : CommutingSystem k X μ) (i j : Fin k) (a : Fin k → X → ℂ)
    (u : X → ℂ) (s : Finset ℤ) (d : ℤ → ℂ) (y : Fin k → X) : ℂ :=
  ∑ n ∈ s, d n * (u (zpowMap (sys.S i) n (y i)) *
    otherProduct i j a (shiftArray sys n y))

private noncomputable def wordSum
    (sys : CommutingSystem k X μ) (i j : Fin k) (a : Fin k → X → ℂ)
    (u : Lp ℂ 2 μ) (s : Finset ℤ) (d : ℤ → ℂ) (y : Fin k → X) : ℂ :=
  wordSumFun sys i j a u s d y

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma wordSumFun_update
    (i j : Fin k) (a : Fin k → X → ℂ)
    (u : X → ℂ) (s : Finset ℤ) (d : ℤ → ℂ) (y : Fin k → X) (z : X) :
    wordSumFun sys i j a u s d (Function.update y i z) =
      ∑ n ∈ s, (d n * otherProduct i j a (shiftArray sys n y)) *
        u (zpowMap (sys.S i) n z) := by
  unfold wordSumFun
  apply Finset.sum_congr rfl
  intro n _
  have he : otherProduct i j a (shiftArray sys n (Function.update y i z)) =
      otherProduct i j a (shiftArray sys n y) := by
    unfold otherProduct
    apply Finset.prod_congr rfl
    intro ℓ hℓ
    have hne := (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1
    simp [shiftArray, Function.update_of_ne hne]
  rw [he, Function.update_self]
  ring

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma wordSum_update
    (i j : Fin k) (a : Fin k → X → ℂ)
    (u : Lp ℂ 2 μ) (s : Finset ℤ) (d : ℤ → ℂ) (y : Fin k → X) (z : X) :
    wordSum sys i j a u s d (Function.update y i z) =
      ∑ n ∈ s, (d n * otherProduct i j a (shiftArray sys n y)) *
        u (zpowMap (sys.S i) n z) :=
  wordSumFun_update i j a u s d y z

private lemma wordSum_fiber_bound
    (lam : SelectedJoining sys W)
    {i j : Fin k} {a : Fin k → X → ℂ}
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    {b : ℝ} {u : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBall μ (sys.S i) (W i).proj b)
    (s : Finset ℤ) (d : ℤ → ℂ) :
    ∀ᵐ y ∂lam.law,
      (∫ z, ‖wordSum sys i j a u s d (Function.update y i z)‖ ^ 2
        ∂((W i).fiberLaw ((W i).proj (y i)))) ≤
        b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 := by
  have hw := ae_of_ae_map (W i).measurable_proj.aemeasurable hu.2.2
  filter_upwards [(marginal_preserving lam i).quasiMeasurePreserving.ae hw]
    with y hy
  let e : ℤ → ℂ := fun n => d n * otherProduct i j a (shiftArray sys n y)
  have he : ∀ n, ‖e n‖ ≤ ‖d n‖ := by
    intro n
    unfold e
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 _)
  have hsum : (∑ n ∈ s, ‖e n‖ ^ 2) ≤ ∑ n ∈ s, ‖d n‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro n _
    exact pow_le_pow_left₀ (norm_nonneg _) (he n) 2
  simp only [wordSum_update]
  exact (hy s e).2.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))

private lemma condDistrib_proj_props
    (lam : SelectedJoining sys W) (j : Fin k)
    {F : (Fin k → X) → ℂ} (hFm : StronglyMeasurable F) (hF2 : MemLp F 2 lam.law) :
    let g : X → ℂ := fun x => ∫ y, F y ∂(condDistrib id (fun y : Fin k → X => y j) lam.law x)
    StronglyMeasurable g ∧ MemLp g 2 μ ∧
    (∀ h : X → ℂ, Measurable h → MemLp h 2 μ →
      (∫ x, h x * g x ∂μ) = ∫ y, h (y j) * F y ∂lam.law) ∧
    (∀ E : Set X, MeasurableSet E →
      (∫ x in E, ‖g x‖ ^ 2 ∂μ) ≤ ∫ y in {y : Fin k → X | y j ∈ E}, ‖F y‖ ^ 2 ∂lam.law) := by
  intro g
  let πj : (Fin k → X) → X := fun y => y j
  have hπj : Measurable πj := measurable_pi_apply j
  have hmp : MeasurePreserving πj lam.law μ := marginal_preserving lam j
  let κ : Kernel X (Fin k → X) := condDistrib id πj lam.law
  have hg_sm : StronglyMeasurable g := hFm.integral_kernel
  have hdist : μ ⊗ₘ κ = lam.law.map (fun y => (πj y, id y)) := by
    have h0 := compProd_map_condDistrib (μ := lam.law) hπj.aemeasurable aemeasurable_id
    rwa [lam.marginal j] at h0
  have hmap : Measurable (fun y : Fin k → X => (πj y, id y)) := hπj.prodMk measurable_id
  have hF2_norm_int : Integrable (fun y => ‖F y‖ ^ 2) lam.law := integrable_sq_norm hF2
  have hF2_prod_int : Integrable (fun z : X × (Fin k → X) => ‖F z.2‖ ^ 2) (μ ⊗ₘ κ) := by
    rw [hdist]
    exact (integrable_map_measure (g := fun z : X × (Fin k → X) => ‖F z.2‖ ^ 2)
      ((hFm.norm.pow 2).comp_measurable measurable_snd).aestronglyMeasurable hmap.aemeasurable).mpr
      hF2_norm_int
  have hcp := compProd_snd_props (hFm.norm.pow 2) hF2_prod_int
  have hF_fiber_memLp : ∀ᵐ x ∂μ, MemLp F 2 (κ x) := by
    filter_upwards [hcp.1] with x hx
    exact memLp_two_of_sq_norm hFm.aestronglyMeasurable hx
  have hpt : ∀ᵐ x ∂μ, ‖g x‖ ^ 2 ≤ ∫ y, ‖F y‖ ^ 2 ∂(κ x) := by
    filter_upwards [hF_fiber_memLp] with x hx
    exact sq_integral_le hx
  have hker_int : Integrable (fun x => ∫ y, ‖F y‖ ^ 2 ∂(κ x)) μ := hcp.2
  have hg2_norm_int : Integrable (fun x => ‖g x‖ ^ 2) μ := by
    refine hker_int.mono' (hg_sm.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx
  have hg2 : MemLp g 2 μ := memLp_two_of_sq_norm hg_sm.aestronglyMeasurable hg2_norm_int
  refine ⟨hg_sm, hg2, ?_, ?_⟩
  · intro h hh hh2
    let H : X × (Fin k → X) → ℂ := fun z => h z.1 * F z.2
    have hHm : StronglyMeasurable H :=
      (hh.stronglyMeasurable.comp_measurable measurable_fst).mul
        (hFm.comp_measurable measurable_snd)
    have hh_pull : MemLp (fun y => h (πj y)) 2 lam.law :=
      hh2.comp_measurePreserving hmp
    have hH_int : Integrable H (μ ⊗ₘ κ) := by
      rw [hdist]
      exact (integrable_map_measure (g := H) hHm.aestronglyMeasurable hmap.aemeasurable).mpr
        (integrable_mul_of_memLp hh_pull hF2)
    calc
      (∫ x, h x * g x ∂μ) = ∫ x, ∫ y, H (x, y) ∂(κ x) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [H, g, integral_const_mul]
        rfl
      _ = ∫ z, H z ∂(μ ⊗ₘ κ) := (Measure.integral_compProd hH_int).symm
      _ = ∫ y, h (y j) * F y ∂lam.law := by
        rw [hdist, integral_map hmap.aemeasurable hHm.aestronglyMeasurable]
        rfl
  · intro E hE
    let IE : X × (Fin k → X) → ℝ :=
      fun z => E.indicator (fun _ => (1 : ℝ)) z.1 * ‖F z.2‖ ^ 2
    have hIEm : StronglyMeasurable IE :=
      ((stronglyMeasurable_const.indicator hE).comp_measurable measurable_fst).mul
        ((hFm.norm.pow 2).comp_measurable measurable_snd)
    have hIE_int : Integrable IE (μ ⊗ₘ κ) := by
      refine hF2_prod_int.norm.mono' hIEm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      dsimp only [IE]
      by_cases hz : z.1 ∈ E <;> simp [hz]
    calc
      (∫ x in E, ‖g x‖ ^ 2 ∂μ) ≤ ∫ x in E, (∫ y, ‖F y‖ ^ 2 ∂(κ x)) ∂μ :=
        integral_mono_ae hg2_norm_int.integrableOn hker_int.integrableOn
          (ae_restrict_of_ae hpt)
      _ = ∫ x, ∫ y, IE (x, y) ∂(κ x) ∂μ := by
        rw [← integral_indicator hE]
        apply integral_congr_ae
        filter_upwards with x
        dsimp only [IE]
        rw [integral_const_mul]
        by_cases hx : x ∈ E <;> simp [hx]
      _ = ∫ z, IE z ∂(μ ⊗ₘ κ) := (Measure.integral_compProd hIE_int).symm
      _ = ∫ y in {y : Fin k → X | y j ∈ E}, ‖F y‖ ^ 2 ∂lam.law := by
        have hEj : MeasurableSet {y : Fin k → X | y j ∈ E} := hπj hE
        rw [hdist, integral_map hmap.aemeasurable hIEm.aestronglyMeasurable,
          ← integral_indicator hEj]
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy : y j ∈ E
        · have hy' : y ∈ {y : Fin k → X | y j ∈ E} := hy
          simp [IE, πj, hy, hy']
        · have hy' : y ∉ {y : Fin k → X | y j ∈ E} := hy
          simp [IE, πj, hy, hy']

private lemma transfer_representation
    (lam : SelectedJoining sys W) (i j : Fin k) (_hij : i ≠ j)
    (a : Fin k → X → ℂ) (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    (u : Lp ℂ 2 μ) :
    ∃ v : Lp ℂ 2 μ, (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u ∧
      (∀ h : X → ℂ, Measurable h → MemLp h 2 μ →
        (∫ x, h x * v x ∂μ) = pairing lam i j a u h) ∧
      ∀ (s : Finset ℤ) (d : ℤ → ℂ) (E : Set X), MeasurableSet E →
        (∫ x in E, ‖∑ n ∈ s, d n * v (zpowMap (sys.S j) n x)‖ ^ 2 ∂μ) ≤
        ∫ y in {y : Fin k → X | y j ∈ E},
          ‖wordSum sys i j a u s d y‖ ^ 2 ∂lam.law := by
  let F : (Fin k → X) → ℂ := fun y => u (y i) * otherProduct i j a y
  have hFm : StronglyMeasurable F :=
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_pi_apply i)).mul
      (otherProduct_measurable ha).stronglyMeasurable
  have hu_pull : MemLp (fun y : Fin k → X => u (y i)) 2 lam.law :=
    (Lp.memLp u).comp_measurePreserving (marginal_preserving lam i)
  have hF2 : MemLp F 2 lam.law := by
    refine hu_pull.norm.mono' hFm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    dsimp [F]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 y)
  obtain ⟨_, hg2, hpair, _⟩ := condDistrib_proj_props lam j hFm hF2
  let v : Lp ℂ 2 μ := hg2.toLp (transferOp lam i j a u)
  have hv : (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u := hg2.coeFn_toLp
  have hv_pair : ∀ h : X → ℂ, Measurable h → MemLp h 2 μ →
      (∫ x, h x * v x ∂μ) = pairing lam i j a u h := by
    intro h hh hh2
    change (∫ x, h x * v x ∂μ) = ∫ y, h (y j) * F y ∂lam.law
    rw [← hpair h hh hh2]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
    rfl
  refine ⟨v, hv, hv_pair, ?_⟩
  intro s d E hE
  let Fs : (Fin k → X) → ℂ := wordSum sys i j a u s d
  have hFsm : StronglyMeasurable Fs := by
    change StronglyMeasurable (fun y => ∑ n ∈ s, d n *
      (u (zpowMap (sys.S i) n (y i)) * otherProduct i j a (shiftArray sys n y)))
    refine stronglyMeasurable_finset_sum s _ fun n _ => ?_
    have h1 : StronglyMeasurable (fun y : Fin k → X => u (zpowMap (sys.S i) n (y i))) :=
      (Lp.stronglyMeasurable u).comp_measurable
        ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))
    have h2 : StronglyMeasurable (fun y : Fin k → X => otherProduct i j a (shiftArray sys n y)) :=
      ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable
    exact stronglyMeasurable_const.mul (h1.mul h2)
  have hFs2 : MemLp Fs 2 lam.law := by
    change MemLp (fun y => ∑ n ∈ s, d n *
      (u (zpowMap (sys.S i) n (y i)) * otherProduct i j a (shiftArray sys n y))) 2 lam.law
    refine memLp_finsetSum s fun n _ => ?_
    have hterm : MemLp (fun y : Fin k → X => F (shiftArray sys n y)) 2 lam.law :=
      hF2.comp_measurePreserving (preserving_shiftArray lam n)
    simpa [F, shiftArray] using hterm.const_mul (d n)
  obtain ⟨_, hgs2, hgs_pair, hgs_le⟩ := condDistrib_proj_props lam j hFsm hFs2
  let gs : X → ℂ := fun x => ∫ y, Fs y ∂(condDistrib id (fun y : Fin k → X => y j) lam.law x)
  let lhs : X → ℂ := fun x => ∑ n ∈ s, d n * v (zpowMap (sys.S j) n x)
  have hlhs_int : Integrable lhs μ := by
    refine integrable_finsetSum s fun n _ => ?_
    exact (integrable_comp_mp (preserving_zpowMap (sys.S j) (sys.measurePreserving j) n)
      ((Lp.memLp v).integrable one_le_two)).const_mul (d n)
  have hlhs_eq : lhs =ᵐ[μ] gs := by
    apply ae_eq_of_forall_setIntegral_eq_full hlhs_int (hgs2.integrable one_le_two)
    intro A hA
    let hA_ind : X → ℂ := A.indicator (fun _ => (1 : ℂ))
    have hhA_m : Measurable hA_ind := measurable_const.indicator hA
    have hhA_2 : MemLp hA_ind 2 μ :=
      MemLp.of_bound hhA_m.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
        by_cases hx : x ∈ A <;> simp [hA_ind, hx])
    have hL : (∫ x in A, lhs x ∂μ) = ∫ y, hA_ind (y j) * Fs y ∂lam.law := by
      rw [← integral_indicator hA]
      have hsplit : ∀ x, A.indicator lhs x =
          ∑ n ∈ s, d n * (hA_ind x * v (zpowMap (sys.S j) n x)) := by
        intro x
        by_cases hx : x ∈ A
        · simp [lhs, hA_ind, hx]
        · simp [lhs, hA_ind, hx]
      simp_rw [hsplit]
      have hint_L : ∀ n ∈ s, Integrable (fun x => d n * (hA_ind x * v (zpowMap (sys.S j) n x))) μ := by
        intro n _
        have hv_shift : MemLp (fun x => v (zpowMap (sys.S j) n x)) 2 μ :=
          (Lp.memLp v).comp_measurePreserving
            (preserving_zpowMap (sys.S j) (sys.measurePreserving j) n)
        exact (integrable_mul_of_memLp hhA_2 hv_shift).const_mul (d n)
      have hint_R : ∀ n ∈ s, Integrable (fun y : Fin k → X =>
          d n * (hA_ind (y j) * (u (zpowMap (sys.S i) n (y i)) *
            otherProduct i j a (shiftArray sys n y)))) lam.law := by
        intro n _
        have hterm2 : MemLp (fun y : Fin k → X => F (shiftArray sys n y)) 2 lam.law :=
          hF2.comp_measurePreserving (preserving_shiftArray lam n)
        have hhpull : MemLp (fun y : Fin k → X => hA_ind (y j)) 2 lam.law :=
          hhA_2.comp_measurePreserving (marginal_preserving lam j)
        exact (integrable_mul_of_memLp hhpull hterm2).const_mul (d n)
      rw [integral_finsetSum s hint_L]
      have hterm : ∀ n ∈ s,
          (∫ x, d n * (hA_ind x * v (zpowMap (sys.S j) n x)) ∂μ) =
            ∫ y, d n * (hA_ind (y j) * (u (zpowMap (sys.S i) n (y i)) *
              otherProduct i j a (shiftArray sys n y))) ∂lam.law := by
        intro n _
        rw [integral_const_mul, integral_const_mul]
        congr 1
        have hmp_neg := preserving_zpowMap (sys.S j) (sys.measurePreserving j) (-n)
        let hshift : X → ℂ := fun x => hA_ind (zpowMap (sys.S j) (-n) x)
        have hhshift_m : Measurable hshift := hhA_m.comp (zpowMap (sys.S j) (-n)).measurable
        have hhshift_2 : MemLp hshift 2 μ := hhA_2.comp_measurePreserving hmp_neg
        have h1 : (∫ x, hA_ind x * v (zpowMap (sys.S j) n x) ∂μ) =
            ∫ x, hshift x * v x ∂μ := by
          have hpb := integral_pullback (preserving_zpowMap (sys.S j) (sys.measurePreserving j) n)
            (f := fun x => hshift x * v x) (hhshift_m.stronglyMeasurable.mul (Lp.stronglyMeasurable v))
          rw [← hpb]
          apply integral_congr_ae
          filter_upwards with x
          simp [hshift, zpowMap_neg_cancel]
        rw [h1, hv_pair hshift hhshift_m hhshift_2]
        unfold pairing
        have hpb2 := integral_pullback (preserving_shiftArray lam n)
          (f := fun y => hshift (y j) * F y)
          ((hhshift_m.comp (measurable_pi_apply j)).stronglyMeasurable.mul hFm)
        rw [← hpb2]
        apply integral_congr_ae
        filter_upwards with y
        simp [hshift, F, shiftArray, zpowMap_neg_cancel]
      rw [Finset.sum_congr rfl hterm, ← integral_finsetSum s hint_R]
      apply integral_congr_ae
      filter_upwards with y
      simp only [Fs, wordSum, wordSumFun, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring
    have hR : (∫ x in A, gs x ∂μ) = ∫ y, hA_ind (y j) * Fs y ∂lam.law := by
      rw [← hgs_pair hA_ind hhA_m hhA_2, ← integral_indicator hA]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ A
      · simp [hA_ind, hx]; rfl
      · simp [hA_ind, hx]
    rw [hL, hR]
  have hnorm_eq : (∫ x in E, ‖lhs x‖ ^ 2 ∂μ) = ∫ x in E, ‖gs x‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hlhs_eq] with x hx
    rw [hx]
  rw [hnorm_eq]
  exact hgs_le E hE

private lemma transfer_pairing
    (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    {u v : Lp ℂ 2 μ} (hv : (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u)
    {h : X → ℂ} (hh : Measurable h) (hh2 : MemLp h 2 μ) :
    (∫ x, h x * v x ∂μ) = pairing lam i j a u h := by
  obtain ⟨v', hv', hp, _⟩ := transfer_representation lam i j hij a ha ha1 u
  have he : v = v' := Lp.ext (hv.trans hv'.symm)
  rw [he]
  exact hp h hh hh2

private lemma fiber_i_average_eq
    (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    {p : X → ℂ} (hp : IsBoundedMeasurable p)
    {q : Fin k → X → ℂ} (hq : ∀ ℓ, IsBoundedMeasurable (q ℓ))
    {h : (∀ ℓ : Fin k, (W ℓ).Y) → ℂ} (hh : Measurable h) (hhb : ∃ C : ℝ, ∀ w, ‖h w‖ ≤ C) :
    (∫ y, h (fun ℓ => (W ℓ).proj (y ℓ)) *
        (p (y i) * ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)) ∂lam.law) =
      ∫ y, h (fun ℓ => (W ℓ).proj (y ℓ)) *
        ((∫ z, p z ∂((W i).fiberLaw ((W i).proj (y i)))) *
          ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)) ∂lam.law := by
  classical
  let I : Finset (Fin k) := (Finset.univ.erase i).erase j
  have hi_not : i ∉ I := by simp [I]
  have hj_not : j ∉ I := by simp [I]
  have hI_ne : I ≠ Finset.univ := fun he => hj_not (he.symm ▸ Finset.mem_univ j)
  have hIi_ne : insert i I ≠ Finset.univ := by
    intro he
    have hj_mem : j ∈ insert i I := he.symm ▸ Finset.mem_univ j
    exact hj_not ((Finset.mem_insert.mp hj_mem).resolve_left hij.symm)
  let q' : Fin k → X → ℂ := fun ℓ => if ℓ = i then p else q ℓ
  have hq' : ∀ ℓ, IsBoundedMeasurable (q' ℓ) := fun ℓ => by
    by_cases hℓ : ℓ = i
    · simpa [q', hℓ] using hp
    · simpa [q', hℓ] using hq ℓ
  let e : (W i).Y → ℂ := fun w => ∫ z, p z ∂((W i).fiberLaw w)
  have he_m : Measurable e := hp.1.stronglyMeasurable.integral_kernel.measurable
  obtain ⟨Cp, hCp⟩ := hp.2
  have he_b : ∀ w, ‖e w‖ ≤ Cp := fun w => by
    dsimp only [e, DirectionalFactor.fiberLaw]
    calc
      ‖∫ z, p z ∂(condDistrib id (W i).proj μ w)‖ ≤
          ∫ z, ‖p z‖ ∂(condDistrib id (W i).proj μ w) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : X, Cp ∂(condDistrib id (W i).proj μ w) :=
        integral_mono hp.integrable.norm (integrable_const Cp) hCp
      _ = Cp := by simp
  obtain ⟨Ch, hCh⟩ := hhb
  let h' : (∀ ℓ : Fin k, (W ℓ).Y) → ℂ := fun w => h w * e (w i)
  have hh'_m : Measurable h' := hh.mul (he_m.comp (measurable_pi_apply i))
  have hh'_b : ∃ C : ℝ, ∀ w, ‖h' w‖ ≤ C :=
    ⟨Ch * Cp, fun w => by
      dsimp [h']
      rw [norm_mul]
      exact mul_le_mul (hCh w) (he_b (w i)) (norm_nonneg _) ((norm_nonneg _).trans (hCh w))⟩
  have hprod_eq : ∀ y : Fin k → X, (∏ ℓ ∈ I, q' ℓ (y ℓ)) = ∏ ℓ ∈ I, q ℓ (y ℓ) := fun y =>
    Finset.prod_congr rfl fun ℓ hℓ => by
      have hℓi : ℓ ≠ i := fun h => hi_not (h ▸ hℓ)
      simp [q', hℓi]
  have hprod_fib_eq : ∀ y : Fin k → X,
      (∏ ℓ ∈ I, ∫ z, q' ℓ z ∂((W ℓ).fiberLaw ((W ℓ).proj (y ℓ)))) =
        ∏ ℓ ∈ I, ∫ z, q ℓ z ∂((W ℓ).fiberLaw ((W ℓ).proj (y ℓ))) := fun y =>
    Finset.prod_congr rfl fun ℓ hℓ => by
      have hℓi : ℓ ≠ i := fun h => hi_not (h ▸ hℓ)
      simp [q', hℓi]
  calc
    (∫ y, h (fun ℓ => (W ℓ).proj (y ℓ)) * (p (y i) * ∏ ℓ ∈ I, q ℓ (y ℓ)) ∂lam.law) =
        ∫ y, h (fun ℓ => (W ℓ).proj (y ℓ)) * ∏ ℓ ∈ insert i I, q' ℓ (y ℓ) ∂lam.law := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Finset.prod_insert hi_not, hprod_eq]
      simp [q']
    _ = ∫ y, h (fun ℓ => (W ℓ).proj (y ℓ)) *
          ∏ ℓ ∈ insert i I, (∫ z, q' ℓ z ∂((W ℓ).fiberLaw ((W ℓ).proj (y ℓ)))) ∂lam.law :=
      lam.proper_subset_fiber_law (insert i I) hIi_ne q' (fun ℓ _ => hq' ℓ) h hh ⟨Ch, hCh⟩
    _ = ∫ y, h' (fun ℓ => (W ℓ).proj (y ℓ)) *
          ∏ ℓ ∈ I, (∫ z, q ℓ z ∂((W ℓ).fiberLaw ((W ℓ).proj (y ℓ)))) ∂lam.law := by
      apply integral_congr_ae
      filter_upwards with y
      rw [Finset.prod_insert hi_not, hprod_fib_eq]
      simp only [h', e, q', ite_true, mul_assoc]
    _ = ∫ y, h' (fun ℓ => (W ℓ).proj (y ℓ)) * ∏ ℓ ∈ I, q ℓ (y ℓ) ∂lam.law :=
      (lam.proper_subset_fiber_law I hI_ne q (fun ℓ _ => hq ℓ) h' hh'_m hh'_b).symm
    _ = ∫ y, h (fun ℓ => (W ℓ).proj (y ℓ)) *
          ((∫ z, p z ∂((W i).fiberLaw ((W i).proj (y i)))) * ∏ ℓ ∈ I, q ℓ (y ℓ)) ∂lam.law := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [h', e, mul_assoc]

private lemma wordSum_bounded_eq
    (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ))
    {u : X → ℂ} (hu : IsBoundedMeasurable u)
    (s : Finset ℤ) (d : ℤ → ℂ)
    (E : Set (W j).Y) (hE : MeasurableSet E) :
    (∫ y in {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E},
      ‖wordSumFun sys i j a u s d y‖ ^ 2 ∂lam.law) =
      ∫ y in {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E},
        (∫ z, ‖wordSumFun sys i j a u s d (Function.update y i z)‖ ^ 2
          ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law := by
  let hE_base : (∀ ℓ : Fin k, (W ℓ).Y) → ℂ := fun w => E.indicator (fun _ => (1 : ℂ)) (w j)
  have hhE_m : Measurable hE_base :=
    (measurable_const.indicator hE).comp (measurable_pi_apply j)
  have hhE_b : ∃ C : ℝ, ∀ w, ‖hE_base w‖ ≤ C :=
    ⟨1, fun w => by dsimp [hE_base]; by_cases hw : w j ∈ E <;> simp [hw]⟩
  have hbmul : ∀ {f g : X → ℂ}, IsBoundedMeasurable f → IsBoundedMeasurable g →
      IsBoundedMeasurable (fun x => f x * g x) := fun hf hg => by
    obtain ⟨C, hC⟩ := hf.2
    obtain ⟨D, hD⟩ := hg.2
    exact ⟨hf.1.mul hg.1, C * D, fun x => by
      rw [norm_mul]
      exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))⟩
  have hbconj : ∀ {f : X → ℂ}, IsBoundedMeasurable f →
      IsBoundedMeasurable (fun x => conj (f x)) := fun hf => by
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨Complex.continuous_conj.measurable.comp hf.1, C, fun x => by simpa using hC x⟩
  have hbcomp : ∀ {f : X → ℂ} (T : X → X), IsBoundedMeasurable f → Measurable T →
      IsBoundedMeasurable (fun x => f (T x)) := fun _ hf hT => by
    obtain ⟨C, hC⟩ := hf.2
    exact ⟨hf.1.comp hT, C, fun x => hC _⟩
  have hterm : ∀ n m : ℤ,
      (∫ y, hE_base (fun ℓ => (W ℓ).proj (y ℓ)) *
          ((d n * conj (d m)) *
            ((u (zpowMap (sys.S i) n (y i)) * conj (u (zpowMap (sys.S i) m (y i)))) *
              ∏ ℓ ∈ (Finset.univ.erase i).erase j,
                (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ)))))) ∂lam.law) =
        ∫ y, hE_base (fun ℓ => (W ℓ).proj (y ℓ)) *
          ((d n * conj (d m)) *
            ((∫ z, u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))
                ∂((W i).fiberLaw ((W i).proj (y i)))) *
              ∏ ℓ ∈ (Finset.univ.erase i).erase j,
                (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ)))))) ∂lam.law := by
    intro n m
    let p : X → ℂ := fun x => u (zpowMap (sys.S i) n x) * conj (u (zpowMap (sys.S i) m x))
    have hp : IsBoundedMeasurable p :=
      hbmul (hbcomp _ hu (zpowMap (sys.S i) n).measurable)
        (hbconj (hbcomp _ hu (zpowMap (sys.S i) m).measurable))
    let q : Fin k → X → ℂ := fun ℓ x =>
      a ℓ (zpowMap (sys.S ℓ) n x) * conj (a ℓ (zpowMap (sys.S ℓ) m x))
    have hq : ∀ ℓ, IsBoundedMeasurable (q ℓ) := fun ℓ =>
      hbmul (hbcomp _ (ha ℓ) (zpowMap (sys.S ℓ) n).measurable)
        (hbconj (hbcomp _ (ha ℓ) (zpowMap (sys.S ℓ) m).measurable))
    have h1 := fiber_i_average_eq lam hij hp hq hhE_m hhE_b
    have hpull := congrArg ((d n * conj (d m)) * ·) h1
    rw [← integral_const_mul, ← integral_const_mul] at hpull
    convert hpull using 1 <;>
      · apply integral_congr_ae
        filter_upwards with y
        simp only [p, q]
        ring
  have hexp_pt : ∀ (y : Fin k → X),
      ((‖wordSumFun sys i j a u s d y‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ s, ∑ m ∈ s, (d n * conj (d m)) *
          ((u (zpowMap (sys.S i) n (y i)) * conj (u (zpowMap (sys.S i) m (y i)))) *
            ∏ ℓ ∈ (Finset.univ.erase i).erase j,
              (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ))))) := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold wordSumFun otherProduct
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [map_mul, map_prod, shiftArray, Finset.prod_mul_distrib]
    ring
  have hS_meas : MeasurableSet {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E} :=
    (measurable_pi_apply j) ((W j).measurable_proj hE)
  have hC_eq :
      ((∫ y in {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E},
          ‖wordSumFun sys i j a u s d y‖ ^ 2 ∂lam.law : ℝ) : ℂ) =
      ((∫ y in {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E},
          (∫ z, ‖wordSumFun sys i j a u s d (Function.update y i z)‖ ^ 2
            ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal,
      ← integral_indicator hS_meas, ← integral_indicator hS_meas]
    have hL_rew : (∫ y, {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E}.indicator
        (fun y => ((‖wordSumFun sys i j a u s d y‖ ^ 2 : ℝ) : ℂ)) y ∂lam.law) =
        ∑ n ∈ s, ∑ m ∈ s, ∫ y, hE_base (fun ℓ => (W ℓ).proj (y ℓ)) *
          ((d n * conj (d m)) *
            ((u (zpowMap (sys.S i) n (y i)) * conj (u (zpowMap (sys.S i) m (y i)))) *
              ∏ ℓ ∈ (Finset.univ.erase i).erase j,
                (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ)))))) ∂lam.law := by
      have hint_nm : ∀ n m : ℤ, Integrable (fun y : Fin k → X =>
          hE_base (fun ℓ => (W ℓ).proj (y ℓ)) *
            ((d n * conj (d m)) *
              ((u (zpowMap (sys.S i) n (y i)) * conj (u (zpowMap (sys.S i) m (y i)))) *
                ∏ ℓ ∈ (Finset.univ.erase i).erase j,
                  (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ))))))) lam.law := by
        intro n m
        let q : Fin k → X → ℂ := fun ℓ x =>
          a ℓ (zpowMap (sys.S ℓ) n x) * conj (a ℓ (zpowMap (sys.S ℓ) m x))
        have hq : ∀ ℓ, IsBoundedMeasurable (q ℓ) := fun ℓ =>
          hbmul (hbcomp _ (ha ℓ) (zpowMap (sys.S ℓ) n).measurable)
            (hbconj (hbcomp _ (ha ℓ) (zpowMap (sys.S ℓ) m).measurable))
        have hp : IsBoundedMeasurable (fun x => u (zpowMap (sys.S i) n x) * conj (u (zpowMap (sys.S i) m x))) :=
          hbmul (hbcomp _ hu (zpowMap (sys.S i) n).measurable)
            (hbconj (hbcomp _ hu (zpowMap (sys.S i) m).measurable))
        obtain ⟨Cp, hCp⟩ := hp.2
        choose Cq hCq using fun ℓ => (hq ℓ).2
        have hprod_m : Measurable (fun y : Fin k → X => ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)) :=
          Finset.measurable_prod _ fun ℓ _ => (hq ℓ).1.comp (measurable_pi_apply ℓ)
        have hbase_m : Measurable (fun y : Fin k → X => hE_base (fun ℓ => (W ℓ).proj (y ℓ))) :=
          hhE_m.comp (Measurable.of_eval fun ℓ => (W ℓ).measurable_proj.comp (measurable_pi_apply ℓ))
        have hm : Measurable (fun y : Fin k → X =>
            hE_base (fun ℓ => (W ℓ).proj (y ℓ)) * ((d n * conj (d m)) *
              ((u (zpowMap (sys.S i) n (y i)) * conj (u (zpowMap (sys.S i) m (y i)))) *
                ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)))) :=
          hbase_m.mul (measurable_const.mul ((hp.1.comp (measurable_pi_apply i)).mul hprod_m))
        refine (integrable_const (1 * (‖d n * conj (d m)‖ * (Cp * ∏ ℓ ∈ (Finset.univ.erase i).erase j, (|Cq ℓ| + 1))))).mono'
          hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        have h1 : ‖hE_base (fun ℓ => (W ℓ).proj (y ℓ))‖ ≤ 1 := by
          dsimp [hE_base]; by_cases hy : (W j).proj (y j) ∈ E <;> simp [hy]
        have h2 : ‖u (zpowMap (sys.S i) n (y i)) * conj (u (zpowMap (sys.S i) m (y i)))‖ ≤ Cp := hCp (y i)
        have h3 : ‖∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)‖ ≤
            ∏ ℓ ∈ (Finset.univ.erase i).erase j, (|Cq ℓ| + 1) := by
          rw [norm_prod]
          have hpm : ∀ (t : Finset (Fin k)),
              (∏ ℓ ∈ t, ‖q ℓ (y ℓ)‖) ≤ ∏ ℓ ∈ t, (|Cq ℓ| + 1) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | @insert c t hc ih =>
              rw [Finset.prod_insert hc, Finset.prod_insert hc]
              exact mul_le_mul ((hCq c (y c)).trans ((le_abs_self _).trans (by linarith)))
                ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          exact hpm _
        have h23 : ‖(u (zpowMap (sys.S i) n (y i)) * conj (u (zpowMap (sys.S i) m (y i)))) *
            ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)‖ ≤
            Cp * ∏ ℓ ∈ (Finset.univ.erase i).erase j, (|Cq ℓ| + 1) := by
          rw [norm_mul]
          exact mul_le_mul h2 h3 (norm_nonneg _) ((norm_nonneg _).trans h2)
        have h123 : ‖(d n * conj (d m)) *
            ((u (zpowMap (sys.S i) n (y i)) * conj (u (zpowMap (sys.S i) m (y i)))) *
              ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ))‖ ≤
            ‖d n * conj (d m)‖ * (Cp * ∏ ℓ ∈ (Finset.univ.erase i).erase j, (|Cq ℓ| + 1)) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left h23 (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_mul h1 h123 (norm_nonneg _) zero_le_one
      simp_rw [← integral_finsetSum s (fun m _ => hint_nm _ m)]
      rw [← integral_finsetSum s (fun n _ => integrable_finsetSum s fun m _ => hint_nm n m)]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : (W j).proj (y j) ∈ E
      · have hy' : y ∈ {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E} := hy
        rw [Set.indicator_of_mem hy', hexp_pt y]
        simp [hE_base, hy]
      · have hy' : y ∉ {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E} := hy
        rw [Set.indicator_of_notMem hy']
        simp [hE_base, hy]
    have hR_rew : (∫ y, {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E}.indicator
        (fun y => ((∫ z, ‖wordSumFun sys i j a u s d (Function.update y i z)‖ ^ 2
          ∂((W i).fiberLaw ((W i).proj (y i))) : ℝ) : ℂ)) y ∂lam.law) =
        ∑ n ∈ s, ∑ m ∈ s, ∫ y, hE_base (fun ℓ => (W ℓ).proj (y ℓ)) *
          ((d n * conj (d m)) *
            ((∫ z, u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))
                ∂((W i).fiberLaw ((W i).proj (y i)))) *
              ∏ ℓ ∈ (Finset.univ.erase i).erase j,
                (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ)))))) ∂lam.law := by
      have hint_nm : ∀ n m : ℤ, Integrable (fun y : Fin k → X =>
          hE_base (fun ℓ => (W ℓ).proj (y ℓ)) *
            ((d n * conj (d m)) *
              ((∫ z, u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))
                  ∂((W i).fiberLaw ((W i).proj (y i)))) *
                ∏ ℓ ∈ (Finset.univ.erase i).erase j,
                  (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ))))))) lam.law := by
        intro n m
        let q : Fin k → X → ℂ := fun ℓ x =>
          a ℓ (zpowMap (sys.S ℓ) n x) * conj (a ℓ (zpowMap (sys.S ℓ) m x))
        have hq : ∀ ℓ, IsBoundedMeasurable (q ℓ) := fun ℓ =>
          hbmul (hbcomp _ (ha ℓ) (zpowMap (sys.S ℓ) n).measurable)
            (hbconj (hbcomp _ (ha ℓ) (zpowMap (sys.S ℓ) m).measurable))
        have hp : IsBoundedMeasurable (fun x => u (zpowMap (sys.S i) n x) * conj (u (zpowMap (sys.S i) m x))) :=
          hbmul (hbcomp _ hu (zpowMap (sys.S i) n).measurable)
            (hbconj (hbcomp _ hu (zpowMap (sys.S i) m).measurable))
        obtain ⟨Cp, hCp⟩ := hp.2
        choose Cq hCq using fun ℓ => (hq ℓ).2
        have hfib_m : Measurable (fun y : Fin k → X =>
            ∫ z, u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))
              ∂((W i).fiberLaw ((W i).proj (y i)))) :=
          hp.1.stronglyMeasurable.integral_kernel.measurable.comp
            ((W i).measurable_proj.comp (measurable_pi_apply i))
        have hprod_m : Measurable (fun y : Fin k → X => ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)) :=
          Finset.measurable_prod _ fun ℓ _ => (hq ℓ).1.comp (measurable_pi_apply ℓ)
        have hbase_m : Measurable (fun y : Fin k → X => hE_base (fun ℓ => (W ℓ).proj (y ℓ))) :=
          hhE_m.comp (Measurable.of_eval fun ℓ => (W ℓ).measurable_proj.comp (measurable_pi_apply ℓ))
        have hm : Measurable (fun y : Fin k → X =>
            hE_base (fun ℓ => (W ℓ).proj (y ℓ)) * ((d n * conj (d m)) *
              ((∫ z, u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))
                  ∂((W i).fiberLaw ((W i).proj (y i)))) *
                ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)))) :=
          hbase_m.mul ((measurable_const (a := d n * conj (d m))).mul (hfib_m.mul hprod_m))
        refine (integrable_const (1 * (‖d n * conj (d m)‖ * (|Cp| * ∏ ℓ ∈ (Finset.univ.erase i).erase j, (|Cq ℓ| + 1))))).mono'
          hm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        have h1 : ‖hE_base (fun ℓ => (W ℓ).proj (y ℓ))‖ ≤ 1 := by
          dsimp [hE_base]; by_cases hy : (W j).proj (y j) ∈ E <;> simp [hy]
        have h2 : ‖∫ z, u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))
            ∂((W i).fiberLaw ((W i).proj (y i)))‖ ≤ |Cp| := by
          dsimp only [DirectionalFactor.fiberLaw]
          calc
            _ ≤ ∫ z, ‖u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))‖
                ∂(condDistrib id (W i).proj μ ((W i).proj (y i))) :=
              norm_integral_le_integral_norm _
            _ ≤ ∫ _ : X, |Cp| ∂(condDistrib id (W i).proj μ ((W i).proj (y i))) :=
              integral_mono hp.integrable.norm (integrable_const _)
                (fun z => (hCp z).trans (le_abs_self _))
            _ = |Cp| := by simp
        have h3 : ‖∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)‖ ≤
            ∏ ℓ ∈ (Finset.univ.erase i).erase j, (|Cq ℓ| + 1) := by
          rw [norm_prod]
          have hpm : ∀ (t : Finset (Fin k)),
              (∏ ℓ ∈ t, ‖q ℓ (y ℓ)‖) ≤ ∏ ℓ ∈ t, (|Cq ℓ| + 1) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | @insert c t hc ih =>
              rw [Finset.prod_insert hc, Finset.prod_insert hc]
              exact mul_le_mul ((hCq c (y c)).trans ((le_abs_self _).trans (by linarith)))
                ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          exact hpm _
        have h23 : ‖(∫ z, u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))
            ∂((W i).fiberLaw ((W i).proj (y i)))) * ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ)‖ ≤
            |Cp| * ∏ ℓ ∈ (Finset.univ.erase i).erase j, (|Cq ℓ| + 1) := by
          rw [norm_mul]
          exact mul_le_mul h2 h3 (norm_nonneg _) (abs_nonneg _)
        have h123 : ‖(d n * conj (d m)) * ((∫ z, u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))
            ∂((W i).fiberLaw ((W i).proj (y i)))) * ∏ ℓ ∈ (Finset.univ.erase i).erase j, q ℓ (y ℓ))‖ ≤
            ‖d n * conj (d m)‖ * (|Cp| * ∏ ℓ ∈ (Finset.univ.erase i).erase j, (|Cq ℓ| + 1)) := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left h23 (norm_nonneg _)
        rw [norm_mul]
        exact mul_le_mul h1 h123 (norm_nonneg _) zero_le_one
      simp_rw [← integral_finsetSum s (fun m _ => hint_nm _ m)]
      rw [← integral_finsetSum s (fun n _ => integrable_finsetSum s fun m _ => hint_nm n m)]
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : (W j).proj (y j) ∈ E
      · have hy' : y ∈ {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E} := hy
        rw [Set.indicator_of_mem hy', ← integral_complex_ofReal]
        have hupd : ∀ z,
            ((‖wordSumFun sys i j a u s d (Function.update y i z)‖ ^ 2 : ℝ) : ℂ) =
              ∑ n ∈ s, ∑ m ∈ s, (d n * conj (d m)) *
                ((u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))) *
                  ∏ ℓ ∈ (Finset.univ.erase i).erase j,
                    (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ))))) := by
          intro z
          rw [hexp_pt (Function.update y i z)]
          apply Finset.sum_congr rfl
          intro n _
          apply Finset.sum_congr rfl
          intro m _
          simp only [Function.update_self]
          congr 2
          apply Finset.prod_congr rfl
          intro ℓ hℓ
          have hℓi : ℓ ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hℓ).2).1
          simp [Function.update_of_ne hℓi]
        simp_rw [hupd]
        dsimp only [DirectionalFactor.fiberLaw]
        have hfib_int : ∀ n m : ℤ, Integrable (fun z =>
            (d n * conj (d m)) *
              ((u (zpowMap (sys.S i) n z) * conj (u (zpowMap (sys.S i) m z))) *
                ∏ ℓ ∈ (Finset.univ.erase i).erase j,
                  (a ℓ (zpowMap (sys.S ℓ) n (y ℓ)) * conj (a ℓ (zpowMap (sys.S ℓ) m (y ℓ))))))
            (condDistrib id (W i).proj μ ((W i).proj (y i))) := fun n m =>
          (((hbmul (hbcomp _ hu (zpowMap (sys.S i) n).measurable)
            (hbconj (hbcomp _ hu (zpowMap (sys.S i) m).measurable))).integrable).mul_const _).const_mul _
        rw [integral_finsetSum s (fun n _ => integrable_finsetSum s fun m _ => hfib_int n m)]
        simp_rw [integral_finsetSum s (fun m _ => hfib_int _ m), integral_const_mul, integral_mul_const]
        simp [hE_base, hy]
      · have hy' : y ∉ {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E} := hy
        rw [Set.indicator_of_notMem hy']
        simp [hE_base, hy]
    rw [hL_rew, hR_rew]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => hterm n m
  exact_mod_cast hC_eq

private lemma wordSum_set_bound
    (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    (u : Lp ℂ 2 μ) (s : Finset ℤ) (d : ℤ → ℂ)
    (E : Set (W j).Y) (hE : MeasurableSet E)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ y ∂lam.law,
      (∫ z, ‖wordSum sys i j a u s d (Function.update y i z)‖ ^ 2
        ∂((W i).fiberLaw ((W i).proj (y i)))) ≤ C) :
    (∫ y in {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E},
      ‖wordSum sys i j a u s d y‖ ^ 2 ∂lam.law) ≤
      C * μ.real ((W j).proj ⁻¹' E) := by
  let uM : ℕ → X → ℂ := fun M => {x : X | ‖u x‖ ≤ (M : ℝ)}.indicator u
  have huM_bd : ∀ M : ℕ, IsBoundedMeasurable (uM M) := fun M => by
    have hsm : MeasurableSet {x : X | ‖u x‖ ≤ (M : ℝ)} :=
      measurableSet_le (Lp.stronglyMeasurable u).measurable.norm measurable_const
    refine ⟨(Lp.stronglyMeasurable u).measurable.indicator hsm, (M : ℝ), fun x => ?_⟩
    by_cases hx : ‖u x‖ ≤ (M : ℝ)
    · simp [uM, hx]
    · simp [uM, hx]
  have huM_L2_zero : Tendsto (fun M : ℕ => ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have hdom : Integrable (fun x => ‖u x‖ ^ 2) μ := integrable_sq_norm (Lp.memLp u)
    have hlim : Tendsto (fun M : ℕ => ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ ^ 2)
        (fun M => (((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).norm.pow 2).aestronglyMeasurable)
        hdom ?_ ?_
      · intro M
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        by_cases hx : ‖u x‖ ≤ (M : ℝ)
        · simp [uM, hx]
        · simp [uM, hx]
      · filter_upwards with x
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖u x‖)] with M hM
        have hx : ‖u x‖ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
        simp [uM, hx]
    simpa using hlim
  let S_set : Set (Fin k → X) := {y : Fin k → X | y j ∈ (W j).proj ⁻¹' E}
  have hS_meas : MeasurableSet S_set := (measurable_pi_apply j) ((W j).measurable_proj hE)
  let K : ℝ := ∑ n ∈ s, ‖d n‖ ^ 2
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs_sum : ∀ (f : ℤ → ℂ), ‖∑ n ∈ s, d n * f n‖ ^ 2 ≤ K * ∑ n ∈ s, ‖f n‖ ^ 2 := by
    intro f
    have h1 : ‖∑ n ∈ s, d n * f n‖ ≤ ∑ n ∈ s, ‖d n‖ * ‖f n‖ :=
      (norm_sum_le s _).trans (Finset.sum_le_sum fun n _ => by rw [norm_mul])
    have h2 : (∑ n ∈ s, ‖d n‖ * ‖f n‖) ^ 2 ≤ (∑ n ∈ s, ‖d n‖ ^ 2) * (∑ n ∈ s, ‖f n‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq s (fun n => ‖d n‖) (fun n => ‖f n‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  have hL_tend : Tendsto (fun M : ℕ =>
      ∫ y in S_set, ‖wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law)
      atTop (𝓝 (∫ y in S_set, ‖wordSum sys i j a u s d y‖ ^ 2 ∂lam.law)) := by
    have hdiff_tend : Tendsto (fun M : ℕ =>
        ∫ y in S_set, ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law)
        atTop (𝓝 0) := by
      have hdom_le : ∀ M : ℕ,
          (∫ y in S_set, ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law) ≤
            (K * (s.card : ℝ)) * ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ := by
        intro M
        have hpt : ∀ y : Fin k → X,
            ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ≤
              K * ∑ n ∈ s, ‖u (zpowMap (sys.S i) n (y i)) - uM M (zpowMap (sys.S i) n (y i))‖ ^ 2 := by
          intro y
          have hsub : wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y =
              ∑ n ∈ s, d n * ((u (zpowMap (sys.S i) n (y i)) - uM M (zpowMap (sys.S i) n (y i))) *
                otherProduct i j a (shiftArray sys n y)) := by
            unfold wordSum wordSumFun
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro n _
            ring
          rw [hsub]
          refine (hcs_sum _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) hK_nn)
          rw [norm_mul, mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _)
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) (otherProduct_bound ha1 _) 2)
        have hint_rhs : Integrable (fun y : Fin k → X =>
            K * ∑ n ∈ s, ‖u (zpowMap (sys.S i) n (y i)) - uM M (zpowMap (sys.S i) n (y i))‖ ^ 2) lam.law := by
          refine (integrable_finsetSum s fun n _ => ?_).const_mul K
          have h1 : Integrable (fun x => ‖u x - uM M x‖ ^ 2) μ :=
            integrable_sq_norm ((Lp.memLp u).sub (huM_bd M).memLp_two)
          exact integrable_comp_mp (marginal_preserving lam i)
            (integrable_comp_mp (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n) h1)
        have hint_lhs : Integrable (fun y : Fin k → X =>
            ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2) lam.law := by
          refine hint_rhs.mono' ?_ (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact hpt y)
          have h1 : StronglyMeasurable (wordSum sys i j a u s d) :=
            stronglyMeasurable_finset_sum s _ fun n _ => stronglyMeasurable_const.mul
              (((Lp.stronglyMeasurable u).comp_measurable ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))).mul
                ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable)
          have h2 : StronglyMeasurable (wordSumFun sys i j a (uM M) s d) :=
            stronglyMeasurable_finset_sum s _ fun n _ => stronglyMeasurable_const.mul
              ((((huM_bd M).1.stronglyMeasurable).comp_measurable ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))).mul
                ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable)
          exact ((h1.sub h2).norm.pow 2).aestronglyMeasurable
        calc
          _ ≤ ∫ y, ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law :=
            setIntegral_le_integral hint_lhs (Eventually.of_forall fun _ => sq_nonneg _)
          _ ≤ ∫ y, K * ∑ n ∈ s, ‖u (zpowMap (sys.S i) n (y i)) - uM M (zpowMap (sys.S i) n (y i))‖ ^ 2 ∂lam.law :=
            integral_mono hint_lhs hint_rhs hpt
          _ = K * ∑ n ∈ s, ∫ y, ‖u (zpowMap (sys.S i) n (y i)) - uM M (zpowMap (sys.S i) n (y i))‖ ^ 2 ∂lam.law := by
            rw [integral_const_mul, integral_finsetSum s]
            intro n _
            have h1 : Integrable (fun x => ‖u x - uM M x‖ ^ 2) μ :=
              integrable_sq_norm ((Lp.memLp u).sub (huM_bd M).memLp_two)
            exact integrable_comp_mp (marginal_preserving lam i)
              (integrable_comp_mp (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n) h1)
          _ = (K * (s.card : ℝ)) * ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ := by
            have hterm : ∀ n ∈ s,
                (∫ y, ‖u (zpowMap (sys.S i) n (y i)) - uM M (zpowMap (sys.S i) n (y i))‖ ^ 2 ∂lam.law) =
                  ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ := fun n _ => by
              have hsm : StronglyMeasurable (fun x => ‖u x - uM M x‖ ^ 2) :=
                ((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).norm.pow 2
              have hsm_n : StronglyMeasurable (fun x => ‖u (zpowMap (sys.S i) n x) - uM M (zpowMap (sys.S i) n x)‖ ^ 2) :=
                hsm.comp_measurable (zpowMap (sys.S i) n).measurable
              rw [integral_pullback (marginal_preserving lam i) (f := fun x => ‖u (zpowMap (sys.S i) n x) - uM M (zpowMap (sys.S i) n x)‖ ^ 2) hsm_n,
                integral_pullback (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n) (f := fun x => ‖u x - uM M x‖ ^ 2) hsm]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            ring
      exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hdom_le
        (by simpa using huM_L2_zero.const_mul (K * (s.card : ℝ)))
    -- Use |‖a‖² - ‖b‖²| ≤ ‖a - b‖² + 2 ‖a‖ ‖a - b‖ integrated via Cauchy-Schwarz
    let A : ℝ := ∫ y in S_set, ‖wordSum sys i j a u s d y‖ ^ 2 ∂lam.law
    have hA_nn : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
    have hA_int : Integrable (fun y => ‖wordSum sys i j a u s d y‖ ^ 2) (lam.law.restrict S_set) := by
      have hFs2 : MemLp (wordSum sys i j a u s d) 2 lam.law := by
        refine memLp_finsetSum s fun n _ => ?_
        have hu_p : MemLp (fun y : Fin k → X => u (zpowMap (sys.S i) n (y i))) 2 lam.law :=
          ((Lp.memLp u).comp_measurePreserving (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n)).comp_measurePreserving
            (marginal_preserving lam i)
        refine (hu_p.norm.mono' ?_ (Eventually.of_forall fun y => by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 _))).const_mul (d n)
        exact (((Lp.stronglyMeasurable u).comp_measurable
          ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))).mul
          ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable).aestronglyMeasurable
      exact (integrable_sq_norm hFs2).integrableOn
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hbound : ∀ M : ℕ,
        |(∫ y in S_set, ‖wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law) - A| ≤
          (∫ y in S_set, ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law) +
            2 * Real.sqrt A * Real.sqrt (∫ y in S_set, ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law) := by
      intro M
      let f1 := fun y => wordSum sys i j a u s d y
      let f2 := fun y => wordSumFun sys i j a (uM M) s d y
      let D := ∫ y in S_set, ‖f1 y - f2 y‖ ^ 2 ∂lam.law
      have hD_nn : 0 ≤ D := integral_nonneg fun _ => sq_nonneg _
      have hf2_int : Integrable (fun y => ‖f2 y‖ ^ 2) (lam.law.restrict S_set) := by
        have hF2 : MemLp f2 2 lam.law := by
          refine memLp_finsetSum s fun n _ => ?_
          have hu_p : MemLp (fun y : Fin k → X => uM M (zpowMap (sys.S i) n (y i))) 2 lam.law :=
            (((huM_bd M).memLp_two).comp_measurePreserving (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n)).comp_measurePreserving
              (marginal_preserving lam i)
          refine (hu_p.norm.mono' ?_ (Eventually.of_forall fun y => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 _))).const_mul (d n)
          exact ((((huM_bd M).1.stronglyMeasurable).comp_measurable
            ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))).mul
            ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable).aestronglyMeasurable
        exact (integrable_sq_norm hF2).integrableOn
      have hdiff_int : Integrable (fun y => ‖f1 y - f2 y‖ ^ 2) (lam.law.restrict S_set) := by
        have h1 : ∀ y, ‖f1 y - f2 y‖ ^ 2 ≤ 2 * ‖f1 y‖ ^ 2 + 2 * ‖f2 y‖ ^ 2 := fun y => by
          have htri := norm_sub_le (f1 y) (f2 y)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖f1 y‖ - ‖f2 y‖)]
        refine ((hA_int.const_mul 2).add (hf2_int.const_mul 2)).mono' ?_ (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h1 y)
        have hsm1 : StronglyMeasurable f1 := stronglyMeasurable_finset_sum s _ fun n _ =>
          stronglyMeasurable_const.mul
            (((Lp.stronglyMeasurable u).comp_measurable ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))).mul
              ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable)
        have hsm2 : StronglyMeasurable f2 := stronglyMeasurable_finset_sum s _ fun n _ =>
          stronglyMeasurable_const.mul
            ((((huM_bd M).1.stronglyMeasurable).comp_measurable ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))).mul
              ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable)
        exact ((hsm1.sub hsm2).norm.pow 2).aestronglyMeasurable
      have hprod_int : Integrable (fun y => ‖f1 y‖ * ‖f1 y - f2 y‖) (lam.law.restrict S_set) := by
        refine (hA_int.add hdiff_int).mono' ?_ (Eventually.of_forall fun y => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          nlinarith [sq_nonneg (‖f1 y‖ - ‖f1 y - f2 y‖)])
        have hsm1 : StronglyMeasurable f1 := stronglyMeasurable_finset_sum s _ fun n _ =>
          stronglyMeasurable_const.mul
            (((Lp.stronglyMeasurable u).comp_measurable ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))).mul
              ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable)
        have hsm2 : StronglyMeasurable f2 := stronglyMeasurable_finset_sum s _ fun n _ =>
          stronglyMeasurable_const.mul
            ((((huM_bd M).1.stronglyMeasurable).comp_measurable ((zpowMap (sys.S i) n).measurable.comp (measurable_pi_apply i))).mul
              ((otherProduct_measurable ha).comp (preserving_shiftArray lam n).measurable).stronglyMeasurable)
        exact (hsm1.norm.mul (hsm1.sub hsm2).norm).aestronglyMeasurable
      have hcs_int : (∫ y in S_set, ‖f1 y‖ * ‖f1 y - f2 y‖ ∂lam.law) ≤ Real.sqrt A * Real.sqrt D := by
        by_cases hD0 : D = 0
        · rw [hD0, Real.sqrt_zero, mul_zero]
          have hae0 : (fun y => ‖f1 y - f2 y‖ ^ 2) =ᵐ[lam.law.restrict S_set] 0 :=
            (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hdiff_int).mp hD0
          have hz : (∫ y in S_set, ‖f1 y‖ * ‖f1 y - f2 y‖ ∂lam.law) = 0 := by
            calc
              _ = ∫ _ in S_set, (0 : ℝ) ∂lam.law := by
                apply integral_congr_ae
                filter_upwards [hae0] with y hy
                have : ‖f1 y - f2 y‖ = 0 := by simpa using hy
                simp [this]
              _ = 0 := by simp
          linarith
        · have hDpos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
          by_cases hA0 : A = 0
          · rw [hA0, Real.sqrt_zero, zero_mul]
            have hae0 : (fun y => ‖f1 y‖ ^ 2) =ᵐ[lam.law.restrict S_set] 0 :=
              (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hA_int).mp hA0
            have hz : (∫ y in S_set, ‖f1 y‖ * ‖f1 y - f2 y‖ ∂lam.law) = 0 := by
              calc
                _ = ∫ _ in S_set, (0 : ℝ) ∂lam.law := by
                  apply integral_congr_ae
                  filter_upwards [hae0] with y hy
                  have : ‖f1 y‖ = 0 := by simpa using hy
                  simp [this]
                _ = 0 := by simp
            linarith
          · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
            let t := Real.sqrt (D / A)
            have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hDpos hApos)
            have hpt_am : ∀ y, 2 * (‖f1 y‖ * ‖f1 y - f2 y‖) ≤
                t * ‖f1 y‖ ^ 2 + t⁻¹ * ‖f1 y - f2 y‖ ^ 2 := fun y => by
              have hsq := sq_nonneg (Real.sqrt t * ‖f1 y‖ - (Real.sqrt t)⁻¹ * ‖f1 y - f2 y‖)
              have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
                mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
              have hsq1 : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht.le
              have hsq2 : ((Real.sqrt t)⁻¹) ^ 2 = t⁻¹ := by rw [inv_pow, hsq1]
              have hexp : (Real.sqrt t * ‖f1 y‖ - (Real.sqrt t)⁻¹ * ‖f1 y - f2 y‖) ^ 2 =
                  t * ‖f1 y‖ ^ 2 - 2 * (‖f1 y‖ * ‖f1 y - f2 y‖) + t⁻¹ * ‖f1 y - f2 y‖ ^ 2 := by
                calc
                  _ = (Real.sqrt t) ^ 2 * ‖f1 y‖ ^ 2 -
                      2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * (‖f1 y‖ * ‖f1 y - f2 y‖) +
                      ((Real.sqrt t)⁻¹) ^ 2 * ‖f1 y - f2 y‖ ^ 2 := by ring
                  _ = _ := by rw [hsq1, hsq2, hst]; ring
              linarith
            have h_rhs_int : Integrable (fun y => t * ‖f1 y‖ ^ 2 + t⁻¹ * ‖f1 y - f2 y‖ ^ 2)
                (lam.law.restrict S_set) :=
              (hA_int.const_mul t).add (hdiff_int.const_mul t⁻¹)
            have hi := integral_mono (hprod_int.const_mul 2) h_rhs_int hpt_am
            rw [integral_const_mul, integral_add (hA_int.const_mul t) (hdiff_int.const_mul t⁻¹),
              integral_const_mul, integral_const_mul] at hi
            have htd : t * A + t⁻¹ * D = 2 * (Real.sqrt A * Real.sqrt D) := by
              dsimp [t]
              rw [Real.sqrt_div hDpos.le, inv_div]
              have hA' : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hApos).ne'
              have hD' : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
              field_simp
              rw [Real.sq_sqrt hApos.le, Real.sq_sqrt hDpos.le]
              ring
            linarith
      have hpt_diff : ∀ y, |‖f2 y‖ ^ 2 - ‖f1 y‖ ^ 2| ≤
          ‖f1 y - f2 y‖ ^ 2 + 2 * (‖f1 y‖ * ‖f1 y - f2 y‖) := fun y => by
        have h1 : |‖f2 y‖ - ‖f1 y‖| ≤ ‖f1 y - f2 y‖ := by
          rw [abs_sub_comm]
          exact abs_norm_sub_norm_le (f1 y) (f2 y)
        have h2 : ‖f2 y‖ ≤ ‖f1 y‖ + ‖f1 y - f2 y‖ := by
          linarith [(abs_le.mp h1).2]
        have h3 : |‖f2 y‖ ^ 2 - ‖f1 y‖ ^ 2| = |‖f2 y‖ - ‖f1 y‖| * (‖f2 y‖ + ‖f1 y‖) := by
          rw [show ‖f2 y‖ ^ 2 - ‖f1 y‖ ^ 2 = (‖f2 y‖ - ‖f1 y‖) * (‖f2 y‖ + ‖f1 y‖) by ring,
            abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        rw [h3]
        nlinarith [norm_nonneg (f1 y), norm_nonneg (f2 y), norm_nonneg (f1 y - f2 y), abs_nonneg (‖f2 y‖ - ‖f1 y‖)]
      calc
        |(∫ y in S_set, ‖f2 y‖ ^ 2 ∂lam.law) - A| =
            |∫ y in S_set, (‖f2 y‖ ^ 2 - ‖f1 y‖ ^ 2) ∂lam.law| := by
          rw [integral_sub hf2_int hA_int]
        _ ≤ ∫ y in S_set, |‖f2 y‖ ^ 2 - ‖f1 y‖ ^ 2| ∂lam.law := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun y => ‖f2 y‖ ^ 2 - ‖f1 y‖ ^ 2)
              (μ := lam.law.restrict S_set)
        _ ≤ ∫ y in S_set, (‖f1 y - f2 y‖ ^ 2 + 2 * (‖f1 y‖ * ‖f1 y - f2 y‖)) ∂lam.law :=
          integral_mono (hf2_int.sub hA_int).abs (hdiff_int.add (hprod_int.const_mul 2)) hpt_diff
        _ = D + 2 * ∫ y in S_set, ‖f1 y‖ * ‖f1 y - f2 y‖ ∂lam.law := by
          rw [integral_add hdiff_int (hprod_int.const_mul 2), integral_const_mul]
        _ ≤ D + 2 * Real.sqrt A * Real.sqrt D := by nlinarith
    have hrhs_tend : Tendsto (fun M : ℕ =>
        (∫ y in S_set, ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law) +
          2 * Real.sqrt A * Real.sqrt (∫ y in S_set, ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law))
        atTop (𝓝 0) := by
      have hsq : Tendsto (fun M : ℕ =>
          Real.sqrt (∫ y in S_set, ‖wordSum sys i j a u s d y - wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law))
          atTop (𝓝 0) := by
        have h1 := (Real.continuous_sqrt.tendsto 0).comp hdiff_tend
        rw [Real.sqrt_zero] at h1
        exact h1
      simpa using hdiff_tend.add (hsq.const_mul (2 * Real.sqrt A))
    filter_upwards [hrhs_tend.eventually (gt_mem_nhds hε)] with M hM
    rw [Real.dist_eq]
    exact (hbound M).trans_lt hM
  -- Now bound each M-th RHS via Minkowski on fiber L²:
  -- √(∫_z ‖wordSum_M(update)‖²) ≤ √(∫_z ‖wordSum(update)‖²) + √(∫_z ‖(wordSum - wordSum_M)(update)‖²)
  -- So ∫_z ‖wordSum_M(update)‖² ≤ (1 + δ) C + (1 + 1/δ) ∫_z ‖(wordSum - wordSum_M)(update)‖²!
  have hbound_delta : ∀ δ : ℝ, 0 < δ →
      (∫ y in S_set, ‖wordSum sys i j a u s d y‖ ^ 2 ∂lam.law) ≤
        (1 + δ) * C * μ.real ((W j).proj ⁻¹' E) := by
    intro δ hδ
    have hM_bound : ∀ M : ℕ,
        (∫ y in S_set, ‖wordSumFun sys i j a (uM M) s d y‖ ^ 2 ∂lam.law) ≤
          (1 + δ) * C * μ.real ((W j).proj ⁻¹' E) +
            (1 + 1 / δ) * (K * (s.card : ℝ)) * ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ := by
      intro M
      rw [wordSum_bounded_eq lam hij ha (huM_bd M) s d E hE]
      have hfib_pt : ∀ᵐ y ∂lam.law,
          (∫ z, ‖wordSumFun sys i j a (uM M) s d (Function.update y i z)‖ ^ 2
            ∂((W i).fiberLaw ((W i).proj (y i)))) ≤
            (1 + δ) * C + (1 + 1 / δ) * K *
              ∑ n ∈ s, ∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
                ∂((W i).fiberLaw ((W i).proj (y i))) := by
        have hfib_memLp : ∀ᵐ y ∂lam.law, ∀ n ∈ s,
            Integrable (fun z => ‖u (zpowMap (sys.S i) n z)‖ ^ 2)
              ((W i).fiberLaw ((W i).proj (y i))) := by
          have h1 : ∀ n : ℤ, ∀ᵐ w ∂(μ.map (W i).proj),
              Integrable (fun z => ‖u (zpowMap (sys.S i) n z)‖ ^ 2)
                (condDistrib id (W i).proj μ w) := fun n => by
            have h2 : Integrable (fun z => ‖u (zpowMap (sys.S i) n z)‖ ^ 2) μ :=
              integrable_sq_norm ((Lp.memLp u).comp_measurePreserving
                (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n))
            have hsm_z : StronglyMeasurable (fun z => ‖u (zpowMap (sys.S i) n z)‖ ^ 2) :=
              ((Lp.stronglyMeasurable u).comp_measurable (zpowMap (sys.S i) n).measurable).norm.pow 2
            exact (condDistrib_snd_props (W i).proj (W i).measurable_proj hsm_z h2).1
          have hall : ∀ᵐ w ∂(μ.map (W i).proj), ∀ n : ℤ,
              Integrable (fun z => ‖u (zpowMap (sys.S i) n z)‖ ^ 2)
                (condDistrib id (W i).proj μ w) := ae_all_iff.mpr h1
          have hpull := (marginal_preserving lam i).quasiMeasurePreserving.ae
            (ae_of_ae_map (W i).measurable_proj.aemeasurable hall)
          filter_upwards [hpull] with y hy n _
          exact hy n
        filter_upwards [hb, hfib_memLp] with y hy hmem
        let νy := (W i).fiberLaw ((W i).proj (y i))
        have hpt_z : ∀ z : X,
            ‖wordSumFun sys i j a (uM M) s d (Function.update y i z)‖ ^ 2 ≤
              (1 + δ) * ‖wordSum sys i j a u s d (Function.update y i z)‖ ^ 2 +
              (1 + 1 / δ) * (K * ∑ n ∈ s, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2) := by
          intro z
          let a1 := wordSum sys i j a u s d (Function.update y i z)
          let a2 := wordSumFun sys i j a (uM M) s d (Function.update y i z)
          have htri : ‖a2‖ ≤ ‖a1‖ + ‖a1 - a2‖ := by
            have h0 : a2 = a1 + (a2 - a1) := by abel
            calc
              ‖a2‖ = ‖a1 + (a2 - a1)‖ := congrArg norm h0
              _ ≤ ‖a1‖ + ‖a2 - a1‖ := norm_add_le _ _
              _ = ‖a1‖ + ‖a1 - a2‖ := by rw [norm_sub_rev]
          have hyoung : ‖a2‖ ^ 2 ≤ (1 + δ) * ‖a1‖ ^ 2 + (1 + 1 / δ) * ‖a1 - a2‖ ^ 2 := by
            have hsq := sq_nonneg (Real.sqrt δ * ‖a1‖ - (Real.sqrt δ)⁻¹ * ‖a1 - a2‖)
            have hst : Real.sqrt δ * (Real.sqrt δ)⁻¹ = 1 :=
              mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
            have h1 : (Real.sqrt δ) ^ 2 = δ := Real.sq_sqrt hδ.le
            have h2 : ((Real.sqrt δ)⁻¹) ^ 2 = 1 / δ := by rw [inv_pow, h1, one_div]
            have hexp : (Real.sqrt δ * ‖a1‖ - (Real.sqrt δ)⁻¹ * ‖a1 - a2‖) ^ 2 =
                δ * ‖a1‖ ^ 2 - 2 * ‖a1‖ * ‖a1 - a2‖ + (1 / δ) * ‖a1 - a2‖ ^ 2 := by
              calc
                _ = (Real.sqrt δ) ^ 2 * ‖a1‖ ^ 2 -
                    2 * (Real.sqrt δ * (Real.sqrt δ)⁻¹) * (‖a1‖ * ‖a1 - a2‖) +
                    ((Real.sqrt δ)⁻¹) ^ 2 * ‖a1 - a2‖ ^ 2 := by ring
                _ = _ := by rw [h1, h2, hst]; ring
            have htri2 : ‖a2‖ ^ 2 ≤ ‖a1‖ ^ 2 + 2 * ‖a1‖ * ‖a1 - a2‖ + ‖a1 - a2‖ ^ 2 := by
              have h0 := pow_le_pow_left₀ (norm_nonneg _) htri 2
              linarith [show (‖a1‖ + ‖a1 - a2‖) ^ 2 = ‖a1‖ ^ 2 + 2 * ‖a1‖ * ‖a1 - a2‖ + ‖a1 - a2‖ ^ 2 by ring]
            linarith
          have hdiff_z : ‖a1 - a2‖ ^ 2 ≤
              K * ∑ n ∈ s, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2 := by
            have hsub : a1 - a2 = ∑ n ∈ s, d n *
                ((u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)) *
                  otherProduct i j a (shiftArray sys n y)) := by
              dsimp [a1, a2]
              rw [wordSum_update, wordSumFun_update, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro n _
              ring
            rw [hsub]
            refine (hcs_sum _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) hK_nn)
            rw [norm_mul, mul_pow]
            exact mul_le_of_le_one_right (sq_nonneg _)
              (by simpa using pow_le_pow_left₀ (norm_nonneg _) (otherProduct_bound ha1 _) 2)
          have hmul_d : (1 + 1 / δ) * ‖a1 - a2‖ ^ 2 ≤
              (1 + 1 / δ) * (K * ∑ n ∈ s, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_z (by positivity)
          linarith
        have hint_a2 : Integrable (fun z => ‖wordSumFun sys i j a (uM M) s d (Function.update y i z)‖ ^ 2) νy := by
          dsimp only [νy, DirectionalFactor.fiberLaw]
          have hsm : StronglyMeasurable (fun z => wordSumFun sys i j a (uM M) s d (Function.update y i z)) := by
            simp_rw [wordSumFun_update]
            exact stronglyMeasurable_finset_sum s _ fun n _ => stronglyMeasurable_const.mul
              ((huM_bd M).1.stronglyMeasurable.comp_measurable (zpowMap (sys.S i) n).measurable)
          refine (integrable_const (K * (s.card : ℝ) * (M : ℝ) ^ 2)).mono'
            (hsm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          rw [wordSumFun_update]
          have h1 : ‖∑ n ∈ s, (d n * otherProduct i j a (shiftArray sys n y)) * uM M (zpowMap (sys.S i) n z)‖ ^ 2 ≤
              K * ∑ n ∈ s, ‖otherProduct i j a (shiftArray sys n y) * uM M (zpowMap (sys.S i) n z)‖ ^ 2 := by
            simpa only [mul_assoc] using hcs_sum (fun n => otherProduct i j a (shiftArray sys n y) * uM M (zpowMap (sys.S i) n z))
          refine h1.trans ?_
          have h2 : (∑ n ∈ s, ‖otherProduct i j a (shiftArray sys n y) * uM M (zpowMap (sys.S i) n z)‖ ^ 2) ≤
              (s.card : ℝ) * (M : ℝ) ^ 2 := by
            calc
              _ ≤ ∑ _n ∈ s, (M : ℝ) ^ 2 := Finset.sum_le_sum fun n _ => by
                rw [norm_mul, mul_pow]
                have h3 : ‖otherProduct i j a (shiftArray sys n y)‖ ^ 2 ≤ 1 := by
                  simpa using pow_le_pow_left₀ (norm_nonneg _) (otherProduct_bound ha1 _) 2
                have h4 : ‖uM M (zpowMap (sys.S i) n z)‖ ^ 2 ≤ (M : ℝ) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) (by
                    by_cases hx : ‖u (zpowMap (sys.S i) n z)‖ ≤ (M : ℝ)
                    · simp [uM, hx]
                    · simp [uM, hx]) 2
                nlinarith [sq_nonneg ‖uM M (zpowMap (sys.S i) n z)‖]
              _ = (s.card : ℝ) * (M : ℝ) ^ 2 := by simp
          calc
            K * _ ≤ K * ((s.card : ℝ) * (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 hK_nn
            _ = K * (s.card : ℝ) * (M : ℝ) ^ 2 := by ring
        have hint_a1 : Integrable (fun z => ‖wordSum sys i j a u s d (Function.update y i z)‖ ^ 2) νy := by
          have hsm : StronglyMeasurable (fun z => wordSum sys i j a u s d (Function.update y i z)) := by
            simp_rw [wordSum_update]
            exact stronglyMeasurable_finset_sum s _ fun n _ => stronglyMeasurable_const.mul
              ((Lp.stronglyMeasurable u).comp_measurable (zpowMap (sys.S i) n).measurable)
          refine ((integrable_finsetSum s fun n hn => hmem n hn).const_mul K).mono'
            (hsm.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), wordSum_update]
          have h1 : ‖∑ n ∈ s, (d n * otherProduct i j a (shiftArray sys n y)) * u (zpowMap (sys.S i) n z)‖ ^ 2 ≤
              K * ∑ n ∈ s, ‖otherProduct i j a (shiftArray sys n y) * u (zpowMap (sys.S i) n z)‖ ^ 2 := by
            simpa only [mul_assoc] using hcs_sum (fun n => otherProduct i j a (shiftArray sys n y) * u (zpowMap (sys.S i) n z))
          refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) hK_nn)
          rw [norm_mul, mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) (otherProduct_bound ha1 _) 2)
        have hint_diff : ∀ n ∈ s, Integrable (fun z => ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2) νy := by
          intro n hn
          refine (hmem n hn).mono' ?_ (Eventually.of_forall fun z => ?_)
          · exact (((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).comp_measurable
              (zpowMap (sys.S i) n).measurable).norm.pow 2 |>.aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            by_cases hx : ‖u (zpowMap (sys.S i) n z)‖ ≤ (M : ℝ) <;> simp [uM, hx]
        have hint_rhs_z : Integrable (fun z =>
            (1 + δ) * ‖wordSum sys i j a u s d (Function.update y i z)‖ ^ 2 +
            (1 + 1 / δ) * (K * ∑ n ∈ s, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2)) νy :=
          (hint_a1.const_mul _).add (((integrable_finsetSum s hint_diff).const_mul K).const_mul _)
        calc
          _ ≤ ∫ z, ((1 + δ) * ‖wordSum sys i j a u s d (Function.update y i z)‖ ^ 2 +
              (1 + 1 / δ) * (K * ∑ n ∈ s, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2)) ∂νy :=
            integral_mono hint_a2 hint_rhs_z hpt_z
          _ = (1 + δ) * (∫ z, ‖wordSum sys i j a u s d (Function.update y i z)‖ ^ 2 ∂νy) +
              (1 + 1 / δ) * K * ∑ n ∈ s, ∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2 ∂νy := by
            rw [integral_add (hint_a1.const_mul _) (((integrable_finsetSum s hint_diff).const_mul K).const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul, integral_finsetSum s hint_diff]
            ring
          _ ≤ (1 + δ) * C + (1 + 1 / δ) * K *
              ∑ n ∈ s, ∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2 ∂νy := by
            gcongr
      -- Integrate hfib_pt over S_set
      have hint_term : ∀ n ∈ s, Integrable (fun y : Fin k → X =>
          ∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
            ∂((W i).fiberLaw ((W i).proj (y i)))) lam.law := by
        intro n _
        have h1 : Integrable (fun z => ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2) μ :=
          integrable_comp_mp (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n)
            (integrable_sq_norm ((Lp.memLp u).sub (huM_bd M).memLp_two))
        have hsm_z : StronglyMeasurable (fun z => ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2) :=
          (((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).comp_measurable
            (zpowMap (sys.S i) n).measurable).norm.pow 2
        have hbase_int := (condDistrib_snd_props (W i).proj (W i).measurable_proj hsm_z h1).2.1
        have hX_int : Integrable (fun x : X =>
            ∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
              ∂(condDistrib id (W i).proj μ ((W i).proj x))) μ :=
          (integrable_map_measure (g := fun w : (W i).Y =>
            ∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
              ∂(condDistrib id (W i).proj μ w)) hsm_z.integral_kernel.aestronglyMeasurable
            (W i).measurable_proj.aemeasurable).mp hbase_int
        exact integrable_comp_mp (marginal_preserving lam i) hX_int
      have hint_lhs_y : Integrable (fun y : Fin k → X =>
          ∫ z, ‖wordSumFun sys i j a (uM M) s d (Function.update y i z)‖ ^ 2
            ∂((W i).fiberLaw ((W i).proj (y i)))) (lam.law.restrict S_set) := by
        have hsm_prod : StronglyMeasurable (fun p : (Fin k → X) × X =>
            ‖wordSumFun sys i j a (uM M) s d (Function.update p.1 i p.2)‖ ^ 2) := by
          have h1 : StronglyMeasurable (fun p : (Fin k → X) × X =>
              wordSumFun sys i j a (uM M) s d (Function.update p.1 i p.2)) := by
            simp_rw [wordSumFun_update]
            exact stronglyMeasurable_finset_sum s _ fun n _ =>
              (stronglyMeasurable_const.mul ((otherProduct_measurable ha).comp
                ((preserving_shiftArray lam n).measurable.comp measurable_fst)).stronglyMeasurable).mul
                ((huM_bd M).1.stronglyMeasurable.comp_measurable
                  ((zpowMap (sys.S i) n).measurable.comp measurable_snd))
          exact h1.norm.pow 2
        have hsm_y : StronglyMeasurable (fun y : Fin k → X =>
            ∫ z, ‖wordSumFun sys i j a (uM M) s d (Function.update y i z)‖ ^ 2
              ∂((W i).fiberLaw ((W i).proj (y i)))) :=
          StronglyMeasurable.integral_kernel_prod_right
            (κ := (condDistrib id (W i).proj μ).comap (fun y : Fin k → X => (W i).proj (y i))
              ((W i).measurable_proj.comp (measurable_pi_apply i))) hsm_prod
        refine (integrable_const (K * (s.card : ℝ) * (M : ℝ) ^ 2)).mono'
          hsm_y.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        dsimp only [DirectionalFactor.fiberLaw]
        calc
          _ ≤ ∫ _ : X, K * (s.card : ℝ) * (M : ℝ) ^ 2 ∂(condDistrib id (W i).proj μ ((W i).proj (y i))) := by
            apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
              (integrable_const _) (Eventually.of_forall fun z => ?_)
            rw [wordSumFun_update]
            have h1 : ‖∑ n ∈ s, (d n * otherProduct i j a (shiftArray sys n y)) * uM M (zpowMap (sys.S i) n z)‖ ^ 2 ≤
                K * ∑ n ∈ s, ‖otherProduct i j a (shiftArray sys n y) * uM M (zpowMap (sys.S i) n z)‖ ^ 2 := by
              simpa only [mul_assoc] using hcs_sum (fun n => otherProduct i j a (shiftArray sys n y) * uM M (zpowMap (sys.S i) n z))
            refine h1.trans ?_
            have h2 : (∑ n ∈ s, ‖otherProduct i j a (shiftArray sys n y) * uM M (zpowMap (sys.S i) n z)‖ ^ 2) ≤
                (s.card : ℝ) * (M : ℝ) ^ 2 := by
              calc
                _ ≤ ∑ _n ∈ s, (M : ℝ) ^ 2 := Finset.sum_le_sum fun n _ => by
                  rw [norm_mul, mul_pow]
                  have h3 : ‖otherProduct i j a (shiftArray sys n y)‖ ^ 2 ≤ 1 := by
                    simpa using pow_le_pow_left₀ (norm_nonneg _) (otherProduct_bound ha1 _) 2
                  have h4 : ‖uM M (zpowMap (sys.S i) n z)‖ ^ 2 ≤ (M : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) (by
                      by_cases hx : ‖u (zpowMap (sys.S i) n z)‖ ≤ (M : ℝ)
                      · simp [uM, hx]
                      · simp [uM, hx]) 2
                  nlinarith [sq_nonneg ‖uM M (zpowMap (sys.S i) n z)‖]
                _ = (s.card : ℝ) * (M : ℝ) ^ 2 := by simp
            calc
              K * _ ≤ K * ((s.card : ℝ) * (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h2 hK_nn
              _ = K * (s.card : ℝ) * (M : ℝ) ^ 2 := by ring
          _ = K * (s.card : ℝ) * (M : ℝ) ^ 2 := by simp
      have hterm_eq : ∀ n ∈ s,
          (∫ y, (∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
              ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law) =
            ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ := by
        intro n _
        have hsm_z : StronglyMeasurable (fun z => ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2) :=
          (((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).comp_measurable
            (zpowMap (sys.S i) n).measurable).norm.pow 2
        have h1 : Integrable (fun z => ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2) μ :=
          integrable_comp_mp (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n)
            (integrable_sq_norm ((Lp.memLp u).sub (huM_bd M).memLp_two))
        calc
          _ = ∫ x, (∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
                ∂(condDistrib id (W i).proj μ ((W i).proj x))) ∂μ :=
            integral_pullback (marginal_preserving lam i)
              (hsm_z.integral_kernel.comp_measurable (W i).measurable_proj)
          _ = ∫ w, (∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
                ∂(condDistrib id (W i).proj μ w)) ∂(μ.map (W i).proj) :=
            (integral_map (W i).measurable_proj.aemeasurable hsm_z.integral_kernel.aestronglyMeasurable).symm
          _ = ∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2 ∂μ :=
            (condDistrib_snd_props (W i).proj (W i).measurable_proj hsm_z h1).2.2
          _ = ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ :=
            integral_pullback (preserving_zpowMap (sys.S i) (sys.measurePreserving i) n)
              (((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).norm.pow 2)
      have hS_measure : lam.law.real S_set = μ.real ((W j).proj ⁻¹' E) := by
        unfold Measure.real
        have h1 : lam.law S_set = (lam.law.map (fun y : Fin k → X => y j)) ((W j).proj ⁻¹' E) :=
          (Measure.map_apply (measurable_pi_apply j) ((W j).measurable_proj hE)).symm
        rw [h1, lam.marginal j]
      calc
        _ ≤ ∫ y in S_set, ((1 + δ) * C + (1 + 1 / δ) * K *
              ∑ n ∈ s, ∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
                ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law :=
          integral_mono_ae hint_lhs_y
            ((integrable_const _).add (((integrable_finsetSum s hint_term).integrableOn).const_mul _))
            (ae_restrict_of_ae hfib_pt)
        _ = (1 + δ) * C * lam.law.real S_set + (1 + 1 / δ) * K *
              ∑ n ∈ s, ∫ y in S_set, (∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
                ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law := by
          rw [integral_add (integrable_const _) (((integrable_finsetSum s hint_term).integrableOn).const_mul _),
            setIntegral_const, smul_eq_mul, mul_comm (lam.law.real S_set),
            integral_const_mul, integral_finsetSum s (fun n hn => (hint_term n hn).integrableOn)]
        _ ≤ (1 + δ) * C * μ.real ((W j).proj ⁻¹' E) + (1 + 1 / δ) * K *
              ∑ n ∈ s, ∫ y, (∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
                ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law := by
          rw [hS_measure]
          have hsum_le :
              (∑ n ∈ s, ∫ y in S_set, (∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
                ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law) ≤
              ∑ n ∈ s, ∫ y, (∫ z, ‖u (zpowMap (sys.S i) n z) - uM M (zpowMap (sys.S i) n z)‖ ^ 2
                ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law :=
            Finset.sum_le_sum fun n hn =>
              setIntegral_le_integral (hint_term n hn)
                (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
          have hcoeff : 0 ≤ (1 + 1 / δ) * K := by positivity
          nlinarith
        _ = (1 + δ) * C * μ.real ((W j).proj ⁻¹' E) +
              (1 + 1 / δ) * (K * (s.card : ℝ)) * ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ := by
          rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
          ring
    have hR_tend : Tendsto (fun M : ℕ =>
        (1 + δ) * C * μ.real ((W j).proj ⁻¹' E) +
          (1 + 1 / δ) * (K * (s.card : ℝ)) * ∫ x, ‖u x - uM M x‖ ^ 2 ∂μ)
        atTop (𝓝 ((1 + δ) * C * μ.real ((W j).proj ⁻¹' E))) := by
      simpa using tendsto_const_nhds.add
        (huM_L2_zero.const_mul ((1 + 1 / δ) * (K * (s.card : ℝ))))
    exact le_of_tendsto_of_tendsto hL_tend hR_tend (Eventually.of_forall hM_bound)
  -- Let δ → 0+
  apply le_of_forall_pos_le_add
  intro ε hε
  by_cases h0 : C * μ.real ((W j).proj ⁻¹' E) = 0
  · have h1 := hbound_delta 1 zero_lt_one
    have h2 : (1 + 1) * C * μ.real ((W j).proj ⁻¹' E) = 0 := by
      rw [mul_assoc, h0, mul_zero]
    rw [h2] at h1
    rw [h0]
    linarith
  · have hpos : 0 < C * μ.real ((W j).proj ⁻¹' E) :=
      lt_of_le_of_ne (mul_nonneg hC ENNReal.toReal_nonneg) (Ne.symm h0)
    let δ := ε / (C * μ.real ((W j).proj ⁻¹' E))
    have h1 := hbound_delta δ (div_pos hε hpos)
    have h2 : (1 + δ) * C * μ.real ((W j).proj ⁻¹' E) =
        C * μ.real ((W j).proj ⁻¹' E) + ε := by
      dsimp [δ]
      have hne : C * μ.real ((W j).proj ⁻¹' E) ≠ 0 := hpos.ne'
      calc
        (1 + ε / (C * μ.real ((W j).proj ⁻¹' E))) * C * μ.real ((W j).proj ⁻¹' E) =
            (1 + ε / (C * μ.real ((W j).proj ⁻¹' E))) * (C * μ.real ((W j).proj ⁻¹' E)) := by ring
        _ = C * μ.real ((W j).proj ⁻¹' E) + ε / (C * μ.real ((W j).proj ⁻¹' E)) * (C * μ.real ((W j).proj ⁻¹' E)) := by ring
        _ = C * μ.real ((W j).proj ⁻¹' E) + ε := by rw [div_mul_cancel₀ ε hne]
    linarith

private lemma ball_of_set_bounds
    {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (hπ : Measurable π) (v : Lp ℂ 2 μ)
    (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ (s : Finset ℤ) (d : ℤ → ℂ) (E : Set Y), MeasurableSet E →
      (∫ x in π ⁻¹' E, ‖∑ n ∈ s, d n * v (zpowMap S n x)‖ ^ 2 ∂μ) ≤
        (b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2) * μ.real (π ⁻¹' E)) :
    v ∈ condBesselBall μ S π b := by
  classical
  have hsingle : ∀ (s : Finset ℤ) (d : ℤ → ℂ),
      ∀ᵐ w ∂(μ.map π),
        MemLp (fun x => ∑ n ∈ s, d n * v (zpowMap S n x)) 2 (condDistrib id π μ w) ∧
        (∫ x, ‖∑ n ∈ s, d n * v (zpowMap S n x)‖ ^ 2 ∂(condDistrib id π μ w)) ≤
          b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 := by
    intro s d
    let G : X → ℂ := fun x => ∑ n ∈ s, d n * v (zpowMap S n x)
    have hGm : StronglyMeasurable G :=
      stronglyMeasurable_finset_sum s _ fun n _ => stronglyMeasurable_const.mul
        ((Lp.stronglyMeasurable v).comp_measurable (zpowMap S n).measurable)
    have hG2 : MemLp G 2 μ :=
      memLp_finsetSum s fun n _ =>
        ((Lp.memLp v).comp_measurePreserving (preserving_zpowMap S hS n)).const_mul (d n)
    have hG2_norm : Integrable (fun x => ‖G x‖ ^ 2) μ := integrable_sq_norm hG2
    have hdist := compProd_map_condDistrib (μ := μ) hπ.aemeasurable aemeasurable_id
    have hmap : Measurable (fun x : X => (π x, id x)) := hπ.prodMk measurable_id
    have hprod_int : Integrable (fun p : Y × X => ‖G p.2‖ ^ 2) ((μ.map π) ⊗ₘ condDistrib id π μ) := by
      rw [hdist]
      exact (integrable_map_measure (g := fun p : Y × X => ‖G p.2‖ ^ 2)
        ((hGm.norm.pow 2).comp_measurable measurable_snd).aestronglyMeasurable hmap.aemeasurable).mpr
        hG2_norm
    have hcp := compProd_snd_props (hGm.norm.pow 2) hprod_int
    have hφ_int : Integrable (fun w => ∫ x, ‖G x‖ ^ 2 ∂(condDistrib id π μ w)) (μ.map π) := hcp.2
    have hmem_ae : ∀ᵐ w ∂(μ.map π), MemLp G 2 (condDistrib id π μ w) := by
      filter_upwards [hcp.1] with w hw
      exact memLp_two_of_sq_norm hGm.aestronglyMeasurable hw
    have hle_ae : ∀ᵐ w ∂(μ.map π),
        (∫ x, ‖G x‖ ^ 2 ∂(condDistrib id π μ w)) ≤ b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 := by
      apply ae_le_of_forall_setIntegral_le hφ_int (b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2)
      intro E hE
      let IE : Y × X → ℝ := fun p => E.indicator (fun _ => (1 : ℝ)) p.1 * ‖G p.2‖ ^ 2
      have hIEm : StronglyMeasurable IE :=
        ((stronglyMeasurable_const.indicator hE).comp_measurable measurable_fst).mul
          ((hGm.norm.pow 2).comp_measurable measurable_snd)
      have hIE_int : Integrable IE ((μ.map π) ⊗ₘ condDistrib id π μ) := by
        refine hprod_int.norm.mono' hIEm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        dsimp only [IE]
        by_cases hp : p.1 ∈ E <;> simp [hp]
      have heq : (∫ w in E, (∫ x, ‖G x‖ ^ 2 ∂(condDistrib id π μ w)) ∂(μ.map π)) =
          ∫ x in π ⁻¹' E, ‖G x‖ ^ 2 ∂μ := by
        calc
          _ = ∫ w, ∫ x, IE (w, x) ∂(condDistrib id π μ w) ∂(μ.map π) := by
            rw [← integral_indicator hE]
            apply integral_congr_ae
            filter_upwards with w
            dsimp [IE]
            rw [integral_const_mul]
            by_cases hw : w ∈ E <;> simp [hw]
          _ = ∫ p, IE p ∂((μ.map π) ⊗ₘ condDistrib id π μ) :=
            (Measure.integral_compProd hIE_int).symm
          _ = ∫ x in π ⁻¹' E, ‖G x‖ ^ 2 ∂μ := by
            rw [hdist, integral_map hmap.aemeasurable hIEm.aestronglyMeasurable,
              ← integral_indicator (hπ hE)]
            apply integral_congr_ae
            filter_upwards with x
            by_cases hx : π x ∈ E <;> simp [IE, hx]
      rw [heq]
      have hmE : (μ.map π).real E = μ.real (π ⁻¹' E) := by
        unfold Measure.real
        rw [Measure.map_apply hπ hE]
      rw [hmE]
      exact h s d E hE
    exact hmem_ae.and hle_ae
  -- Quantify over countable rational finite linear combinations
  let decodeS (L : List (ℤ × ℚ × ℚ)) : Finset ℤ := (L.map Prod.fst).toFinset
  let decodeD (L : List (ℤ × ℚ × ℚ)) (n : ℤ) : ℂ :=
    match L.find? (fun t => t.1 == n) with
    | some t => (t.2.1 : ℂ) + Complex.I * (t.2.2 : ℂ)
    | none => 0
  have hcount_L : ∀ᵐ w ∂(μ.map π), ∀ L : List (ℤ × ℚ × ℚ),
      MemLp (fun x => ∑ n ∈ decodeS L, decodeD L n * v (zpowMap S n x)) 2 (condDistrib id π μ w) ∧
      (∫ x, ‖∑ n ∈ decodeS L, decodeD L n * v (zpowMap S n x)‖ ^ 2 ∂(condDistrib id π μ w)) ≤
        b ^ 2 * ∑ n ∈ decodeS L, ‖decodeD L n‖ ^ 2 :=
    ae_all_iff.mpr fun L => hsingle (decodeS L) (decodeD L)
  have hcount_n : ∀ᵐ w ∂(μ.map π), ∀ n : ℤ,
      MemLp (fun x => v (zpowMap S n x)) 2 (condDistrib id π μ w) := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [hsingle {n} (fun _ => 1)] with w hw
    simpa using hw.1
  refine ⟨hb, Lp.memLp v, ?_⟩
  filter_upwards [hcount_L, hcount_n] with w hwL hwn
  intro s d
  have hmem : MemLp (fun x => ∑ n ∈ s, d n * v (zpowMap S n x)) 2 (condDistrib id π μ w) :=
    memLp_finsetSum s fun n _ => (hwn n).const_mul (d n)
  refine ⟨hmem, ?_⟩
  -- Approximate d on s by rational complex numbers
  let νw := condDistrib id π μ w
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ q : ℤ → ℂ, (∀ n ∈ s, ‖d n - q n‖ < ε) ∧
        (∫ x, ‖∑ n ∈ s, q n * v (zpowMap S n x)‖ ^ 2 ∂νw) ≤ b ^ 2 * ∑ n ∈ s, ‖q n‖ ^ 2 := by
    intro ε hε
    have hex_q : ∀ n : ℤ, ∃ p : ℚ × ℚ, ‖d n - ((p.1 : ℂ) + Complex.I * (p.2 : ℂ))‖ < ε := by
      intro n
      obtain ⟨r1, hr1_lt, hr1_gt⟩ := exists_rat_btwn (sub_lt_self (d n).re (by positivity : (0 : ℝ) < ε / 2))
      obtain ⟨r2, hr2_lt, hr2_gt⟩ := exists_rat_btwn (sub_lt_self (d n).im (by positivity : (0 : ℝ) < ε / 2))
      refine ⟨(r1, r2), ?_⟩
      have hre : |(d n).re - (r1 : ℝ)| < ε / 2 := by rw [abs_lt]; constructor <;> linarith
      have him : |(d n).im - (r2 : ℝ)| < ε / 2 := by rw [abs_lt]; constructor <;> linarith
      have hsub : d n - ((r1 : ℂ) + Complex.I * (r2 : ℂ)) =
          (((d n).re - (r1 : ℝ) : ℝ) : ℂ) + Complex.I * (((d n).im - (r2 : ℝ) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub]
      calc
        ‖(((d n).re - (r1 : ℝ) : ℝ) : ℂ) + Complex.I * (((d n).im - (r2 : ℝ) : ℝ) : ℂ)‖ ≤
            ‖(((d n).re - (r1 : ℝ) : ℝ) : ℂ)‖ + ‖Complex.I * (((d n).im - (r2 : ℝ) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
        _ = |(d n).re - (r1 : ℝ)| + |(d n).im - (r2 : ℝ)| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
        _ < ε / 2 + ε / 2 := add_lt_add hre him
        _ = ε := add_halves ε
    choose pq hpq using hex_q
    let L : List (ℤ × ℚ × ℚ) := s.toList.map fun n => (n, pq n)
    have hS_eq : decodeS L = s := by
      ext n
      simp [decodeS, L]
    have hD_eq : ∀ n ∈ s, decodeD L n = ((pq n).1 : ℂ) + Complex.I * ((pq n).2 : ℂ) := by
      intro n hn
      have hmemL : (n, pq n) ∈ L := List.mem_map.mpr ⟨n, Finset.mem_toList.mpr hn, rfl⟩
      have hfind : ∃ t, L.find? (fun t => t.1 == n) = some t := by
        cases h : L.find? (fun t => t.1 == n) with
        | none =>
          exfalso
          have := List.find?_eq_none.mp h (n, pq n) hmemL
          simp at this
        | some t => exact ⟨t, rfl⟩
      obtain ⟨t, ht⟩ := hfind
      have ht_mem := List.mem_of_find?_eq_some ht
      have ht_eq : t.1 = n := by simpa using List.find?_some ht
      obtain ⟨m, _, hmt⟩ := List.mem_map.mp ht_mem
      have hm_eq : m = n := by
        have := congrArg Prod.fst hmt
        dsimp at this
        exact this.trans ht_eq
      subst hm_eq
      rw [← hmt] at ht
      simp [decodeD, ht]
    refine ⟨decodeD L, fun n hn => by rw [hD_eq n hn]; exact hpq n, ?_⟩
    simpa [hS_eq, νw] using (hwL L).2
  -- Pass ε → 0+ via L² norm continuity
  let V (c : ℤ → ℂ) : Lp ℂ 2 νw :=
    (memLp_finsetSum s fun n _ => (hwn n).const_mul (c n)).toLp
      (fun x => ∑ n ∈ s, c n * v (zpowMap S n x))
  have hV_norm : ∀ c : ℤ → ℂ, ‖V c‖ ^ 2 = ∫ x, ‖∑ n ∈ s, c n * v (zpowMap S n x)‖ ^ 2 ∂νw := by
    intro c
    have h1 : (inner ℂ (V c) (V c)).re = ‖V c‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using inner_self_eq_norm_sq (𝕜 := ℂ) (V c)
    rw [← h1, inner_integral]
    have hcoe := (memLp_finsetSum s fun n _ => (hwn n).const_mul (c n)).coeFn_toLp
    have h2 : (∫ x, conj ((V c) x) * (V c) x ∂νw) =
        ((∫ x, ‖∑ n ∈ s, c n * v (zpowMap S n x)‖ ^ 2 ∂νw : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [hcoe] with x hx
      rw [hx, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h2, Complex.ofReal_re]
  let M : ℝ := ∑ n ∈ s, ‖(hwn n).toLp (fun x => v (zpowMap S n x))‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hV_diff : ∀ c : ℤ → ℂ, ‖V d - V c‖ ≤ (∑ n ∈ s, ‖d n - c n‖ * ‖(hwn n).toLp (fun x => v (zpowMap S n x))‖) := by
    intro c
    have heq : V d - V c = ∑ n ∈ s, (d n - c n) • (hwn n).toLp (fun x => v (zpowMap S n x)) := by
      apply Lp.ext
      have hsum_ae : ((∑ n ∈ s, (d n - c n) • (hwn n).toLp (fun x => v (zpowMap S n x)) : Lp ℂ 2 νw) : X → ℂ) =ᵐ[νw]
          fun x => ∑ n ∈ s, (d n - c n) * v (zpowMap S n x) := by
        have h1 : ∀ t : Finset ℤ,
            ((∑ n ∈ t, (d n - c n) • (hwn n).toLp (fun x => v (zpowMap S n x)) : Lp ℂ 2 νw) : X → ℂ) =ᵐ[νw]
              fun x => ∑ n ∈ t, (d n - c n) * v (zpowMap S n x) := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact (Lp.coeFn_zero ℂ 2 νw).trans (Eventually.of_forall fun _ => rfl)
          | @insert a t ha ih =>
            simp only [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add
                ((d a - c a) • (hwn a).toLp (fun x => v (zpowMap S a x)))
                (∑ n ∈ t, (d n - c n) • (hwn n).toLp (fun x => v (zpowMap S n x))),
              Lp.coeFn_smul (d a - c a) ((hwn a).toLp (fun x => v (zpowMap S a x))),
              (hwn a).coeFn_toLp, ih]
              with x hadd hsmul hae hih
            rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hae, hih]
        exact h1 s
      filter_upwards [Lp.coeFn_sub (V d) (V c),
        (memLp_finsetSum s fun n _ => (hwn n).const_mul (d n)).coeFn_toLp,
        (memLp_finsetSum s fun n _ => (hwn n).const_mul (c n)).coeFn_toLp,
        hsum_ae] with x hsub hd' hc' hs'
      rw [hsub, Pi.sub_apply, hd', hc', hs', ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      ring
    rw [heq]
    exact (norm_sum_le s _).trans (Finset.sum_le_sum fun n _ => by rw [norm_smul])
  rw [← hV_norm d]
  have hgoal_sqrt : ‖V d‖ ≤ b * Real.sqrt (∑ n ∈ s, ‖d n‖ ^ 2) := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let R := Real.sqrt (∑ n ∈ s, ‖d n‖ ^ 2)
    have hε_pos : 0 < δ / (M + b * Real.sqrt (s.card : ℝ) + 1) :=
      div_pos hδ (by positivity)
    obtain ⟨q, hq_close, hq_bd⟩ := happrox _ hε_pos
    have hVq : ‖V q‖ ≤ b * Real.sqrt (∑ n ∈ s, ‖q n‖ ^ 2) := by
      have h1 : ‖V q‖ ^ 2 ≤ (b * Real.sqrt (∑ n ∈ s, ‖q n‖ ^ 2)) ^ 2 := by
        rw [hV_norm q, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hq_bd
      nlinarith [norm_nonneg (V q), mul_nonneg hb (Real.sqrt_nonneg (∑ n ∈ s, ‖q n‖ ^ 2))]
    have hV_step : ‖V d - V q‖ ≤ (δ / (M + b * Real.sqrt (s.card : ℝ) + 1)) * M := by
      refine (hV_diff q).trans ?_
      calc
        _ ≤ ∑ n ∈ s, (δ / (M + b * Real.sqrt (s.card : ℝ) + 1)) * ‖(hwn n).toLp (fun x => v (zpowMap S n x))‖ :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hq_close n hn).le (norm_nonneg _)
        _ = (δ / (M + b * Real.sqrt (s.card : ℝ) + 1)) * M := by rw [← Finset.mul_sum]
    have hq_sqrt : Real.sqrt (∑ n ∈ s, ‖q n‖ ^ 2) ≤
        Real.sqrt (∑ n ∈ s, ‖d n‖ ^ 2) + (δ / (M + b * Real.sqrt (s.card : ℝ) + 1)) * Real.sqrt (s.card : ℝ) := by
      let u1 : EuclideanSpace ℂ s := WithLp.toLp 2 (fun n : s => d n.1)
      let u2 : EuclideanSpace ℂ s := WithLp.toLp 2 (fun n : s => q n.1)
      have hnorm1 : ‖u1‖ = Real.sqrt (∑ n ∈ s, ‖d n‖ ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        simpa [u1] using (Finset.sum_coe_sort s (fun n => ‖d n‖ ^ 2))
      have hnorm2 : ‖u2‖ = Real.sqrt (∑ n ∈ s, ‖q n‖ ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        simpa [u2] using (Finset.sum_coe_sort s (fun n => ‖q n‖ ^ 2))
      have hdiff_u : ‖u2 - u1‖ ≤ (δ / (M + b * Real.sqrt (s.card : ℝ) + 1)) * Real.sqrt (s.card : ℝ) := by
        have hsq : ‖u2 - u1‖ ^ 2 ≤ ((δ / (M + b * Real.sqrt (s.card : ℝ) + 1)) * Real.sqrt (s.card : ℝ)) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          calc
            _ = ∑ n ∈ s, ‖q n - d n‖ ^ 2 := by
              simpa [u1, u2] using (Finset.sum_coe_sort s (fun n => ‖q n - d n‖ ^ 2))
            _ ≤ ∑ _n ∈ s, (δ / (M + b * Real.sqrt (s.card : ℝ) + 1)) ^ 2 := by
              apply Finset.sum_le_sum
              intro n hn
              rw [norm_sub_rev]
              exact pow_le_pow_left₀ (norm_nonneg _) (hq_close n hn).le 2
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        nlinarith [norm_nonneg (u2 - u1), mul_nonneg hε_pos.le (Real.sqrt_nonneg (s.card : ℝ))]
      rw [← hnorm1, ← hnorm2]
      calc
        ‖u2‖ = ‖u1 + (u2 - u1)‖ := by abel_nf
        _ ≤ ‖u1‖ + ‖u2 - u1‖ := norm_add_le _ _
        _ ≤ ‖u1‖ + _ := by linarith
    have htri : ‖V d‖ ≤ ‖V q‖ + ‖V d - V q‖ := by
      calc
        ‖V d‖ = ‖V q + (V d - V q)‖ := by abel_nf
        _ ≤ ‖V q‖ + ‖V d - V q‖ := norm_add_le _ _
    have hcombine : (δ / (M + b * Real.sqrt (s.card : ℝ) + 1)) * (M + b * Real.sqrt (s.card : ℝ)) ≤ δ := by
      have hden : 0 < M + b * Real.sqrt (s.card : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
    have hbq := mul_le_mul_of_nonneg_left hq_sqrt hb
    nlinarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hgoal_sqrt 2
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  exact hsq

private lemma transfer_ball
    (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    (b : ℝ) (u : Lp ℂ 2 μ)
    (hu : u ∈ condBesselBall μ (sys.S i) (W i).proj b) :
    ∃ v : Lp ℂ 2 μ, (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u ∧
      v ∈ condBesselBall μ (sys.S j) (W j).proj b := by
  obtain ⟨v, hv, _, hj⟩ := transfer_representation lam i j hij a ha ha1 u
  refine ⟨v, hv, ball_of_set_bounds (sys.S j) (sys.measurePreserving j)
    (W j).proj (W j).measurable_proj v b hu.1 ?_⟩
  intro s d E hE
  apply (hj s d _ (hE.preimage (W j).measurable_proj)).trans
  exact wordSum_set_bound lam hij ha ha1 u s d E hE _
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (wordSum_fiber_bound lam ha1 hu s d)

private lemma transfer_centered
    (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    (u : Lp ℂ 2 μ)
    (hu : μ[(u : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) :
    μ[transferOp lam i j a u | (W j).sigmaAlgebra.ms] =ᵐ[μ] 0 := by
  obtain ⟨v, hv, hpair, _⟩ := transfer_representation lam i j hij a ha ha1 u
  refine (condExp_congr_ae hv.symm).trans ?_
  apply centered_of_setIntegral_zero (W j).sigmaAlgebra ((Lp.memLp v).integrable one_le_two)
  rintro _ ⟨E, hE, rfl⟩
  let h_ind : X → ℂ := ((W j).proj ⁻¹' E).indicator (fun _ => (1 : ℂ))
  have hh_m : Measurable h_ind := measurable_const.indicator ((W j).measurable_proj hE)
  have hh_2 : MemLp h_ind 2 μ :=
    MemLp.of_bound hh_m.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      by_cases hx : (W j).proj x ∈ E <;> simp [h_ind, hx])
  have h1 : (∫ x in (W j).proj ⁻¹' E, v x ∂μ) = pairing lam i j a u h_ind := by
    rw [← hpair h_ind hh_m hh_2, ← integral_indicator ((W j).measurable_proj hE)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : (W j).proj x ∈ E <;> simp [h_ind, hx]
  rw [h1]
  unfold pairing
  -- Truncate u to uM and pass M → ∞
  let uM : ℕ → X → ℂ := fun M => {x : X | ‖u x‖ ≤ (M : ℝ)}.indicator u
  have huM_bd : ∀ M : ℕ, IsBoundedMeasurable (uM M) := fun M => by
    have hsm : MeasurableSet {x : X | ‖u x‖ ≤ (M : ℝ)} :=
      measurableSet_le (Lp.stronglyMeasurable u).measurable.norm measurable_const
    refine ⟨(Lp.stronglyMeasurable u).measurable.indicator hsm, (M : ℝ), fun x => ?_⟩
    by_cases hx : ‖u x‖ ≤ (M : ℝ)
    · simp [uM, hx]
    · simp [uM, hx]
  have huM_L1_zero : Tendsto (fun M : ℕ => ∫ x, ‖u x - uM M x‖ ∂μ) atTop (𝓝 0) := by
    have hdom : Integrable (fun x => ‖u x‖) μ := ((Lp.memLp u).integrable one_le_two).norm
    have hlim : Tendsto (fun M : ℕ => ∫ x, ‖u x - uM M x‖ ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖)
        (fun M => ((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).norm.aestronglyMeasurable)
        hdom ?_ ?_
      · intro M
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        by_cases hx : ‖u x‖ ≤ (M : ℝ) <;> simp [uM, hx]
      · filter_upwards with x
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖u x‖)] with M hM
        have hx : ‖u x‖ ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
        simp [uM, hx]
    simpa using hlim
  have hfib_zero : ∀ᵐ x ∂μ, (∫ z, u z ∂((W i).fiberLaw ((W i).proj x))) = 0 := by
    have hce := condExp_eq_fiber_integral (W i).proj (W i).measurable_proj
      (Lp.stronglyMeasurable u) ((Lp.memLp u).integrable one_le_two)
    exact hce.symm.trans hu
  have hfib_zero_lam : ∀ᵐ y : Fin k → X ∂lam.law,
      (∫ z, u z ∂((W i).fiberLaw ((W i).proj (y i)))) = 0 :=
    (marginal_preserving lam i).quasiMeasurePreserving.ae hfib_zero
  let hE_base : (∀ ℓ : Fin k, (W ℓ).Y) → ℂ := fun w => E.indicator (fun _ => (1 : ℂ)) (w j)
  have hhE_m : Measurable hE_base := (measurable_const.indicator hE).comp (measurable_pi_apply j)
  have hhE_b : ∃ C : ℝ, ∀ w, ‖hE_base w‖ ≤ C :=
    ⟨1, fun w => by dsimp [hE_base]; by_cases hw : w j ∈ E <;> simp [hw]⟩
  have hbound : ∀ M : ℕ,
      ‖∫ y, h_ind (y j) * (u (y i) * otherProduct i j a y) ∂lam.law‖ ≤
        2 * ∫ x, ‖u x - uM M x‖ ∂μ := by
    intro M
    have hM_avg : (∫ y, h_ind (y j) * (uM M (y i) * otherProduct i j a y) ∂lam.law) =
        ∫ y, h_ind (y j) * ((∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) *
          otherProduct i j a y) ∂lam.law := by
      have h0 := fiber_i_average_eq lam hij (huM_bd M) ha hhE_m hhE_b
      convert h0 using 2 <;>
        · funext y
          dsimp only [h_ind, hE_base, otherProduct]
          by_cases hy : (W j).proj (y j) ∈ E <;> simp [hy]
    have hpart1 : ‖(∫ y, h_ind (y j) * (u (y i) * otherProduct i j a y) ∂lam.law) -
        (∫ y, h_ind (y j) * (uM M (y i) * otherProduct i j a y) ∂lam.law)‖ ≤
        ∫ x, ‖u x - uM M x‖ ∂μ := by
      have hi1 : Integrable (fun y => h_ind (y j) * (u (y i) * otherProduct i j a y)) lam.law := by
        refine (integrable_comp_mp (marginal_preserving lam i) ((Lp.memLp u).integrable one_le_two)).norm.mono'
          ?_ (Eventually.of_forall fun y => ?_)
        · exact ((hh_m.comp (measurable_pi_apply j)).stronglyMeasurable.mul
            (((Lp.stronglyMeasurable u).comp_measurable (measurable_pi_apply i)).mul
              (otherProduct_measurable ha).stronglyMeasurable)).aestronglyMeasurable
        · rw [norm_mul, norm_mul]
          have h1' : ‖h_ind (y j)‖ ≤ 1 := by
            by_cases hx : (W j).proj (y j) ∈ E <;> simp [h_ind, hx]
          have h2' : ‖u (y i)‖ * ‖otherProduct i j a y‖ ≤ ‖u (y i)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 y)
          exact (mul_le_mul h1' h2' (by positivity) zero_le_one).trans_eq (one_mul _)
      have hi2 : Integrable (fun y => h_ind (y j) * (uM M (y i) * otherProduct i j a y)) lam.law := by
        refine (integrable_comp_mp (marginal_preserving lam i) ((huM_bd M).integrable (μ := μ))).norm.mono'
          ?_ (Eventually.of_forall fun y => ?_)
        · exact ((hh_m.comp (measurable_pi_apply j)).stronglyMeasurable.mul
            (((huM_bd M).1.stronglyMeasurable.comp_measurable (measurable_pi_apply i)).mul
              (otherProduct_measurable ha).stronglyMeasurable)).aestronglyMeasurable
        · rw [norm_mul, norm_mul]
          have h1' : ‖h_ind (y j)‖ ≤ 1 := by
            by_cases hx : (W j).proj (y j) ∈ E <;> simp [h_ind, hx]
          have h2' : ‖uM M (y i)‖ * ‖otherProduct i j a y‖ ≤ ‖uM M (y i)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 y)
          exact (mul_le_mul h1' h2' (by positivity) zero_le_one).trans_eq (one_mul _)
      rw [← integral_sub hi1 hi2]
      calc
        _ ≤ ∫ y, ‖h_ind (y j) * (u (y i) * otherProduct i j a y) -
            h_ind (y j) * (uM M (y i) * otherProduct i j a y)‖ ∂lam.law :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ y, ‖u (y i) - uM M (y i)‖ ∂lam.law := by
          apply integral_mono (hi1.sub hi2).norm
            (integrable_comp_mp (marginal_preserving lam i)
              (((Lp.memLp u).integrable one_le_two).sub ((huM_bd M).integrable (μ := μ))).norm)
          intro y
          dsimp only [Pi.sub_apply]
          have hfac : h_ind (y j) * (u (y i) * otherProduct i j a y) -
              h_ind (y j) * (uM M (y i) * otherProduct i j a y) =
              h_ind (y j) * ((u (y i) - uM M (y i)) * otherProduct i j a y) := by ring
          rw [hfac, norm_mul, norm_mul]
          have h1' : ‖h_ind (y j)‖ ≤ 1 := by
            by_cases hx : (W j).proj (y j) ∈ E <;> simp [h_ind, hx]
          have h2' : ‖u (y i) - uM M (y i)‖ * ‖otherProduct i j a y‖ ≤ ‖u (y i) - uM M (y i)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 y)
          exact (mul_le_mul h1' h2' (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = ∫ x, ‖u x - uM M x‖ ∂μ :=
          integral_pullback (marginal_preserving lam i)
            ((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).norm
    have hpart2 : ‖∫ y, h_ind (y j) * ((∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) *
        otherProduct i j a y) ∂lam.law‖ ≤ ∫ x, ‖u x - uM M x‖ ∂μ := by
      have hfib_int_u : ∀ᵐ y : Fin k → X ∂lam.law,
          Integrable u ((W i).fiberLaw ((W i).proj (y i))) :=
        (marginal_preserving lam i).quasiMeasurePreserving.ae
          (ae_of_ae_map (W i).measurable_proj.aemeasurable
            (condDistrib_snd_props (W i).proj (W i).measurable_proj
              (Lp.stronglyMeasurable u) ((Lp.memLp u).integrable one_le_two)).1)
      have hsm_d : StronglyMeasurable (fun z => ‖u z - uM M z‖) :=
        ((Lp.stronglyMeasurable u).sub (huM_bd M).1.stronglyMeasurable).norm
      have hint_d : Integrable (fun z => ‖u z - uM M z‖) μ :=
        (((Lp.memLp u).integrable one_le_two).sub ((huM_bd M).integrable (μ := μ))).norm
      have hcp_d := condDistrib_snd_props (W i).proj (W i).measurable_proj hsm_d hint_d
      have hker_diff_int : Integrable (fun y : Fin k → X =>
          ∫ z, ‖u z - uM M z‖ ∂((W i).fiberLaw ((W i).proj (y i)))) lam.law := by
        have hX := (integrable_map_measure (g := fun w : (W i).Y =>
            ∫ z, ‖u z - uM M z‖ ∂(condDistrib id (W i).proj μ w))
          hsm_d.integral_kernel.aestronglyMeasurable (W i).measurable_proj.aemeasurable).mp hcp_d.2.1
        exact integrable_comp_mp (marginal_preserving lam i) hX
      have hker_diff_eq : (∫ y, (∫ z, ‖u z - uM M z‖ ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law) =
          ∫ x, ‖u x - uM M x‖ ∂μ := by
        calc
          _ = ∫ x, (∫ z, ‖u z - uM M z‖ ∂(condDistrib id (W i).proj μ ((W i).proj x))) ∂μ :=
            integral_pullback (marginal_preserving lam i)
              (hsm_d.integral_kernel.comp_measurable (W i).measurable_proj)
          _ = ∫ w, (∫ z, ‖u z - uM M z‖ ∂(condDistrib id (W i).proj μ w)) ∂(μ.map (W i).proj) :=
            (integral_map (W i).measurable_proj.aemeasurable hsm_d.integral_kernel.aestronglyMeasurable).symm
          _ = ∫ x, ‖u x - uM M x‖ ∂μ := hcp_d.2.2
      have h_int_body : Integrable (fun y =>
          h_ind (y j) * ((∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) *
            otherProduct i j a y)) lam.law := by
        have hsm : StronglyMeasurable (fun y : Fin k → X =>
            h_ind (y j) * ((∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) *
              otherProduct i j a y)) :=
          (hh_m.comp (measurable_pi_apply j)).stronglyMeasurable.mul
            (((huM_bd M).1.stronglyMeasurable.integral_kernel.comp_measurable
              ((W i).measurable_proj.comp (measurable_pi_apply i))).mul
              (otherProduct_measurable ha).stronglyMeasurable)
        refine (integrable_const (M : ℝ)).mono' hsm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        rw [norm_mul, norm_mul]
        have h1' : ‖h_ind (y j)‖ ≤ 1 := by
          by_cases hx : (W j).proj (y j) ∈ E <;> simp [h_ind, hx]
        have h2' : ‖∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))‖ ≤ (M : ℝ) := by
          dsimp only [DirectionalFactor.fiberLaw]
          calc
            _ ≤ ∫ z, ‖uM M z‖ ∂(condDistrib id (W i).proj μ ((W i).proj (y i))) :=
              norm_integral_le_integral_norm _
            _ ≤ ∫ _ : X, (M : ℝ) ∂(condDistrib id (W i).proj μ ((W i).proj (y i))) :=
              integral_mono (huM_bd M).integrable.norm (integrable_const _) (fun z => by
                by_cases hx : ‖u z‖ ≤ (M : ℝ)
                · simp [uM, hx]
                · simp [uM, hx])
            _ = (M : ℝ) := by simp
        have h3' : ‖(∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i))))‖ * ‖otherProduct i j a y‖ ≤ (M : ℝ) :=
          (mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 y)).trans h2'
        exact (mul_le_mul h1' h3' (by positivity) zero_le_one).trans_eq (one_mul _)
      calc
        _ ≤ ∫ y, ‖h_ind (y j) * ((∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) *
            otherProduct i j a y)‖ ∂lam.law := norm_integral_le_integral_norm _
        _ ≤ ∫ y, (∫ z, ‖u z - uM M z‖ ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law := by
          apply integral_mono_ae h_int_body.norm hker_diff_int
          filter_upwards [hfib_zero_lam, hfib_int_u] with y hy0 hyi
          rw [norm_mul, norm_mul]
          have h1' : ‖h_ind (y j)‖ ≤ 1 := by
            by_cases hx : (W j).proj (y j) ∈ E <;> simp [h_ind, hx]
          have hsub_fib : ‖∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))‖ ≤
              ∫ z, ‖u z - uM M z‖ ∂((W i).fiberLaw ((W i).proj (y i))) := by
            have heq : (∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) =
                -(∫ z, (u z - uM M z) ∂((W i).fiberLaw ((W i).proj (y i)))) := by
              have hM_i : Integrable (uM M) ((W i).fiberLaw ((W i).proj (y i))) := by
                dsimp only [DirectionalFactor.fiberLaw]
                exact (huM_bd M).integrable
              rw [integral_sub hyi hM_i, hy0, zero_sub, neg_neg]
            rw [heq, norm_neg]
            exact norm_integral_le_integral_norm _
          have h3' : ‖(∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i))))‖ * ‖otherProduct i j a y‖ ≤
              ∫ z, ‖u z - uM M z‖ ∂((W i).fiberLaw ((W i).proj (y i))) :=
            (mul_le_of_le_one_right (norm_nonneg _) (otherProduct_bound ha1 y)).trans hsub_fib
          exact (mul_le_mul h1' h3' (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = ∫ x, ‖u x - uM M x‖ ∂μ := hker_diff_eq
    calc
      ‖∫ y, h_ind (y j) * (u (y i) * otherProduct i j a y) ∂lam.law‖ =
          ‖((∫ y, h_ind (y j) * (u (y i) * otherProduct i j a y) ∂lam.law) -
              (∫ y, h_ind (y j) * (uM M (y i) * otherProduct i j a y) ∂lam.law)) +
            (∫ y, h_ind (y j) * ((∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) *
              otherProduct i j a y) ∂lam.law)‖ := by rw [← hM_avg, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hnorm0 : ‖∫ y, h_ind (y j) * (u (y i) * otherProduct i j a y) ∂lam.law‖ ≤ 0 :=
    ge_of_tendsto (by simpa using huM_L1_zero.const_mul 2) (Eventually.of_forall hbound)
  exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _))

private lemma transfer_unit_bound
    (hk : 3 ≤ k) (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    (u : Lp ℂ 2 μ)
    (hu : ∀ᵐ w ∂(W i).baseLaw, (∫ x : X, ‖u x‖ ^ 2 ∂((W i).fiberLaw w)) ≤ 1) :
    ∀ᵐ x ∂μ, ‖transferOp lam i j a u x‖ ≤ 1 := by
  classical
  obtain ⟨v, hv, _, hj⟩ := transfer_representation lam i j hij a ha ha1 u
  have hv_le : ∀ᵐ x ∂μ, ‖v x‖ ^ 2 ≤ 1 := by
    have hv2_int : Integrable (fun x => ‖v x‖ ^ 2) μ := integrable_sq_norm (Lp.memLp v)
    apply ae_le_of_forall_setIntegral_le hv2_int 1
    intro E hE
    rw [one_mul]
    have h1 := hj {0} (fun _ => 1) E hE
    simp only [Finset.sum_singleton, one_mul, zpowMap_zero_apply] at h1
    have h2 : (∫ y in {y : Fin k → X | y j ∈ E}, ‖wordSum sys i j a u {0} (fun _ => 1) y‖ ^ 2 ∂lam.law) ≤
        ∫ y in {y : Fin k → X | y j ∈ E}, ‖u (y i)‖ ^ 2 ∂lam.law := by
      have hu_pull_int : Integrable (fun y : Fin k → X => ‖u (y i)‖ ^ 2) lam.law :=
        integrable_comp_mp (marginal_preserving lam i) (integrable_sq_norm (Lp.memLp u))
      have hws_int : Integrable (fun y : Fin k → X => ‖wordSum sys i j a u {0} (fun _ => 1) y‖ ^ 2) lam.law := by
        refine hu_pull_int.mono' ?_ (Eventually.of_forall fun y => ?_)
        · have hsm : StronglyMeasurable (fun y : Fin k → X => wordSum sys i j a u {0} (fun _ => 1) y) := by
            simp only [wordSum, wordSumFun, Finset.sum_singleton, one_mul, zpowMap_zero_apply]
            exact ((Lp.stronglyMeasurable u).comp_measurable (measurable_pi_apply i)).mul
              ((otherProduct_measurable ha).comp (preserving_shiftArray lam 0).measurable).stronglyMeasurable
          exact (hsm.norm.pow 2).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          simp only [wordSum, wordSumFun, Finset.sum_singleton, one_mul, zpowMap_zero_apply, norm_mul, mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _)
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) (otherProduct_bound ha1 _) 2)
      apply integral_mono hws_int.integrableOn hu_pull_int.integrableOn
      intro y
      simp only [wordSum, wordSumFun, Finset.sum_singleton, one_mul, zpowMap_zero_apply, norm_mul, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (by simpa using pow_le_pow_left₀ (norm_nonneg _) (otherProduct_bound ha1 _) 2)
    -- Now use {i, j} ≠ univ (since k ≥ 3) and proper_subset_fiber_law on {i, j} and {j}
    have hij_ne : ({i, j} : Finset (Fin k)) ≠ Finset.univ := by
      intro he
      have hcard : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
      rw [he, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hj_ne : ({j} : Finset (Fin k)) ≠ Finset.univ := by
      intro he
      have hcard : ({j} : Finset (Fin k)).card = 1 := Finset.card_singleton j
      rw [he, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    let uM : ℕ → X → ℝ := fun M x => min (‖u x‖ ^ 2) (M : ℝ)
    have huM_m : ∀ M : ℕ, Measurable (uM M) := fun M =>
      ((Lp.stronglyMeasurable u).measurable.norm.pow_const 2).min measurable_const
    have huM_le : ∀ M x, uM M x ≤ ‖u x‖ ^ 2 := fun M x => min_le_left _ _
    have huM_nn : ∀ M x, 0 ≤ uM M x := fun M x => le_min (sq_nonneg _) (Nat.cast_nonneg _)
    have huM_bd : ∀ M : ℕ, IsBoundedMeasurable (fun x => (uM M x : ℂ)) := fun M =>
      ⟨Complex.continuous_ofReal.measurable.comp (huM_m M), (M : ℝ), fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (huM_nn M x)]
        exact min_le_right _ _⟩
    have hE_ind : IsBoundedMeasurable (E.indicator (fun _ => (1 : ℂ))) :=
      ⟨measurable_const.indicator hE, 1, fun x => by by_cases hx : x ∈ E <;> simp [hx]⟩
    have hM_bound : ∀ M : ℕ,
        (∫ y in {y : Fin k → X | y j ∈ E}, uM M (y i) ∂lam.law) ≤ μ.real E := by
      intro M
      let g : Fin k → X → ℂ := fun ℓ =>
        if ℓ = i then (fun x => (uM M x : ℂ)) else E.indicator (fun _ => (1 : ℂ))
      have hg : ∀ ℓ, IsBoundedMeasurable (g ℓ) := fun ℓ => by
        by_cases hℓ : ℓ = i <;> simp [g, hℓ, huM_bd M, hE_ind]
      let e : (W i).Y → ℂ := fun w => ∫ z, (uM M z : ℂ) ∂((W i).fiberLaw w)
      have he_m : Measurable e := (huM_bd M).1.stronglyMeasurable.integral_kernel.measurable
      have he_b : ∃ C : ℝ, ∀ w, ‖e w‖ ≤ C := ⟨(M : ℝ), fun w => by
        dsimp only [e, DirectionalFactor.fiberLaw]
        calc
          _ ≤ ∫ z, ‖(uM M z : ℂ)‖ ∂(condDistrib id (W i).proj μ w) := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X, (M : ℝ) ∂(condDistrib id (W i).proj μ w) :=
            integral_mono (huM_bd M).integrable.norm (integrable_const _) (fun z => by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (huM_nn M z)]
              exact min_le_right _ _)
          _ = (M : ℝ) := by simp⟩
      have hC_eq :
          ((∫ y in {y : Fin k → X | y j ∈ E}, uM M (y i) ∂lam.law : ℝ) : ℂ) =
          ((∫ y in {y : Fin k → X | y j ∈ E},
              (∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law : ℝ) : ℂ) := by
        have hEj_set : MeasurableSet {y : Fin k → X | y j ∈ E} := (measurable_pi_apply j) hE
        rw [← integral_complex_ofReal, ← integral_complex_ofReal,
          ← integral_indicator hEj_set, ← integral_indicator hEj_set]
        have h1' := lam.proper_subset_fiber_law {i, j} hij_ne g (fun ℓ _ => hg ℓ)
          (fun _ => (1 : ℂ)) measurable_const ⟨1, fun _ => by simp⟩
        have h2' := lam.proper_subset_fiber_law {j} hj_ne g (fun ℓ _ => hg ℓ)
          (fun w => e (w i)) (he_m.comp (measurable_pi_apply i))
          (let ⟨C, hC⟩ := he_b; ⟨C, fun w => hC (w i)⟩)
        have hL : (∫ y, {y : Fin k → X | y j ∈ E}.indicator (fun y => (uM M (y i) : ℂ)) y ∂lam.law) =
            ∫ y, (1 : ℂ) * ∏ ℓ ∈ ({i, j} : Finset (Fin k)), g ℓ (y ℓ) ∂lam.law := by
          apply integral_congr_ae
          filter_upwards with y
          rw [one_mul, Finset.prod_pair hij]
          by_cases hy : y j ∈ E <;> simp [g, hij.symm, hy]
        have hR : (∫ y, {y : Fin k → X | y j ∈ E}.indicator
              (fun y => ((∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i))) : ℝ) : ℂ)) y ∂lam.law) =
            ∫ y, e ((W i).proj (y i)) * ∏ ℓ ∈ ({j} : Finset (Fin k)), g ℓ (y ℓ) ∂lam.law := by
          apply integral_congr_ae
          filter_upwards with y
          rw [Finset.prod_singleton]
          have he_real : ((∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i))) : ℝ) : ℂ) =
              e ((W i).proj (y i)) := by
            dsimp only [e]; rw [← integral_complex_ofReal]
          by_cases hy : y j ∈ E <;> simp [g, hij.symm, hy, he_real]
        dsimp only at h2'
        rw [hL, hR, h1', h2']
        apply integral_congr_ae
        filter_upwards with y
        rw [one_mul, Finset.prod_pair hij, Finset.prod_singleton]
        simp [g, hij.symm, e]
      have hR_eq : (∫ y in {y : Fin k → X | y j ∈ E}, uM M (y i) ∂lam.law) =
          ∫ y in {y : Fin k → X | y j ∈ E},
            (∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) ∂lam.law := by
        exact_mod_cast hC_eq
      rw [hR_eq]
      have hfib_le1 : ∀ᵐ y : Fin k → X ∂lam.law,
          (∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) ≤ 1 := by
        have hpull := (marginal_preserving lam i).quasiMeasurePreserving.ae
          (ae_of_ae_map (W i).measurable_proj.aemeasurable hu)
        have hfib_u2 : ∀ᵐ y : Fin k → X ∂lam.law,
            Integrable (fun z => ‖u z‖ ^ 2) ((W i).fiberLaw ((W i).proj (y i))) :=
          (marginal_preserving lam i).quasiMeasurePreserving.ae
            (ae_of_ae_map (W i).measurable_proj.aemeasurable
              (condDistrib_snd_props (W i).proj (W i).measurable_proj
                ((Lp.stronglyMeasurable u).norm.pow 2) (integrable_sq_norm (Lp.memLp u))).1)
        filter_upwards [hpull, hfib_u2] with y hy hyi
        calc
          (∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) ≤
              ∫ z, ‖u z‖ ^ 2 ∂((W i).fiberLaw ((W i).proj (y i))) := by
            apply integral_mono _ hyi (huM_le M)
            dsimp only [DirectionalFactor.fiberLaw]
            exact (integrable_const (M : ℝ)).mono' (huM_m M).aestronglyMeasurable
              (Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_of_nonneg (huM_nn M z)]
                exact min_le_right _ _)
          _ ≤ 1 := hy
      have hint_fib : Integrable (fun y : Fin k → X =>
          ∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) (lam.law.restrict {y | y j ∈ E}) := by
        have hsm : StronglyMeasurable (fun y : Fin k → X =>
            ∫ z, uM M z ∂((W i).fiberLaw ((W i).proj (y i)))) :=
          (huM_m M).stronglyMeasurable.integral_kernel.comp_measurable
            ((W i).measurable_proj.comp (measurable_pi_apply i))
        refine (integrable_const (M : ℝ)).mono' hsm.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (huM_nn M))]
        dsimp only [DirectionalFactor.fiberLaw]
        calc
          _ ≤ ∫ _ : X, (M : ℝ) ∂(condDistrib id (W i).proj μ ((W i).proj (y i))) :=
            integral_mono_of_nonneg (Eventually.of_forall (huM_nn M)) (integrable_const _)
              (Eventually.of_forall fun z => min_le_right _ _)
          _ = (M : ℝ) := by simp
      have hEj_meas : lam.law.real {y : Fin k → X | y j ∈ E} = μ.real E := by
        unfold Measure.real
        have h1' : lam.law {y : Fin k → X | y j ∈ E} =
            (lam.law.map (fun y : Fin k → X => y j)) E :=
          (Measure.map_apply (measurable_pi_apply j) hE).symm
        rw [h1', lam.marginal j]
      calc
        _ ≤ ∫ _ in {y : Fin k → X | y j ∈ E}, (1 : ℝ) ∂lam.law :=
          integral_mono_ae hint_fib (integrable_const 1) (ae_restrict_of_ae hfib_le1)
        _ = μ.real E := by
          rw [setIntegral_const, smul_eq_mul, mul_one, hEj_meas]
    have hM_tend : Tendsto (fun M : ℕ => ∫ y in {y : Fin k → X | y j ∈ E}, uM M (y i) ∂lam.law)
        atTop (𝓝 (∫ y in {y : Fin k → X | y j ∈ E}, ‖u (y i)‖ ^ 2 ∂lam.law)) := by
      have hdom : Integrable (fun y : Fin k → X => ‖u (y i)‖ ^ 2) (lam.law.restrict {y | y j ∈ E}) :=
        (integrable_comp_mp (marginal_preserving lam i) (integrable_sq_norm (Lp.memLp u))).integrableOn
      refine tendsto_integral_of_dominated_convergence (fun y => ‖u (y i)‖ ^ 2)
        (fun M => ((huM_m M).comp (measurable_pi_apply i)).aestronglyMeasurable) hdom ?_ ?_
      · intro M
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg (huM_nn M (y i))]
        exact huM_le M (y i)
      · filter_upwards with y
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (Nat.ceil (‖u (y i)‖ ^ 2))] with M hM
        have hle : ‖u (y i)‖ ^ 2 ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
        simp [uM, min_eq_left hle]
    have h3 : (∫ y in {y : Fin k → X | y j ∈ E}, ‖u (y i)‖ ^ 2 ∂lam.law) ≤ μ.real E :=
      le_of_tendsto hM_tend (Eventually.of_forall hM_bound)
    exact (h1.trans h2).trans h3
  filter_upwards [hv, hv_le] with x hxv hle
  rw [← hxv]
  nlinarith [norm_nonneg (v x)]

omit [StandardBorelSpace X] [Nonempty X] in
private lemma bounded_conjugate {f : X → ℂ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (fun x => conj (f x)) := by
  obtain ⟨hm, C, hC⟩ := hf
  refine ⟨Complex.continuous_conj.measurable.comp hm, C, ?_⟩
  intro x
  simpa using hC x

private lemma transfer_orth
    (lam : SelectedJoining sys W) {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1)
    (u : Lp ℂ 2 μ)
    (hu : u ∈ besselOrthSubspace μ (sys.S i) (W i).proj) :
    ∃ v : Lp ℂ 2 μ, (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u ∧
      v ∈ besselOrthSubspace μ (sys.S j) (W j).proj := by
  obtain ⟨v, hv, hp, _⟩ := transfer_representation lam i j hij a ha ha1 u
  refine ⟨v, hv, ?_⟩
  apply orth_of_balls
  intro b w hw
  let a' : Fin k → X → ℂ := fun ℓ x => conj (a ℓ x)
  have ha' : ∀ ℓ, IsBoundedMeasurable (a' ℓ) :=
    fun ℓ => bounded_conjugate (ha ℓ)
  have ha1' : ∀ ℓ : Fin k, ℓ ≠ j → ℓ ≠ i → ∀ x : X, ‖a' ℓ x‖ ≤ 1 := by
    intro ℓ hℓj hℓi x
    simpa [a'] using ha1 ℓ hℓi hℓj x
  obtain ⟨p, hp', hpb⟩ := transfer_ball lam hij.symm ha' ha1' b w hw
  have he := transfer_pairing lam hij.symm ha' ha1' hp'
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable u).measurable)
    (memLp_conjugate (Lp.memLp u))
  have hz : inner ℂ u p = 0 :=
    inner_eq_zero_symm.mp (hu p (ball_subset_bessel hpb))
  rw [inner_integral] at hz
  have hz' : pairing lam j i a' w (fun x => conj (u x)) = 0 := he.symm.trans hz
  rw [inner_integral, hp (fun x => conj (w x))
    (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable w).measurable)
    (memLp_conjugate (Lp.memLp w))]
  calc
    _ = conj (pairing lam j i a' w (fun x => conj (u x))) := by
      unfold pairing
      rw [← integral_conj]
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      dsimp only
      have he' : otherProduct j i a' y = conj (otherProduct i j a y) :=
        otherProduct_conjugate i j a y
      rw [he']
      simp only [map_mul, starRingEnd_self_apply]
      ring
    _ = 0 := by rw [hz', map_zero]

end Transfer

/-- **Lemma 4 (`lem:wordtransfer`, §4)**:
For `i ≠ j` and bounded measurable tests `a_ℓ` with `‖a_ℓ‖ ≤ 1` (`ℓ ∉ {i, j}`),
the transfer operator `T = transferOp lam i j a`:
1. takes `K_b(i)` into `K_b(j)`,
2. takes `D_i` into `D_j`,
3. preserves centering over `W_i → W_j`,
4. sends any `u ∈ L²(μ)` with fiber `L²`-norm `≤ 1` a.s. to `|Tu| ≤ 1` a.e. -/
theorem lemma_4_word_transfer
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (i j : Fin k) (hij : i ≠ j)
    (a : Fin k → X → ℂ) (ha : ∀ ℓ : Fin k, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1) :
    (∀ (b : ℝ) (u : Lp ℂ 2 μ), u ∈ condBesselBall μ (sys.S i) (W i).proj b →
      ∃ v : Lp ℂ 2 μ, (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u ∧
        v ∈ condBesselBall μ (sys.S j) (W j).proj b) ∧
    (∀ u : Lp ℂ 2 μ, u ∈ besselOrthSubspace μ (sys.S i) (W i).proj →
      ∃ v : Lp ℂ 2 μ, (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u ∧
        v ∈ besselOrthSubspace μ (sys.S j) (W j).proj) ∧
    (∀ u : Lp ℂ 2 μ, μ[(u : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 →
      μ[transferOp lam i j a u | (W j).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
    (∀ u : Lp ℂ 2 μ,
      (∀ᵐ w ∂(W i).baseLaw, (∫ x : X, ‖u x‖ ^ 2 ∂((W i).fiberLaw w)) ≤ 1) →
      ∀ᵐ x ∂μ, ‖transferOp lam i j a u x‖ ≤ 1) := by
  exact ⟨transfer_ball lam hij ha ha1, transfer_orth lam hij ha ha1,
    transfer_centered lam hij ha ha1, transfer_unit_bound hk lam hij ha ha1⟩

section Replacement

variable {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  {μ : Measure X} [IsProbabilityMeasure μ]
  {sys : CommutingSystem k X μ}
  {W : ∀ i : Fin k, DirectionalFactor sys i}

private def UnitTest (μ : Measure X) (m : SubSigmaAlgebra X) (f : X → ℂ) : Prop :=
  IsBoundedMeasurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧ μ[f | m.ms] =ᵐ[μ] 0

private def Represented (P : Set (Lp ℂ 2 μ)) (f : X → ℂ) : Prop :=
  ∃ u : Lp ℂ 2 μ, u ∈ P ∧ (u : X → ℂ) =ᵐ[μ] f

private def Successful (lam : SelectedJoining sys W)
    (P : Fin k → Set (Lp ℂ 2 μ)) : Prop :=
  ∃ g : Fin k → X → ℂ,
    (∀ i, UnitTest μ (W i).sigmaAlgebra (g i)) ∧
    (∫ y, ∏ i, g i (y i) ∂lam.law) ≠ 0 ∧
    ∀ i, Represented (P i) (g i)

private def StableClass (lam : SelectedJoining sys W)
    (P : Fin k → Set (Lp ℂ 2 μ)) : Prop :=
  (∀ i j : Fin k, i ≠ j → ∀ a : Fin k → X → ℂ,
    (∀ ℓ, IsBoundedMeasurable (a ℓ)) →
    (∀ ℓ, ℓ ≠ i → ℓ ≠ j → ∀ x, ‖a ℓ x‖ ≤ 1) →
    ∀ u : Lp ℂ 2 μ, u ∈ P i →
      ∃ v : Lp ℂ 2 μ, (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u ∧ v ∈ P j) ∧
  ∀ i (u v : Lp ℂ 2 μ), u ∈ P i →
    (v : X → ℂ) =ᵐ[μ] (fun x => conj (u x)) → v ∈ P i

private lemma stable_balls (hk : 3 ≤ k) (lam : SelectedJoining sys W) :
    StableClass lam (fun i => condBesselBall μ (sys.S i) (W i).proj 1) := by
  constructor
  · intro i j hij a ha ha1
    exact (lemma_4_word_transfer hk sys W lam i j hij a ha ha1).1 1
  · intro i u v hu hv
    exact ball_conjugate (sys.measurePreserving i) (W i).measurable_proj hu hv

private lemma stable_orth (hk : 3 ≤ k) (lam : SelectedJoining sys W) :
    StableClass lam (fun i =>
      (besselOrthSubspace μ (sys.S i) (W i).proj : Set (Lp ℂ 2 μ))) := by
  constructor
  · intro i j hij a ha ha1
    exact (lemma_4_word_transfer hk sys W lam i j hij a ha ha1).2.1
  · intro i u v hu hv
    exact besselOrthSubspace_conj μ (sys.S i) (sys.measurePreserving i)
      (W i).proj (W i).measurable_proj u v hu hv

omit [StandardBorelSpace X] [Nonempty X] in
private lemma represented_toLp
    {P : Set (Lp ℂ 2 μ)} {f : X → ℂ}
    (hf : IsBoundedMeasurable f) (h : Represented P f) :
    hf.memLp_two.toLp f ∈ P := by
  obtain ⟨u, hu, he⟩ := h
  have he' : hf.memLp_two.toLp f = u :=
    Lp.ext (hf.memLp_two.coeFn_toLp.trans he.symm)
  rw [he']
  exact hu

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma represented_centered
    {m : SubSigmaAlgebra X} {f : X → ℂ}
    (hf : UnitTest μ m f) {u : Lp ℂ 2 μ} (he : (u : X → ℂ) =ᵐ[μ] f) :
    μ[(u : X → ℂ) | m.ms] =ᵐ[μ] 0 :=
  (condExp_congr_ae he).trans hf.2.2

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma represented_bounded
    {m : SubSigmaAlgebra X} {f : X → ℂ}
    (hf : UnitTest μ m f) {u : Lp ℂ 2 μ} (he : (u : X → ℂ) =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ 1 := by
  filter_upwards [he] with x hx
  rw [hx]
  exact hf.2.1 x

omit [StandardBorelSpace X] [Nonempty X] in
private lemma clip_conjugate
    (m : SubSigmaAlgebra X) (v : Lp ℂ 2 μ)
    (hc : μ[(v : X → ℂ) | m.ms] =ᵐ[μ] 0)
    (hb : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1) :
    ∃ g : X → ℂ, UnitTest μ m g ∧
      g =ᵐ[μ] (fun x => conj (v x)) := by
  classical
  let E := {x : X | ‖v x‖ ≤ 1}
  have hE : MeasurableSet E :=
    measurableSet_le (Lp.stronglyMeasurable v).measurable.norm measurable_const
  let g : X → ℂ := E.indicator (fun x => conj (v x))
  have hgm : Measurable g :=
    (Complex.continuous_conj.measurable.comp
      (Lp.stronglyMeasurable v).measurable).indicator hE
  have hgb : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ E
    · have hx' : ‖v x‖ ≤ 1 := hx
      simpa [g, hx] using hx'
    · simp [g, hx]
  have hge : g =ᵐ[μ] (fun x => conj (v x)) := by
    filter_upwards [hb] with x hx
    exact Set.indicator_of_mem (show x ∈ E from hx) _
  have hg : IsBoundedMeasurable g := ⟨hgm, 1, hgb⟩
  let w : Lp ℂ 2 μ := hg.memLp_two.toLp g
  have hw : (w : X → ℂ) =ᵐ[μ] g := hg.memLp_two.coeFn_toLp
  have hwc := centered_conjugate m hc (hw.trans hge)
  exact ⟨g, ⟨hg, hgb, (condExp_congr_ae hw.symm).trans hwc⟩, hge⟩

private lemma one_replacement
    (hk : 3 ≤ k) (lam : SelectedJoining sys W)
    {P : Fin k → Set (Lp ℂ 2 μ)} (hP : StableClass lam P)
    {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (a ℓ))
    (u : Lp ℂ 2 μ) (hu : u ∈ P i)
    (huc : μ[(u : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (hub : ∀ᵐ w ∂(W i).baseLaw, (∫ x, ‖u x‖ ^ 2 ∂((W i).fiberLaw w)) ≤ 1)
    (h : X → ℂ) (hh : Measurable h) (hh2 : MemLp h 2 μ)
    (hnz : pairing lam i j a u h ≠ 0) :
    ∃ g : X → ℂ, UnitTest μ (W j).sigmaAlgebra g ∧
      Represented (P j) g ∧ pairing lam i j a u g ≠ 0 := by
  have ham := fun ℓ => (ha ℓ).1
  have ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x, ‖a ℓ x‖ ≤ 1 :=
    fun ℓ _ _ => (ha ℓ).2.1
  obtain ⟨v, hv, hvP⟩ := hP.1 i j hij a ham ha1 u hu
  have ht := lemma_4_word_transfer hk sys W lam i j hij a ham ha1
  have hvc : μ[(v : X → ℂ) | (W j).sigmaAlgebra.ms] =ᵐ[μ] 0 :=
    (condExp_congr_ae hv).trans (ht.2.2.1 u huc)
  have hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1 := by
    filter_upwards [hv, ht.2.2.2 u hub] with x hx hbx
    rw [hx]
    exact hbx
  have hvnz : v ≠ 0 := by
    intro hvzero
    apply hnz
    rw [← transfer_pairing lam hij ham ha1 hv hh hh2]
    have hzero : (v : X → ℂ) =ᵐ[μ] 0 := by
      rw [hvzero]
      exact Lp.coeFn_zero _ _ _
    calc
      _ = ∫ _x, (0 : ℂ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hzero] with x hx
        simp [hx]
      _ = 0 := by simp
  obtain ⟨g, hg, hge⟩ := clip_conjugate (W j).sigmaAlgebra v hvc hvb
  let w : Lp ℂ 2 μ := hg.1.memLp_two.toLp g
  have hw : (w : X → ℂ) =ᵐ[μ] g := hg.1.memLp_two.coeFn_toLp
  have hwP : w ∈ P j := hP.2 j v w hvP (hw.trans hge)
  refine ⟨g, hg, ⟨w, hwP, hw⟩, ?_⟩
  have he : pairing lam i j a u g = inner ℂ v v := by
    rw [← transfer_pairing lam hij ham ha1 hv hg.1.1 hg.1.memLp_two,
      inner_integral]
    apply integral_congr_ae
    filter_upwards [hge] with x hx
    rw [hx]
  rw [he]
  exact fun hz => hvnz (inner_self_eq_zero.mp hz)

private lemma two_replacements
    (hk : 3 ≤ k) (lam : SelectedJoining sys W)
    {P : Fin k → Set (Lp ℂ 2 μ)} (hP : StableClass lam P)
    {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (a ℓ))
    (u : Lp ℂ 2 μ) (hu : u ∈ P i)
    (huc : μ[(u : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (hub : ∀ᵐ w ∂(W i).baseLaw, (∫ x, ‖u x‖ ^ 2 ∂((W i).fiberLaw w)) ≤ 1)
    (hnz : pairing lam i j a u (a j) ≠ 0) :
    ∃ g : Fin k → X → ℂ,
      (∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (g ℓ)) ∧
      (∫ y, ∏ ℓ, g ℓ (y ℓ) ∂lam.law) ≠ 0 ∧
      Represented (P i) (g i) ∧ Represented (P j) (g j) ∧
      ∀ ℓ, ℓ ≠ i → ℓ ≠ j → g ℓ = a ℓ := by
  classical
  obtain ⟨q, hq, hqP, hqz⟩ := one_replacement hk lam hP hij ha u hu huc hub
    (a j) (ha j).1.1 (ha j).1.memLp_two hnz
  obtain ⟨v, hvP, hv⟩ := hqP
  have hvc := represented_centered hq hv
  have hvb := unit_fiber_of_bounded (W j).measurable_proj
    (represented_bounded hq hv)
  have hvz : pairing lam j i a v u ≠ 0 := by
    rw [pairing_swap]
    have he := pairing_congr lam i j (a := a) (a' := a)
      (fun _ _ _ => rfl) (EventuallyEq.refl (ae μ) (u : X → ℂ)) hv
    rw [he]
    exact hqz
  obtain ⟨p, hp, hpP, hpz⟩ := one_replacement hk lam hP hij.symm ha v hvP
    hvc hvb u (Lp.stronglyMeasurable u).measurable (Lp.memLp u) hvz
  let g := Function.update (Function.update a j q) i p
  have hgi : g i = p := Function.update_self _ _ _
  have hgj : g j = q := by simp [g, hij.symm]
  have hgo : ∀ ℓ, ℓ ≠ i → ℓ ≠ j → g ℓ = a ℓ := by
    intro ℓ hℓi hℓj
    simp [g, hℓi, hℓj]
  have hg : ∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (g ℓ) := by
    intro ℓ
    by_cases hi : ℓ = i
    · subst ℓ
      rw [hgi]
      exact hp
    by_cases hj : ℓ = j
    · subst ℓ
      rw [hgj]
      exact hq
    rw [hgo ℓ hi hj]
    exact ha ℓ
  refine ⟨g, hg, ?_, ?_, ?_, hgo⟩
  · rw [← pairing_tuple lam hij.symm g]
    have he : (v : X → ℂ) =ᵐ[μ] g j := by rw [hgj]; exact hv
    have he' : p =ᵐ[μ] g i := by rw [hgi]
    rw [← pairing_congr lam j i (a := a) (a' := g)
      (fun ℓ hℓj hℓi => (hgo ℓ hℓi hℓj).symm) he he']
    exact hpz
  · rw [hgi]
    exact hpP
  · rw [hgj]
    exact ⟨v, hvP, hv⟩

private lemma finish_replacements
    (hk : 3 ≤ k) (lam : SelectedJoining sys W)
    {P : Fin k → Set (Lp ℂ 2 μ)} (hP : StableClass lam P)
    (i : Fin k)
    (a : Fin k → X → ℂ) (ha : ∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (a ℓ))
    (hnz : (∫ y, ∏ ℓ, a ℓ (y ℓ) ∂lam.law) ≠ 0)
    (hi : Represented (P i) (a i)) :
    Successful lam P := by
  classical
  have hstep : ∀ s : Finset (Fin k), ∃ g : Fin k → X → ℂ,
      (∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (g ℓ)) ∧
      (∫ y, ∏ ℓ, g ℓ (y ℓ) ∂lam.law) ≠ 0 ∧
      Represented (P i) (g i) ∧ ∀ ℓ ∈ s, Represented (P ℓ) (g ℓ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨a, ha, hnz, hi, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨g, hg, hgz, hgi, hgs⟩ := ih
      by_cases hij : i = j
      · subst j
        refine ⟨g, hg, hgz, hgi, ?_⟩
        intro ℓ hℓ
        rcases Finset.mem_insert.mp hℓ with rfl | hℓ
        · exact hgi
        · exact hgs ℓ hℓ
      obtain ⟨u, hu, he⟩ := hgi
      have huc := represented_centered (hg i) he
      have hub := unit_fiber_of_bounded (W i).measurable_proj
        (represented_bounded (hg i) he)
      have huz : pairing lam i j g u (g j) ≠ 0 := by
        rw [pairing_congr lam i j (a := g) (a' := g)
          (fun _ _ _ => rfl) he EventuallyEq.rfl,
          pairing_tuple lam hij g]
        exact hgz
      obtain ⟨g', hg', hgz', hgi', hgj', hgo⟩ :=
        two_replacements hk lam hP hij hg u hu huc hub huz
      refine ⟨g', hg', hgz', hgi', ?_⟩
      intro ℓ hℓ
      by_cases hℓi : ℓ = i
      · subst ℓ
        exact hgi'
      by_cases hℓj : ℓ = j
      · subst ℓ
        exact hgj'
      rw [hgo ℓ hℓi hℓj]
      exact hgs ℓ ((Finset.mem_insert.mp hℓ).resolve_left hℓj)
  obtain ⟨g, hg, hgz, _, hgs⟩ := hstep Finset.univ
  exact ⟨g, hg, hgz, fun ℓ => hgs ℓ (Finset.mem_univ _)⟩

private lemma successful_of_seed
    (hk : 3 ≤ k) (lam : SelectedJoining sys W)
    {P : Fin k → Set (Lp ℂ 2 μ)} (hP : StableClass lam P)
    {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (a ℓ))
    (u : Lp ℂ 2 μ) (hu : u ∈ P i)
    (huc : μ[(u : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (hub : ∀ᵐ w ∂(W i).baseLaw, (∫ x, ‖u x‖ ^ 2 ∂((W i).fiberLaw w)) ≤ 1)
    (hnz : pairing lam i j a u (a j) ≠ 0) :
    Successful lam P := by
  obtain ⟨g, hg, hgz, hgi, _, _⟩ :=
    two_replacements hk lam hP hij ha u hu huc hub hnz
  exact finish_replacements hk lam hP i g hg hgz hgi

private lemma normalize_tuple
    (lam : SelectedJoining sys W)
    (f : Fin k → X → ℂ) (hf : ∀ i, IsBoundedMeasurable (f i))
    (hc : ∀ i, μ[f i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (hz : (∫ y, ∏ i, f i (y i) ∂lam.law) ≠ 0) :
    ∃ (a : Fin k → X → ℂ) (ha : ∀ i, UnitTest μ (W i).sigmaAlgebra (a i)),
      (∫ y, ∏ i, a i (y i) ∂lam.law) ≠ 0 ∧
      ∀ i, ∃ c : ℂ, (ha i).1.memLp_two.toLp (a i) =
        c • ((hf i).memLp_two.toLp (f i) : Lp ℂ 2 μ) := by
  classical
  choose C hC using fun i => (hf i).2
  let r : Fin k → ℝ := fun i => max 1 (C i)
  have hr : ∀ i, 0 < r i := fun i => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : Fin k → ℂ := fun i => ((r i : ℝ) : ℂ)⁻¹
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i
    exact inv_ne_zero (by exact_mod_cast (hr i).ne')
  let a : Fin k → X → ℂ := fun i x => c i * f i x
  have ha : ∀ i, UnitTest μ (W i).sigmaAlgebra (a i) := by
    intro i
    have hm : Measurable (a i) := measurable_const.mul (hf i).1
    have hb : ∀ x, ‖a i x‖ ≤ 1 := by
      intro x
      simp only [a, c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hr i)]
      rw [inv_mul_eq_div]
      exact (div_le_one (hr i)).mpr ((hC i x).trans (le_max_right _ _))
    have ham : IsBoundedMeasurable (a i) := ⟨hm, 1, hb⟩
    refine ⟨ham, hb, centered_of_setIntegral_zero _ ham.integrable ?_⟩
    intro s hs
    change (∫ x in s, c i * f i x ∂μ) = 0
    rw [integral_const_mul, setIntegral_zero_of_centered (W i).sigmaAlgebra
      (hf i).integrable (hc i) s hs, mul_zero]
  refine ⟨a, ha, ?_, ?_⟩
  · have he : (∫ y, ∏ i, a i (y i) ∂lam.law) =
        (∏ i, c i) * ∫ y, ∏ i, f i (y i) ∂lam.law := by
      simp only [a, Finset.prod_mul_distrib, integral_const_mul]
    rw [he]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hc0 i) hz
  · intro i
    refine ⟨c i, Lp.ext ?_⟩
    have he := Lp.coeFn_smul (c i) ((hf i).memLp_two.toLp (f i) : Lp ℂ 2 μ)
    filter_upwards [(ha i).1.memLp_two.coeFn_toLp (μ := μ),
      (hf i).memLp_two.coeFn_toLp (μ := μ), he] with x hx hy hz'
    rw [hx, hz']
    simp [a, hy]

private lemma distinct_coordinate (hk : 3 ≤ k) (i : Fin k) :
    ∃ j : Fin k, i ≠ j := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    intro he
    exact h (congrArg Fin.val he)

private lemma successful_ball_of_pairing
    (hk : 3 ≤ k) (lam : SelectedJoining sys W)
    {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (a ℓ))
    {b : ℝ} {u : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBall μ (sys.S i) (W i).proj b)
    (hz : pairing lam i j a u (a j) ≠ 0) :
    Successful lam (fun ℓ => condBesselBall μ (sys.S ℓ) (W ℓ).proj 1) := by
  obtain ⟨c, hc, hcu⟩ := ball_rescale (sys.measurePreserving i)
    (W i).measurable_proj hu
  have hcenter := besselSubspace_orth_base μ (sys.S i) (sys.measurePreserving i)
    (W i).proj (W i).T (W i).measurable_proj (W i).semiconj
    (c • u) (ball_subset_bessel hcu)
  have hpair : pairing lam i j a (c • u : Lp ℂ 2 μ) (a j) =
      c * pairing lam i j a u (a j) := by
    unfold pairing
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(marginal_preserving lam i).quasiMeasurePreserving.ae
      (Lp.coeFn_smul c u)] with y hy
    rw [hy]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  apply successful_of_seed hk lam (stable_balls hk lam) hij ha (c • u)
    hcu hcenter (ball_unit_fiber hcu)
  rw [hpair]
  exact mul_ne_zero hc hz

private lemma tuple_representer
    (hk : 3 ≤ k) (lam : SelectedJoining sys W)
    {i j : Fin k} (hij : i ≠ j)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (a ℓ)) :
    ∃ t : Lp ℂ 2 μ,
      (μ[(t : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
      (∀ᵐ x ∂μ, ‖t x‖ ≤ 1) ∧
      ∀ u : Lp ℂ 2 μ,
        pairing lam i j a u (a j) = inner ℂ t u := by
  let p : Lp ℂ 2 μ := (ha j).1.memLp_two.toLp (a j)
  have hp : (p : X → ℂ) =ᵐ[μ] a j := (ha j).1.memLp_two.coeFn_toLp
  have hpc := represented_centered (ha j) hp
  have hpb := unit_fiber_of_bounded (W j).measurable_proj
    (represented_bounded (ha j) hp)
  have ham := fun ℓ => (ha ℓ).1
  have hab : ∀ ℓ : Fin k, ℓ ≠ j → ℓ ≠ i → ∀ x, ‖a ℓ x‖ ≤ 1 :=
    fun ℓ _ _ => (ha ℓ).2.1
  obtain ⟨v, hv, hpair, _⟩ := transfer_representation lam j i hij.symm a ham hab p
  have ht := lemma_4_word_transfer hk sys W lam j i hij.symm a ham hab
  have hvc : μ[(v : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 :=
    (condExp_congr_ae hv).trans (ht.2.2.1 p hpc)
  have hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ 1 := by
    filter_upwards [hv, ht.2.2.2 p hpb] with x hx hy
    rw [hx]
    exact hy
  let t : Lp ℂ 2 μ := (memLp_conjugate (Lp.memLp v)).toLp
    (fun x => conj (v x))
  have he : (t : X → ℂ) =ᵐ[μ] fun x => conj (v x) :=
    (memLp_conjugate (Lp.memLp v)).coeFn_toLp
  refine ⟨t, centered_conjugate _ hvc he, ?_, ?_⟩
  · filter_upwards [he, hvb] with x hx hy
    simpa [hx] using hy
  · intro u
    rw [pairing_swap, ← pairing_congr lam j i (a := a) (a' := a)
      (fun _ _ _ => rfl) hp EventuallyEq.rfl,
      ← hpair u (Lp.stronglyMeasurable u).measurable (Lp.memLp u),
      inner_integral]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simp [hx, mul_comm]

private lemma normalized_alternatives
    (hk : 3 ≤ k) (lam : SelectedJoining sys W)
    {a : Fin k → X → ℂ} (ha : ∀ ℓ, UnitTest μ (W ℓ).sigmaAlgebra (a ℓ))
    (hz : (∫ y, ∏ ℓ, a ℓ (y ℓ) ∂lam.law) ≠ 0)
    (i : Fin k) :
    Successful lam (fun ℓ => condBesselBall μ (sys.S ℓ) (W ℓ).proj 1) ∨
    (Successful lam (fun ℓ =>
      (besselOrthSubspace μ (sys.S ℓ) (W ℓ).proj : Set (Lp ℂ 2 μ))) ∧
      (ha i).1.memLp_two.toLp (a i) ∉ besselSubspace μ (sys.S i) (W i).proj) := by
  classical
  obtain ⟨j, hij⟩ := distinct_coordinate hk i
  obtain ⟨t, htc, htb, htp⟩ := tuple_representer hk lam hij ha
  let p : Lp ℂ 2 μ := (ha i).1.memLp_two.toLp (a i)
  have hp : (p : X → ℂ) =ᵐ[μ] a i := (ha i).1.memLp_two.coeFn_toLp
  have htpnz : inner ℂ t p ≠ 0 := by
    rw [← htp, pairing_congr lam i j (a := a) (a' := a)
      (fun _ _ _ => rfl) hp EventuallyEq.rfl,
      pairing_tuple lam hij a]
    exact hz
  by_cases h : ∃ (b : ℝ) (u : Lp ℂ 2 μ),
      u ∈ condBesselBall μ (sys.S i) (W i).proj b ∧
      pairing lam i j a u (a j) ≠ 0
  · obtain ⟨b, u, hu, huz⟩ := h
    exact Or.inl (successful_ball_of_pairing hk lam hij ha hu huz)
  right
  have htD : t ∈ besselOrthSubspace μ (sys.S i) (W i).proj := by
    apply orth_of_balls
    intro b u hu
    apply inner_eq_zero_symm.mp
    rw [← htp]
    by_contra hne
    exact h ⟨b, u, hu, hne⟩
  have htnz : t ≠ 0 := by
    intro he
    apply htpnz
    rw [he, inner_zero_left]
  constructor
  · have htz : pairing lam i j a t (a j) ≠ 0 := by
      rw [htp]
      exact fun he => htnz (inner_self_eq_zero.mp he)
    exact successful_of_seed hk lam (stable_orth hk lam) hij ha t htD htc
      (unit_fiber_of_bounded (W i).measurable_proj htb) htz
  · intro hpB
    exact htpnz (inner_eq_zero_symm.mp (htD p hpB))

private lemma successful_unpack
    (lam : SelectedJoining sys W) {P : Fin k → Set (Lp ℂ 2 μ)}
    (h : Successful lam P) :
    ∃ (g : Fin k → X → ℂ) (hg : ∀ i, IsBoundedMeasurable (g i)),
      (∀ i x, ‖g i x‖ ≤ 1) ∧
      (∀ i, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
      (∫ y, ∏ i, g i (y i) ∂lam.law) ≠ 0 ∧
      ∀ i, (hg i).memLp_two.toLp (g i) ∈ P i := by
  obtain ⟨g, hg, hz, hP⟩ := h
  exact ⟨g, fun i => (hg i).1, fun i => (hg i).2.1,
    fun i => (hg i).2.2, hz, fun i => represented_toLp (hg i).1 (hP i)⟩

end Replacement

/-- **Proposition 5 (`prop:wordtransfer`, §4)**:
Suppose a bounded measurable tuple `f` centered over the respective `W_i` has nonzero product
integral under `lam`. Then:
1. There is a bounded measurable centered tuple `g` with `‖g_i‖ ≤ 1` and nonzero product integral
   under `lam` such that either every `g_i ∈ K_1(i)` or every `g_i ∈ D_i`.
2. If a single input `f_{i₀}` already belongs to `B_{i₀}`, the all-`K_1` alternative holds;
   if it already belongs to `D_{i₀}`, the all-`D_i` alternative holds. -/
theorem proposition_5_word_transfer
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (hcent : ∀ i : Fin k, μ[f i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (hnz : (∫ y : Fin k → X, ∏ i : Fin k, f i (y i) ∂lam.law) ≠ 0) :
    (∃ (g : Fin k → X → ℂ) (hg : ∀ i : Fin k, IsBoundedMeasurable (g i)),
      (∀ i x, ‖g i x‖ ≤ 1) ∧
      (∀ i, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
      (∫ y : Fin k → X, ∏ i : Fin k, g i (y i) ∂lam.law) ≠ 0 ∧
      ((∀ i, (hg i).memLp_two.toLp (g i) ∈ condBesselBall μ (sys.S i) (W i).proj 1) ∨
       (∀ i, (hg i).memLp_two.toLp (g i) ∈ besselOrthSubspace μ (sys.S i) (W i).proj))) ∧
    (∀ i₀ : Fin k, (hf i₀).memLp_two.toLp (f i₀) ∈ besselSubspace μ (sys.S i₀) (W i₀).proj →
      ∃ (g : Fin k → X → ℂ) (hg : ∀ i : Fin k, IsBoundedMeasurable (g i)),
        (∀ i x, ‖g i x‖ ≤ 1) ∧
        (∀ i, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
        (∫ y : Fin k → X, ∏ i : Fin k, g i (y i) ∂lam.law) ≠ 0 ∧
        ∀ i, (hg i).memLp_two.toLp (g i) ∈ condBesselBall μ (sys.S i) (W i).proj 1) ∧
    (∀ i₀ : Fin k, (hf i₀).memLp_two.toLp (f i₀) ∈ besselOrthSubspace μ (sys.S i₀) (W i₀).proj →
      ∃ (g : Fin k → X → ℂ) (hg : ∀ i : Fin k, IsBoundedMeasurable (g i)),
        (∀ i x, ‖g i x‖ ≤ 1) ∧
        (∀ i, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
        (∫ y : Fin k → X, ∏ i : Fin k, g i (y i) ∂lam.law) ≠ 0 ∧
        ∀ i, (hg i).memLp_two.toLp (g i) ∈ besselOrthSubspace μ (sys.S i) (W i).proj) := by
  obtain ⟨a, ha, haz, hscale⟩ := normalize_tuple lam f hf hcent hnz
  refine ⟨?_, ?_, ?_⟩
  · let i : Fin k := ⟨0, by omega⟩
    rcases normalized_alternatives hk lam ha haz i with h | ⟨h, _⟩
    · obtain ⟨g, hg, hb, hc, hz, hP⟩ := successful_unpack lam h
      exact ⟨g, hg, hb, hc, hz, Or.inl hP⟩
    · obtain ⟨g, hg, hb, hc, hz, hP⟩ := successful_unpack lam h
      exact ⟨g, hg, hb, hc, hz, Or.inr hP⟩
  · intro i hi
    obtain ⟨c, hci⟩ := hscale i
    have hai : (ha i).1.memLp_two.toLp (a i) ∈
        besselSubspace μ (sys.S i) (W i).proj := by
      rw [hci]
      exact Submodule.smul_mem _ c hi
    rcases normalized_alternatives hk lam ha haz i with h | ⟨_, h⟩
    · exact successful_unpack lam h
    · exact (h hai).elim
  · intro i hi
    obtain ⟨c, hci⟩ := hscale i
    have hai : (ha i).1.memLp_two.toLp (a i) ∈
        besselOrthSubspace μ (sys.S i) (W i).proj := by
      rw [hci]
      exact Submodule.smul_mem _ c hi
    have hr : Represented
        (besselOrthSubspace μ (sys.S i) (W i).proj : Set (Lp ℂ 2 μ)) (a i) :=
      ⟨(ha i).1.memLp_two.toLp (a i), hai, (ha i).1.memLp_two.coeFn_toLp⟩
    exact successful_unpack lam
      (finish_replacements hk lam (stable_orth hk lam) i a ha haz hr)

end SpectralErgodicAverages
