-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs

@[expose] public section

/-!
# Section 2: The joining at selected lengths

Proves:
1. Pair marginal formula (2): any subsequential selected joining arising from `P(k-1)` (`k ≥ 3`)
   and Paik–Shmalo Lemma 33 has pair marginals `μ ⊗_{I_{ij}} μ` (via `P(2)` + Mean Ergodic Theorem).
2. Failure-to-selected-joining extraction: if `A_N(f)` fails to converge a.e., replacing each `f_i`
   by its centered part `g_i = f_i - E_μ[f_i | W_i]` produces a selected joining `λ` with pair
   marginals `μ ⊗_{I_{ij}} μ` and `∫ ∏ g_i(x_i) dλ ≠ 0`.
3. Zero-limit criterion: if a bounded measurable tuple `g` has `A_N(g) → 0` in `L²(μ)` (or each
   `g_i` has a coordinate centered over `W_i` so `A_N(g) → 0` in `L²(μ)`) and every selected joining
   with pair marginals has `∫ ∏ g_i(x_i) dλ = 0`, then `A_N(g) → 0` a.e.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace SpectralErgodicAverages

/-! ### Part 1: Countable generating π-system and measure-extension helpers -/

private lemma exists_countable_piSystem_generateFrom
    {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] :
    ∃ (G : ℕ → Set X),
      (∀ n, MeasurableSet (G n)) ∧
      (∀ n m, ∃ r, G n ∩ G m = G r) ∧
      (∃ n₀, G n₀ = Set.univ) ∧
      mX = MeasurableSpace.generateFrom (Set.range G) := by
  let b : Set (Set X) := MeasurableSpace.countableGeneratingSet X
  have hb_count : b.Countable := MeasurableSpace.countable_countableGeneratingSet
  have hb_gen : mX = MeasurableSpace.generateFrom b :=
    MeasurableSpace.generateFrom_countableGeneratingSet.symm
  -- Close `b` under finite intersections (including empty intersection = `univ`)
  have : Countable b := hb_count.to_subtype
  let f : Finset b → Set X := fun t => ⋂ u ∈ t, (u : Set X)
  have hfin_count : Countable (Finset b) := inferInstance
  have hne : Nonempty (Finset b) := ⟨∅⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset b)
  refine ⟨fun n => f (e n), ?_, ?_, ?_, ?_⟩
  · intro n
    refine MeasurableSet.biInter (Finset.countable_toSet _) fun u _ => ?_
    rw [hb_gen]
    exact MeasurableSpace.measurableSet_generateFrom u.2
  · intro n m
    classical
    obtain ⟨r, hr⟩ := he (e n ∪ e m)
    refine ⟨r, ?_⟩
    dsimp only
    rw [hr]
    ext x
    simp only [f, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ u hu => hu.elim (h1 u) (h2 u),
      fun h => ⟨fun u hu => h u (Or.inl hu), fun u hu => h u (Or.inr hu)⟩⟩
  · obtain ⟨n₀, hn₀⟩ := he ∅
    exact ⟨n₀, by simp [f, hn₀]⟩
  · apply le_antisymm
    · rw [hb_gen]
      refine MeasurableSpace.generateFrom_mono fun s hs => ?_
      obtain ⟨n, hn⟩ := he {⟨s, hs⟩}
      refine ⟨n, ?_⟩
      ext x
      simp [f, hn, hs]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨n, rfl⟩
      refine MeasurableSet.biInter (Finset.countable_toSet _) fun u _ => ?_
      rw [hb_gen]
      exact MeasurableSpace.measurableSet_generateFrom u.2

private lemma measure_eq_of_eq_on_piSystem
    {X : Type} [mX : MeasurableSpace X]
    {μ₁ μ₂ : Measure X} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (G : ℕ → Set X)
    (hpi : ∀ n m, ∃ r, G n ∩ G m = G r)
    (huniv : ∃ n₀, G n₀ = Set.univ)
    (hgen : mX = MeasurableSpace.generateFrom (Set.range G))
    (heq : ∀ n, μ₁ (G n) = μ₂ (G n)) :
    μ₁ = μ₂ := by
  rcases huniv with ⟨n₀, hn₀⟩
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range G) (fun _ => Set.univ) hgen ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩ _
    rcases hpi n m with ⟨r, hr⟩
    exact ⟨r, hr.symm⟩
  · exact Set.iUnion_const Set.univ
  · intro _
    exact ⟨n₀, hn₀⟩
  · intro _
    exact measure_ne_top μ₁ Set.univ
  · rintro _ ⟨n, rfl⟩
    exact heq n

/-! ### Part 2: Mean Ergodic Theorem for `ratioMap` -/

private lemma zpowMap_ratio_mp {X : Type} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (n : ℤ) :
    MeasurePreserving (zpowMap T n) μ μ := by
  cases n with
  | ofNat m =>
    have h : ⇑(zpowMap T (Int.ofNat m)) = T^[m] := by simp [zpowMap, Equiv.Perm.coe_pow]
    refine ⟨(zpowMap T (Int.ofNat m)).measurable, ?_⟩
    rw [h]
    exact (hT.iterate m).map_eq
  | negSucc m =>
    have h : ⇑(zpowMap T (Int.negSucc m)) = T.symm^[m + 1] := by
      simp [zpowMap, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    refine ⟨(zpowMap T (Int.negSucc m)).measurable, ?_⟩
    rw [h]
    exact (hT.symm.iterate (m + 1)).map_eq

private lemma zpowMap_add_apply {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (m n : ℤ) (x : X) :
    zpowMap T m (zpowMap T n x) = zpowMap T (m + n) x := by
  have hcoe : ∀ k : ℤ, ⇑(zpowMap T k) = ⇑((T.toEquiv : Equiv.Perm X) ^ k) := by
    intro k; cases k <;> rfl
  simp only [hcoe]
  rw [zpow_add, Equiv.Perm.mul_apply]

private noncomputable def koopmanLI
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun := Lp.compMeasurePreserving (T : X → X) hT
  map_add' f g := (Lp.compMeasurePreserving (T : X → X) hT).map_add f g
  map_smul' c f := by
    apply Lp.ext_iff.mpr
    have h1 := Lp.coeFn_compMeasurePreserving (c • f) hT
    have h2 := Lp.coeFn_smul c (Lp.compMeasurePreserving (T : X → X) hT f)
    have h3 := Lp.coeFn_compMeasurePreserving f hT
    have h4 := hT.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 hx4 ⊢
    change ((Lp.compMeasurePreserving (T : X → X) hT (c • f) : Lp ℂ 2 μ) : X → ℂ) x =
      ((c • Lp.compMeasurePreserving (T : X → X) hT f : Lp ℂ 2 μ) : X → ℂ) x
    rw [hx1, hx4, hx2, hx3]
  norm_map' f := Lp.norm_compMeasurePreserving f hT

private lemma ae_norm_condExp_le_of_bound
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (m : SubSigmaAlgebra X)
    {h : X → ℂ} {C : ℝ} (hC : 0 ≤ C) (hh : IsBoundedMeasurable h) (hbd : ∀ x, ‖h x‖ ≤ C) :
    ∀ᵐ x ∂μ, ‖μ[h | m.ms] x‖ ≤ C := by
  let g : X → ℂ := μ[h | m.ms]
  have hg_sm : StronglyMeasurable[m.ms] g := stronglyMeasurable_condExp
  have hg_m : Measurable[m.ms] g := hg_sm.measurable
  let S : Set X := {x : X | C < ‖g x‖}
  have hS_m : MeasurableSet[m.ms] S := by
    let := m.ms
    exact measurableSet_lt measurable_const hg_m.norm
  have hS : MeasurableSet S := m.le S hS_m
  let u : X → ℂ := fun x => if x ∈ S then starRingEnd ℂ (g x) / (‖g x‖ : ℂ) else 0
  have hu_m : Measurable[m.ms] u := by
    let := m.ms
    exact Measurable.ite hS_m
      ((Complex.continuous_conj.measurable.comp hg_m).div
        (Complex.continuous_ofReal.measurable.comp hg_m.norm))
      measurable_const
  have hu_bd : ∀ x : X, ‖u x‖ ≤ 1 := by
    intro x
    dsimp only [u]
    split_ifs with hx
    · have hpos : (0 : ℝ) < ‖g x‖ := lt_of_le_of_lt hC hx
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_self hpos.ne']
    · simp
  have h_ug_eq : ∀ x : X, u x * g x = if x ∈ S then (‖g x‖ : ℂ) else 0 := by
    intro x
    dsimp only [u]
    split_ifs with hx
    · have hpos : (0 : ℝ) < ‖g x‖ := lt_of_le_of_lt hC hx
      have hne : (‖g x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
      exact mul_div_cancel_right₀ _ hne
    · simp
  have h_ug_int : Integrable (fun x => u x * g x) μ := by
    have h1 : Integrable (fun x => ‖g x‖) μ := integrable_condExp.norm
    refine Integrable.mono' h1 ((hu_m.mono m.le le_rfl).mul (hg_m.mono m.le le_rfl)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      calc ‖u x‖ * ‖g x‖ ≤ 1 * ‖g x‖ := mul_le_mul_of_nonneg_right (hu_bd x) (norm_nonneg _)
        _ = ‖g x‖ := one_mul _
  have h_uh_int : Integrable (u * h) μ :=
    Integrable.of_bound ((hu_m.mono m.le le_rfl).mul hh.1).aestronglyMeasurable C
      (Eventually.of_forall fun x => by
        change ‖u x * h x‖ ≤ C
        rw [norm_mul]
        calc ‖u x‖ * ‖h x‖ ≤ 1 * C := mul_le_mul (hu_bd x) (hbd x) (norm_nonneg _) zero_le_one
          _ = C := one_mul C)
  have hint_eq : (∫ x : X, u x * g x ∂μ) = ∫ x : X, u x * h x ∂μ := by
    let hLp : Lp ℂ 2 μ := hh.memLp_two.toLp h
    let ubar_mem : MemLp (fun x => starRingEnd ℂ (u x)) 2 μ :=
      MemLp.of_bound (Complex.continuous_conj.measurable.comp (hu_m.mono m.le le_rfl)).aestronglyMeasurable 1
        (Eventually.of_forall fun x => by simpa using hu_bd x)
    let ubarLp : Lp ℂ 2 μ := ubar_mem.toLp (fun x => starRingEnd ℂ (u x))
    have hubar_m : AEStronglyMeasurable[m.ms] (ubarLp : X → ℂ) μ := by
      have hm_ubar : StronglyMeasurable[m.ms] (fun x => starRingEnd ℂ (u x)) :=
        (Complex.continuous_conj.measurable.comp hu_m).stronglyMeasurable
      exact hm_ubar.aestronglyMeasurable.congr ubar_mem.coeFn_toLp.symm
    have hce_lp : ((condExpL2 ℂ ℂ m.le hLp : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] g := by
      have h1 : ((condExpL2 ℂ ℂ m.le hLp : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] μ[(hLp : X → ℂ) | m.ms] :=
        ae_eq_condExp_of_forall_setIntegral_eq m.le (Lp.memLp hLp |>.integrable one_le_two)
          (fun _ _ _ => (Lp.memLp (condExpL2 ℂ ℂ m.le hLp : Lp ℂ 2 μ) |>.integrable one_le_two).integrableOn)
          (fun s hs _ => integral_condExpL2_eq m.le hLp hs (measure_ne_top μ s))
          (lpMeas.aestronglyMeasurable _)
      exact h1.trans (condExp_congr_ae hh.memLp_two.coeFn_toLp)
    have hinner := inner_condExpL2_eq_inner_fun (𝕜 := ℂ) m.le hLp ubarLp hubar_m
    have hinner' : inner ℂ ubarLp (condExpL2 ℂ ℂ m.le hLp : Lp ℂ 2 μ) = inner ℂ ubarLp hLp := by
      have := congrArg (starRingEnd ℂ) hinner
      simpa only [inner_conj_symm] using this
    rw [L2.inner_def, L2.inner_def] at hinner'
    have hL : (∫ x : X, inner ℂ ((ubarLp : X → ℂ) x) (((condExpL2 ℂ ℂ m.le hLp : Lp ℂ 2 μ) : X → ℂ) x) ∂μ) =
        ∫ x : X, u x * g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ubar_mem.coeFn_toLp, hce_lp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    have hR : (∫ x : X, inner ℂ ((ubarLp : X → ℂ) x) ((hLp : X → ℂ) x) ∂μ) =
        ∫ x : X, u x * h x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ubar_mem.coeFn_toLp, hh.memLp_two.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    rw [← hL, ← hR, hinner']
  have hLHS : (∫ x : X, u x * g x ∂μ).re = ∫ x in S, ‖g x‖ ∂μ := by
    have h1 : (∫ x : X, u x * g x ∂μ).re = ∫ x : X, (u x * g x).re ∂μ :=
      (Complex.reCLM.integral_comp_comm h_ug_int).symm
    rw [h1, ← integral_indicator hS]
    congr 1; ext x
    rw [h_ug_eq x]
    rw [Set.indicator_apply]
    split_ifs <;> simp
  have hRHS : (∫ x : X, u x * h x ∂μ).re ≤ ∫ x in S, C ∂μ := by
    have h1 : (∫ x : X, u x * h x ∂μ).re = ∫ x : X, (u x * h x).re ∂μ :=
      (Complex.reCLM.integral_comp_comm h_uh_int).symm
    rw [h1, ← integral_indicator hS]
    refine integral_mono (Complex.reCLM.integrable_comp h_uh_int)
      ((integrable_const C).indicator hS) fun x => ?_
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx]
      calc (u x * h x).re ≤ ‖u x * h x‖ := Complex.re_le_norm _
        _ = ‖u x‖ * ‖h x‖ := norm_mul _ _
        _ ≤ 1 * C := mul_le_mul (hu_bd x) (hbd x) (norm_nonneg _) zero_le_one
        _ = C := one_mul C
    · simp [u, hx]
  have hle : (∫ x in S, ‖g x‖ ∂μ) ≤ ∫ x in S, C ∂μ := by
    rw [← hLHS, hint_eq]; exact hRHS
  have hsub_le : (∫ x in S, (‖g x‖ - C) ∂μ) ≤ 0 := by
    rw [integral_sub integrable_condExp.norm.integrableOn (integrable_const C).integrableOn]
    linarith
  have hsub_nn : ∀ᵐ x ∂(μ.restrict S), 0 ≤ ‖g x‖ - C :=
    (ae_restrict_mem hS).mono fun x hx => le_of_lt (sub_pos.mpr hx)
  have hsub_zero : (∫ x in S, (‖g x‖ - C) ∂μ) = 0 :=
    le_antisymm hsub_le (integral_nonneg_of_ae hsub_nn)
  have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hsub_nn
    (integrable_condExp.norm.integrableOn.sub (integrable_const C).integrableOn)).mp hsub_zero
  have hS_null : μ S = 0 := by
    have h1 : ∀ᵐ x ∂(μ.restrict S), False := by
      filter_upwards [ae_restrict_mem hS, h_ae_zero] with x hx h0
      simp only [Pi.zero_apply] at h0
      have : C < ‖g x‖ := hx
      linarith
    have h2 : (μ.restrict S) Set.univ = 0 := by
      rw [ae_iff] at h1
      simpa using h1
    rwa [Measure.restrict_apply_univ] at h2
  rw [ae_iff]
  convert hS_null using 2
  ext x
  simp [S, g]

private lemma koopman_eqLocus_eq_lpMeas
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) :
    let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (koopmanLI T hT).toContinuousLinearMap
    U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = lpMeas ℂ ℂ (invSigmaAlgebra T).ms 2 μ := by
  intro U
  ext f
  rw [LinearMap.mem_eqLocus, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe,
    mem_lpMeas_iff_aestronglyMeasurable]
  change U f = f ↔ _
  constructor
  · intro hf
    -- `U f = f` means `(f ∘ T) =ᵐ[μ] f`
    have hcomp_ae : (fun x => (f : X → ℂ) (T x)) =ᵐ[μ] (f : X → ℂ) := by
      have h1 : ((U f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => (f : X → ℂ) (T x) :=
        Lp.coeFn_compMeasurePreserving f hT
      have h2 : ((U f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] (f : X → ℂ) := by rw [hf]
      exact h1.symm.trans h2
    -- Take a measurable representative `g` of `f`
    obtain ⟨g, hg_sm, hg_ae⟩ := Lp.aestronglyMeasurable f
    have hg_meas : Measurable g := hg_sm.measurable
    have hg_T : ∀ᵐ x ∂μ, g (T x) = g x := by
      filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp hg_ae, hcomp_ae, hg_ae] with x hx1 hx2 hx3
      dsimp only [Function.comp_apply] at hx1
      rw [← hx1, hx2, hx3]
    have hg_zpow : ∀ n : ℤ, ∀ᵐ x ∂μ, g (zpowMap T n x) = g x := by
      have hnat : ∀ m : ℕ, ∀ᵐ x ∂μ, g (T^[m] x) = g x := by
        intro m
        induction m with
        | zero => exact Eventually.of_forall fun _ => rfl
        | succ m ih =>
          have hstep := (hT.iterate m).quasiMeasurePreserving.ae_eq_comp hg_T
          filter_upwards [hstep, ih] with x hx1 hx2
          dsimp only [Function.comp_apply] at hx1
          rw [Function.iterate_succ_apply', hx1, hx2]
      have hsymm : ∀ᵐ x ∂μ, g (T.symm x) = g x := by
        have h1 := hT.symm.quasiMeasurePreserving.ae_eq_comp hg_T
        filter_upwards [h1] with x hx
        simpa [T.apply_symm_apply] using hx.symm
      have hnat_symm : ∀ m : ℕ, ∀ᵐ x ∂μ, g (T.symm^[m] x) = g x := by
        intro m
        induction m with
        | zero => exact Eventually.of_forall fun _ => rfl
        | succ m ih =>
          have hstep := (hT.symm.iterate m).quasiMeasurePreserving.ae_eq_comp hsymm
          filter_upwards [hstep, ih] with x hx1 hx2
          dsimp only [Function.comp_apply] at hx1
          rw [Function.iterate_succ_apply', hx1, hx2]
      intro n
      cases n with
      | ofNat m =>
        have h : ∀ x : X, zpowMap T (Int.ofNat m) x = T^[m] x := by
          intro x
          change ((T.toEquiv : Equiv.Perm X) ^ (m : ℕ)) x = T^[m] x
          simp [Equiv.Perm.coe_pow]
        filter_upwards [hnat m] with x hx
        rw [h x, hx]
      | negSucc m =>
        have h : ∀ x : X, zpowMap T (Int.negSucc m) x = T.symm^[m + 1] x := by
          intro x
          simp [zpowMap, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
        filter_upwards [hnat_symm (m + 1)] with x hx
        rw [h x, hx]
    let E : Set X := ⋂ n : ℤ, {x : X | g (zpowMap T n x) = g x}
    have hE_meas : MeasurableSet E :=
      MeasurableSet.iInter fun n =>
        measurableSet_eq_fun (hg_meas.comp (zpowMap T n).measurable) hg_meas
    have hE_ae : ∀ᵐ x ∂μ, x ∈ E := by
      have hall := ae_all_iff.mpr hg_zpow
      filter_upwards [hall] with x hx
      exact Set.mem_iInter.mpr hx
    have hE_inv : T ⁻¹' E = E := by
      ext x
      simp only [E, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro hx n
        have h1 : T x = zpowMap T 1 x := by simp [zpowMap]
        have h0 := hx (-1)
        have hn := hx (n - 1)
        rw [h1, zpowMap_add_apply] at h0 hn
        have h0' : g x = g (zpowMap T 1 x) := by
          simpa [add_neg_cancel, zpowMap] using h0
        have hn' : g (zpowMap T n x) = g (zpowMap T 1 x) := by
          simpa [sub_add_cancel] using hn
        exact hn'.trans h0'.symm
      · intro hx n
        have h1 : T x = zpowMap T 1 x := by simp [zpowMap]
        rw [h1, zpowMap_add_apply]
        exact (hx (n + 1)).trans (hx 1).symm
    let g' : X → ℂ := E.indicator g
    have hg'_inv : ∀ x : X, g' (T x) = g' x := by
      intro x
      by_cases hx : x ∈ E
      · have hTx : T x ∈ E := by rwa [← hE_inv] at hx
        have h1 : g (T x) = g x := by
          have := Set.mem_iInter.mp hx 1
          simpa [zpowMap] using this
        simp [g', hx, hTx, h1]
      · have hTx : T x ∉ E := by rwa [← hE_inv] at hx
        simp [g', hx, hTx]
    have hg'_meas : Measurable[(invSigmaAlgebra T).ms] g' := by
      intro s hs
      refine ⟨(hg_meas.indicator hE_meas) hs, ?_⟩
      ext x
      simp [hg'_inv x]
    refine ⟨g', hg'_meas.stronglyMeasurable, ?_⟩
    filter_upwards [hg_ae, hE_ae] with x hx1 hx2
    rw [hx1]
    simp [g', hx2]
  · intro hf_meas
    obtain ⟨g, hg_sm, hg_ae⟩ := hf_meas
    have hg_meas : Measurable[(invSigmaAlgebra T).ms] g := hg_sm.measurable
    have hg_inv : ∀ x : X, g (T x) = g x := by
      intro x
      -- Every singleton `{g x}` is Borel-measurable in `ℂ`
      have hs : MeasurableSet[(invSigmaAlgebra T).ms] (g ⁻¹' {g x}) :=
        hg_meas (measurableSet_singleton (g x))
      have hmem : x ∈ T ⁻¹' (g ⁻¹' {g x}) := by
        rw [hs.2]
        exact Set.mem_singleton (g x)
      exact hmem
    apply Lp.ext_iff.mpr
    have h1 : ((U f : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => (f : X → ℂ) (T x) :=
      Lp.coeFn_compMeasurePreserving f hT
    filter_upwards [h1, hT.quasiMeasurePreserving.ae_eq_comp hg_ae, hg_ae] with x hx1 hx2 hx3
    dsimp only [Function.comp_apply] at hx2
    rw [hx1, hx2, hg_inv x, ← hx3]

/-- Mean Ergodic Theorem for a pair `(S_i, S_j)` of commuting transformations:
`(1/N) ∑_{n=1}^N ∫ f(S_i^n x) * g(S_j^n x) dμ → ∫ μ[f | I_{ij}] * μ[g | I_{ij}] dμ`. -/
private lemma pair_deterministic_limit
    {k : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ) (i j : Fin k)
    (f g : X → ℂ) (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    Tendsto (fun N : ℕ =>
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x : X, f ((sys.S i)^[n + 1] x) * g ((sys.S j)^[n + 1] x) ∂μ)
      atTop (𝓝 (∫ x : X, μ[f | (pairInvFactor sys i j).ms] x * μ[g | (pairInvFactor sys i j).ms] x ∂μ)) := by
  let T : X ≃ᵐ X := ratioMap sys i j
  have hT : MeasurePreserving T μ μ := (sys.measurePreserving i).comp (sys.measurePreserving j).symm
  let U : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := (koopmanLI T hT).toContinuousLinearMap
  have hU_norm : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    exact le_of_eq ((koopmanLI T hT).norm_map v)
  let fLp : Lp ℂ 2 μ := hf.memLp_two.toLp f
  let gbar_bm : IsBoundedMeasurable (fun x => starRingEnd ℂ (g x)) := by
    rcases hg with ⟨hm, C, hC⟩
    exact ⟨Complex.continuous_conj.measurable.comp hm, C, fun x => by simpa using hC x⟩
  let gbarLp : Lp ℂ 2 μ := gbar_bm.memLp_two.toLp (fun x => starRingEnd ℂ (g x))
  -- Apply Von Neumann Mean Ergodic Theorem to `U fLp` (shifted by 1 step for `n + 1`)
  have hmet := U.tendsto_birkhoffAverage_orthogonalProjection hU_norm (U fLp)
  -- Identify the inner product `⟪gbarLp, birkhoffAverage ℂ U id N (U fLp)⟫_ℂ`
  have hterm : ∀ n : ℕ,
      inner ℂ gbarLp (U^[n] (U fLp)) =
        ∫ x : X, f ((sys.S i)^[n + 1] x) * g ((sys.S j)^[n + 1] x) ∂μ := by
    intro n
    have hUn : ∀ (m : ℕ) (v : Lp ℂ 2 μ), ((U^[m] v : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => (v : X → ℂ) (T^[m] x) := by
      intro m
      induction m with
      | zero => intro v; exact EventuallyEq.rfl
      | succ m ih =>
        intro v
        rw [Function.iterate_succ_apply']
        have hstep : ((U (U^[m] v) : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => ((U^[m] v : Lp ℂ 2 μ) : X → ℂ) (T x) :=
          Lp.coeFn_compMeasurePreserving (U^[m] v) hT
        have hprev := hT.quasiMeasurePreserving.ae_eq_comp (ih v)
        filter_upwards [hstep, hprev] with x hx1 hx2
        dsimp only [Function.comp_apply] at hx2
        rw [hx1, hx2, ← Function.iterate_succ_apply T m x]
    have hUf : ((U^[n] (U fLp) : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => f (T^[n + 1] x) := by
      have h1 := hUn (n + 1) fLp
      rw [Function.iterate_succ_apply] at h1
      filter_upwards [h1, (hT.iterate (n + 1)).quasiMeasurePreserving.ae_eq_comp hf.memLp_two.coeFn_toLp] with x hx1 hx2
      dsimp only [Function.comp_apply] at hx2
      rw [hx1, hx2]
    rw [L2.inner_def]
    have hint1 : (∫ x : X, inner ℂ ((gbarLp : X → ℂ) x) (((U^[n] (U fLp) : Lp ℂ 2 μ) : X → ℂ) x) ∂μ) =
        ∫ x : X, f (T^[n + 1] x) * g x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [gbar_bm.memLp_two.coeFn_toLp, hUf] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
    rw [hint1]
    -- Change variables by `zpowMap (sys.S j) (n + 1)` (measure-preserving!)
    have hcomm_iter : ∀ m : ℕ, ∀ x : X, T^[m] ((sys.S j)^[m] x) = (sys.S i)^[m] x := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        have hcomm_Tj : ∀ y : X, T (sys.S j y) = sys.S i y := fun y => by
          simp [T, ratioMap]
        have hTcomm : ∀ z : X, T (sys.S i z) = sys.S i (T z) := by
          intro z
          simp only [T, ratioMap, MeasurableEquiv.trans_apply]
          have hinv : (sys.S j).symm (sys.S i z) = sys.S i ((sys.S j).symm z) := by
            apply (sys.S j).injective
            rw [(sys.S j).apply_symm_apply, sys.comm j i, (sys.S j).apply_symm_apply]
          rw [hinv]
        have hcomm_T_Sj : ∀ r : ℕ, ∀ y : X, T^[r] (sys.S i y) = sys.S i (T^[r] y) := by
          intro r
          induction r with
          | zero => intro y; rfl
          | succ r ihr =>
            intro y
            rw [Function.iterate_succ_apply', ihr, hTcomm, ← Function.iterate_succ_apply' T]
        rw [Function.iterate_succ_apply T, Function.iterate_succ_apply' (sys.S j), hcomm_Tj,
          hcomm_T_Sj, ih, ← Function.iterate_succ_apply' (sys.S i)]
    have hmp_j := zpowMap_ratio_mp (sys.S j) (sys.measurePreserving j) ((n + 1 : ℕ) : ℤ)
    have hchg := hmp_j.integral_comp' (g := fun x : X => f (T^[n + 1] x) * g x)
    rw [← hchg]
    congr 1; ext x
    have hzpow_eq : zpowMap (sys.S j) ((n + 1 : ℕ) : ℤ) x = (sys.S j)^[n + 1] x := by
      change ((sys.S j).toEquiv ^ (n + 1 : ℕ)) x = (sys.S j)^[n + 1] x
      simp [Equiv.Perm.coe_pow]
    rw [hzpow_eq, hcomm_iter (n + 1) x]
  -- Now take `inner ℂ gbarLp ·` of `hmet`
  have hlim_inner : Tendsto (fun N : ℕ => inner ℂ gbarLp (birkhoffAverage ℂ U id N (U fLp))) atTop
      (𝓝 (inner ℂ gbarLp ((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ))) :=
    ((innerSL ℂ gbarLp).continuous.tendsto _).comp hmet
  have hLHS_eq : ∀ N : ℕ,
      inner ℂ gbarLp (birkhoffAverage ℂ U id N (U fLp)) =
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, ∫ x : X, f ((sys.S i)^[n + 1] x) * g ((sys.S j)^[n + 1] x) ∂μ := by
    intro N
    simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum]
    congr 1
    exact Finset.sum_congr rfl fun n _ => hterm n
  -- Identify the RHS limit with `∫ μ[f | I_{ij}] * μ[g | I_{ij}] ∂μ`
  have hRHS_eq :
      inner ℂ gbarLp ((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ) =
        ∫ x : X, μ[f | (pairInvFactor sys i j).ms] x * μ[g | (pairInvFactor sys i j).ms] x ∂μ := by
    let mI := pairInvFactor sys i j
    have heq_sub : U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = lpMeas ℂ ℂ mI.ms 2 μ :=
      koopman_eqLocus_eq_lpMeas T hT
    -- Note `(U.eqLocus 1).orthogonalProjectionOnto (U fLp) = condExpL2 ℂ ℂ mI.le fLp`
    -- because `U` is unitary and fixes `U.eqLocus 1`!
    have hproj_eq :
        ((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ) =
          (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ) := by
      have h1 : ∀ z : Lp ℂ 2 μ, z ∈ lpMeas ℂ ℂ mI.ms 2 μ →
          inner ℂ (((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ)) z =
          inner ℂ (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ) z := by
        intro z hz
        have hz_fix : U z = z := by
          have : z ∈ U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by rwa [heq_sub]
          exact this
        have hleft : inner ℂ (((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ)) z =
            inner ℂ (U fLp) z := by
          have hz' : z ∈ U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by rwa [heq_sub]
          have hst := Submodule.inner_starProjection_left_eq_right (U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (U fLp) z
          rw [Submodule.starProjection_eq_self_iff.mpr hz'] at hst
          exact hst
        have hright : inner ℂ (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ) z = inner ℂ fLp z :=
          inner_condExpL2_eq_inner_fun mI.le fLp z ((mem_lpMeas_iff_aestronglyMeasurable).mp hz)
        rw [hleft, hright]
        conv_lhs => rw [← hz_fix]
        exact (koopmanLI T hT).inner_map_map fLp z
      have hmem1 : ((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ) ∈
          lpMeas ℂ ℂ mI.ms 2 μ := by
        rw [← heq_sub]
        exact Submodule.coe_mem _
      have hdiff_mem : (((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ) -
          (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ)) ∈ lpMeas ℂ ℂ mI.ms 2 μ :=
        (lpMeas ℂ ℂ mI.ms 2 μ).sub_mem hmem1 (condExpL2 ℂ ℂ mI.le fLp).2
      have h0 : inner ℂ
          (((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ) -
            (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ))
          (((U.eqLocus (1 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)).orthogonalProjectionOnto (U fLp) : Lp ℂ 2 μ) -
            (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ)) = 0 := by
        rw [inner_sub_left, h1 _ hdiff_mem, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
    rw [hproj_eq]
    have hsym := inner_condExpL2_left_eq_right (𝕜 := ℂ) mI.le (f := gbarLp) (g := fLp)
    have hidem : inner ℂ gbarLp (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ) =
        inner ℂ (condExpL2 ℂ ℂ mI.le gbarLp : Lp ℂ 2 μ) (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ) :=
      (inner_condExpL2_eq_inner_fun mI.le gbarLp (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ)
        (lpMeas.aestronglyMeasurable _)).symm
    rw [hidem, L2.inner_def]
    have hf_ce : ((condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] μ[f | mI.ms] := by
      have h1 : ((condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] μ[(fLp : X → ℂ) | mI.ms] :=
        ae_eq_condExp_of_forall_setIntegral_eq mI.le (Lp.memLp fLp |>.integrable one_le_two)
          (fun _ _ _ => (Lp.memLp (condExpL2 ℂ ℂ mI.le fLp : Lp ℂ 2 μ) |>.integrable one_le_two).integrableOn)
          (fun s hs _ => integral_condExpL2_eq mI.le fLp hs (measure_ne_top μ s))
          (lpMeas.aestronglyMeasurable _)
      exact h1.trans (condExp_congr_ae hf.memLp_two.coeFn_toLp)
    have hgbar_ce : ((condExpL2 ℂ ℂ mI.le gbarLp : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
        fun x => starRingEnd ℂ (μ[g | mI.ms] x) := by
      have h1 : ((condExpL2 ℂ ℂ mI.le gbarLp : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] μ[(gbarLp : X → ℂ) | mI.ms] :=
        ae_eq_condExp_of_forall_setIntegral_eq mI.le (Lp.memLp gbarLp |>.integrable one_le_two)
          (fun _ _ _ => (Lp.memLp (condExpL2 ℂ ℂ mI.le gbarLp : Lp ℂ 2 μ) |>.integrable one_le_two).integrableOn)
          (fun s hs _ => integral_condExpL2_eq mI.le gbarLp hs (measure_ne_top μ s))
          (lpMeas.aestronglyMeasurable _)
      have h2 : μ[(gbarLp : X → ℂ) | mI.ms] =ᵐ[μ] μ[fun x => starRingEnd ℂ (g x) | mI.ms] :=
        condExp_congr_ae gbar_bm.memLp_two.coeFn_toLp
      have h3 : (fun x => starRingEnd ℂ (μ[g | mI.ms] x)) =ᵐ[μ] μ[fun x => starRingEnd ℂ (g x) | mI.ms] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq mI.le gbar_bm.integrable
          (fun _ _ _ => (Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_condExp)).integrableOn)
          (fun s hs _ => ?_)
          (Complex.continuous_conj.comp_aestronglyMeasurable stronglyMeasurable_condExp.aestronglyMeasurable)
        have hcomm1 := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
          ((integrable_condExp (μ := μ) (m := mI.ms) (f := g)).integrableOn (s := s))
        have hcomm2 := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
          ((hg.integrable (μ := μ)).integrableOn (s := s))
        change (∫ x in s, Complex.conjCLE.toContinuousLinearMap (μ[g | mI.ms] x) ∂μ) =
          ∫ x in s, Complex.conjCLE.toContinuousLinearMap (g x) ∂μ
        rw [hcomm1, hcomm2, setIntegral_condExp mI.le hg.integrable hs]
      exact (h1.trans h2).trans h3.symm
    refine integral_congr_ae ?_
    filter_upwards [hgbar_ce, hf_ce] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, Complex.conj_conj, mul_comm]
  rw [← hRHS_eq]
  simpa only [hLHS_eq] using hlim_inner

/-! ### Part 3: Selected joining with pair marginals (2) -/

private lemma exists_selected_joining_with_pairMarginals
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (N : ℕ → X → ℕ) (hNm : ∀ l, Measurable (N l)) (hNge : ∀ l x, max 1 l ≤ N l x)
    (g₀ : Fin k → X → ℂ) (hg₀ : ∀ i : Fin k, IsBoundedMeasurable (g₀ i)) :
    ∃ (lam : SelectedJoining sys W) (φ : ℕ → ℕ), StrictMono φ ∧
      lam.HasPairMarginals ∧
      Tendsto (fun l : ℕ => ∫ x : X,
        ((N (φ l) x : ℂ)⁻¹ *
          ∑ n ∈ Finset.range (N (φ l) x), ∏ i : Fin k, g₀ i ((sys.S i)^[n + 1] x)) ∂μ)
        atTop (𝓝 (∫ y : Fin k → X, ∏ i : Fin k, g₀ i (y i) ∂lam.law)) := by
  obtain ⟨G, hG_meas, hG_pi, hG_univ, hG_gen⟩ := exists_countable_piSystem_generateFrom (X := X)
  -- Enumerate all triples `(i, j, a, b)` together with index `0` for `g₀`
  let idxType := Unit ⊕ (Fin k × Fin k × ℕ × ℕ)
  have : Countable idxType := inferInstance
  obtain ⟨enc, henc⟩ := exists_surjective_nat idxType
  let indG : ℕ → X → ℂ := fun a x => (G a).indicator (fun _ => (1 : ℂ)) x
  have hindG_bm : ∀ a, IsBoundedMeasurable (indG a) := fun a =>
    ⟨measurable_const.indicator (hG_meas a), 1, fun x => by
      by_cases hx : x ∈ G a <;> simp [indG, hx]⟩
  let testTuple : idxType → Fin k → X → ℂ := fun
    | Sum.inl () => g₀
    | Sum.inr (i, j, a, b) => fun r x =>
        if r = i then indG a x else if r = j then indG b x else (1 : ℂ)
  have htest_bm : ∀ t r, IsBoundedMeasurable (testTuple t r) := by
    rintro (_ | ⟨i, j, a, b⟩) r
    · exact hg₀ r
    · dsimp [testTuple]
      split_ifs
      · exact hindG_bm a
      · exact hindG_bm b
      · exact ⟨measurable_const, 1, fun _ => by simp⟩
  obtain ⟨lam, φ, hφ, hlim⟩ :=
    hW.ps_lem33_selected_joining N hNm hNge (fun m => testTuple (enc m)) (fun m r => htest_bm (enc m) r)
  obtain ⟨m₀, hm₀⟩ := henc (Sum.inl ())
  refine ⟨lam, φ, hφ, ?_, ?_⟩
  · -- Prove `lam.HasPairMarginals`
    intro i j hij
    -- First show the pair-marginal identity on all generating rectangles `G a × G b`
    have hrect : ∀ a b : ℕ,
        (∫ p : X × X, indG a p.1 * indG b p.2 ∂(lam.law.map (fun y : Fin k → X => (y i, y j)))) =
          ∫ x : X, μ[indG a | (pairInvFactor sys i j).ms] x * μ[indG b | (pairInvFactor sys i j).ms] x ∂μ := by
      intro a b
      obtain ⟨m, hm⟩ := henc (Sum.inr (i, j, a, b))
      have hlim_m := hlim m
      rw [hm] at hlim_m
      -- Simplify the product `∏ r, testTuple (Sum.inr (i, j, a, b)) r (y r) = indG a (y i) * indG b (y j)`
      have hprod_eq : ∀ y : Fin k → X,
          (∏ r : Fin k, testTuple (Sum.inr (i, j, a, b)) r (y r)) = indG a (y i) * indG b (y j) := by
        intro y
        have hsplit : Finset.univ = insert i (insert j ((Finset.univ.erase i).erase j)) := by
          ext r; by_cases hri : r = i <;> by_cases hrj : r = j <;> simp [hri, hrj]
        rw [hsplit, Finset.prod_insert, Finset.prod_insert]
        · have hrest : (∏ r ∈ (Finset.univ.erase i).erase j,
              testTuple (Sum.inr (i, j, a, b)) r (y r)) = 1 := by
            refine Finset.prod_eq_one fun r hr => ?_
            have hri : r ≠ i := by simp at hr; exact hr.2
            have hrj : r ≠ j := by simp at hr; exact hr.1
            simp [testTuple, hri, hrj]
          rw [hrest, mul_one]
          simp [testTuple, hij.symm]
        · simp
        · simp [hij]
      -- LHS of `hrect` equals `∫ y, ∏ r, testTuple ... r (y r) ∂lam.law`
      have hmap_int :
          (∫ p : X × X, indG a p.1 * indG b p.2 ∂(lam.law.map (fun y : Fin k → X => (y i, y j)))) =
            ∫ y : Fin k → X, ∏ r : Fin k, testTuple (Sum.inr (i, j, a, b)) r (y r) ∂lam.law := by
        have hpair_meas : Measurable (fun y : Fin k → X => (y i, y j)) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        have hfg_meas : Measurable (fun p : X × X => indG a p.1 * indG b p.2) :=
          ((hindG_bm a).1.comp measurable_fst).mul ((hindG_bm b).1.comp measurable_snd)
        rw [integral_map hpair_meas.aemeasurable hfg_meas.aestronglyMeasurable]
        congr 1; ext y; exact (hprod_eq y).symm
      rw [hmap_int]
      -- Use `hPk : UniversalPointwiseConvergence (k - 1)` to get pointwise convergence of pair averages
      have hkm1 : 2 ≤ k - 1 := by omega
      let i0 : Fin (k - 1) := ⟨0, by omega⟩
      let i1 : Fin (k - 1) := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by simp [i0, i1]
      let sys2 : CommutingSystem (k - 1) X μ :=
        { S := fun r => if r = i0 then sys.S i else sys.S j
          measurePreserving := fun r => by
            split_ifs
            · exact sys.measurePreserving i
            · exact sys.measurePreserving j
          comm := fun r₁ r₂ x => by
            split_ifs
            · rfl
            · exact sys.comm i j x
            · exact sys.comm j i x
            · rfl }
      let f2 : Fin (k - 1) → X → ℂ := fun r x =>
        if r = i0 then indG a x else if r = i1 then indG b x else 1
      have hf2 : ∀ r, IsBoundedMeasurable (f2 r) := fun r => by
        dsimp [f2]; split_ifs
        · exact hindG_bm a
        · exact hindG_bm b
        · exact ⟨measurable_const, 1, fun _ => by simp⟩
      have havg2_eq : ∀ (N₀ : ℕ) (x : X),
          ergodicAverage sys2 f2 N₀ x =
            (N₀ : ℂ)⁻¹ * ∑ n ∈ Finset.range N₀, indG a ((sys.S i)^[n + 1] x) * indG b ((sys.S j)^[n + 1] x) := by
        intro N₀ x
        unfold ergodicAverage
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        have hsplit : (Finset.univ : Finset (Fin (k - 1))) =
            insert i0 (insert i1 ((Finset.univ.erase i0).erase i1)) := by
          ext r; by_cases h0 : r = i0 <;> by_cases h1 : r = i1 <;> simp [h0, h1]
        rw [hsplit, Finset.prod_insert, Finset.prod_insert]
        · have hrest : (∏ r ∈ (Finset.univ.erase i0).erase i1, f2 r ((sys2.S r)^[n + 1] x)) = 1 := by
            refine Finset.prod_eq_one fun r hr => ?_
            have h0 : r ≠ i0 := by simp at hr; exact hr.2
            have h1 : r ≠ i1 := by simp at hr; exact hr.1
            simp [f2, h0, h1]
          rw [hrest, mul_one]
          simp [f2, sys2, hi01.symm]
        · simp
        · simp [hi01]
      have hconv_ae : ConvergesAE sys2 f2 := hPk μ sys2 f2 hf2
      -- Define the pointwise a.e. limit function `L(x)`
      classical
      let L : X → ℂ := fun x =>
        if h : ∃ z : ℂ, Tendsto (fun M : ℕ => ergodicAverage sys2 f2 M x) atTop (𝓝 z)
        then Classical.choose h else 0
      have hL_lim : ∀ᵐ x ∂μ, Tendsto (fun M : ℕ => ergodicAverage sys2 f2 M x) atTop (𝓝 (L x)) := by
        filter_upwards [hconv_ae] with x hx
        dsimp only [L]
        split_ifs
        exact Classical.choose_spec hx
      have havg2_meas : ∀ M : ℕ, Measurable (fun x => ergodicAverage sys2 f2 M x) := by
        intro M
        unfold ergodicAverage
        refine measurable_const.mul (Finset.measurable_sum _ fun n _ => ?_)
        exact Finset.measurable_prod _ fun r _ => (hf2 r).1.comp ((sys2.S r).measurable.iterate (n + 1))
      have havg2_bd : ∀ M x, ‖ergodicAverage sys2 f2 M x‖ ≤ 1 := by
        intro M x
        rw [havg2_eq M x]
        by_cases hM : M = 0
        · simp [hM]
        · rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
          calc (M : ℝ)⁻¹ * ‖∑ n ∈ Finset.range M, indG a ((sys.S i)^[n + 1] x) * indG b ((sys.S j)^[n + 1] x)‖
              ≤ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, ‖indG a ((sys.S i)^[n + 1] x) * indG b ((sys.S j)^[n + 1] x)‖ := by
                gcongr; exact norm_sum_le _ _
            _ ≤ (M : ℝ)⁻¹ * ∑ _n ∈ Finset.range M, (1 : ℝ) := by
                gcongr with n _
                rw [norm_mul]
                have ha : ‖indG a ((sys.S i)^[n + 1] x)‖ ≤ 1 := by
                  dsimp only [indG]; rw [Set.indicator_apply]; split_ifs <;> simp
                have hb : ‖indG b ((sys.S j)^[n + 1] x)‖ ≤ 1 := by
                  dsimp only [indG]; rw [Set.indicator_apply]; split_ifs <;> simp
                nlinarith [norm_nonneg (indG a ((sys.S i)^[n + 1] x)),
                  norm_nonneg (indG b ((sys.S j)^[n + 1] x))]
            _ = 1 := by simp [inv_mul_cancel₀ hMpos.ne']
      -- Deterministic integral limit equals `∫ L ∂μ` by dominated convergence
      have hdet_L : Tendsto (fun M : ℕ => ∫ x : X, ergodicAverage sys2 f2 M x ∂μ) atTop (𝓝 (∫ x : X, L x ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun M => (havg2_meas M).aestronglyMeasurable) (integrable_const 1)
          (fun M => Eventually.of_forall fun x => havg2_bd M x) hL_lim
      -- Deterministic integral ALSO equals `(M : ℂ)⁻¹ * ∑ ∫ ...`, which tends to the `pair_deterministic_limit`
      have hdet_eq : ∀ M : ℕ,
          (∫ x : X, ergodicAverage sys2 f2 M x ∂μ) =
            (M : ℂ)⁻¹ * ∑ n ∈ Finset.range M, ∫ x : X, indG a ((sys.S i)^[n + 1] x) * indG b ((sys.S j)^[n + 1] x) ∂μ := by
        intro M
        simp_rw [havg2_eq M]
        rw [integral_const_mul]
        congr 1
        have hint_n : ∀ n : ℕ, Integrable (fun x : X => indG a ((sys.S i)^[n + 1] x) * indG b ((sys.S j)^[n + 1] x)) μ :=
          fun n => Integrable.of_bound
            (((hindG_bm a).1.comp ((sys.S i).measurable.iterate (n + 1))).mul
              ((hindG_bm b).1.comp ((sys.S j).measurable.iterate (n + 1)))).aestronglyMeasurable
            1 (Eventually.of_forall fun x => by
              rw [norm_mul]
              have ha : ‖indG a ((sys.S i)^[n + 1] x)‖ ≤ 1 := by
                dsimp only [indG]; rw [Set.indicator_apply]; split_ifs <;> simp
              have hb : ‖indG b ((sys.S j)^[n + 1] x)‖ ≤ 1 := by
                dsimp only [indG]; rw [Set.indicator_apply]; split_ifs <;> simp
              nlinarith [norm_nonneg (indG a ((sys.S i)^[n + 1] x)),
                norm_nonneg (indG b ((sys.S j)^[n + 1] x))])
        have hint_fsum : ∀ (t : Finset ℕ) (F : ℕ → X → ℂ), (∀ n ∈ t, Integrable (F n) μ) →
            Integrable (fun x => ∑ n ∈ t, F n x) μ := by
          intro t F hF
          induction t using Finset.induction_on with
          | empty => simp
          | insert n t hn ih =>
            simp only [Finset.sum_insert hn]
            exact (hF n (Finset.mem_insert_self n t)).add
              (ih fun r hr => hF r (Finset.mem_insert_of_mem hr))
        have hsum_int : ∀ (t : Finset ℕ) (F : ℕ → X → ℂ), (∀ n ∈ t, Integrable (F n) μ) →
            (∫ x : X, ∑ n ∈ t, F n x ∂μ) = ∑ n ∈ t, ∫ x : X, F n x ∂μ := by
          intro t F hF
          induction t using Finset.induction_on with
          | empty => simp
          | insert n t hn ih =>
            simp only [Finset.sum_insert hn]
            rw [integral_add (hF n (Finset.mem_insert_self n t))
              (hint_fsum t F fun r hr => hF r (Finset.mem_insert_of_mem hr)),
              ih fun r hr => hF r (Finset.mem_insert_of_mem hr)]
        exact hsum_int (Finset.range M) _ fun n _ => hint_n n
      have hdet_pair := pair_deterministic_limit sys i j (indG a) (indG b) (hindG_bm a) (hindG_bm b)
      have hL_eq_pair : (∫ x : X, L x ∂μ) =
          ∫ x : X, μ[indG a | (pairInvFactor sys i j).ms] x * μ[indG b | (pairInvFactor sys i j).ms] x ∂μ :=
        tendsto_nhds_unique hdet_L (by simpa only [← hdet_eq] using hdet_pair)
      -- Random-length integral `hlim_m` ALSO tends to `∫ L ∂μ` by dominated convergence!
      have hrand_meas : ∀ l : ℕ, Measurable (fun x : X => ergodicAverage sys2 f2 (N (φ l) x) x) := by
        intro l
        -- Measurable since `N (φ l) x` takes values in countable `ℕ`
        have hpre : ∀ s : Set ℂ, MeasurableSet s →
            MeasurableSet ((fun x : X => ergodicAverage sys2 f2 (N (φ l) x) x) ⁻¹' s) := by
          intro s hs
          have hunion : ((fun x : X => ergodicAverage sys2 f2 (N (φ l) x) x) ⁻¹' s) =
              ⋃ M : ℕ, ({x : X | N (φ l) x = M} ∩ ((fun x => ergodicAverage sys2 f2 M x) ⁻¹' s)) := by
            ext x; simp
          rw [hunion]
          exact MeasurableSet.iUnion fun M =>
            ((hNm (φ l)) (measurableSet_singleton M)).inter ((havg2_meas M) hs)
        exact hpre
      have hrand_lim_ae : ∀ᵐ x ∂μ,
          Tendsto (fun l : ℕ => ergodicAverage sys2 f2 (N (φ l) x) x) atTop (𝓝 (L x)) := by
        filter_upwards [hL_lim] with x hx
        have hN_top : Tendsto (fun l : ℕ => N (φ l) x) atTop atTop :=
          tendsto_atTop_mono (fun l => le_trans (le_max_right 1 (φ l)) (hNge (φ l) x))
            hφ.tendsto_atTop
        exact hx.comp hN_top
      have hrand_L : Tendsto (fun l : ℕ => ∫ x : X, ergodicAverage sys2 f2 (N (φ l) x) x ∂μ)
          atTop (𝓝 (∫ x : X, L x ∂μ)) :=
        tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
          (fun l => (hrand_meas l).aestronglyMeasurable) (integrable_const 1)
          (fun l => Eventually.of_forall fun x => havg2_bd (N (φ l) x) x) hrand_lim_ae
      have hrand_eq : ∀ l : ℕ,
          (∫ x : X, ((N (φ l) x : ℂ)⁻¹ *
            ∑ n ∈ Finset.range (N (φ l) x), ∏ r : Fin k, testTuple (Sum.inr (i, j, a, b)) r ((sys.S r)^[n + 1] x)) ∂μ) =
            ∫ x : X, ergodicAverage sys2 f2 (N (φ l) x) x ∂μ := by
        intro l
        congr 1; ext x
        rw [havg2_eq (N (φ l) x) x]
        congr 1
        refine Finset.sum_congr rfl fun n _ => hprod_eq (fun r => (sys.S r)^[n + 1] x)
      rw [← hL_eq_pair]
      exact tendsto_nhds_unique (by simpa only [hrand_eq] using hlim_m) hrand_L
    -- Step 2: Extend from generating rectangles `G a × G b` to ALL measurable sets `E, F` via π-λ
    let mI := pairInvFactor sys i j
    let ν₁ : Measure (X × X) := lam.law.map (fun y : Fin k → X => (y i, y j))
    have hν₁_prob : IsProbabilityMeasure ν₁ := by
      have hm : Measurable (fun y : Fin k → X => (y i, y j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
    -- Helper: real conditional expectation of a real indicator is in `[0, 1]` and matches complex condExp
    have hind_ce_real : ∀ (E : Set X), MeasurableSet E →
        (fun x => (μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x : ℂ)) =ᵐ[μ]
          μ[E.indicator (fun _ => (1 : ℂ)) | mI.ms] := by
      intro E hE
      refine ae_eq_condExp_of_forall_setIntegral_eq mI.le
        (Integrable.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx]))
        (fun _ _ _ => (Complex.ofRealCLM.integrable_comp integrable_condExp).integrableOn)
        (fun s hs _ => ?_)
        (Complex.continuous_ofReal.comp_aestronglyMeasurable stronglyMeasurable_condExp.aestronglyMeasurable)
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        ((integrable_condExp (μ := μ) (m := mI.ms) (f := E.indicator (fun _ => (1 : ℝ)))).integrableOn (s := s))
      have hint_r : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
        Integrable.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx])
      have hcomm2 := Complex.ofRealCLM.integral_comp_comm (hint_r.integrableOn (s := s))
      change (∫ x in s, Complex.ofRealCLM (μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x) ∂μ) = _
      rw [hcomm, setIntegral_condExp mI.le hint_r hs, ← hcomm2]
      congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx]
    have hce_inner_set : ∀ (E F : Set X), MeasurableSet E → MeasurableSet F →
        (∫ x : X, μ[E.indicator (fun _ => (1 : ℂ)) | mI.ms] x * μ[F.indicator (fun _ => (1 : ℂ)) | mI.ms] x ∂μ) =
          ((∫ x in E, μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ : ℝ) : ℂ) := by
      intro E F hE hF
      have hE_r := hind_ce_real E hE
      have hF_r := hind_ce_real F hF
      have h1 : (∫ x : X, μ[E.indicator (fun _ => (1 : ℂ)) | mI.ms] x * μ[F.indicator (fun _ => (1 : ℂ)) | mI.ms] x ∂μ) =
          ((∫ x : X, μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x * μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ : ℝ) : ℂ) := by
        have h_ae : (fun x : X => μ[E.indicator (fun _ => (1 : ℂ)) | mI.ms] x * μ[F.indicator (fun _ => (1 : ℂ)) | mI.ms] x) =ᵐ[μ]
            fun x => ((μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x * μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x : ℝ) : ℂ) := by
          filter_upwards [hE_r, hF_r] with x hx1 hx2
          rw [← hx1, ← hx2]; push_cast; rfl
        rw [integral_congr_ae h_ae]
        have hint : Integrable (fun x => μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x *
            μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x) μ := by
          have hE_bd : ∀ᵐ x ∂μ, 0 ≤ μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∧
              μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x ≤ 1 := by
            have h0 : 0 ≤ᵐ[μ] μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] :=
              condExp_nonneg (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx])
            have h1' : μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | mI.ms] :=
              condExp_mono
                (Integrable.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
                  (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx]))
                (integrable_const 1)
                (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx])
            filter_upwards [h0, h1'] with x hx0 hx1
            rw [condExp_const mI.le (1 : ℝ)] at hx1
            exact ⟨hx0, hx1⟩
          have hF_bd : ∀ᵐ x ∂μ, 0 ≤ μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∧
              μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ≤ 1 := by
            have h0 : 0 ≤ᵐ[μ] μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] :=
              condExp_nonneg (Eventually.of_forall fun x => by by_cases hx : x ∈ F <;> simp [hx])
            have h1' : μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | mI.ms] :=
              condExp_mono
                (Integrable.of_bound (measurable_const.indicator hF).aestronglyMeasurable 1
                  (Eventually.of_forall fun x => by by_cases hx : x ∈ F <;> simp [hx]))
                (integrable_const 1)
                (Eventually.of_forall fun x => by by_cases hx : x ∈ F <;> simp [hx])
            filter_upwards [h0, h1'] with x hx0 hx1
            rw [condExp_const mI.le (1 : ℝ)] at hx1
            exact ⟨hx0, hx1⟩
          refine Integrable.of_bound ((stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable.mul
            (stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable) 1 ?_
          filter_upwards [hE_bd, hF_bd] with x ⟨hE0, hE1⟩ ⟨hF0, hF1⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hE0 hF0)]
          nlinarith
        exact Complex.ofRealCLM.integral_comp_comm hint
      rw [h1]
      congr 1
      -- Show `∫ μ[1_E|mI] * μ[1_F|mI] = ∫ in E, μ[1_F|mI]` via `condExp_mul_of_stronglyMeasurable_right`
      have hF_bd : ∀ᵐ x ∂μ, 0 ≤ μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∧
          μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ≤ 1 := by
        have h0 : 0 ≤ᵐ[μ] μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] :=
          condExp_nonneg (Eventually.of_forall fun x => by by_cases hx : x ∈ F <;> simp [hx])
        have h1' : μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | mI.ms] :=
          condExp_mono
            (Integrable.of_bound (measurable_const.indicator hF).aestronglyMeasurable 1
              (Eventually.of_forall fun x => by by_cases hx : x ∈ F <;> simp [hx]))
            (integrable_const 1)
            (Eventually.of_forall fun x => by by_cases hx : x ∈ F <;> simp [hx])
        filter_upwards [h0, h1'] with x hx0 hx1
        rw [condExp_const mI.le (1 : ℝ)] at hx1
        exact ⟨hx0, hx1⟩
      have hE_int : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
        Integrable.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
          (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx])
      have hprod_int : Integrable (fun x => E.indicator (fun _ => (1 : ℝ)) x * μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x) μ := by
        refine Integrable.of_bound ((measurable_const.indicator hE).aestronglyMeasurable.mul
          (stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable) 1 ?_
        filter_upwards [hF_bd] with x ⟨hF0, hF1⟩
        rw [Real.norm_eq_abs, abs_mul]
        have h1E : |E.indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by by_cases hx : x ∈ E <;> simp [hx]
        rw [abs_of_nonneg hF0]; nlinarith
      have hpull := condExp_mul_of_stronglyMeasurable_right (m := mI.ms)
        stronglyMeasurable_condExp hprod_int hE_int
      have h2 : (∫ x : X, μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x * μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ) =
          ∫ x : X, E.indicator (fun _ => (1 : ℝ)) x * μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ := by
        calc (∫ x : X, μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x * μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ)
            = ∫ x : X, μ[fun x => E.indicator (fun _ => (1 : ℝ)) x * μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x | mI.ms] x ∂μ :=
              integral_congr_ae hpull.symm
          _ = ∫ x : X, E.indicator (fun _ => (1 : ℝ)) x * μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ :=
              integral_condExp mI.le
      rw [h2, ← integral_indicator hE]
      congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx]
    have hrect_meas : ∀ (E F : Set X), MeasurableSet E → MeasurableSet F →
        ν₁ (E ×ˢ F) = ENNReal.ofReal (∫ x in E, μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ) := by
      -- First fix `b : ℕ` (so `F = G b`) and extend `E` from `G a` to all measurable `E`
      have hstep1 : ∀ (b : ℕ) (E : Set X), MeasurableSet E →
          ν₁ (E ×ˢ G b) = ENNReal.ofReal (∫ x in E, μ[(G b).indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ) := by
        intro b
        let α₁ : Measure X := (ν₁.restrict (Set.univ ×ˢ G b)).map Prod.fst
        let α₂ : Measure X := μ.withDensity (fun x => ENNReal.ofReal (μ[(G b).indicator (fun _ => (1 : ℝ)) | mI.ms] x))
        have hα₁_fin : IsFiniteMeasure α₁ := by
          refine ⟨?_⟩
          rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
            Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top ν₁ Set.univ)
        have hGb_nonneg : 0 ≤ᵐ[μ] μ[(G b).indicator (fun _ => (1 : ℝ)) | mI.ms] :=
          condExp_nonneg (Eventually.of_forall fun x => by by_cases hx : x ∈ G b <;> simp [hx])
        have hGb_le1 : μ[(G b).indicator (fun _ => (1 : ℝ)) | mI.ms] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
          have h1' : μ[(G b).indicator (fun _ => (1 : ℝ)) | mI.ms] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | mI.ms] :=
            condExp_mono
              (Integrable.of_bound (measurable_const.indicator (hG_meas b)).aestronglyMeasurable 1
                (Eventually.of_forall fun x => by by_cases hx : x ∈ G b <;> simp [hx]))
              (integrable_const 1)
              (Eventually.of_forall fun x => by by_cases hx : x ∈ G b <;> simp [hx])
          filter_upwards [h1'] with x hx
          rwa [condExp_const mI.le (1 : ℝ)] at hx
        have hα₂_fin : IsFiniteMeasure α₂ := by
          refine ⟨?_⟩
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          calc (∫⁻ x : X, ENNReal.ofReal (μ[(G b).indicator (fun _ => (1 : ℝ)) | mI.ms] x) ∂μ)
              ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae (hGb_le1.mono fun x hx => by
                simpa using ENNReal.ofReal_le_ofReal hx)
            _ < ⊤ := by simp
        have hα₁_val : ∀ E : Set X, MeasurableSet E → α₁ E = ν₁ (E ×ˢ G b) := by
          intro E hE
          rw [Measure.map_apply measurable_fst hE, Measure.restrict_apply (hE.preimage measurable_fst)]
          congr 1; ext p; simp [Set.mem_prod]
        have hα₂_val : ∀ E : Set X, MeasurableSet E →
            α₂ E = ENNReal.ofReal (∫ x in E, μ[(G b).indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ) := by
          intro E hE
          rw [withDensity_apply _ hE]
          exact (ofReal_integral_eq_lintegral_ofReal (integrable_condExp.integrableOn)
            (ae_restrict_of_ae hGb_nonneg)).symm
        have hα_eq : α₁ = α₂ := by
          refine measure_eq_of_eq_on_piSystem G hG_pi hG_univ hG_gen fun a => ?_
          rw [hα₁_val (G a) (hG_meas a), hα₂_val (G a) (hG_meas a)]
          have h1 := hrect a b
          rw [hce_inner_set (G a) (G b) (hG_meas a) (hG_meas b)] at h1
          have hLHS_rect : (∫ p : X × X, indG a p.1 * indG b p.2 ∂ν₁) = ((ν₁.real (G a ×ˢ G b) : ℝ) : ℂ) := by
            have heq_ind : (fun p : X × X => indG a p.1 * indG b p.2) =
                (G a ×ˢ G b).indicator (fun _ => (1 : ℂ)) := by
              ext p; by_cases h1 : p.1 ∈ G a <;> by_cases h2 : p.2 ∈ G b <;> simp [indG, Set.indicator, h1, h2]
            rw [heq_ind, integral_indicator_const (1 : ℂ) ((hG_meas a).prod (hG_meas b))]
            simp
          rw [hLHS_rect] at h1
          have hreal : ν₁.real (G a ×ˢ G b) = ∫ x in G a, μ[(G b).indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ :=
            Complex.ofReal_injective h1
          rw [← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top ν₁ _)]
        intro E hE
        rw [← hα₁_val E hE, hα_eq, hα₂_val E hE]
      -- Now fix arbitrary measurable `E` and extend `F` from `G b` to all measurable `F`
      intro E F hE hF
      revert F hF
      let β₁ : Measure X := (ν₁.restrict (E ×ˢ Set.univ)).map Prod.snd
      let β₂ : Measure X := μ.withDensity (fun x => ENNReal.ofReal (μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x))
      have hβ₁_fin : IsFiniteMeasure β₁ := by
        refine ⟨?_⟩
        rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
          Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top ν₁ Set.univ)
      have hE_nonneg : 0 ≤ᵐ[μ] μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] :=
        condExp_nonneg (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx])
      have hE_le1 : μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
        have h1' : μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | mI.ms] :=
          condExp_mono
            (Integrable.of_bound (measurable_const.indicator hE).aestronglyMeasurable 1
              (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx]))
            (integrable_const 1)
            (Eventually.of_forall fun x => by by_cases hx : x ∈ E <;> simp [hx])
        filter_upwards [h1'] with x hx
        rwa [condExp_const mI.le (1 : ℝ)] at hx
      have hβ₂_fin : IsFiniteMeasure β₂ := by
        refine ⟨?_⟩
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        calc (∫⁻ x : X, ENNReal.ofReal (μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x) ∂μ)
            ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono_ae (hE_le1.mono fun x hx => by
              simpa using ENNReal.ofReal_le_ofReal hx)
          _ < ⊤ := by simp
      have hβ₁_val : ∀ F : Set X, MeasurableSet F → β₁ F = ν₁ (E ×ˢ F) := by
        intro F hF
        rw [Measure.map_apply measurable_snd hF, Measure.restrict_apply (hF.preimage measurable_snd)]
        congr 1; ext p; simp [Set.mem_prod, and_comm]
      have hβ₂_val : ∀ F : Set X, MeasurableSet F →
          β₂ F = ENNReal.ofReal (∫ x in F, μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ) := by
        intro F hF
        rw [withDensity_apply _ hF]
        exact (ofReal_integral_eq_lintegral_ofReal (integrable_condExp.integrableOn)
          (ae_restrict_of_ae hE_nonneg)).symm
      have hsymm_set : ∀ F : Set X, MeasurableSet F →
          (∫ x in E, μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ) =
            ∫ x in F, μ[E.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ := by
        intro F hF
        apply Complex.ofReal_injective
        rw [← hce_inner_set E F hE hF, ← hce_inner_set F E hF hE]
        congr 1; ext x; ring
      have hβ_eq : β₁ = β₂ := by
        refine measure_eq_of_eq_on_piSystem G hG_pi hG_univ hG_gen fun b => ?_
        rw [hβ₁_val (G b) (hG_meas b), hβ₂_val (G b) (hG_meas b),
          hstep1 b E hE, hsymm_set (G b) (hG_meas b)]
      intro F hF
      rw [← hβ₁_val F hF, hβ_eq, hβ₂_val F hF, hsymm_set F hF]
    -- Convert `hrect_meas` back to the complex integral identity for all indicator pairs `1_E, 1_F`
    have hind_pair : ∀ (E F : Set X), MeasurableSet E → MeasurableSet F →
        (∫ p : X × X, E.indicator (fun _ => (1 : ℂ)) p.1 * F.indicator (fun _ => (1 : ℂ)) p.2 ∂ν₁) =
          ∫ x : X, μ[E.indicator (fun _ => (1 : ℂ)) | mI.ms] x * μ[F.indicator (fun _ => (1 : ℂ)) | mI.ms] x ∂μ := by
      intro E F hE hF
      have heq_ind : (fun p : X × X => E.indicator (fun _ => (1 : ℂ)) p.1 * F.indicator (fun _ => (1 : ℂ)) p.2) =
          (E ×ˢ F).indicator (fun _ => (1 : ℂ)) := by
        ext p; by_cases h1 : p.1 ∈ E <;> by_cases h2 : p.2 ∈ F <;> simp [Set.indicator, h1, h2]
      rw [heq_ind, integral_indicator_const (1 : ℂ) (hE.prod hF), hce_inner_set E F hE hF]
      have hreal_eq : ν₁.real (E ×ˢ F) = ∫ x in E, μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ := by
        have hnn : 0 ≤ ∫ x in E, μ[F.indicator (fun _ => (1 : ℝ)) | mI.ms] x ∂μ :=
          integral_nonneg_of_ae (ae_restrict_of_ae (condExp_nonneg
            (Eventually.of_forall fun x => by by_cases hx : x ∈ F <;> simp [hx])))
        rw [Measure.real, hrect_meas E F hE hF, ENNReal.toReal_ofReal hnn]
      simp [hreal_eq]
    -- Step 3: Extend from indicators `1_E, 1_F` to ALL bounded measurable `f, g : X → ℂ`
    -- via dyadic uniform simple-function approximation!
    have hextend_one : ∀ (P : (X → ℂ) → Prop),
        (∀ E : Set X, MeasurableSet E → P (E.indicator (fun _ => (1 : ℂ)))) →
        (∀ u v, IsBoundedMeasurable u → IsBoundedMeasurable v → P u → P v → P (fun x => u x + v x)) →
        (∀ (c : ℂ) (u : X → ℂ), IsBoundedMeasurable u → P u → P (fun x => c * u x)) →
        (∀ (u : ℕ → X → ℂ) (f : X → ℂ),
          (∀ n, IsBoundedMeasurable (u n)) → IsBoundedMeasurable f →
          (∀ n, P (u n)) →
          (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : X, ‖u n x - f x‖ ≤ ε) →
          P f) →
        ∀ f : X → ℂ, IsBoundedMeasurable f → P f := by
      intro P hInd hAdd hSmul hUnif
      -- First handle real nonnegative bounded measurable functions `0 ≤ r x ≤ C`
      have hnonneg : ∀ (r : X → ℝ) (C : ℝ), 0 ≤ C → Measurable r → (∀ x, 0 ≤ r x ∧ r x ≤ C) →
          P (fun x => (r x : ℂ)) := by
        intro r C hC hr hrbd
        let stepFun : ℕ → X → ℂ := fun m x =>
          ∑ q ∈ Finset.range (2 ^ m), ((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
            {y : X | ((q + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x
        have hstep_bm : ∀ m, IsBoundedMeasurable (stepFun m) := by
          intro m
          refine ⟨Finset.measurable_sum _ fun q _ => measurable_const.mul
            (measurable_const.indicator (measurableSet_le measurable_const hr)),
            C, fun x => ?_⟩
          calc ‖stepFun m x‖
              ≤ ∑ q ∈ Finset.range (2 ^ m), ‖((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
                  {y : X | ((q + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _q ∈ Finset.range (2 ^ m), (C / (2 ^ m : ℝ)) := by
                refine Finset.sum_le_sum fun q _ => ?_
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
                  Set.indicator_apply]
                split_ifs
                · simp
                · simp; exact div_nonneg hC (by positivity)
            _ = C := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                have hpos : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
                push_cast
                field_simp [hpos]
        have hstep_P : ∀ m, P (stepFun m) := by
          intro m
          have hfin : ∀ t : Finset ℕ, P (fun x => ∑ q ∈ t, ((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
              {y : X | ((q + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x) := by
            intro t
            induction t using Finset.induction_on with
            | empty =>
              have h0 := hSmul 0 (Set.univ.indicator (fun _ => (1 : ℂ)))
                ⟨measurable_const.indicator MeasurableSet.univ, 1, fun _ => by simp⟩
                (hInd Set.univ MeasurableSet.univ)
              simpa using h0
            | insert q t hq ih =>
              have hq_bm : IsBoundedMeasurable (fun x => ((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
                  {y : X | ((q + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x) :=
                ⟨measurable_const.mul (measurable_const.indicator (measurableSet_le measurable_const hr)),
                  C / (2 ^ m : ℝ), fun x => by
                    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
                      Set.indicator_apply]
                    split_ifs
                    · simp
                    · simp; exact div_nonneg hC (by positivity)⟩
              have ht_bm : IsBoundedMeasurable (fun x => ∑ q' ∈ t, ((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
                  {y : X | ((q' + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x) :=
                ⟨Finset.measurable_sum _ fun q' _ => measurable_const.mul
                  (measurable_const.indicator (measurableSet_le measurable_const hr)),
                  (t.card : ℝ) * (C / (2 ^ m : ℝ)), fun x => by
                    calc ‖∑ q' ∈ t, _‖
                        ≤ ∑ q' ∈ t, ‖((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
                            {y : X | ((q' + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x‖ :=
                          norm_sum_le _ _
                      _ ≤ ∑ _q' ∈ t, (C / (2 ^ m : ℝ)) := Finset.sum_le_sum fun q' _ => by
                          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
                            Set.indicator_apply]
                          split_ifs
                          · simp
                          · simp; exact div_nonneg hC (by positivity)
                      _ = (t.card : ℝ) * (C / (2 ^ m : ℝ)) := by simp [nsmul_eq_mul]⟩
              have hq_P := hSmul ((C / (2 ^ m : ℝ) : ℝ) : ℂ)
                ({y : X | ((q + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)))
                ⟨measurable_const.indicator (measurableSet_le measurable_const hr), 1, fun x => by
                  rw [Set.indicator_apply]; split_ifs <;> simp⟩
                (hInd _ (measurableSet_le measurable_const hr))
              have hsum_ins : (fun x => ∑ q' ∈ insert q t, ((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
                  {y : X | ((q' + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x) =
                  fun x => (((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
                    {y : X | ((q + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x) +
                    ∑ q' ∈ t, ((C / (2 ^ m : ℝ) : ℝ) : ℂ) *
                      {y : X | ((q' + 1 : ℕ) : ℝ) * (C / (2 ^ m : ℝ)) ≤ r y}.indicator (fun _ => (1 : ℂ)) x := by
                ext x; exact Finset.sum_insert hq
              rw [hsum_ins]
              exact hAdd _ _ hq_bm ht_bm hq_P ih
          exact hfin (Finset.range (2 ^ m))
        refine hUnif stepFun (fun x => (r x : ℂ)) hstep_bm
          ⟨Complex.continuous_ofReal.measurable.comp hr, C, fun x => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hrbd x).1]; exact (hrbd x).2⟩
          hstep_P fun ε hε => ?_
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
        refine ⟨N₀, fun m hm x => ?_⟩
        by_cases hC0 : C = 0
        · have hrx0 : r x = 0 := le_antisymm (hC0 ▸ (hrbd x).2) (hrbd x).1
          simp [stepFun, hC0, hrx0, hε.le]
        · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
          let δ : ℝ := C / (2 ^ m : ℝ)
          have hδpos : 0 < δ := by positivity
          let k₀ : ℕ := Nat.floor (r x / δ)
          have hk₀_le : k₀ ≤ 2 ^ m := by
            have h1 : r x / δ ≤ ((2 ^ m : ℕ) : ℝ) := by
              rw [div_le_iff₀ hδpos]
              have : ((2 ^ m : ℕ) : ℝ) * δ = C := by
                dsimp [δ]; push_cast; field_simp [(by positivity : (2 ^ m : ℝ) ≠ 0)]
              rw [this]; exact (hrbd x).2
            exact Nat.floor_le_of_le h1
          have hsum_val : stepFun m x = ((k₀ : ℝ) * δ : ℝ) := by
            have hcard : (Finset.filter (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * δ ≤ r x) (Finset.range (2 ^ m))).card = k₀ := by
              have hset : Finset.filter (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * δ ≤ r x) (Finset.range (2 ^ m)) =
                  Finset.range k₀ := by
                ext q
                simp only [Finset.mem_filter, Finset.mem_range]
                constructor
                · rintro ⟨_, hq⟩
                  have hq' : ((q + 1 : ℕ) : ℝ) ≤ r x / δ := (le_div_iff₀ hδpos).mpr hq
                  have hle : q + 1 ≤ k₀ := Nat.le_floor hq'
                  omega
                · intro hq
                  refine ⟨lt_of_lt_of_le hq hk₀_le, ?_⟩
                  have hle : ((q + 1 : ℕ) : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hq
                  exact (le_div_iff₀ hδpos).mp (hle.trans (Nat.floor_le (div_nonneg (hrbd x).1 hδpos.le)))
              rw [hset, Finset.card_range]
            dsimp [stepFun]
            have hrew : (∑ q ∈ Finset.range (2 ^ m), ((δ : ℝ) : ℂ) *
                {y : X | ((q + 1 : ℕ) : ℝ) * δ ≤ r y}.indicator (fun _ => (1 : ℂ)) x) =
                ∑ q ∈ Finset.filter (fun q : ℕ => ((q + 1 : ℕ) : ℝ) * δ ≤ r x) (Finset.range (2 ^ m)), ((δ : ℝ) : ℂ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Set.indicator_apply]
              simp only [Set.mem_ofPred_eq]
              split_ifs <;> simp
            rw [hrew, Finset.sum_const, hcard, nsmul_eq_mul]
            push_cast; ring
          rw [hsum_val, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hlo : (k₀ : ℝ) * δ ≤ r x :=
            (le_div_iff₀ hδpos).mp (Nat.floor_le (div_nonneg (hrbd x).1 hδpos.le))
          have hhi : r x < ((k₀ : ℝ) + 1) * δ :=
            (div_lt_iff₀ hδpos).mp (Nat.lt_floor_add_one (r x / δ))
          have habs : |(k₀ : ℝ) * δ - r x| ≤ δ := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
          have hδ_le : δ ≤ ε := by
            dsimp [δ]
            have hpow : (N₀ : ℝ) ≤ (2 ^ m : ℝ) := by
              have h1 : N₀ ≤ m := hm
              have h2 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
              exact_mod_cast le_trans h1 h2
            rw [div_le_iff₀ (by positivity)]
            have hlt : C / ε < (2 ^ m : ℝ) := lt_of_lt_of_le hN₀ hpow
            have := (div_lt_iff₀ hε).mp hlt
            linarith
          exact habs.trans hδ_le
      -- Now extend to all bounded measurable complex functions via `re⁺ - re⁻ + I * (im⁺ - im⁻)`
      intro f hf
      rcases hf with ⟨hm, C, hC⟩
      have hC0 : 0 ≤ max C 0 := le_max_right _ _
      let C' := max C 0
      have hC' : ∀ x, ‖f x‖ ≤ C' := fun x => (hC x).trans (le_max_left _ _)
      let reP : X → ℝ := fun x => max (f x).re 0
      let reM : X → ℝ := fun x => max (-(f x).re) 0
      let imP : X → ℝ := fun x => max (f x).im 0
      let imM : X → ℝ := fun x => max (-(f x).im) 0
      have hreP_bd : ∀ x, ‖(reP x : ℂ)‖ ≤ C' := fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((Complex.re_le_norm (f x)).trans (hC' x)) hC0
      have hreM_bd : ∀ x, ‖(reM x : ℂ)‖ ≤ C' := fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [(abs_le.mp (Complex.abs_re_le_norm (f x))).1, hC' x]) hC0
      have himP_bd : ∀ x, ‖(imP x : ℂ)‖ ≤ C' := fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le ((Complex.im_le_norm (f x)).trans (hC' x)) hC0
      have himM_bd : ∀ x, ‖(imM x : ℂ)‖ ≤ C' := fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [(abs_le.mp (Complex.abs_im_le_norm (f x))).1, hC' x]) hC0
      have hreP := hnonneg reP C' hC0 ((Complex.continuous_re.measurable.comp hm).max measurable_const)
        (fun x => ⟨le_max_right _ _, max_le ((Complex.re_le_norm (f x)).trans (hC' x)) hC0⟩)
      have hreM := hnonneg reM C' hC0 (((Complex.continuous_re.measurable.comp hm).neg).max measurable_const)
        (fun x => ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp (Complex.abs_re_le_norm (f x))).1, hC' x]) hC0⟩)
      have himP := hnonneg imP C' hC0 ((Complex.continuous_im.measurable.comp hm).max measurable_const)
        (fun x => ⟨le_max_right _ _, max_le ((Complex.im_le_norm (f x)).trans (hC' x)) hC0⟩)
      have himM := hnonneg imM C' hC0 (((Complex.continuous_im.measurable.comp hm).neg).max measurable_const)
        (fun x => ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp (Complex.abs_im_le_norm (f x))).1, hC' x]) hC0⟩)
      have hreP_bm : IsBoundedMeasurable (fun x => (reP x : ℂ)) :=
        ⟨Complex.continuous_ofReal.measurable.comp ((Complex.continuous_re.measurable.comp hm).max measurable_const),
          C', hreP_bd⟩
      have hreM_bm : IsBoundedMeasurable (fun x => (reM x : ℂ)) :=
        ⟨Complex.continuous_ofReal.measurable.comp (((Complex.continuous_re.measurable.comp hm).neg).max measurable_const),
          C', hreM_bd⟩
      have himP_bm : IsBoundedMeasurable (fun x => (imP x : ℂ)) :=
        ⟨Complex.continuous_ofReal.measurable.comp ((Complex.continuous_im.measurable.comp hm).max measurable_const),
          C', himP_bd⟩
      have himM_bm : IsBoundedMeasurable (fun x => (imM x : ℂ)) :=
        ⟨Complex.continuous_ofReal.measurable.comp (((Complex.continuous_im.measurable.comp hm).neg).max measurable_const),
          C', himM_bd⟩
      have hre_P := hAdd _ _ hreP_bm
        ⟨measurable_const.mul hreM_bm.1, C', fun x => by simpa [norm_mul] using hreM_bd x⟩
        hreP (hSmul (-1) _ hreM_bm hreM)
      have him_P := hAdd _ _ himP_bm
        ⟨measurable_const.mul himM_bm.1, C', fun x => by simpa [norm_mul] using himM_bd x⟩
        himP (hSmul (-1) _ himM_bm himM)
      have hre_bm : IsBoundedMeasurable (fun x => (reP x : ℂ) + (-1 : ℂ) * (reM x : ℂ)) :=
        ⟨hreP_bm.1.add (measurable_const.mul hreM_bm.1), 2 * C', fun x => by
          calc ‖(reP x : ℂ) + (-1 : ℂ) * (reM x : ℂ)‖
              ≤ ‖(reP x : ℂ)‖ + ‖(-1 : ℂ) * (reM x : ℂ)‖ := norm_add_le _ _
            _ = ‖(reP x : ℂ)‖ + ‖(reM x : ℂ)‖ := by rw [norm_mul, norm_neg, norm_one, one_mul]
            _ ≤ C' + C' := add_le_add (hreP_bd x) (hreM_bd x)
            _ = 2 * C' := by ring⟩
      have him_bm : IsBoundedMeasurable (fun x => (imP x : ℂ) + (-1 : ℂ) * (imM x : ℂ)) :=
        ⟨himP_bm.1.add (measurable_const.mul himM_bm.1), 2 * C', fun x => by
          calc ‖(imP x : ℂ) + (-1 : ℂ) * (imM x : ℂ)‖
              ≤ ‖(imP x : ℂ)‖ + ‖(-1 : ℂ) * (imM x : ℂ)‖ := norm_add_le _ _
            _ = ‖(imP x : ℂ)‖ + ‖(imM x : ℂ)‖ := by rw [norm_mul, norm_neg, norm_one, one_mul]
            _ ≤ C' + C' := add_le_add (himP_bd x) (himM_bd x)
            _ = 2 * C' := by ring⟩
      have hIim_P := hSmul Complex.I _ him_bm him_P
      have hIim_bm : IsBoundedMeasurable (fun x => Complex.I * ((imP x : ℂ) + (-1 : ℂ) * (imM x : ℂ))) :=
        ⟨measurable_const.mul him_bm.1, 2 * C', fun x => by
          rw [norm_mul, Complex.norm_I, one_mul]
          calc ‖(imP x : ℂ) + (-1 : ℂ) * (imM x : ℂ)‖
              ≤ ‖(imP x : ℂ)‖ + ‖(-1 : ℂ) * (imM x : ℂ)‖ := norm_add_le _ _
            _ = ‖(imP x : ℂ)‖ + ‖(imM x : ℂ)‖ := by rw [norm_mul, norm_neg, norm_one, one_mul]
            _ ≤ C' + C' := add_le_add (himP_bd x) (himM_bd x)
            _ = 2 * C' := by ring⟩
      have htot := hAdd _ _ hre_bm hIim_bm hre_P hIim_P
      have hfeq : (fun x => ((reP x : ℂ) + (-1 : ℂ) * (reM x : ℂ)) +
          Complex.I * ((imP x : ℂ) + (-1 : ℂ) * (imM x : ℂ))) = f := by
        ext x
        apply Complex.ext <;> simp [reP, reM, imP, imM, max_def] <;> split_ifs <;> linarith
      rwa [hfeq] at htot
    -- Helper: boundedness & uniform convergence of conditional expectations
    have hce_bound : ∀ (h : X → ℂ) (C : ℝ), 0 ≤ C → IsBoundedMeasurable h → (∀ x, ‖h x‖ ≤ C) →
        ∀ᵐ x ∂μ, ‖μ[h | mI.ms] x‖ ≤ C :=
      fun h C hC hh hbd => ae_norm_condExp_le_of_bound mI hC hh hbd
    -- First extend `f` for fixed indicator `g = 1_F`, then extend `g` for fixed bounded `f`
    have hstep_f : ∀ (F : Set X), MeasurableSet F →
        ∀ (f : X → ℂ), IsBoundedMeasurable f →
          (∫ p : X × X, f p.1 * F.indicator (fun _ => (1 : ℂ)) p.2 ∂ν₁) =
            ∫ x : X, μ[f | mI.ms] x * μ[F.indicator (fun _ => (1 : ℂ)) | mI.ms] x ∂μ := by
      intro F hF
      classical
      let gF : X → ℂ := F.indicator (fun _ => (1 : ℂ))
      have hgF_bm : IsBoundedMeasurable gF :=
        ⟨measurable_const.indicator hF, 1, fun x => by
          dsimp only [gF]; rw [Set.indicator_apply]; split_ifs <;> simp⟩
      have hgF_ce_bd : ∀ᵐ x ∂μ, ‖μ[gF | mI.ms] x‖ ≤ 1 :=
        hce_bound gF 1 zero_le_one hgF_bm (fun x => by
          dsimp only [gF]; rw [Set.indicator_apply]; split_ifs <;> simp)
      refine hextend_one (fun f => (∫ p : X × X, f p.1 * gF p.2 ∂ν₁) =
          ∫ x : X, μ[f | mI.ms] x * μ[gF | mI.ms] x ∂μ)
        (fun E hE => hind_pair E F hE hF) ?_ ?_ ?_
      · intro u v hu hv hPu hPv
        have hint_p : ∀ w, IsBoundedMeasurable w → Integrable (fun p : X × X => w p.1 * gF p.2) ν₁ :=
          fun w hw => Integrable.of_bound
            ((hw.1.comp measurable_fst).mul (hgF_bm.1.comp measurable_snd)).aestronglyMeasurable
            (max hw.2.choose 0) (Eventually.of_forall fun p => by
              rw [norm_mul]
              have h1 : ‖w p.1‖ ≤ max hw.2.choose 0 := (hw.2.choose_spec p.1).trans (le_max_left _ _)
              have h2 : ‖gF p.2‖ ≤ 1 := by
                dsimp only [gF]; rw [Set.indicator_apply]; split_ifs <;> simp
              calc ‖w p.1‖ * ‖gF p.2‖ ≤ max hw.2.choose 0 * 1 :=
                    mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
                _ = max hw.2.choose 0 := mul_one _)
        have hint_ce : ∀ w, IsBoundedMeasurable w → Integrable (fun x => μ[w | mI.ms] x * μ[gF | mI.ms] x) μ :=
          fun w hw => by
            let C := max hw.2.choose 0
            refine Integrable.of_bound
              ((stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable.mul
                (stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable) C ?_
            filter_upwards [hce_bound w C (le_max_right _ _) hw
              (fun x => (hw.2.choose_spec x).trans (le_max_left _ _)), hgF_ce_bd] with x hx1 hx2
            rw [norm_mul]; nlinarith [norm_nonneg (μ[w | mI.ms] x), norm_nonneg (μ[gF | mI.ms] x)]
        have hLHS : (∫ p : X × X, (u p.1 + v p.1) * gF p.2 ∂ν₁) =
            (∫ p : X × X, u p.1 * gF p.2 ∂ν₁) + (∫ p : X × X, v p.1 * gF p.2 ∂ν₁) := by
          simp_rw [add_mul]
          exact integral_add (hint_p u hu) (hint_p v hv)
        have hRHS : (∫ x : X, μ[fun x => u x + v x | mI.ms] x * μ[gF | mI.ms] x ∂μ) =
            (∫ x : X, μ[u | mI.ms] x * μ[gF | mI.ms] x ∂μ) + (∫ x : X, μ[v | mI.ms] x * μ[gF | mI.ms] x ∂μ) := by
          have hadd_ae := condExp_add (hu.integrable (μ := μ)) (hv.integrable (μ := μ)) mI.ms
          rw [integral_congr_ae (hadd_ae.mono fun x hx => by
            change μ[u + v | mI.ms] x * μ[gF | mI.ms] x = _
            rw [hx, Pi.add_apply, add_mul])]
          exact integral_add (hint_ce u hu) (hint_ce v hv)
        rw [hLHS, hRHS, hPu, hPv]
      · intro c u hu hPu
        have hLHS : (∫ p : X × X, (c * u p.1) * gF p.2 ∂ν₁) = c * ∫ p : X × X, u p.1 * gF p.2 ∂ν₁ := by
          simp_rw [mul_assoc]; exact integral_const_mul c _
        have hRHS : (∫ x : X, μ[fun x => c * u x | mI.ms] x * μ[gF | mI.ms] x ∂μ) =
            c * ∫ x : X, μ[u | mI.ms] x * μ[gF | mI.ms] x ∂μ := by
          have hsmul_ae := condExp_smul (μ := μ) c u mI.ms
          rw [integral_congr_ae (hsmul_ae.mono fun x hx => by
            change μ[c • u | mI.ms] x * μ[gF | mI.ms] x = _
            rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc])]
          exact integral_const_mul c _
        rw [hLHS, hRHS, hPu]
      · intro u f hu hf hPu hunif
        apply eq_of_forall_dist_le
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := hunif (ε / 2) (by linarith)
        have hdiff_p : ‖(∫ p : X × X, u N₀ p.1 * gF p.2 ∂ν₁) - (∫ p : X × X, f p.1 * gF p.2 ∂ν₁)‖ ≤ ε / 2 := by
          have hint_u : Integrable (fun p : X × X => u N₀ p.1 * gF p.2) ν₁ :=
            Integrable.of_bound (((hu N₀).1.comp measurable_fst).mul (hgF_bm.1.comp measurable_snd)).aestronglyMeasurable
              (max (hu N₀).2.choose 0) (Eventually.of_forall fun p => by
                rw [norm_mul]
                have h1 : ‖u N₀ p.1‖ ≤ max (hu N₀).2.choose 0 := ((hu N₀).2.choose_spec p.1).trans (le_max_left _ _)
                have h2 : ‖gF p.2‖ ≤ 1 := by
                  dsimp only [gF]; rw [Set.indicator_apply]; split_ifs <;> simp
                calc ‖u N₀ p.1‖ * ‖gF p.2‖ ≤ max (hu N₀).2.choose 0 * 1 :=
                      mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
                  _ = max (hu N₀).2.choose 0 := mul_one _)
          have hint_f : Integrable (fun p : X × X => f p.1 * gF p.2) ν₁ :=
            Integrable.of_bound ((hf.1.comp measurable_fst).mul (hgF_bm.1.comp measurable_snd)).aestronglyMeasurable
              (max hf.2.choose 0) (Eventually.of_forall fun p => by
                rw [norm_mul]
                have h1 : ‖f p.1‖ ≤ max hf.2.choose 0 := (hf.2.choose_spec p.1).trans (le_max_left _ _)
                have h2 : ‖gF p.2‖ ≤ 1 := by
                  dsimp only [gF]; rw [Set.indicator_apply]; split_ifs <;> simp
                calc ‖f p.1‖ * ‖gF p.2‖ ≤ max hf.2.choose 0 * 1 :=
                      mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _)
                  _ = max hf.2.choose 0 := mul_one _)
          rw [← integral_sub hint_u hint_f]
          calc ‖∫ p : X × X, (u N₀ p.1 * gF p.2 - f p.1 * gF p.2) ∂ν₁‖
              ≤ ∫ p : X × X, ‖u N₀ p.1 * gF p.2 - f p.1 * gF p.2‖ ∂ν₁ := norm_integral_le_integral_norm _
            _ ≤ ∫ _ : X × X, (ε / 2) ∂ν₁ := integral_mono (hint_u.sub hint_f).norm (integrable_const _) fun p => by
                rw [← sub_mul, norm_mul]
                have h1 := hN₀ N₀ le_rfl p.1
                have h2 : ‖gF p.2‖ ≤ 1 := by
                  dsimp only [gF]; rw [Set.indicator_apply]; split_ifs <;> simp
                nlinarith [norm_nonneg (u N₀ p.1 - f p.1), norm_nonneg (gF p.2)]
            _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
        have hdiff_ce : ‖(∫ x : X, μ[u N₀ | mI.ms] x * μ[gF | mI.ms] x ∂μ) -
            (∫ x : X, μ[f | mI.ms] x * μ[gF | mI.ms] x ∂μ)‖ ≤ ε / 2 := by
          have hint_ce : ∀ w, IsBoundedMeasurable w → Integrable (fun x => μ[w | mI.ms] x * μ[gF | mI.ms] x) μ :=
            fun w hw => by
              let C := max hw.2.choose 0
              refine Integrable.of_bound
                ((stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable.mul
                  (stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable) C ?_
              filter_upwards [hce_bound w C (le_max_right _ _) hw
                (fun x => (hw.2.choose_spec x).trans (le_max_left _ _)), hgF_ce_bd] with x hx1 hx2
              rw [norm_mul]; nlinarith [norm_nonneg (μ[w | mI.ms] x), norm_nonneg (μ[gF | mI.ms] x)]
          have hsub_ce := condExp_sub ((hu N₀).integrable (μ := μ)) (hf.integrable (μ := μ)) mI.ms
          have hsub_bm : IsBoundedMeasurable (fun x => u N₀ x - f x) :=
            ⟨(hu N₀).1.sub hf.1, ε / 2, fun x => hN₀ N₀ le_rfl x⟩
          have hsub_bd := hce_bound _ (ε / 2) (by linarith) hsub_bm (fun x => hN₀ N₀ le_rfl x)
          rw [← integral_sub (hint_ce _ (hu N₀)) (hint_ce _ hf)]
          calc ‖∫ x : X, (μ[u N₀ | mI.ms] x * μ[gF | mI.ms] x - μ[f | mI.ms] x * μ[gF | mI.ms] x) ∂μ‖
              ≤ ∫ x : X, ‖μ[u N₀ | mI.ms] x * μ[gF | mI.ms] x - μ[f | mI.ms] x * μ[gF | mI.ms] x‖ ∂μ :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _ : X, (ε / 2) ∂μ := by
                refine integral_mono_ae ((hint_ce _ (hu N₀)).sub (hint_ce _ hf)).norm (integrable_const _) ?_
                filter_upwards [hsub_ce, hsub_bd, hgF_ce_bd] with x hx1 hx2 hx3
                rw [← sub_mul, norm_mul]
                have hce_eq : μ[u N₀ | mI.ms] x - μ[f | mI.ms] x = μ[fun y => u N₀ y - f y | mI.ms] x := hx1.symm
                rw [hce_eq]
                nlinarith [norm_nonneg (μ[fun y => u N₀ y - f y | mI.ms] x), norm_nonneg (μ[gF | mI.ms] x)]
            _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
        rw [dist_eq_norm]
        calc ‖(∫ p : X × X, f p.1 * gF p.2 ∂ν₁) - (∫ x : X, μ[f | mI.ms] x * μ[gF | mI.ms] x ∂μ)‖
            = ‖((∫ p : X × X, f p.1 * gF p.2 ∂ν₁) - (∫ p : X × X, u N₀ p.1 * gF p.2 ∂ν₁)) +
               ((∫ x : X, μ[u N₀ | mI.ms] x * μ[gF | mI.ms] x ∂μ) - (∫ x : X, μ[f | mI.ms] x * μ[gF | mI.ms] x ∂μ))‖ := by
              rw [hPu N₀]; congr 1; ring
          _ ≤ ‖(∫ p : X × X, f p.1 * gF p.2 ∂ν₁) - (∫ p : X × X, u N₀ p.1 * gF p.2 ∂ν₁)‖ +
              ‖(∫ x : X, μ[u N₀ | mI.ms] x * μ[gF | mI.ms] x ∂μ) - (∫ x : X, μ[f | mI.ms] x * μ[gF | mI.ms] x ∂μ)‖ :=
              norm_add_le _ _
          _ ≤ ε / 2 + ε / 2 := by rw [norm_sub_rev]; linarith
          _ = ε := by ring
    -- Now fix arbitrary bounded measurable `f` and extend `g` from indicators `1_F` to all bounded `g`!
    intro f g hf hg
    let Cf := max hf.2.choose 0
    have hf_bd : ∀ x, ‖f x‖ ≤ Cf := fun x => (hf.2.choose_spec x).trans (le_max_left _ _)
    have hf_ce_bd : ∀ᵐ x ∂μ, ‖μ[f | mI.ms] x‖ ≤ Cf := hce_bound f Cf (le_max_right _ _) hf hf_bd
    refine hextend_one (fun g => (∫ p : X × X, f p.1 * g p.2 ∂ν₁) =
        ∫ x : X, μ[f | mI.ms] x * μ[g | mI.ms] x ∂μ)
      (fun F hF => hstep_f F hF f hf) ?_ ?_ ?_ g hg
    · intro u v hu hv hPu hPv
      have hint_p : ∀ w, IsBoundedMeasurable w → Integrable (fun p : X × X => f p.1 * w p.2) ν₁ :=
        fun w hw => Integrable.of_bound
          ((hf.1.comp measurable_fst).mul (hw.1.comp measurable_snd)).aestronglyMeasurable
          (Cf * max hw.2.choose 0) (Eventually.of_forall fun p => by
            rw [norm_mul]
            exact mul_le_mul (hf_bd p.1) ((hw.2.choose_spec p.2).trans (le_max_left _ _))
              (norm_nonneg _) (le_max_right _ _))
      have hint_ce : ∀ w, IsBoundedMeasurable w → Integrable (fun x => μ[f | mI.ms] x * μ[w | mI.ms] x) μ :=
        fun w hw => by
          let C := max hw.2.choose 0
          refine Integrable.of_bound
            ((stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable.mul
              (stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable) (Cf * C) ?_
          filter_upwards [hf_ce_bd, hce_bound w C (le_max_right _ _) hw
            (fun x => (hw.2.choose_spec x).trans (le_max_left _ _))] with x hx1 hx2
          rw [norm_mul]; exact mul_le_mul hx1 hx2 (norm_nonneg _) (le_max_right _ _)
      have hLHS : (∫ p : X × X, f p.1 * (u p.2 + v p.2) ∂ν₁) =
          (∫ p : X × X, f p.1 * u p.2 ∂ν₁) + (∫ p : X × X, f p.1 * v p.2 ∂ν₁) := by
        simp_rw [mul_add]
        exact integral_add (hint_p u hu) (hint_p v hv)
      have hRHS : (∫ x : X, μ[f | mI.ms] x * μ[fun x => u x + v x | mI.ms] x ∂μ) =
          (∫ x : X, μ[f | mI.ms] x * μ[u | mI.ms] x ∂μ) + (∫ x : X, μ[f | mI.ms] x * μ[v | mI.ms] x ∂μ) := by
        have hadd_ae := condExp_add (hu.integrable (μ := μ)) (hv.integrable (μ := μ)) mI.ms
        rw [integral_congr_ae (hadd_ae.mono fun x hx => by
          change μ[f | mI.ms] x * μ[u + v | mI.ms] x = _
          rw [hx, Pi.add_apply, mul_add])]
        exact integral_add (hint_ce u hu) (hint_ce v hv)
      rw [hLHS, hRHS, hPu, hPv]
    · intro c u hu hPu
      have hLHS : (∫ p : X × X, f p.1 * (c * u p.2) ∂ν₁) = c * ∫ p : X × X, f p.1 * u p.2 ∂ν₁ := by
        simp_rw [← mul_assoc, mul_comm (f _) c, mul_assoc]; exact integral_const_mul c _
      have hRHS : (∫ x : X, μ[f | mI.ms] x * μ[fun x => c * u x | mI.ms] x ∂μ) =
          c * ∫ x : X, μ[f | mI.ms] x * μ[u | mI.ms] x ∂μ := by
        have hsmul_ae := condExp_smul (μ := μ) c u mI.ms
        rw [integral_congr_ae (hsmul_ae.mono fun x hx => by
          change μ[f | mI.ms] x * μ[c • u | mI.ms] x = _
          rw [hx, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ c, mul_assoc])]
        exact integral_const_mul c _
      rw [hLHS, hRHS, hPu]
    · intro u g hu hg hPu hunif
      apply eq_of_forall_dist_le
      intro ε hε
      have hCf1 : 0 < Cf + 1 := by linarith [le_max_right hf.2.choose 0]
      obtain ⟨N₀, hN₀⟩ := hunif (ε / (2 * (Cf + 1))) (by positivity)
      have hdiff_p : ‖(∫ p : X × X, f p.1 * u N₀ p.2 ∂ν₁) - (∫ p : X × X, f p.1 * g p.2 ∂ν₁)‖ ≤ ε / 2 := by
        have hint_p : ∀ w, IsBoundedMeasurable w → Integrable (fun p : X × X => f p.1 * w p.2) ν₁ :=
          fun w hw => Integrable.of_bound
            ((hf.1.comp measurable_fst).mul (hw.1.comp measurable_snd)).aestronglyMeasurable
            (Cf * max hw.2.choose 0) (Eventually.of_forall fun p => by
              rw [norm_mul]
              exact mul_le_mul (hf_bd p.1) ((hw.2.choose_spec p.2).trans (le_max_left _ _))
                (norm_nonneg _) (le_max_right _ _))
        rw [← integral_sub (hint_p _ (hu N₀)) (hint_p _ hg)]
        calc ‖∫ p : X × X, (f p.1 * u N₀ p.2 - f p.1 * g p.2) ∂ν₁‖
            ≤ ∫ p : X × X, ‖f p.1 * u N₀ p.2 - f p.1 * g p.2‖ ∂ν₁ := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X × X, (ε / 2) ∂ν₁ := integral_mono ((hint_p _ (hu N₀)).sub (hint_p _ hg)).norm
              (integrable_const _) fun p => by
                rw [← mul_sub, norm_mul]
                calc ‖f p.1‖ * ‖u N₀ p.2 - g p.2‖
                    ≤ (Cf + 1) * (ε / (2 * (Cf + 1))) :=
                      mul_le_mul (by linarith [hf_bd p.1]) (hN₀ N₀ le_rfl p.2) (norm_nonneg _) hCf1.le
                  _ = ε / 2 := by field_simp [hCf1.ne']
          _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
      have hdiff_ce : ‖(∫ x : X, μ[f | mI.ms] x * μ[u N₀ | mI.ms] x ∂μ) -
          (∫ x : X, μ[f | mI.ms] x * μ[g | mI.ms] x ∂μ)‖ ≤ ε / 2 := by
        have hint_ce : ∀ w, IsBoundedMeasurable w → Integrable (fun x => μ[f | mI.ms] x * μ[w | mI.ms] x) μ :=
          fun w hw => by
            let C := max hw.2.choose 0
            refine Integrable.of_bound
              ((stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable.mul
                (stronglyMeasurable_condExp.mono mI.le).aestronglyMeasurable) (Cf * C) ?_
            filter_upwards [hf_ce_bd, hce_bound w C (le_max_right _ _) hw
              (fun x => (hw.2.choose_spec x).trans (le_max_left _ _))] with x hx1 hx2
            rw [norm_mul]; exact mul_le_mul hx1 hx2 (norm_nonneg _) (le_max_right _ _)
        have hsub_ce := condExp_sub ((hu N₀).integrable (μ := μ)) (hg.integrable (μ := μ)) mI.ms
        have hsub_bm : IsBoundedMeasurable (fun x => u N₀ x - g x) :=
          ⟨(hu N₀).1.sub hg.1, ε / (2 * (Cf + 1)), fun x => hN₀ N₀ le_rfl x⟩
        have hsub_bd := hce_bound _ (ε / (2 * (Cf + 1))) (by positivity) hsub_bm (fun x => hN₀ N₀ le_rfl x)
        rw [← integral_sub (hint_ce _ (hu N₀)) (hint_ce _ hg)]
        calc ‖∫ x : X, (μ[f | mI.ms] x * μ[u N₀ | mI.ms] x - μ[f | mI.ms] x * μ[g | mI.ms] x) ∂μ‖
            ≤ ∫ x : X, ‖μ[f | mI.ms] x * μ[u N₀ | mI.ms] x - μ[f | mI.ms] x * μ[g | mI.ms] x‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ : X, (ε / 2) ∂μ := by
              refine integral_mono_ae ((hint_ce _ (hu N₀)).sub (hint_ce _ hg)).norm (integrable_const _) ?_
              filter_upwards [hf_ce_bd, hsub_ce, hsub_bd] with x hx1 hx2 hx3
              rw [← mul_sub, norm_mul]
              have hce_eq : μ[u N₀ | mI.ms] x - μ[g | mI.ms] x = μ[fun y => u N₀ y - g y | mI.ms] x := hx2.symm
              rw [hce_eq]
              calc ‖μ[f | mI.ms] x‖ * ‖μ[fun y => u N₀ y - g y | mI.ms] x‖
                  ≤ (Cf + 1) * (ε / (2 * (Cf + 1))) :=
                    mul_le_mul (by linarith) hx3 (norm_nonneg _) hCf1.le
                _ = ε / 2 := by field_simp [hCf1.ne']
          _ = ε / 2 := by rw [integral_const, probReal_univ, one_smul]
      rw [dist_eq_norm]
      calc ‖(∫ p : X × X, f p.1 * g p.2 ∂ν₁) - (∫ x : X, μ[f | mI.ms] x * μ[g | mI.ms] x ∂μ)‖
          = ‖((∫ p : X × X, f p.1 * g p.2 ∂ν₁) - (∫ p : X × X, f p.1 * u N₀ p.2 ∂ν₁)) +
             ((∫ x : X, μ[f | mI.ms] x * μ[u N₀ | mI.ms] x ∂μ) - (∫ x : X, μ[f | mI.ms] x * μ[g | mI.ms] x ∂μ))‖ := by
            rw [hPu N₀]; congr 1; ring
        _ ≤ ‖(∫ p : X × X, f p.1 * g p.2 ∂ν₁) - (∫ p : X × X, f p.1 * u N₀ p.2 ∂ν₁)‖ +
            ‖(∫ x : X, μ[f | mI.ms] x * μ[u N₀ | mI.ms] x ∂μ) - (∫ x : X, μ[f | mI.ms] x * μ[g | mI.ms] x ∂μ)‖ :=
            norm_add_le _ _
        _ ≤ ε / 2 + ε / 2 := by rw [norm_sub_rev]; linarith
        _ = ε := by ring
  · simpa [hm₀, testTuple] using hlim m₀

/-! ### Part 4: Tail-extremum selection & main Section 2 theorems -/

/-- Section 2 zero-limit criterion (used in §6 Theorem 7):
If `g` is a bounded measurable tuple with `A_N(g) → 0` in `L²(μ)` such that
`∫ ∏ g_i(x_i) dlam = 0` for every selected joining `lam : SelectedJoining sys W` with pair
marginals, then `A_N(g)(x) → 0` for `μ`-a.e. `x`. -/
theorem ae_tendsto_zero_of_all_selected_zero
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (g : Fin k → X → ℂ) (hg : ∀ i : Fin k, IsBoundedMeasurable (g i))
    (hnorm : Tendsto (fun N : ℕ => ∫ x : X, ‖ergodicAverage sys g N x‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hzero : ∀ lam : SelectedJoining sys W, lam.HasPairMarginals →
      (∫ y : Fin k → X, ∏ i : Fin k, g i (y i) ∂lam.law) = 0) :
    ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => ergodicAverage sys g N x) atTop (𝓝 0) := by
  -- Helper: for any unit complex scalar `α` (`‖α‖ = 1`), the real part of `α * A_N(g)` has `limsup ≤ 0` a.e.
  have hlimsup_le_zero : ∀ α : ℂ, ‖α‖ = 1 →
      ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (α * ergodicAverage sys g N x).re ≤ ε := by
    intro α hα
    by_contra hnot
    -- Bound on `ergodicAverage sys g N x`
    let M : ℝ := ∏ i : Fin k, max (hg i).2.choose 0
    have hM0 : 0 ≤ M := Finset.prod_nonneg fun i _ => le_max_right _ _
    have havg_bd : ∀ N x, ‖ergodicAverage sys g N x‖ ≤ M := by
      intro N x
      unfold ergodicAverage
      by_cases hN : N = 0
      · simp [hN, hM0]
      · rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.range N, ∏ i : Fin k, g i ((sys.S i)^[n + 1] x)‖
            ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, ‖∏ i : Fin k, g i ((sys.S i)^[n + 1] x)‖ := by
              gcongr; exact norm_sum_le _ _
          _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.range N, M := by
              gcongr with n _
              rw [norm_prod]
              dsimp only [M]
              gcongr with i _
              exact ((hg i).2.choose_spec _).trans (le_max_left _ _)
          _ = M := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hNpos.ne', one_mul]
    let u : ℕ → X → ℝ := fun N x => (α * ergodicAverage sys g N x).re
    have havg_meas : ∀ N, Measurable (fun x => ergodicAverage sys g N x) := fun N => by
      unfold ergodicAverage
      exact measurable_const.mul (Finset.measurable_sum _ fun n _ =>
        Finset.measurable_prod _ fun i _ => (hg i).1.comp ((sys.S i).measurable.iterate (n + 1)))
    have hu_meas : ∀ N, Measurable (u N) := fun N =>
      Complex.continuous_re.measurable.comp (measurable_const.mul (havg_meas N))
    have hu_bd : ∀ N x, |u N x| ≤ M := fun N x => by
      dsimp [u]
      calc |(α * ergodicAverage sys g N x).re|
          ≤ ‖α * ergodicAverage sys g N x‖ := Complex.abs_re_le_norm _
        _ = ‖ergodicAverage sys g N x‖ := by rw [norm_mul, hα, one_mul]
        _ ≤ M := havg_bd N x
    -- Define `L(x) = inf_m sup_{n ≥ m} max 0 (u n x)` in `[0, M]`
    let L : X → ℝ := fun x => ⨅ m : ℕ, ⨆ n : {n : ℕ // m ≤ n}, max 0 (u n.1 x)
    have hsup_bdd : ∀ m x, BddAbove (Set.range fun n : {n : ℕ // m ≤ n} => max 0 (u n.1 x)) :=
      fun m x => ⟨M, by rintro _ ⟨n, rfl⟩; exact max_le hM0 (le_trans (le_abs_self _) (hu_bd n.1 x))⟩
    have hinf_bdd : ∀ x, BddBelow (Set.range fun m : ℕ => ⨆ n : {n : ℕ // m ≤ n}, max 0 (u n.1 x)) :=
      fun x => ⟨0, by rintro _ ⟨m, rfl⟩; exact le_ciSup_of_le (hsup_bdd m x) ⟨m, le_rfl⟩ (le_max_left _ _)⟩
    have hL_nonneg : ∀ x, 0 ≤ L x := fun x =>
      le_ciInf fun m => le_ciSup_of_le (hsup_bdd m x) ⟨m, le_rfl⟩ (le_max_left _ _)
    have hL_le : ∀ x, L x ≤ M := fun x => by
      have : Nonempty {n : ℕ // 0 ≤ n} := ⟨⟨0, le_rfl⟩⟩
      exact ciInf_le_of_le (hinf_bdd x) 0 (ciSup_le fun n => max_le hM0 (le_trans (le_abs_self _) (hu_bd n.1 x)))
    have hL_meas : Measurable L :=
      Measurable.iInf fun m => Measurable.iSup fun n => measurable_const.max (hu_meas n.1)
    -- Show `L x > 0` on the positive-measure failure set, hence `∫ L dμ > 0`
    have hL_pos_set : {x : X | ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, u N x ≤ ε} ⊆ {x : X | 0 < L x} := by
      intro x hx
      push Not at hx
      rcases hx with ⟨ε, hε, hfreq⟩
      rw [Filter.frequently_atTop] at hfreq
      have hge : ε ≤ L x := by
        refine le_ciInf fun m => ?_
        obtain ⟨n, hnm, hne⟩ := hfreq m
        exact le_ciSup_of_le (hsup_bdd m x) ⟨n, hnm⟩ (le_trans hne.le (le_max_right _ _))
      exact lt_of_lt_of_le hε hge
    have hpos_meas : 0 < μ {x : X | 0 < L x} := by
      have hne0 : μ {x : X | ¬ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, u N x ≤ ε} ≠ 0 := by
        intro h0; exact hnot (ae_iff.mpr h0)
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne0) (measure_mono hL_pos_set)
    have hL_int_pos : 0 < ∫ x : X, L x ∂μ := by
      have hL_int : Integrable L μ :=
        Integrable.of_bound hL_meas.aestronglyMeasurable M
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hL_nonneg x)]; exact hL_le x)
      have hne0 : ¬ (L =ᵐ[μ] 0) := by
        intro h0
        have hnull : μ {x : X | 0 < L x} = 0 :=
          measure_mono_null (fun x hx => by
            intro heq
            change L x = 0 at heq
            have hpos : 0 < L x := hx
            linarith) h0
        exact hpos_meas.ne' hnull
      rcases lt_or_eq_of_le (integral_nonneg_of_ae (Eventually.of_forall hL_nonneg)) with hlt | heq
      · exact hlt
      · exfalso
        exact hne0 ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hL_nonneg) hL_int).mp heq.symm)
    -- Extract a deterministic subsequence `N_k` with `u (N_k) x → 0` a.e. (from `hnorm`)
    have hsub_zero : ∀ᵐ x ∂μ, ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, max 1 m ≤ n ∧ L x - ε ≤ u n x := by
      -- Even better: for EVERY `x`, if `L x > 0`, `u n x ≥ L x - ε` infinitely often!
      -- And if `L x = 0`, we use `u (N_k) x → 0` a.e. along a subsequence where `∫ ‖A_{N_k}‖² ≤ 2^{-k}`!
      have hex_sub : ∀ r : ℕ, ∃ M_r : ℕ, max 1 r ≤ M_r ∧
          (∫ x : X, ‖ergodicAverage sys g M_r x‖ ^ 2 ∂μ) < (1 / 2 : ℝ) ^ r := by
        intro r
        have h1 := (Metric.tendsto_atTop.mp hnorm) ((1 / 2 : ℝ) ^ r) (by positivity)
        rcases h1 with ⟨M₀, hM₀⟩
        refine ⟨max (max 1 r) M₀, le_max_left _ _, ?_⟩
        have hlt := hM₀ (max (max 1 r) M₀) (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
        exact hlt
      choose seq hseq_ge hseq_int using hex_sub
      have hae_seq : ∀ᵐ x ∂μ, Tendsto (fun r : ℕ => ‖ergodicAverage sys g (seq r) x‖ ^ 2) atTop (𝓝 0) := by
        -- Summable expectations `∑ ∫ ‖A_{seq r}‖² < ∞` imply `‖A_{seq r} x‖² → 0` a.e.
        have hseq_sq_meas : ∀ r : ℕ, Measurable (fun x : X => ‖ergodicAverage sys g (seq r) x‖ ^ 2) :=
          fun r => (havg_meas (seq r)).norm.pow_const 2
        have hsum_fin : (∑' r : ℕ, ∫⁻ x : X, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2) ∂μ) < ⊤ := by
          calc (∑' r : ℕ, ∫⁻ x : X, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2) ∂μ)
              = ∑' r : ℕ, ENNReal.ofReal (∫ x : X, ‖ergodicAverage sys g (seq r) x‖ ^ 2 ∂μ) := by
                congr 1; ext r
                exact (ofReal_integral_eq_lintegral_ofReal
                  (Integrable.of_bound (hseq_sq_meas r).aestronglyMeasurable
                    (M ^ 2) (Eventually.of_forall fun x => by
                      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                      exact pow_le_pow_left₀ (norm_nonneg _) (havg_bd _ x) 2))
                  (Eventually.of_forall fun _ => sq_nonneg _)).symm
            _ ≤ ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ r) :=
                tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal (hseq_int r).le
            _ = ENNReal.ofReal (∑' r : ℕ, (1 / 2 : ℝ) ^ r) :=
                (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
                  (summable_geometric_of_lt_one (by norm_num) (by norm_num))).symm
            _ < ⊤ := ENNReal.ofReal_lt_top
        have hlint_fin : (∫⁻ x : X, ∑' r : ℕ, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2) ∂μ) < ⊤ := by
          rw [lintegral_tsum (f := fun r x => ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2))
            fun r => (ENNReal.measurable_ofReal.comp (hseq_sq_meas r)).aemeasurable]
          exact hsum_fin
        have htsum_meas : Measurable (fun x : X => ∑' r : ℕ, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2)) := by
          have heq : (fun x : X => ∑' r : ℕ, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2)) =
              fun x : X => ⨆ s : Finset ℕ, ∑ r ∈ s, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2) := by
            ext x; exact tsum_eq_iSup_sum
          rw [heq]
          exact Measurable.iSup fun s => Finset.measurable_sum s fun r _ =>
            ENNReal.measurable_ofReal.comp (hseq_sq_meas r)
        have hae_fin : ∀ᵐ x ∂μ, (∑' r : ℕ, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2)) ≠ ⊤ :=
          (ae_lt_top htsum_meas hlint_fin.ne).mono fun _ hx => hx.ne
        filter_upwards [hae_fin] with x hx
        have hsumm : Summable (fun r : ℕ => ‖ergodicAverage sys g (seq r) x‖ ^ 2) := by
          refine summable_of_sum_le
            (c := (∑' r : ℕ, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2)).toReal)
            (fun _ => sq_nonneg _) fun s => ?_
          have h1 : ENNReal.ofReal (∑ r ∈ s, ‖ergodicAverage sys g (seq r) x‖ ^ 2) ≤
              ∑' r : ℕ, ENNReal.ofReal (‖ergodicAverage sys g (seq r) x‖ ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
            exact sum_le_tsum s
          have h2 := ENNReal.toReal_mono hx h1
          rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
        exact hsumm.tendsto_atTop_zero
      filter_upwards [hae_seq] with x hx m ε hε
      by_cases hLx : 0 < L x
      · let δ : ℝ := min ε (L x / 2)
        have hδ : 0 < δ := lt_min hε (by linarith)
        have hsup_ge : L x ≤ ⨆ n : {n : ℕ // max 1 m ≤ n}, max 0 (u n.1 x) :=
          ciInf_le (hinf_bdd x) (max 1 m)
        have hlt : L x - δ < ⨆ n : {n : ℕ // max 1 m ≤ n}, max 0 (u n.1 x) := by linarith
        have : Nonempty {n : ℕ // max 1 m ≤ n} := ⟨⟨max 1 m, le_rfl⟩⟩
        obtain ⟨⟨n, hnm⟩, hn⟩ := exists_lt_of_lt_ciSup hlt
        have hpos_val : 0 < L x - δ := by
          have : δ ≤ L x / 2 := min_le_right _ _
          linarith
        have hu_pos : 0 < u n x := by
          by_contra hle; push Not at hle
          rw [max_eq_left hle] at hn
          linarith
        rw [max_eq_right hu_pos.le] at hn
        exact ⟨n, hnm, by linarith [min_le_left ε (L x / 2)]⟩
      · have hLx0 : L x = 0 := le_antisymm (not_lt.mp hLx) (hL_nonneg x)
        have hsq := (Metric.tendsto_atTop.mp hx) (ε ^ 2) (by positivity)
        rcases hsq with ⟨R, hR⟩
        let r := max R (max 1 m)
        have hr_ge : max 1 m ≤ seq r := le_trans (le_trans (le_max_right R (max 1 m)) (le_max_right 1 r)) (hseq_ge r)
        have hlt := hR r (le_max_left R (max 1 m))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
        have hnorm_lt : ‖ergodicAverage sys g (seq r) x‖ < ε := by
          nlinarith [norm_nonneg (ergodicAverage sys g (seq r) x)]
        have hu_ge : -ε ≤ u (seq r) x := by
          have habs : |u (seq r) x| ≤ ‖ergodicAverage sys g (seq r) x‖ := by
            dsimp [u]
            calc |(α * ergodicAverage sys g (seq r) x).re|
                ≤ ‖α * ergodicAverage sys g (seq r) x‖ := Complex.abs_re_le_norm _
              _ = ‖ergodicAverage sys g (seq r) x‖ := by rw [norm_mul, hα, one_mul]
          linarith [(abs_le.mp habs).1]
        exact ⟨seq r, hr_ge, by linarith⟩
    -- Define measurable `N l x`: least `n ≥ max 1 l` with `L x - 1 / (l + 1) ≤ u n x`, else `max 1 l`
    classical
    let P : ℕ → ℕ → X → Prop := fun l n x => max 1 l ≤ n ∧ L x - ((l + 1 : ℕ) : ℝ)⁻¹ ≤ u n x
    have hP_meas : ∀ l n, MeasurableSet {x : X | P l n x} := fun l n =>
      (MeasurableSet.const _).inter (measurableSet_le (hL_meas.sub measurable_const) (hu_meas n))
    let N : ℕ → X → ℕ := fun l x =>
      if h : ∃ n : ℕ, P l n x then Nat.find h else max 1 l
    have hNm : ∀ l, Measurable (N l) := by
      intro l
      have hsing : ∀ m : ℕ, MeasurableSet (N l ⁻¹' {m}) := by
        intro m
        by_cases hm : m = max 1 l
        · have hset : N l ⁻¹' {m} =
              ({x : X | P l m x} ∩ ⋂ r < m, {x : X | ¬ P l r x}) ∪
              (⋂ r : ℕ, {x : X | ¬ P l r x}) := by
            ext x
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff,
              Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff, N]
            by_cases hex : ∃ n, P l n x
            · rw [dite_eq_left_of_eq_true (eq_true hex)]
              constructor
              · intro hfind
                left
                refine ⟨hfind ▸ Nat.find_spec hex, fun r hr => ?_⟩
                exact Nat.find_min hex (hfind.symm ▸ hr)
              · rintro (⟨hPm, hmin⟩ | hnone)
                · exact le_antisymm (Nat.find_min' hex hPm) (not_lt.mp fun hlt => hmin _ hlt (Nat.find_spec hex))
                · rcases hex with ⟨n, hn⟩; exact absurd hn (hnone n)
            · rw [dite_eq_right_of_eq_false (eq_false hex)]
              constructor
              · intro _; right; intro r hr; exact hex ⟨r, hr⟩
              · intro _; exact hm.symm
          rw [hset]
          exact ((hP_meas l m).inter (MeasurableSet.biInter (Set.to_countable _) fun r _ => (hP_meas l r).compl)).union
            (MeasurableSet.iInter fun r => (hP_meas l r).compl)
        · have hset : N l ⁻¹' {m} =
              {x : X | P l m x} ∩ ⋂ r < m, {x : X | ¬ P l r x} := by
            ext x
            simp only [Set.mem_preimage, Set.mem_inter_iff,
              Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff, N]
            by_cases hex : ∃ n, P l n x
            · rw [dite_eq_left_of_eq_true (eq_true hex)]
              constructor
              · intro hfind
                exact ⟨hfind ▸ Nat.find_spec hex, fun r hr => Nat.find_min hex (hfind.symm ▸ hr)⟩
              · rintro ⟨hPm, hmin⟩
                exact le_antisymm (Nat.find_min' hex hPm) (not_lt.mp fun hlt => hmin _ hlt (Nat.find_spec hex))
            · rw [dite_eq_right_of_eq_false (eq_false hex)]
              constructor
              · intro heq; exact absurd heq.symm hm
              · rintro ⟨hPm, _⟩; exact absurd ⟨m, hPm⟩ hex
          rw [hset]
          exact (hP_meas l m).inter (MeasurableSet.biInter (Set.to_countable _) fun r _ => (hP_meas l r).compl)
      intro s _
      have hs : N l ⁻¹' s = ⋃ m ∈ s, N l ⁻¹' {m} := by ext x; simp
      rw [hs]
      exact MeasurableSet.biUnion (Set.to_countable s) fun m _ => hsing m
    have hNge : ∀ l x, max 1 l ≤ N l x := by
      intro l x
      dsimp [N]
      split_ifs with hex
      · exact (Nat.find_spec hex).1
      · exact le_rfl
    -- Apply `exists_selected_joining_with_pairMarginals` to `N` and `g`!
    obtain ⟨lam, φ, hφ, hpair, hlim⟩ :=
      exists_selected_joining_with_pairMarginals hk sys hPk W hW N hNm hNge g hg
    -- By `hzero`, the limit of `∫ A_{N(φ l)}(g)` is `0`!
    rw [hzero lam hpair] at hlim
    -- Multiply by `α` and take real part: `∫ u (N (φ l) x) x ∂μ → 0`
    have hlim_re : Tendsto (fun l : ℕ => ∫ x : X, u (N (φ l) x) x ∂μ) atTop (𝓝 0) := by
      have hmul : Tendsto (fun l : ℕ => α * ∫ x : X, ((N (φ l) x : ℂ)⁻¹ *
          ∑ n ∈ Finset.range (N (φ l) x), ∏ i : Fin k, g i ((sys.S i)^[n + 1] x)) ∂μ) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hlim
      have h1 : Tendsto (fun l : ℕ => (α * ∫ x : X, ((N (φ l) x : ℂ)⁻¹ *
          ∑ n ∈ Finset.range (N (φ l) x), ∏ i : Fin k, g i ((sys.S i)^[n + 1] x)) ∂μ).re) atTop (𝓝 0) := by
        have hre0 : Tendsto Complex.re (𝓝 (0 : ℂ)) (𝓝 (0 : ℝ)) := by
          simpa using Complex.continuous_re.tendsto (0 : ℂ)
        exact hre0.comp hmul
      have heq_l : ∀ l : ℕ,
          (α * ∫ x : X, ((N (φ l) x : ℂ)⁻¹ *
            ∑ n ∈ Finset.range (N (φ l) x), ∏ i : Fin k, g i ((sys.S i)^[n + 1] x)) ∂μ).re =
            ∫ x : X, u (N (φ l) x) x ∂μ := by
        intro l
        rw [← integral_const_mul]
        have hint : Integrable (fun x : X => α * ergodicAverage sys g (N (φ l) x) x) μ := by
          have hm : Measurable (fun x : X => α * ergodicAverage sys g (N (φ l) x) x) := by
            intro s hs
            have hunion : (fun x : X => α * ergodicAverage sys g (N (φ l) x) x) ⁻¹' s =
                ⋃ m : ℕ, ({x : X | N (φ l) x = m} ∩ ((fun x => α * ergodicAverage sys g m x) ⁻¹' s)) := by
              ext x; simp
            rw [hunion]
            exact MeasurableSet.iUnion fun m =>
              ((hNm (φ l)) (measurableSet_singleton m)).inter
                ((measurable_const.mul (by
                  unfold ergodicAverage
                  exact measurable_const.mul (Finset.measurable_sum _ fun n _ =>
                    Finset.measurable_prod _ fun i _ => (hg i).1.comp ((sys.S i).measurable.iterate (n + 1))))) hs)
          exact Integrable.of_bound hm.aestronglyMeasurable M (Eventually.of_forall fun x => by
            rw [norm_mul, hα, one_mul]; exact havg_bd _ x)
        exact (Complex.reCLM.integral_comp_comm hint).symm
      simpa only [heq_l] using h1
    -- On the other hand, `∫ u (N (φ l) x) x ∂μ ≥ ∫ L ∂μ - 1 / (φ l + 1)`!
    have hlower : ∀ l : ℕ, (∫ x : X, L x ∂μ) - ((φ l + 1 : ℕ) : ℝ)⁻¹ ≤ ∫ x : X, u (N (φ l) x) x ∂μ := by
      intro l
      have hae_l : ∀ᵐ x ∂μ, L x - ((φ l + 1 : ℕ) : ℝ)⁻¹ ≤ u (N (φ l) x) x := by
        filter_upwards [hsub_zero] with x hx
        have hex : ∃ n : ℕ, P (φ l) n x := hx (φ l) (((φ l + 1 : ℕ) : ℝ)⁻¹) (by positivity)
        dsimp [N]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact (Nat.find_spec hex).2
      have hL_int : Integrable L μ :=
        Integrable.of_bound hL_meas.aestronglyMeasurable M
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hL_nonneg x)]; exact hL_le x)
      have huN_int : Integrable (fun x : X => u (N (φ l) x) x) μ := by
        have hm : Measurable (fun x : X => u (N (φ l) x) x) := by
          intro s hs
          have hunion : (fun x : X => u (N (φ l) x) x) ⁻¹' s =
              ⋃ m : ℕ, ({x : X | N (φ l) x = m} ∩ ((fun x => u m x) ⁻¹' s)) := by
            ext x; simp
          rw [hunion]
          exact MeasurableSet.iUnion fun m =>
            ((hNm (φ l)) (measurableSet_singleton m)).inter ((hu_meas m) hs)
        exact Integrable.of_bound hm.aestronglyMeasurable M
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hu_bd _ x)
      calc (∫ x : X, L x ∂μ) - ((φ l + 1 : ℕ) : ℝ)⁻¹
          = ∫ x : X, (L x - ((φ l + 1 : ℕ) : ℝ)⁻¹) ∂μ := by
            rw [integral_sub hL_int (integrable_const _), integral_const, probReal_univ, one_smul]
        _ ≤ ∫ x : X, u (N (φ l) x) x ∂μ :=
            integral_mono_ae (hL_int.sub (integrable_const _)) huN_int hae_l
    -- Passing to the limit `l → ∞` gives `∫ L ∂μ ≤ 0`, contradicting `0 < ∫ L ∂μ`!
    have hlow_lim : Tendsto (fun l : ℕ => (∫ x : X, L x ∂μ) - ((φ l + 1 : ℕ) : ℝ)⁻¹)
        atTop (𝓝 (∫ x : X, L x ∂μ)) := by
      have hinv : Tendsto (fun l : ℕ => ((φ l + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun l => Nat.le_succ (φ l)) hφ.tendsto_atTop))
      simpa using tendsto_const_nhds.sub hinv
    have hle0 : (∫ x : X, L x ∂μ) ≤ 0 :=
      le_of_tendsto_of_tendsto hlow_lim hlim_re (Eventually.of_forall hlower)
    linarith
  -- Combine the 4 directions `1, -1, I, -I` to get `A_N(g)(x) → 0` a.e.
  have h1 := hlimsup_le_zero 1 (by simp)
  have h2 := hlimsup_le_zero (-1) (by simp)
  have h3 := hlimsup_le_zero Complex.I (by simp)
  have h4 := hlimsup_le_zero (-Complex.I) (by simp)
  filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 3 := by linarith
  have hev : ∀ᶠ N : ℕ in atTop,
      (ergodicAverage sys g N x).re ≤ ε / 3 ∧
      -(ergodicAverage sys g N x).re ≤ ε / 3 ∧
      -(ergodicAverage sys g N x).im ≤ ε / 3 ∧
      (ergodicAverage sys g N x).im ≤ ε / 3 := by
    filter_upwards [hx1 (ε / 3) hε2, hx2 (ε / 3) hε2, hx3 (ε / 3) hε2, hx4 (ε / 3) hε2]
      with N hN1 hN2 hN3 hN4
    refine ⟨by simpa using hN1, by simpa using hN2, by simpa using hN3, by simpa using hN4⟩
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hN₀ N hN with ⟨hr1, hr2, hi1, hi2⟩
  rw [dist_zero_right]
  have habs_re : |(ergodicAverage sys g N x).re| ≤ ε / 3 := abs_le.mpr ⟨by linarith, hr1⟩
  have habs_im : |(ergodicAverage sys g N x).im| ≤ ε / 3 := abs_le.mpr ⟨by linarith, hi2⟩
  calc ‖ergodicAverage sys g N x‖
      ≤ |(ergodicAverage sys g N x).re| + |(ergodicAverage sys g N x).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ε / 3 + ε / 3 := add_le_add habs_re habs_im
    _ < ε := by linarith

/-- Section 2 reduction (failure to nonzero centered selected integral):
Assuming `k ≥ 3`, `P(k - 1)`, and the directional factor inputs `hW`, if `A_N(f)` fails to
converge a.e. for a bounded measurable tuple `f`, then there exist bounded measurable centered
functions `g_i =ᵐ[μ] f_i - E_μ[f_i | W_i]` and a selected joining `lam` with pair marginals (2)
such that `∫ ∏ g_i(x_i) dlam ≠ 0`. -/
theorem exists_selected_joining_of_not_convergesAE
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (hnot : ¬ ConvergesAE sys f) :
    ∃ (g : Fin k → X → ℂ) (lam : SelectedJoining sys W),
      (∀ i : Fin k, IsBoundedMeasurable (g i)) ∧
      (∀ i : Fin k, g i =ᵐ[μ] fun x => f i x - μ[f i | (W i).sigmaAlgebra.ms] x) ∧
      (∀ i : Fin k, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
      lam.HasPairMarginals ∧
      (∫ y : Fin k → X, ∏ i : Fin k, g i (y i) ∂lam.law) ≠ 0 := by
  -- Define everywhere-bounded measurable versions `h i` of `μ[f i | W_i]` by clamping norm to `C_i`
  let C : Fin k → ℝ := fun i => max (hf i).2.choose 0
  have hC0 : ∀ i, 0 ≤ C i := fun i => le_max_right _ _
  have hf_bd : ∀ i x, ‖f i x‖ ≤ C i := fun i x => ((hf i).2.choose_spec x).trans (le_max_left _ _)
  let h : Fin k → X → ℂ := fun i x =>
    if ‖μ[f i | (W i).sigmaAlgebra.ms] x‖ ≤ C i then μ[f i | (W i).sigmaAlgebra.ms] x else 0
  have hh_bm : ∀ i, IsBoundedMeasurable (h i) := by
    intro i
    have hm_ce : Measurable (μ[f i | (W i).sigmaAlgebra.ms]) :=
      (stronglyMeasurable_condExp.mono (W i).sigmaAlgebra.le).measurable
    refine ⟨Measurable.ite (measurableSet_le hm_ce.norm measurable_const) hm_ce measurable_const,
      C i, fun x => ?_⟩
    dsimp [h]; split_ifs with hle
    · exact hle
    · simpa using hC0 i
  have hh_ae : ∀ i, h i =ᵐ[μ] μ[f i | (W i).sigmaAlgebra.ms] := by
    intro i
    have hbd := ae_norm_condExp_le_of_bound (μ := μ) (W i).sigmaAlgebra (hC0 i) (hf i) (hf_bd i)
    filter_upwards [hbd] with x hx
    simp [h, hx]
  let g : Fin k → X → ℂ := fun i x => f i x - h i x
  have hg_bm : ∀ i, IsBoundedMeasurable (g i) := fun i =>
    ⟨(hf i).1.sub (hh_bm i).1, 2 * C i, fun x => by
      calc ‖f i x - h i x‖ ≤ ‖f i x‖ + ‖h i x‖ := norm_sub_le _ _
        _ ≤ C i + C i := add_le_add (hf_bd i x) (by dsimp [h]; split_ifs with hle; exact hle; simpa using hC0 i)
        _ = 2 * C i := by ring⟩
  have hg_ae : ∀ i, g i =ᵐ[μ] fun x => f i x - μ[f i | (W i).sigmaAlgebra.ms] x := fun i =>
    (hh_ae i).mono fun x hx => by simp [g, hx]
  have hg_cent : ∀ i, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 := by
    intro i
    have h1 : μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] μ[f i - μ[f i | (W i).sigmaAlgebra.ms] | (W i).sigmaAlgebra.ms] :=
      condExp_congr_ae (hg_ae i)
    have h2 := condExp_sub ((hf i).integrable (μ := μ))
      (integrable_condExp (μ := μ) (m := (W i).sigmaAlgebra.ms) (f := f i)) (W i).sigmaAlgebra.ms
    have h3 : μ[μ[f i | (W i).sigmaAlgebra.ms] | (W i).sigmaAlgebra.ms] = μ[f i | (W i).sigmaAlgebra.ms] :=
      condExp_of_stronglyMeasurable (W i).sigmaAlgebra.le stronglyMeasurable_condExp integrable_condExp
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, Pi.sub_apply, h3, sub_self]; rfl
  -- Show `A_N(g)` cannot tend to `0` a.e. (otherwise expanding `f = g + h` gives `ConvergesAE sys f`!)
  have hg_not_zero : ¬ (∀ᵐ x ∂μ, Tendsto (fun N : ℕ => ergodicAverage sys g N x) atTop (𝓝 0)) := by
    intro hgz
    apply hnot
    -- Expand `ergodicAverage sys f N x = ∑ t : Finset (Fin k), ergodicAverage sys (branch t) N x`
    let branch : Finset (Fin k) → Fin k → X → ℂ := fun t i => if i ∈ t then h i else g i
    have hbranch_bm : ∀ t i, IsBoundedMeasurable (branch t i) := fun t i => by
      dsimp [branch]; split_ifs
      · exact hh_bm i
      · exact hg_bm i
    have hbranch_conv : ∀ t : Finset (Fin k), ConvergesAE sys (branch t) := by
      intro t
      by_cases hex : t.Nonempty
      · rcases hex with ⟨i, hi⟩
        refine hW.ps_thm28_factor_conv hPk (branch t) (hbranch_bm t) ⟨i, ?_⟩
        have hbi : branch t i = h i := by simp [branch, hi]
        rw [hbi]
        have hce_h : μ[h i | (W i).sigmaAlgebra.ms] =ᵐ[μ] μ[μ[f i | (W i).sigmaAlgebra.ms] | (W i).sigmaAlgebra.ms] :=
          condExp_congr_ae (hh_ae i)
        have hce_idem : μ[μ[f i | (W i).sigmaAlgebra.ms] | (W i).sigmaAlgebra.ms] = μ[f i | (W i).sigmaAlgebra.ms] :=
          condExp_of_stronglyMeasurable (W i).sigmaAlgebra.le stronglyMeasurable_condExp integrable_condExp
        filter_upwards [hh_ae i, hce_h] with x hx1 hx2
        rw [hx1, hx2, hce_idem]
      · rw [Finset.not_nonempty_iff_eq_empty] at hex
        have hbeq : branch t = g := by
          ext i x; simp [branch, hex]
        rw [hbeq]
        filter_upwards [hgz] with x hx
        exact ⟨0, hx⟩
    have hall : ∀ᵐ x ∂μ, ∀ t : Finset (Fin k),
        ∃ L : ℂ, Tendsto (fun N : ℕ => ergodicAverage sys (branch t) N x) atTop (𝓝 L) :=
      ae_all_iff.mpr hbranch_conv
    filter_upwards [hall] with x hx
    choose Lm hLm using hx
    refine ⟨∑ t : Finset (Fin k), Lm t, ?_⟩
    have hexpand : ∀ N : ℕ, ergodicAverage sys f N x =
        ∑ t : Finset (Fin k), ergodicAverage sys (branch t) N x := by
      intro N
      unfold ergodicAverage
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have hfg : ∀ i : Fin k, f i ((sys.S i)^[n + 1] x) =
          h i ((sys.S i)^[n + 1] x) + g i ((sys.S i)^[n + 1] x) := fun i => by simp [g]
      simp_rw [hfg]
      rw [Fintype.prod_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hite : (∏ i : Fin k, branch t i ((sys.S i)^[n + 1] x)) =
          (∏ i ∈ Finset.univ with i ∈ t, h i ((sys.S i)^[n + 1] x)) *
          (∏ i ∈ Finset.univ with i ∉ t, g i ((sys.S i)^[n + 1] x)) := by
        have hstep : (∏ i : Fin k, branch t i ((sys.S i)^[n + 1] x)) =
            ∏ i : Fin k, if i ∈ t then h i ((sys.S i)^[n + 1] x) else g i ((sys.S i)^[n + 1] x) :=
          Finset.prod_congr rfl fun i _ => by dsimp only [branch]; split_ifs <;> rfl
        rw [hstep]
        exact Finset.prod_ite (s := Finset.univ) (p := fun i : Fin k => i ∈ t)
          (f := fun i => h i ((sys.S i)^[n + 1] x)) (g := fun i => g i ((sys.S i)^[n + 1] x))
      rw [hite]
      congr 1
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext i; simp
      · refine Finset.prod_congr ?_ fun _ _ => rfl
        ext i; simp
    simp_rw [hexpand]
    have hsum_tendsto : ∀ (S : Finset (Finset (Fin k))),
        Tendsto (fun N : ℕ => ∑ t ∈ S, ergodicAverage sys (branch t) N x) atTop (𝓝 (∑ t ∈ S, Lm t)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert t S ht ih =>
        simp only [Finset.sum_insert ht]
        exact (hLm t).add ih
    exact hsum_tendsto Finset.univ
  -- Since `g` is centered over `W_0`, `hW.ps_sec11_norm_zero` gives `A_N(g) → 0` in `L²(μ)`
  have hnorm : Tendsto (fun N : ℕ => ∫ x : X, ‖ergodicAverage sys g N x‖ ^ 2 ∂μ) atTop (𝓝 0) :=
    hW.ps_sec11_norm_zero g hg_bm ⟨⟨0, by omega⟩, hg_cent ⟨0, by omega⟩⟩
  -- Contrapositive of `ae_tendsto_zero_of_all_selected_zero` yields `lam`!
  by_contra hall_zero
  push Not at hall_zero
  exact hg_not_zero (ae_tendsto_zero_of_all_selected_zero hk sys hPk W hW g hg_bm hnorm
    fun lam hpair => hall_zero g lam hg_bm hg_ae hg_cent hpair)

end SpectralErgodicAverages
