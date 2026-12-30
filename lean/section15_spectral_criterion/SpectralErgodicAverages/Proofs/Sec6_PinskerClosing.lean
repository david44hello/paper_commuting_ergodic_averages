-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs

@[expose] public section

/-!
# Section 6 Closing Reduction: `D_i ⊆ L²(Π_i)`

Proves the closing inclusion of Section 6:
for every coordinate `i`, every bounded real martingale difference `u` for `(S_i, Π_i)` lies in
the conditional Bessel ball `K_B(S_i, W_i)`, hence in `B_i`, and by `L²`-density of bounded
martingale differences in `L²(Π_i)ᗮ`, the orthogonal complement `D_i = B_iᗮ` is contained in
`L²(Π_i)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace SpectralErgodicAverages

private lemma zpowMap_measurePreserving {X : Type} [MeasurableSpace X] {μ : Measure X}
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ) (n : ℤ) :
    MeasurePreserving (zpowMap S n) μ μ := by
  cases n with
  | ofNat m =>
    have h : ⇑(zpowMap S (Int.ofNat m)) = S^[m] := by
      simp [zpowMap, Equiv.Perm.coe_pow]
    refine ⟨(zpowMap S (Int.ofNat m)).measurable, ?_⟩
    rw [h]
    exact (hS.iterate m).map_eq
  | negSucc m =>
    have h : ⇑(zpowMap S (Int.negSucc m)) = S.symm^[m + 1] := by
      simp [zpowMap, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    refine ⟨(zpowMap S (Int.negSucc m)).measurable, ?_⟩
    rw [h]
    exact (hS.symm.iterate (m + 1)).map_eq

private lemma zpowMap_add {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X) (m n : ℤ) (x : X) :
    zpowMap S m (zpowMap S n x) = zpowMap S (m + n) x := by
  have hcoe : ∀ k : ℤ, ⇑(zpowMap S k) = ⇑((S.toEquiv : Equiv.Perm X) ^ k) := by
    intro k; cases k <;> rfl
  simp only [hcoe]
  rw [zpow_add, Equiv.Perm.mul_apply]

private lemma zpowMap_zero {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X) (x : X) :
    zpowMap S 0 x = x := by
  simp [zpowMap]

private lemma zpowMap_neg_symm {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X) (n : ℤ) :
    ⇑((zpowMap S n).symm) = ⇑(zpowMap S (-n)) := by
  ext x
  apply (zpowMap S n).injective
  rw [(zpowMap S n).apply_symm_apply, zpowMap_add, add_neg_cancel, zpowMap_zero]

private lemma measurableSet_inv_zpowMap {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X)
    (mP : SubSigmaAlgebra X)
    (hinv : ∀ s : Set X, MeasurableSet[mP.ms] s →
      MeasurableSet[mP.ms] (S ⁻¹' s) ∧ MeasurableSet[mP.ms] (S.symm ⁻¹' s))
    (n : ℤ) {s : Set X} (hs : MeasurableSet[mP.ms] s) :
    MeasurableSet[mP.ms] (zpowMap S n ⁻¹' s) := by
  have hiter : ∀ (T : X ≃ᵐ X), (∀ t, MeasurableSet[mP.ms] t → MeasurableSet[mP.ms] (T ⁻¹' t)) →
      ∀ (m : ℕ) (t : Set X), MeasurableSet[mP.ms] t → MeasurableSet[mP.ms] (T^[m] ⁻¹' t) := by
    intro T hT m
    induction m with
    | zero => intro t ht; simpa using ht
    | succ m ih =>
      intro t ht
      have hpre : T^[m + 1] ⁻¹' t = T^[m] ⁻¹' (T ⁻¹' t) := by
        ext x; simp only [Set.mem_preimage, Function.iterate_succ_apply']
      rw [hpre]
      exact ih (T ⁻¹' t) (hT t ht)
  cases n with
  | ofNat m =>
    have h : ⇑(zpowMap S (Int.ofNat m)) = S^[m] := by simp [zpowMap, Equiv.Perm.coe_pow]
    rw [h]
    exact hiter S (fun t ht => (hinv t ht).1) m s hs
  | negSucc m =>
    have h : ⇑(zpowMap S (Int.negSucc m)) = S.symm^[m + 1] := by
      simp [zpowMap, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
    rw [h]
    exact hiter S.symm (fun t ht => (hinv t ht).2) (m + 1) s hs

private lemma comap_le_of_filtration {X : Type} [MeasurableSpace X] (S : X ≃ᵐ X)
    (F₀ : SubSigmaAlgebra X)
    (hF : MeasurableSpace.comap S.symm F₀.ms ≤ F₀.ms) :
    ∀ k : ℕ, MeasurableSpace.comap (S.symm^[k + 1]) F₀.ms ≤ MeasurableSpace.comap S.symm F₀.ms := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    intro s hs
    rcases hs with ⟨t, ht, rfl⟩
    have hpre : S.symm^[k + 2] ⁻¹' t = S.symm^[k + 1] ⁻¹' (S.symm ⁻¹' t) := by
      ext x; simp only [Set.mem_preimage, Function.iterate_succ_apply']
    rw [hpre]
    exact ih _ ⟨S.symm ⁻¹' t, hF _ ⟨t, ht, rfl⟩, rfl⟩

private lemma ae_ae_condDistrib_of_ae {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ]
    {π : X → Y} (hπ : Measurable π) {p : X → Prop} (hp : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ w ∂(μ.map π), ∀ᵐ x ∂(condDistrib id π μ w), p x := by
  have hcomp : μ.map (fun x => (π x, id x)) = (μ.map π) ⊗ₘ condDistrib id π μ :=
    (compProd_map_condDistrib (μ := μ) (X := π) (Y := id) hπ.aemeasurable measurable_id.aemeasurable).symm
  have hprod : ∀ᵐ q ∂((μ.map π) ⊗ₘ condDistrib id π μ), p q.2 := by
    rw [← hcomp]
    obtain ⟨t, ht_sub, ht_meas, ht_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
    rw [ae_iff]
    refine measure_mono_null (t := Prod.snd ⁻¹' t) (fun q hq => ht_sub hq) ?_
    rw [Measure.map_apply (hπ.prodMk measurable_id) (ht_meas.preimage measurable_snd)]
    simpa [Set.preimage] using ht_null
  exact Measure.ae_ae_of_ae_compProd hprod

/-- Every bounded real martingale difference `u` for `(S_i, Π_i)` with bound `B > 0`
belongs to the conditional Bessel ball `K_B(S_i, W_i)`. -/
theorem boundedMartingaleDiff_mem_condBesselBall
    {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (pinsker : Fin k → SubSigmaAlgebra X)
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (i : Fin k) {B : ℝ} {u : X → ℝ}
    (hu : IsBoundedMartingaleDiff μ (sys.S i) (pinsker i) B u) :
    let uc : X → ℂ := fun x => (u x : ℂ)
    have hmem : MemLp uc 2 μ :=
      MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hu.2.1).aestronglyMeasurable B
        (Eventually.of_forall fun x => by simpa [uc] using hu.2.2.1 x)
    hmem.toLp uc ∈ condBesselBall μ (sys.S i) (W i).proj B := by
  intro uc hmem
  rcases hu with ⟨hBpos, hu_meas, hu_bd, F₀, hPF₀, hF₀_step, hu_F₀, hu_ce⟩
  let S := sys.S i
  let hS := sys.measurePreserving i
  let π := (W i).proj
  let hπ := (W i).measurable_proj
  let mP := pinsker i
  have hF₀_prev_le : MeasurableSpace.comap S.symm F₀.ms ≤ (inferInstance : MeasurableSpace X) :=
    le_trans hF₀_step F₀.le
  have hP_le_prev : mP.ms ≤ MeasurableSpace.comap S.symm F₀.ms := by
    intro s hs
    refine ⟨S ⁻¹' s, hPF₀ _ (hPinsker.S_inv i s hs).1, ?_⟩
    ext x
    simp
  -- Step 1: For `m < n`, the fiberwise cross-integral of `u(S^n x) * u(S^m x)` vanishes a.e.
  have hcross_ae : ∀ (m n : ℤ), m < n →
      ∀ᵐ w ∂(μ.map π),
        (∫ x : X, u (zpowMap S n x) * u (zpowMap S m x) ∂(condDistrib id π μ w)) = 0 := by
    intro m n hmn
    have hpair_meas : Measurable (fun x : X => u (zpowMap S n x) * u (zpowMap S m x)) :=
      (hu_meas.comp (zpowMap S n).measurable).mul (hu_meas.comp (zpowMap S m).measurable)
    have hpair_int : Integrable (fun x : X => u (zpowMap S n x) * u (zpowMap S m x)) μ :=
      Integrable.of_bound hpair_meas.aestronglyMeasurable (B * B) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hu_bd _) (hu_bd _) (abs_nonneg _) hBpos.le)
    have hcond_int : Integrable (fun w : (W i).Y =>
        ∫ x : X, u (zpowMap S n x) * u (zpowMap S m x) ∂(condDistrib id π μ w)) (μ.map π) := by
      have hcomp := compProd_map_condDistrib (μ := μ) (X := π) (Y := id) hπ.aemeasurable measurable_id.aemeasurable
      have hprod_int : Integrable (fun q : (W i).Y × X => u (zpowMap S n q.2) * u (zpowMap S m q.2))
          ((μ.map π) ⊗ₘ condDistrib id π μ) := by
        rw [hcomp]
        exact (integrable_map_measure (hpair_meas.comp measurable_snd).aestronglyMeasurable
          (hπ.prodMk measurable_id).aemeasurable).mpr hpair_int
      exact hprod_int.integral_compProd
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hcond_int.integrableOn) fun E hE _ => ?_
    have hcomp := compProd_map_condDistrib (μ := μ) (X := π) (Y := id) hπ.aemeasurable measurable_id.aemeasurable
    have hE_eq : (∫ w in E, (∫ x : X, u (zpowMap S n x) * u (zpowMap S m x) ∂(condDistrib id π μ w))
        ∂(μ.map π)) =
        ∫ x : X, E.indicator (fun _ => (1 : ℝ)) (π x) * (u (zpowMap S n x) * u (zpowMap S m x)) ∂μ := by
      rw [← integral_indicator hE]
      have hprod_int : Integrable
          (fun q : (W i).Y × X => E.indicator (fun _ => (1 : ℝ)) q.1 * (u (zpowMap S n q.2) * u (zpowMap S m q.2)))
          ((μ.map π) ⊗ₘ condDistrib id π μ) := by
        rw [hcomp]
        have hm1 : Measurable (fun x : X => E.indicator (fun _ => (1 : ℝ)) (π x) *
            (u (zpowMap S n x) * u (zpowMap S m x))) :=
          ((measurable_const.indicator hE).comp hπ).mul hpair_meas
        refine (integrable_map_measure (((measurable_const.indicator hE).comp measurable_fst).mul
          (hpair_meas.comp measurable_snd)).aestronglyMeasurable
          (hπ.prodMk measurable_id).aemeasurable).mpr ?_
        exact Integrable.of_bound hm1.aestronglyMeasurable (B * B) (Eventually.of_forall fun x => by
          dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hind : |E.indicator (fun _ => (1 : ℝ)) (π x)| ≤ 1 := by
            by_cases hx : π x ∈ E <;> simp [hx]
          calc |E.indicator (fun _ => (1 : ℝ)) (π x)| * (|u (zpowMap S n x)| * |u (zpowMap S m x)|)
              ≤ 1 * (B * B) := mul_le_mul hind (mul_le_mul (hu_bd _) (hu_bd _) (abs_nonneg _) hBpos.le)
                (by positivity) zero_le_one
            _ = B * B := one_mul _)
      have hLHS : (∫ w : (W i).Y, E.indicator (fun w =>
            ∫ x : X, u (zpowMap S n x) * u (zpowMap S m x) ∂(condDistrib id π μ w)) w ∂(μ.map π)) =
          ∫ q : (W i).Y × X, E.indicator (fun _ => (1 : ℝ)) q.1 *
            (u (zpowMap S n q.2) * u (zpowMap S m q.2)) ∂((μ.map π) ⊗ₘ condDistrib id π μ) := by
        rw [Measure.integral_compProd hprod_int]
        congr 1; ext w
        by_cases hw : w ∈ E
        · simp [hw]
        · simp [hw]
      rw [hLHS, hcomp]
      exact integral_map (hπ.prodMk measurable_id).aemeasurable
        (((measurable_const.indicator hE).comp measurable_fst).mul
          (hpair_meas.comp measurable_snd)).aestronglyMeasurable
    rw [hE_eq]
    -- Change variables by `zpowMap S (-n)` (measure-preserving)
    have hmp_neg := zpowMap_measurePreserving S hS (-n)
    have hchg : (∫ x : X, E.indicator (fun _ => (1 : ℝ)) (π x) * (u (zpowMap S n x) * u (zpowMap S m x)) ∂μ) =
        ∫ x : X, (E.indicator (fun _ => (1 : ℝ)) (π (zpowMap S (-n) x)) * u (zpowMap S (m - n) x)) * u x ∂μ := by
      have h1 := hmp_neg.integral_comp' (g := fun x : X =>
        E.indicator (fun _ => (1 : ℝ)) (π x) * (u (zpowMap S n x) * u (zpowMap S m x)))
      rw [← h1]
      congr 1; ext x
      simp only [zpowMap_add, add_neg_cancel, zpowMap_zero, sub_eq_add_neg]
      ring
    rw [hchg]
    -- Show the prefactor `g` is bounded and `comap S.symm F₀.ms`-measurable
    let g : X → ℝ := fun x =>
      E.indicator (fun _ => (1 : ℝ)) (π (zpowMap S (-n) x)) * u (zpowMap S (m - n) x)
    have hg_meas_prev : Measurable[MeasurableSpace.comap S.symm F₀.ms] g := by
      have h1 : Measurable[mP.ms] (fun x : X => E.indicator (fun _ => (1 : ℝ)) (π (zpowMap S (-n) x))) := by
        have hset_W : MeasurableSet[(W i).sigmaAlgebra.ms] (π ⁻¹' E) := ⟨E, hE, rfl⟩
        have hset_P : MeasurableSet[mP.ms] (π ⁻¹' E) := hPinsker.W_le i _ hset_W
        have hset_shift : MeasurableSet[mP.ms] (zpowMap S (-n) ⁻¹' (π ⁻¹' E)) :=
          measurableSet_inv_zpowMap S mP (hPinsker.S_inv i) (-n) hset_P
        have heq_ind : (fun x : X => E.indicator (fun _ => (1 : ℝ)) (π (zpowMap S (-n) x))) =
            (zpowMap S (-n) ⁻¹' (π ⁻¹' E)).indicator (fun _ => (1 : ℝ)) := by
          ext x; by_cases hx : π (zpowMap S (-n) x) ∈ E <;> simp [hx]
        rw [heq_ind]
        exact Measurable.indicator (m := mP.ms) measurable_const hset_shift
      have h1' : Measurable[MeasurableSpace.comap S.symm F₀.ms]
          (fun x : X => E.indicator (fun _ => (1 : ℝ)) (π (zpowMap S (-n) x))) :=
        h1.mono hP_le_prev le_rfl
      have h2 : Measurable[MeasurableSpace.comap S.symm F₀.ms] (fun x : X => u (zpowMap S (m - n) x)) := by
        have hsub : m - n = Int.negSucc (n - m - 1).toNat := by omega
        have hcoe : ⇑(zpowMap S (m - n)) = S.symm^[(n - m - 1).toNat + 1] := by
          rw [hsub]
          simp [zpowMap, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
        have hcomp_m : Measurable[MeasurableSpace.comap (S.symm^[(n - m - 1).toNat + 1]) F₀.ms]
            (fun x : X => u (S.symm^[(n - m - 1).toNat + 1] x)) :=
          hu_F₀.comp (comap_measurable _)
        simpa [hcoe] using hcomp_m.mono (comap_le_of_filtration S F₀ hF₀_step _) le_rfl
      exact h1'.mul h2
    have hg_bd : ∀ x : X, |g x| ≤ B := by
      intro x
      dsimp [g]
      rw [abs_mul]
      have hind : |E.indicator (fun _ => (1 : ℝ)) (π (zpowMap S (-n) x))| ≤ 1 := by
        by_cases hx : π (zpowMap S (-n) x) ∈ E <;> simp [hx]
      calc |E.indicator (fun _ => (1 : ℝ)) (π (zpowMap S (-n) x))| * |u (zpowMap S (m - n) x)|
          ≤ 1 * B := mul_le_mul hind (hu_bd _) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    have hu_int : Integrable u μ :=
      Integrable.of_bound hu_meas.aestronglyMeasurable B (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hu_bd x)
    have hgu_int : Integrable (fun x => g x * u x) μ :=
      Integrable.of_bound ((hg_meas_prev.mono hF₀_prev_le le_rfl).mul hu_meas).aestronglyMeasurable
        (B * B) (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hg_bd x) (hu_bd x) (abs_nonneg _) hBpos.le)
    have hce_pull := condExp_mul_of_stronglyMeasurable_left hg_meas_prev.stronglyMeasurable hgu_int hu_int
    have hzero_ce : μ[g * u | MeasurableSpace.comap S.symm F₀.ms] =ᵐ[μ] 0 := by
      filter_upwards [hce_pull, hu_ce] with x hx1 hx2
      rw [hx1, Pi.mul_apply, hx2, Pi.zero_apply, mul_zero]
    calc (∫ x : X, g x * u x ∂μ)
        = ∫ x : X, (g * u) x ∂μ := rfl
      _ = ∫ x : X, μ[g * u | MeasurableSpace.comap S.symm F₀.ms] x ∂μ :=
          (integral_condExp hF₀_prev_le).symm
      _ = ∫ x : X, (0 : ℝ) ∂μ := integral_congr_ae hzero_ce
      _ = 0 := integral_zero _ _
  -- Step 2: Combine all countable a.e. properties on `μ.map π`
  have hae_toLp : ∀ n : ℤ,
      ∀ᵐ w ∂(μ.map π), ∀ᵐ x ∂(condDistrib id π μ w),
        (hmem.toLp uc : X → ℂ) (zpowMap S n x) = uc (zpowMap S n x) := by
    intro n
    have h1 : ∀ᵐ x ∂μ, (hmem.toLp uc : X → ℂ) (zpowMap S n x) = uc (zpowMap S n x) :=
      (zpowMap_measurePreserving S hS n).quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp
    exact ae_ae_condDistrib_of_ae hπ h1
  have hall_toLp : ∀ᵐ w ∂(μ.map π), ∀ n : ℤ, ∀ᵐ x ∂(condDistrib id π μ w),
      (hmem.toLp uc : X → ℂ) (zpowMap S n x) = uc (zpowMap S n x) :=
    ae_all_iff.mpr hae_toLp
  have hall_cross : ∀ᵐ w ∂(μ.map π), ∀ (m n : ℤ), m ≠ n →
      (∫ x : X, u (zpowMap S n x) * u (zpowMap S m x) ∂(condDistrib id π μ w)) = 0 := by
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro n
    by_cases hmn : m = n
    · exact Eventually.of_forall fun _ hne => absurd hmn hne
    · rcases lt_or_gt_of_ne hmn with hlt | hgt
      · filter_upwards [hcross_ae m n hlt] with w hw _ using hw
      · filter_upwards [hcross_ae n m hgt] with w hw _
        simpa [mul_comm] using hw
  -- Step 3: Conclude `IsCondBesselFun μ S π B (hmem.toLp uc)`
  refine ⟨hBpos.le, Lp.memLp _, ?_⟩
  filter_upwards [hall_toLp, hall_cross] with w hw_toLp hw_cross
  intro s d
  have hsum_ae : (fun x : X => ∑ n ∈ s, d n * (hmem.toLp uc : X → ℂ) (zpowMap S n x)) =ᵐ[condDistrib id π μ w]
      (fun x : X => ∑ n ∈ s, d n * uc (zpowMap S n x)) := by
    have hfin : ∀ᵐ x ∂(condDistrib id π μ w), ∀ n ∈ s,
        (hmem.toLp uc : X → ℂ) (zpowMap S n x) = uc (zpowMap S n x) :=
      (ae_ball_iff s.countable_toSet).mpr fun n _ => hw_toLp n
    filter_upwards [hfin] with x hx
    exact Finset.sum_congr rfl fun n hn => by rw [hx n hn]
  have huc_sum_meas : Measurable (fun x : X => ∑ n ∈ s, d n * uc (zpowMap S n x)) :=
    Finset.measurable_sum s fun n _ =>
      measurable_const.mul ((Complex.continuous_ofReal.measurable.comp hu_meas).comp (zpowMap S n).measurable)
  have huc_sum_memLp : MemLp (fun x : X => ∑ n ∈ s, d n * uc (zpowMap S n x)) 2 (condDistrib id π μ w) :=
    MemLp.of_bound huc_sum_meas.aestronglyMeasurable (∑ n ∈ s, ‖d n‖ * B)
      (Eventually.of_forall fun x => by
        calc ‖∑ n ∈ s, d n * uc (zpowMap S n x)‖
            ≤ ∑ n ∈ s, ‖d n * uc (zpowMap S n x)‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ s, ‖d n‖ * B := Finset.sum_le_sum fun n _ => by
              rw [norm_mul]; gcongr; simpa [uc] using hu_bd _)
  refine ⟨huc_sum_memLp.ae_eq hsum_ae.symm, ?_⟩
  have hnorm_ae : (fun x : X => ‖∑ n ∈ s, d n * (hmem.toLp uc : X → ℂ) (zpowMap S n x)‖ ^ 2) =ᵐ[condDistrib id π μ w]
      (fun x : X => ‖∑ n ∈ s, d n * uc (zpowMap S n x)‖ ^ 2) :=
    hsum_ae.mono fun x hx => by dsimp only at hx ⊢; rw [hx]
  rw [integral_congr_ae hnorm_ae]
  -- Expand `‖∑ d n * u(S^n x)‖^2` into double sum of real parts
  have hexpand : ∀ x : X,
      ‖∑ n ∈ s, d n * uc (zpowMap S n x)‖ ^ 2 =
        ∑ n ∈ s, ∑ m ∈ s, (d n * starRingEnd ℂ (d m)).re * (u (zpowMap S n x) * u (zpowMap S m x)) := by
    intro x
    have hsq : (‖∑ n ∈ s, d n * uc (zpowMap S n x)‖ ^ 2 : ℝ) =
        ((∑ n ∈ s, d n * uc (zpowMap S n x)) * starRingEnd ℂ (∑ m ∈ s, d m * uc (zpowMap S m x))).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hsq, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [uc, map_mul, Complex.conj_ofReal]
    have hre : (d n * (u (zpowMap S n x) : ℂ) * (starRingEnd ℂ (d m) * (u (zpowMap S m x) : ℂ))) =
        ((u (zpowMap S n x) * u (zpowMap S m x) : ℝ) : ℂ) * (d n * starRingEnd ℂ (d m)) := by
      push_cast; ring
    rw [hre, Complex.re_ofReal_mul, mul_comm]
  simp_rw [hexpand]
  have hint_term : ∀ n m : ℤ,
      Integrable (fun x : X => (d n * starRingEnd ℂ (d m)).re *
        (u (zpowMap S n x) * u (zpowMap S m x))) (condDistrib id π μ w) := by
    intro n m
    exact Integrable.of_bound
      (measurable_const.mul ((hu_meas.comp (zpowMap S n).measurable).mul
        (hu_meas.comp (zpowMap S m).measurable))).aestronglyMeasurable
      (|(d n * starRingEnd ℂ (d m)).re| * (B * B))
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hu_bd _) (hu_bd _) (abs_nonneg _) hBpos.le)
          (abs_nonneg _))
  have hint_int_fsum : ∀ (t : Finset ℤ) (F : ℤ → X → ℝ),
      (∀ a ∈ t, Integrable (F a) (condDistrib id π μ w)) →
      Integrable (fun x : X => ∑ a ∈ t, F a x) (condDistrib id π μ w) := by
    intro t F hF
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hF a (Finset.mem_insert_self a t)).add (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))
  have hint_fsum : ∀ (t : Finset ℤ) (F : ℤ → X → ℝ),
      (∀ a ∈ t, Integrable (F a) (condDistrib id π μ w)) →
      (∫ x : X, ∑ a ∈ t, F a x ∂(condDistrib id π μ w)) =
        ∑ a ∈ t, ∫ x : X, F a x ∂(condDistrib id π μ w) := by
    intro t F hF
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add (hF a (Finset.mem_insert_self a t))
        (hint_int_fsum t F fun b hb => hF b (Finset.mem_insert_of_mem hb)),
        ih fun b hb => hF b (Finset.mem_insert_of_mem hb)]
  have hsum1 := hint_fsum s (fun n x => ∑ m ∈ s, (d n * starRingEnd ℂ (d m)).re *
        (u (zpowMap S n x) * u (zpowMap S m x)))
      (fun n _ => hint_int_fsum s _ fun m _ => hint_term n m)
  rw [hsum1]
  calc ∑ n ∈ s, ∫ x : X, (∑ m ∈ s, (d n * starRingEnd ℂ (d m)).re *
          (u (zpowMap S n x) * u (zpowMap S m x))) ∂(condDistrib id π μ w)
      = ∑ n ∈ s, ∑ m ∈ s, (d n * starRingEnd ℂ (d m)).re *
          (∫ x : X, u (zpowMap S n x) * u (zpowMap S m x) ∂(condDistrib id π μ w)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hsum2 := hint_fsum s (fun m x => (d n * starRingEnd ℂ (d m)).re *
            (u (zpowMap S n x) * u (zpowMap S m x))) (fun m _ => hint_term n m)
        rw [hsum2]
        refine Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    _ = ∑ n ∈ s, ‖d n‖ ^ 2 *
          (∫ x : X, u (zpowMap S n x) * u (zpowMap S n x) ∂(condDistrib id π μ w)) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_eq_single n]
        · congr 1
          rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        · intro m _ hmn
          rw [hw_cross m n hmn, mul_zero]
        · intro hni; exact absurd hn hni
    _ ≤ ∑ n ∈ s, ‖d n‖ ^ 2 * B ^ 2 := by
        refine Finset.sum_le_sum fun n _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hle : ∀ x : X, u (zpowMap S n x) * u (zpowMap S n x) ≤ B ^ 2 := fun x => by
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hu_bd _) 2
        calc (∫ x : X, u (zpowMap S n x) * u (zpowMap S n x) ∂(condDistrib id π μ w))
            ≤ ∫ _ : X, B ^ 2 ∂(condDistrib id π μ w) :=
              integral_mono (Integrable.of_bound
                ((hu_meas.comp (zpowMap S n).measurable).mul (hu_meas.comp (zpowMap S n).measurable)).aestronglyMeasurable
                (B * B) (Eventually.of_forall fun x => by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul (hu_bd _) (hu_bd _) (abs_nonneg _) hBpos.le))
                (integrable_const _) hle
          _ = B ^ 2 := by rw [integral_const, probReal_univ, one_smul]
    _ = B ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => mul_comm _ _

/-- **Section 6 closing inclusion (`D_i ⊆ L²(Π_i)`)**:
Every element of `D_i = B_iᗮ` is `Π_i`-measurable (as an element of `lpMeas ℂ ℂ (pinsker i).ms 2 μ`). -/
theorem besselOrth_subset_pinsker
    {k : ℕ} {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (pinsker : Fin k → SubSigmaAlgebra X)
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (i : Fin k) (v : Lp ℂ 2 μ)
    (hv : v ∈ besselOrthSubspace μ (sys.S i) (W i).proj) :
    v ∈ lpMeas ℂ ℂ (pinsker i).ms 2 μ := by
  let S := sys.S i
  let π := (W i).proj
  let mP := pinsker i
  let p : lpMeas ℂ ℂ mP.ms 2 μ := condExpL2 ℂ ℂ mP.le v
  let w : Lp ℂ 2 μ := v - (p : Lp ℂ 2 μ)
  -- Show `w ∈ besselSubspace μ S π` via `hPinsker.martingale_diff_dense`
  have hw_ce : μ[(w : X → ℂ) | mP.ms] =ᵐ[μ] 0 := by
    have hv_ce : (p : X → ℂ) =ᵐ[μ] μ[(v : X → ℂ) | mP.ms] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq mP.le (Lp.memLp v |>.integrable one_le_two)
        (fun s _ _ => (Lp.memLp (p : Lp ℂ 2 μ) |>.integrable one_le_two).integrableOn)
        (fun s hs _ => integral_condExpL2_eq mP.le v hs (measure_ne_top μ s))
        (lpMeas.aestronglyMeasurable p)
    have hp_ce : μ[(p : X → ℂ) | mP.ms] =ᵐ[μ] (p : X → ℂ) :=
      condExp_of_aestronglyMeasurable' mP.le (lpMeas.aestronglyMeasurable p)
        (Lp.memLp (p : Lp ℂ 2 μ) |>.integrable one_le_two)
    have hsub_ae : (w : X → ℂ) =ᵐ[μ] (v : X → ℂ) - (p : X → ℂ) :=
      Lp.coeFn_sub v (p : Lp ℂ 2 μ)
    have h1 := condExp_congr_ae hsub_ae (m := mP.ms)
    have h2 := condExp_sub (Lp.memLp v |>.integrable one_le_two)
      (Lp.memLp (p : Lp ℂ 2 μ) |>.integrable one_le_two) mP.ms
    filter_upwards [h1, h2, hv_ce, hp_ce] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.sub_apply, ← hx3, hx4, sub_self]
    rfl
  -- Real and imaginary parts of `w` lie in `besselSubspace`
  have hcast_mem : ∀ {g : X → ℝ}, MemLp g 2 μ → MemLp (fun x => (g x : ℂ)) 2 μ := fun hg =>
    hg.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)
      (Eventually.of_forall fun x => by simp)
  have hreal_mem : ∀ (g : X → ℝ) (hg : MemLp g 2 μ), μ[g | mP.ms] =ᵐ[μ] 0 →
      (hcast_mem hg).toLp (fun x => (g x : ℂ)) ∈ besselSubspace μ S π := by
    intro g hg hgc
    let gc : Lp ℂ 2 μ := (hcast_mem hg).toLp (fun x => (g x : ℂ))
    change gc ∈ closure ((Submodule.span ℂ (condBesselAllSet μ S π) : Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, u, B, hu, hdist⟩ := hPinsker.martingale_diff_dense i g hg hgc ε hε
    have hu_mem : ∀ r : Fin m, MemLp (fun x => (u r x : ℂ)) 2 μ := fun r =>
      MemLp.of_bound (Complex.continuous_ofReal.measurable.comp (hu r).2.1).aestronglyMeasurable
        (B r) (Eventually.of_forall fun x => by simpa using (hu r).2.2.1 x)
    let approx : Lp ℂ 2 μ := ∑ r : Fin m, (hu_mem r).toLp (fun x => (u r x : ℂ))
    refine ⟨approx, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun r _ => Submodule.subset_span ?_
      exact Set.mem_iUnion.mpr ⟨B r, boundedMartingaleDiff_mem_condBesselBall sys W pinsker hPinsker i (hu r)⟩
    · rw [dist_eq_norm]
      have hsub_ae : ((gc - approx : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
          fun x => ((g x - ∑ r : Fin m, u r x : ℝ) : ℂ) := by
        have hsum_ae : (approx : X → ℂ) =ᵐ[μ] fun x => ∑ r : Fin m, (u r x : ℂ) := by
          have h1 : ∀ (t : Finset (Fin m)),
              ((∑ r ∈ t, (hu_mem r).toLp (fun x => (u r x : ℂ)) : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ]
                fun x => ∑ r ∈ t, ((hu_mem r).toLp (fun x => (u r x : ℂ)) : X → ℂ) x := by
            intro t
            induction t using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty]
              exact (Lp.coeFn_zero ℂ 2 μ).mono fun _ hx => hx
            | insert r t hr ih =>
              simp only [Finset.sum_insert hr]
              filter_upwards [Lp.coeFn_add ((hu_mem r).toLp (fun x => (u r x : ℂ)))
                (∑ r' ∈ t, (hu_mem r').toLp (fun x => (u r' x : ℂ))), ih] with x hx1 hx2
              rw [hx1, Pi.add_apply, hx2]
          have h2 : ∀ᵐ x ∂μ, ∀ r : Fin m, ((hu_mem r).toLp (fun x => (u r x : ℂ)) : X → ℂ) x = (u r x : ℂ) :=
            ae_all_iff.mpr fun r => (hu_mem r).coeFn_toLp
          filter_upwards [h1 Finset.univ, h2] with x hx1 hx2
          rw [hx1]
          exact Finset.sum_congr rfl fun r _ => hx2 r
        filter_upwards [Lp.coeFn_sub gc approx, (hcast_mem hg).coeFn_toLp, hsum_ae] with x hx1 hx2 hx3
        rw [hx1, Pi.sub_apply, hx2, hx3]
        push_cast; rfl
      have hnorm_sq : ‖gc - approx‖ ^ 2 = ∫ x : X, (g x - ∑ r : Fin m, u r x) ^ 2 ∂μ := by
        have h1 : ‖gc - approx‖ ^ 2 = (inner ℂ (gc - approx) (gc - approx)).re := by
          rw [inner_self_eq_norm_sq_to_K]
          change ‖gc - approx‖ ^ 2 = (((‖gc - approx‖ : ℝ) : ℂ) ^ 2).re
          norm_cast
        rw [h1, L2.inner_def]
        have hre_int : (∫ x : X, inner ℂ (((gc - approx : Lp ℂ 2 μ) : X → ℂ) x)
            (((gc - approx : Lp ℂ 2 μ) : X → ℂ) x) ∂μ).re =
            ∫ x : X, (inner ℂ (((gc - approx : Lp ℂ 2 μ) : X → ℂ) x)
              (((gc - approx : Lp ℂ 2 μ) : X → ℂ) x)).re ∂μ :=
          (Complex.reCLM.integral_comp_comm (L2.integrable_inner (gc - approx) (gc - approx))).symm
        rw [hre_int]
        refine integral_congr_ae ?_
        filter_upwards [hsub_ae] with x hx
        rw [hx, inner_self_eq_norm_sq_to_K]
        change (((‖((g x - ∑ r : Fin m, u r x : ℝ) : ℂ)‖ : ℝ) : ℂ) ^ 2).re = (g x - ∑ r : Fin m, u r x) ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hlt_sq : ‖gc - approx‖ ^ 2 < ε ^ 2 := by rw [hnorm_sq]; exact hdist
      nlinarith [norm_nonneg (gc - approx)]
  have hw_re_mem : MemLp (fun x => ((w : X → ℂ) x).re) 2 μ :=
    (Lp.memLp w).mono (Complex.continuous_re.comp_aestronglyMeasurable (Lp.memLp w).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _)
  have hw_im_mem : MemLp (fun x => ((w : X → ℂ) x).im) 2 μ :=
    (Lp.memLp w).mono (Complex.continuous_im.comp_aestronglyMeasurable (Lp.memLp w).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact Complex.abs_im_le_norm _)
  have hw_set_zero : ∀ s : Set X, MeasurableSet[mP.ms] s → (∫ x in s, (w : X → ℂ) x ∂μ) = 0 := by
    intro s hs
    have h1 := setIntegral_condExp mP.le (Lp.memLp w |>.integrable one_le_two) hs
    rw [← h1, setIntegral_congr_ae (mP.le s hs) (hw_ce.mono fun x hx _ => hx)]
    simp
  have hw_re_ce : μ[fun x => ((w : X → ℂ) x).re | mP.ms] =ᵐ[μ] 0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq mP.le (hw_re_mem.integrable one_le_two)
      (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero
    simp only [Pi.zero_apply, integral_zero]
    have hcomm := Complex.reCLM.integral_comp_comm
      ((Lp.memLp w |>.integrable one_le_two).integrableOn (s := s))
    change 0 = ∫ x in s, Complex.reCLM ((w : X → ℂ) x) ∂μ
    rw [hcomm, hw_set_zero s hs, map_zero]
  have hw_im_ce : μ[fun x => ((w : X → ℂ) x).im | mP.ms] =ᵐ[μ] 0 := by
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq mP.le (hw_im_mem.integrable one_le_two)
      (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_) aestronglyMeasurable_zero
    simp only [Pi.zero_apply, integral_zero]
    have hcomm := Complex.imCLM.integral_comp_comm
      ((Lp.memLp w |>.integrable one_le_two).integrableOn (s := s))
    change 0 = ∫ x in s, Complex.imCLM ((w : X → ℂ) x) ∂μ
    rw [hcomm, hw_set_zero s hs, map_zero]
  have hw_mem_B : w ∈ besselSubspace μ S π := by
    have hre := hreal_mem _ hw_re_mem hw_re_ce
    have him := hreal_mem _ hw_im_mem hw_im_ce
    have hcomb := (besselSubspace μ S π).add_mem hre ((besselSubspace μ S π).smul_mem Complex.I him)
    let wRe : Lp ℂ 2 μ := (hcast_mem hw_re_mem).toLp (fun x => (((w : X → ℂ) x).re : ℂ))
    let wIm : Lp ℂ 2 μ := (hcast_mem hw_im_mem).toLp (fun x => (((w : X → ℂ) x).im : ℂ))
    have hweq : w = wRe + Complex.I • wIm := by
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_add wRe (Complex.I • wIm), Lp.coeFn_smul Complex.I wIm,
        (hcast_mem hw_re_mem).coeFn_toLp,
        (hcast_mem hw_im_mem).coeFn_toLp] with x hx1 hx2 hx3 hx4
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3, hx4]
      simpa [mul_comm] using (Complex.re_add_im ((w : X → ℂ) x)).symm
    rwa [hweq]
  -- Now `w ∈ besselSubspace` and `v ∈ (besselSubspace)ᗮ`, while `w ⊥ p`
  have hwv : inner ℂ w v = 0 := (Submodule.mem_orthogonal _ _).mp hv w hw_mem_B
  have hwp : inner ℂ w (p : Lp ℂ 2 μ) = 0 := by
    rw [inner_sub_left, sub_eq_zero]
    exact (inner_condExpL2_eq_inner_fun mP.le v (p : Lp ℂ 2 μ) (lpMeas.aestronglyMeasurable p)).symm
  have hww : inner ℂ w w = 0 := by
    have hv_eq : v = w + (p : Lp ℂ 2 μ) := by simp [w]
    rw [hv_eq, inner_add_right, hwp, add_zero] at hwv
    exact hwv
  have hw0 : w = 0 := inner_self_eq_zero.mp hww
  have hvp : v = (p : Lp ℂ 2 μ) := sub_eq_zero.mp hw0
  rw [hvp]
  exact p.2

end SpectralErgodicAverages
