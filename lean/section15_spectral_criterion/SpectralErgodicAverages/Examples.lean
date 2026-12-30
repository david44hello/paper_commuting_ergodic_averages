-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# Concrete non-vacuous examples

1. **Three-torus separation example (§1)**:
   On `𝕋³ = Fin 3 → AddCircle (1 : ℝ)` with product Haar probability measure `μ`, the translations
   `S_i(x)_c = x_c + β + (if c = i then α_i else 0)` form a commuting probability-preserving
   system of length 3 where each pairwise-factor common rotation by irrational `β` is everywhere
   aperiodic (`∀ z, ∀ p > 0, (z + β)^[p] ≠ z`).
2. **Nontrivial period-2 system on `ZMod 2`**:
   Concrete system on `ZMod 2` with uniform probability measure, `S_i = (+1)` (period 2),
   `Z = ZMod 2` (`R = (+1)`, `IsPeriodicAE`), non-constant `f₀` with explicit Dirac spectral
   measure `δ_{1/2} ⊥ₘ haarAddCircle`, demonstrating simultaneously that `CommutingSystem`,
   `CommonFactorRealization`, `IsPeriodicAE`, `HasSingularSpectralMeasure`, and `ConvergesAE`
   are all satisfied on a nontrivial finite-period system.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SpectralErgodicAverages.Examples

/-! ## Example 1: Three-torus irrational translation (§1) -/

/-- Translation by a fixed vector `v` on the 3-torus `Fin 3 → AddCircle (1 : ℝ)`. -/
def torusShift (v : Fin 3 → AddCircle (1 : ℝ)) :
    (Fin 3 → AddCircle (1 : ℝ)) ≃ᵐ (Fin 3 → AddCircle (1 : ℝ)) where
  toFun x c := x c + v c
  invFun x c := x c - v c
  left_inv x := by ext c; simp
  right_inv x := by ext c; simp
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun c => ?_
    exact (measurable_pi_apply c).add measurable_const
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun c => ?_
    exact (measurable_pi_apply c).sub measurable_const

/-- The shift vector `β(1,1,1) + α_i e_i` on `𝕋³`. -/
def threeTorusVec (β : ℝ) (α : Fin 3 → ℝ) (i : Fin 3) : Fin 3 → AddCircle (1 : ℝ) :=
  fun c => ((β + if c = i then α i else 0 : ℝ) : AddCircle (1 : ℝ))

/-- Product Haar probability measure on `𝕋³`. -/
noncomputable def threeTorusMeasure : Measure (Fin 3 → AddCircle (1 : ℝ)) :=
  Measure.pi fun _ : Fin 3 => AddCircle.haarAddCircle

instance : IsProbabilityMeasure threeTorusMeasure := by
  unfold threeTorusMeasure
  infer_instance

theorem measurePreserving_torusShift (v : Fin 3 → AddCircle (1 : ℝ)) :
    MeasurePreserving (torusShift v) threeTorusMeasure threeTorusMeasure := by
  refine ⟨(torusShift v).measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (torusShift v).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (torusShift v) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun c : Fin 3 => (fun t : AddCircle (1 : ℝ) => t + v c) ⁻¹' s c) := by
    ext x
    simp [torusShift]
  rw [hpre, threeTorusMeasure, Measure.pi_pi]
  congr 1
  ext c
  have hmp := measurePreserving_add_right AddCircle.haarAddCircle (v c)
  exact hmp.measure_preimage (hs c).nullMeasurableSet

/-- The §1 three-torus commuting probability-preserving system. -/
noncomputable def threeTorusSystem (β : ℝ) (α : Fin 3 → ℝ) :
    CommutingSystem 3 (Fin 3 → AddCircle (1 : ℝ)) threeTorusMeasure where
  S i := torusShift (threeTorusVec β α i)
  measurePreserving i := measurePreserving_torusShift (threeTorusVec β α i)
  comm i j x := by
    ext c
    simp only [torusShift, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    abel

/-- Translation by an irrational `β` on the circle `AddCircle (1 : ℝ)` is everywhere aperiodic:
no point lies on a finite orbit of any positive period `p > 0`. -/
theorem irrational_circle_rotation_aperiodic {β : ℝ} (hβ : Irrational β) :
    ∀ (z : AddCircle (1 : ℝ)) (p : ℕ), 0 < p →
      (fun t : AddCircle (1 : ℝ) => t + (β : AddCircle (1 : ℝ)))^[p] z ≠ z := by
  intro z p hp heq
  have hiter : ∀ n : ℕ,
      (fun t : AddCircle (1 : ℝ) => t + (β : AddCircle (1 : ℝ)))^[n] z =
        z + ((n * β : ℝ) : AddCircle (1 : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, add_assoc]
      congr 1
      have hcast : (((n + 1 : ℕ) : ℝ) * β) = (n : ℝ) * β + β := by push_cast; ring
      rw [hcast]
      exact (QuotientAddGroup.mk_add (AddSubgroup.zmultiples (1 : ℝ)) ((n : ℝ) * β) β).symm
  rw [hiter p] at heq
  have hzero : (((p : ℝ) * β : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    have := sub_eq_zero.mpr heq
    simpa [add_sub_cancel_left] using this
  rw [QuotientAddGroup.eq_zero_iff] at hzero
  rcases hzero with ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hrat : (((m : ℚ) / (p : ℚ) : ℚ) : ℝ) = β := by
    push_cast
    rw [div_eq_iff hp0, mul_comm]
    exact hm
  exact hβ ⟨(m : ℚ) / (p : ℚ), hrat⟩

/-! ## Example 2: Concrete nontrivial period-2 system on `ZMod 2` -/

/-- Uniform probability measure on `ZMod 2`. -/
noncomputable def zmod2Measure : Measure (ZMod 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure zmod2Measure where
  measure_univ := by
    simp [zmod2Measure, Measure.count_univ, ENNReal.inv_mul_cancel]

/-- The period-2 shift `x ↦ x + 1` on `ZMod 2`. -/
def zmod2Shift : ZMod 2 ≃ᵐ ZMod 2 where
  toFun x := x + 1
  invFun x := x + 1
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

theorem measurePreserving_zmod2Shift :
    MeasurePreserving zmod2Shift zmod2Measure zmod2Measure := by
  refine ⟨zmod2Shift.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply zmod2Shift.measurable hs]
  simp only [zmod2Measure, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.count_apply (zmod2Shift.measurable hs), Measure.count_apply hs]
  congr 1
  rw [show zmod2Shift ⁻¹' s = zmod2Shift.symm '' s by
    ext x; constructor
    · intro hx; exact ⟨zmod2Shift x, hx, zmod2Shift.left_inv x⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy]
  exact zmod2Shift.symm.injective.encard_image s

/-- Concrete length-3 commuting system on `ZMod 2` where every `S_i` is the period-2 shift. -/
noncomputable def zmod2System : CommutingSystem 3 (ZMod 2) zmod2Measure where
  S _ := zmod2Shift
  measurePreserving _ := measurePreserving_zmod2Shift
  comm _ _ _ := rfl

/-- The common factor realization on `ZMod 2` has nontrivial period-2 action `R = zmod2Shift`,
which is periodic everywhere (and hence a.e.). -/
theorem zmod2_isPeriodicAE : IsPeriodicAE zmod2Measure zmod2Shift := by
  refine Eventually.of_forall fun z => ⟨2, by omega, ?_⟩
  fin_cases z <;> rfl

/-- A concrete non-constant alternating function `f₀ : ZMod 2 → ℂ`. -/
def zmod2Alt : ZMod 2 → ℂ := fun x => if x = 0 then 1 else -1

theorem zmod2Alt_bounded : IsBoundedMeasurable zmod2Alt :=
  ⟨measurable_of_finite _, 1, fun x => by
    by_cases hx : x = 0 <;> simp [zmod2Alt, hx]⟩

/-- The alternating function on `ZMod 2` has explicit Dirac spectral measure `δ_{1/2}`
on `AddCircle 1`, which is mutually singular with Haar measure `haarAddCircle`. -/
theorem zmod2Alt_hasSingularSpectralMeasure :
    HasSingularSpectralMeasure zmod2Measure zmod2Shift
      (zmod2Alt_bounded.memLp_two.toLp zmod2Alt) := by
  let pt : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  refine ⟨Measure.dirac pt, ⟨inferInstance, ?_⟩, ?_⟩
  · intro n
    rw [integral_dirac' (fun t : AddCircle (1 : ℝ) => (AddCircle.fourier n t : ℂ)) pt
      (AddCircle.fourier n).continuous.stronglyMeasurable]
    have hcoe : ((zmod2Alt_bounded.memLp_two (μ := zmod2Measure)).toLp zmod2Alt : ZMod 2 → ℂ) =ᵐ[zmod2Measure] zmod2Alt :=
      (zmod2Alt_bounded.memLp_two (μ := zmod2Measure)).coeFn_toLp
    have hshift :
        (fun x => ((zmod2Alt_bounded.memLp_two (μ := zmod2Measure)).toLp zmod2Alt) (zpowMap zmod2Shift n x) *
          starRingEnd ℂ (((zmod2Alt_bounded.memLp_two (μ := zmod2Measure)).toLp zmod2Alt) x)) =ᵐ[zmod2Measure]
        (fun x => zmod2Alt (zpowMap zmod2Shift n x) * starRingEnd ℂ (zmod2Alt x)) := by
      have hmp : MeasurePreserving (zpowMap zmod2Shift n) zmod2Measure zmod2Measure := by
        cases n with
        | ofNat m =>
          have : ⇑(zpowMap zmod2Shift (Int.ofNat m)) = zmod2Shift^[m] := by
            simp [zpowMap, Equiv.Perm.coe_pow]
          rw [this]
          exact measurePreserving_zmod2Shift.iterate m
        | negSucc m =>
          have : ⇑(zpowMap zmod2Shift (Int.negSucc m)) = zmod2Shift.symm^[m + 1] := by
            simp [zpowMap, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
          rw [this]
          exact measurePreserving_zmod2Shift.symm.iterate (m + 1)
      filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hcoe, hcoe] with x hx1 hx2
      rw [show ((zmod2Alt_bounded.memLp_two (μ := zmod2Measure)).toLp zmod2Alt)
          (zpowMap zmod2Shift n x) = zmod2Alt (zpowMap zmod2Shift n x) from hx1, hx2]
    rw [integral_congr_ae hshift]
    have hval : ∀ x : ZMod 2,
        zmod2Alt (zpowMap zmod2Shift n x) * starRingEnd ℂ (zmod2Alt x) = (-1 : ℂ) ^ n := by
      have hzpow : ∀ (k : ℤ) (x : ZMod 2),
          zmod2Alt (zpowMap zmod2Shift k x) = (-1 : ℂ) ^ k * zmod2Alt x := by
        intro k
        have hstep : ∀ x : ZMod 2, zmod2Alt (zmod2Shift x) = (-1 : ℂ) * zmod2Alt x := by
          intro x
          by_cases hx : x = 0
          · subst hx
            simp [zmod2Alt, zmod2Shift]
          · have hx1 : x = 1 := by
              fin_cases x
              · exact absurd rfl hx
              · rfl
            subst hx1
            have h2 : (1 : ZMod 2) + 1 = 0 := by decide
            simp [zmod2Alt, zmod2Shift, h2, hx]
        cases k with
        | ofNat m =>
          have hfn : ⇑(zpowMap zmod2Shift (Int.ofNat m)) = zmod2Shift^[m] := by
            simp [zpowMap, Equiv.Perm.coe_pow]
          intro x
          rw [hfn]
          clear hfn
          change zmod2Alt (zmod2Shift^[m] x) = (-1 : ℂ) ^ (m : ℤ) * zmod2Alt x
          rw [zpow_natCast]
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Function.iterate_succ_apply', hstep, ih]; ring
        | negSucc m =>
          have hfn : ⇑(zpowMap zmod2Shift (Int.negSucc m)) = zmod2Shift^[m + 1] := by
            simp [zpowMap, zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]
            rfl
          intro x
          rw [hfn, zpow_negSucc]
          have hinv : ((-1 : ℂ) ^ (m + 1))⁻¹ = (-1 : ℂ) ^ (m + 1) := by
            rw [← inv_pow]; norm_num
          rw [hinv]
          induction (m + 1) with
          | zero => simp
          | succ r ih =>
            rw [Function.iterate_succ_apply', hstep, ih]; ring
      intro x
      rw [hzpow n x, mul_assoc]
      have hsq : zmod2Alt x * starRingEnd ℂ (zmod2Alt x) = 1 := by
        by_cases hx : x = 0 <;> simp [zmod2Alt, hx]
      rw [hsq, mul_one]
    simp_rw [hval]
    rw [integral_const, probReal_univ, one_smul]
    simp only [pt, AddCircle.fourier_coe_apply]
    have h1 : (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        (n : ℂ) * (Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  · rw [Measure.MutuallySingular]
    refine ⟨{pt}ᶜ, (measurableSet_singleton pt).compl, ?_, ?_⟩
    · simp [Measure.dirac_apply']
    · simp [measure_singleton]

/-! ### Simultaneous witness of `CommonFactorRealization`, `DirectionalFactorInputs`,
and `RelativePinskerInputs` on the nontrivial period-2 system `zmod2System` -/

theorem zmod2Measure_singleton (x : ZMod 2) : zmod2Measure {x} = 2⁻¹ := by
  simp [zmod2Measure]

theorem zmod2Measure_ae_iff {p : ZMod 2 → Prop} :
    (∀ᵐ x ∂zmod2Measure, p x) ↔ ∀ x : ZMod 2, p x := by
  constructor
  · intro h x
    by_contra hx
    have h0 : zmod2Measure {x} = 0 :=
      measure_mono_null (fun y hy => by subst hy; exact hx) h
    rw [zmod2Measure_singleton] at h0
    norm_num at h0
  · exact Eventually.of_forall

theorem zmod2_comap_id :
    (MeasurableSpace.comap (id : ZMod 2 → ZMod 2) (inferInstance : MeasurableSpace (ZMod 2))) =
      (inferInstance : MeasurableSpace (ZMod 2)) :=
  MeasurableSpace.comap_id

theorem zmod2_condDistrib_id (w : ZMod 2) :
    condDistrib (id : ZMod 2 → ZMod 2) (id : ZMod 2 → ZMod 2) zmod2Measure w =
      Measure.dirac w := by
  have h1 : ∀ᵐ x ∂(zmod2Measure.map (id : ZMod 2 → ZMod 2)),
      condDistrib (id : ZMod 2 → ZMod 2) (id : ZMod 2 → ZMod 2) zmod2Measure x =
        Measure.dirac x := by
    have h := condDistrib_ae_eq_iff_measure_eq_compProd (μ := zmod2Measure)
      (X := (id : ZMod 2 → ZMod 2)) (Y := (id : ZMod 2 → ZMod 2))
      (κ := Kernel.id) measurable_id.aemeasurable measurable_id.aemeasurable
    have hcomp : zmod2Measure.map (fun a : ZMod 2 => (id a, id a)) =
        (zmod2Measure.map (id : ZMod 2 → ZMod 2)) ⊗ₘ Kernel.id := by
      ext s hs
      rw [Measure.map_apply (measurable_of_finite _) hs,
        Measure.compProd_apply hs, Measure.map_id]
      simp only [Kernel.id_apply]
      rw [← lintegral_indicator_one (hs.preimage (measurable_of_finite _))]
      congr 1; ext a
      rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      by_cases ha : (a, a) ∈ s <;> simp [ha]
    filter_upwards [h.mpr hcomp] with x hx
    simpa [Kernel.id_apply] using hx
  rw [Measure.map_id] at h1
  exact (zmod2Measure_ae_iff.mp h1) w

/-- Concrete common-factor realization of `zmod2System` (`Z = ZMod 2`, `R = zmod2Shift`). -/
noncomputable def zmod2CommonFactor : CommonFactorRealization zmod2System where
  Z := ZMod 2
  proj := id
  R := zmod2Shift
  measurable_proj := measurable_id
  comap_ae_eq := by
    constructor
    · intro s _
      have hs' : MeasurableSet s := MeasurableSet.of_discrete
      refine ⟨s, ?_, by rfl⟩
      refine ⟨?_, hs'⟩
      change MeasurableSet[⨅ (i : Fin 3) (j : Fin 3) (_ : i ≠ j), (pairInvFactor zmod2System i j).ms] s
      rw [MeasurableSpace.measurableSet_iInf]
      intro i
      rw [MeasurableSpace.measurableSet_iInf]
      intro j
      rw [MeasurableSpace.measurableSet_iInf]
      intro _
      refine ⟨hs', ?_⟩
      ext x
      have h2 : x + 1 + 1 = x := by fin_cases x <;> rfl
      simp [ratioMap, zmod2System, zmod2Shift, h2]
    · intro s hs
      exact ⟨s, by
        change MeasurableSet[MeasurableSpace.comap (id : ZMod 2 → ZMod 2) inferInstance] s
        rw [MeasurableSpace.comap_id]
        exact hs.2, by rfl⟩
  semiconj _ := Eventually.of_forall fun _ => rfl

/-- Concrete directional factor `W_i = (ZMod 2, id, zmod2Shift)` for `zmod2System`. -/
abbrev zmod2DirFactor (i : Fin 3) : DirectionalFactor zmod2System i where
  Y := ZMod 2
  proj := id
  T := zmod2Shift
  measurable_proj := measurable_id
  semiconj _ := rfl

theorem zmod2_ergodicAverage_tendsto (f : Fin 3 → ZMod 2 → ℂ) (x : ZMod 2) :
    Tendsto (fun N : ℕ => ergodicAverage zmod2System f N x) atTop
      (𝓝 (((∏ i : Fin 3, f i (x + 1)) + (∏ i : Fin 3, f i x)) / 2)) := by
  let a : ℂ := ∏ i : Fin 3, f i (x + 1)
  let b : ℂ := ∏ i : Fin 3, f i x
  have hshift : ∀ n : ℕ,
      (∏ i : Fin 3, f i ((zmod2System.S i)^[n + 1] x)) = if Even n then a else b := by
    intro n
    have hiter : ∀ m : ℕ, zmod2Shift^[m] x = if Even m then x else x + 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases hm : Even m
        · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
          simp [hm, hodd, zmod2Shift]
        · have hev : Even (m + 1) := by simpa [Nat.even_add_one] using hm
          have h2 : x + 1 + 1 = x := by fin_cases x <;> rfl
          simp [hm, hev, zmod2Shift, h2]
    change (∏ i : Fin 3, f i (zmod2Shift^[n + 1] x)) = if Even n then a else b
    rw [hiter (n + 1)]
    by_cases hn : Even n
    · have hodd : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hodd, a]
    · have hev : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hev, b]
  have hsum : ∀ N : ℕ,
      ‖(∑ n ∈ Finset.range N, ∏ i : Fin 3, f i ((zmod2System.S i)^[n + 1] x)) -
        ((N : ℂ) / 2) * (a + b)‖ ≤ ‖a - b‖ / 2 := by
    intro N
    have hsplit : (∑ n ∈ Finset.range N, ∏ i : Fin 3, f i ((zmod2System.S i)^[n + 1] x)) -
        ((N : ℂ) / 2) * (a + b) =
        (if Even N then (0 : ℂ) else (a - b) / 2) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, hshift N]
        have hstep : ((∑ n ∈ Finset.range N, ∏ i : Fin 3, f i ((zmod2System.S i)^[n + 1] x)) +
            (if Even N then a else b)) - (((N + 1 : ℕ) : ℂ) / 2) * (a + b) =
          ((∑ n ∈ Finset.range N, ∏ i : Fin 3, f i ((zmod2System.S i)^[n + 1] x)) -
            ((N : ℂ) / 2) * (a + b)) + ((if Even N then a else b) - (a + b) / 2) := by
          push_cast; ring
        rw [hstep, ih]
        by_cases hN : Even N
        · have hodd : ¬ Even (N + 1) := by simpa [Nat.even_add_one] using hN
          simp only [hN, hodd, ↓reduceIte]; ring
        · have hev : Even (N + 1) := by simpa [Nat.even_add_one] using hN
          simp only [hN, hev, ↓reduceIte]; ring
    rw [hsplit]
    split_ifs
    · simp only [norm_zero]; positivity
    · simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖a - b‖ / (2 * ε))
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN1 : (1 : ℕ) ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [dist_eq_norm]
  have hrew : ergodicAverage zmod2System f N x - (a + b) / 2 =
      (N : ℂ)⁻¹ * ((∑ n ∈ Finset.range N, ∏ i : Fin 3, f i ((zmod2System.S i)^[n + 1] x)) -
        ((N : ℂ) / 2) * (a + b)) := by
    unfold ergodicAverage
    field_simp [hNne]
  rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖(∑ n ∈ Finset.range N, ∏ i : Fin 3, f i ((zmod2System.S i)^[n + 1] x)) -
        ((N : ℂ) / 2) * (a + b)‖
      ≤ (N : ℝ)⁻¹ * (‖a - b‖ / 2) := by
        gcongr; exact hsum N
    _ < ε := by
        rw [inv_mul_lt_iff₀ hNpos]
        have hlt : ‖a - b‖ / (2 * ε) < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right 1 N₀) hN)
        have h2 : ‖a - b‖ / 2 < (N : ℝ) * ε := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hlt
          linarith
        linarith

/-- The diagonal selected joining on `zmod2System`. -/
noncomputable def zmod2DiagJoining : SelectedJoining zmod2System zmod2DirFactor where
  law := zmod2Measure.map (fun x : ZMod 2 => fun _ : Fin 3 => x)
  isProb := ⟨by rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ]; simp⟩
  invariant := by
    have hdiag : Measurable (fun x : ZMod 2 => fun _ : Fin 3 => x) :=
      measurable_of_finite _
    have hact : Measurable (fun x : Fin 3 → ZMod 2 => fun i => zmod2System.S i (x i)) :=
      measurable_of_finite _
    refine ⟨hact, ?_⟩
    rw [Measure.map_map hact hdiag]
    have hcomp : (fun x : Fin 3 → ZMod 2 => fun i => zmod2System.S i (x i)) ∘
        (fun x : ZMod 2 => fun _ : Fin 3 => x) =
        (fun x : ZMod 2 => fun _ : Fin 3 => x) ∘ zmod2Shift := rfl
    rw [hcomp, ← Measure.map_map hdiag zmod2Shift.measurable, measurePreserving_zmod2Shift.map_eq]
  marginal i := by
    have hdiag : Measurable (fun x : ZMod 2 => fun _ : Fin 3 => x) :=
      measurable_of_finite _
    rw [Measure.map_map (measurable_pi_apply i) hdiag]
    exact Measure.map_id
  proper_subset_fiber_law I _ g hg h hh _ := by
    have hdiag : Measurable (fun x : ZMod 2 => fun _ : Fin 3 => x) :=
      measurable_of_finite _
    have hprod_meas : Measurable (fun x : Fin 3 → ZMod 2 =>
        h (fun i => (zmod2DirFactor i).proj (x i)) * ∏ i ∈ I, g i (x i)) :=
      measurable_of_finite _
    have hprod_rhs : Measurable (fun x : Fin 3 → ZMod 2 =>
        h (fun i => (zmod2DirFactor i).proj (x i)) *
          ∏ i ∈ I, ∫ y : ZMod 2, g i y ∂((zmod2DirFactor i).fiberLaw ((zmod2DirFactor i).proj (x i)))) :=
      measurable_of_finite _
    rw [integral_map hdiag.aemeasurable hprod_meas.aestronglyMeasurable,
      integral_map hdiag.aemeasurable hprod_rhs.aestronglyMeasurable]
    congr 1; ext x; congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    change g i x = ∫ y : ZMod 2, g i y ∂(condDistrib (id : ZMod 2 → ZMod 2) id zmod2Measure x)
    rw [zmod2_condDistrib_id x, integral_dirac' (g i) x (hg i hi).1.stronglyMeasurable]

/-- All five fields of `DirectionalFactorInputs` hold simultaneously on the nontrivial
period-2 system `zmod2System`. -/
theorem zmod2_directionalFactorInputs :
    DirectionalFactorInputs zmod2System zmod2DirFactor where
  contains_pairInv i j _ s hs :=
    ⟨s, by
      change MeasurableSet[MeasurableSpace.comap (id : ZMod 2 → ZMod 2) inferInstance] s
      rw [zmod2_comap_id]
      exact hs.1, by rfl⟩
  relWeakMixing i f _ := by
    have hmeas : Measurable[MeasurableSpace.comap (fun p : ZMod 2 × ZMod 2 => p.1) inferInstance]
        (fun p : ZMod 2 × ZMod 2 => (f : ZMod 2 × ZMod 2 → ℂ) (p.1, p.1)) :=
      (measurable_of_finite (fun x : ZMod 2 => (f : ZMod 2 × ZMod 2 → ℂ) (x, x))).comp
        (comap_measurable Prod.fst)
    have hdiag_ae : ∀ᵐ p ∂(relIndepSquare zmod2Measure (zmod2DirFactor i).proj), p.1 = p.2 := by
      unfold relIndepSquare
      rw [ae_iff]
      have hset : MeasurableSet {a : ZMod 2 × ZMod 2 | ¬ a.1 = a.2} := MeasurableSet.of_discrete
      rw [Measure.bind_apply hset (Kernel.aemeasurable _)]
      have h0 : ∀ w : ZMod 2,
          ((condDistrib id (zmod2DirFactor i).proj zmod2Measure).prod
            (condDistrib id (zmod2DirFactor i).proj zmod2Measure)) w {p : ZMod 2 × ZMod 2 | ¬ p.1 = p.2} = 0 := by
        intro w
        simp only [zmod2DirFactor, Kernel.prod_apply, zmod2_condDistrib_id, Measure.dirac_prod_dirac]
        rw [Measure.dirac_apply' _ hset]
        simp
      simp [h0]
    change AEStronglyMeasurable[MeasurableSpace.comap (fun p : ZMod 2 × ZMod 2 => p.1) inferInstance]
      (f : ZMod 2 × ZMod 2 → ℂ) (relIndepSquare zmod2Measure (zmod2DirFactor i).proj)
    refine ⟨fun p => (f : ZMod 2 × ZMod 2 → ℂ) (p.1, p.1), hmeas.stronglyMeasurable, ?_⟩
    filter_upwards [hdiag_ae] with p hp
    cases p with
    | mk a b =>
      dsimp at hp
      subst hp
      rfl
  ps_thm28_factor_conv _ f _ _ :=
    Eventually.of_forall fun x => ⟨_, zmod2_ergodicAverage_tendsto f x⟩
  ps_sec11_norm_zero f hf hcent := by
    rcases hcent with ⟨i, hi⟩
    have htop : (zmod2DirFactor i).sigmaAlgebra.ms = (inferInstance : MeasurableSpace (ZMod 2)) :=
      zmod2_comap_id
    have hfi : f i =ᵐ[zmod2Measure] 0 := by
      have hcond : zmod2Measure[f i | (zmod2DirFactor i).sigmaAlgebra.ms] = f i := by
        rw [htop]
        exact condExp_of_stronglyMeasurable le_rfl (hf i).1.stronglyMeasurable (hf i).integrable
      rw [hcond] at hi
      exact hi
    have hzero_pt : ∀ x : ZMod 2, f i x = 0 := zmod2Measure_ae_iff.mp hfi
    have havg : ∀ N x, ergodicAverage zmod2System f N x = 0 := by
      intro N x
      unfold ergodicAverage
      have hsum0 : (∑ n ∈ Finset.range N, ∏ j : Fin 3, f j ((zmod2System.S j)^[n + 1] x)) = 0 :=
        Finset.sum_eq_zero fun n _ =>
          Finset.prod_eq_zero (Finset.mem_univ i) (hzero_pt _)
      rw [hsum0, mul_zero]
    simp [havg]
  ps_lem33_selected_joining N _ hN g hg := by
    refine ⟨zmod2DiagJoining, id, strictMono_id, fun m => ?_⟩
    have hsum2 : ∀ φ : ZMod 2 → ℂ, ∑ x : ZMod 2, φ x = φ 0 + φ 1 := fun φ => by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
      simp
    have hdiag : Measurable (fun x : ZMod 2 => fun _ : Fin 3 => x) :=
      measurable_of_finite _
    have hprod_m : Measurable (fun y : Fin 3 → ZMod 2 => ∏ i : Fin 3, g m i (y i)) :=
      measurable_of_finite _
    have hrhs : (∫ y : Fin 3 → ZMod 2, ∏ i : Fin 3, g m i (y i) ∂zmod2DiagJoining.law) =
        ((∏ i : Fin 3, g m i 1) + (∏ i : Fin 3, g m i 0)) / 2 := by
      dsimp only [zmod2DiagJoining]
      rw [integral_map hdiag.aemeasurable hprod_m.aestronglyMeasurable]
      rw [integral_fintype Integrable.of_finite]
      have h0 : zmod2Measure.real {0} = 1 / 2 := by
        simp [Measure.real, zmod2Measure_singleton]
      have h1 : zmod2Measure.real {1} = 1 / 2 := by
        simp [Measure.real, zmod2Measure_singleton]
      rw [hsum2]
      change (zmod2Measure.real {(0 : ZMod 2)} : ℂ) * (∏ i : Fin 3, g m i 0) +
        (zmod2Measure.real {(1 : ZMod 2)} : ℂ) * (∏ i : Fin 3, g m i 1) = _
      rw [h0, h1]; push_cast; ring
    rw [hrhs]
    have hpt : ∀ x : ZMod 2,
        Tendsto (fun l : ℕ => ergodicAverage zmod2System (g m) (N l x) x) atTop
          (𝓝 (((∏ i : Fin 3, g m i 1) + (∏ i : Fin 3, g m i 0)) / 2)) := by
      intro x
      have hlim := (zmod2_ergodicAverage_tendsto (g m) x).comp
        (tendsto_atTop_mono (fun l => le_trans (le_max_right 1 l) (hN l x)) tendsto_id)
      have heq : ((∏ i : Fin 3, g m i (x + 1)) + (∏ i : Fin 3, g m i x)) / 2 =
          ((∏ i : Fin 3, g m i 1) + (∏ i : Fin 3, g m i 0)) / 2 := by
        by_cases hx : x = 0
        · subst hx
          have h01 : (0 : ZMod 2) + 1 = 1 := by decide
          rw [h01]
        · have hx1 : x = 1 := by
            fin_cases x
            · exact absurd rfl hx
            · rfl
          subst hx1
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [h11]; ring
      simpa [Function.comp_def, heq] using hlim
    have hint_eq : ∀ l : ℕ,
        (∫ x : ZMod 2, ((N l x : ℂ)⁻¹ *
          ∑ n ∈ Finset.range (N l x), ∏ i : Fin 3, g m i ((zmod2System.S i)^[n + 1] x)) ∂zmod2Measure) =
        ((1 / 2 : ℂ) * ergodicAverage zmod2System (g m) (N l 0) 0 +
         (1 / 2 : ℂ) * ergodicAverage zmod2System (g m) (N l 1) 1) := by
      intro l
      rw [integral_fintype Integrable.of_finite]
      have h0 : zmod2Measure.real {0} = 1 / 2 := by
        simp [Measure.real, zmod2Measure_singleton]
      have h1 : zmod2Measure.real {1} = 1 / 2 := by
        simp [Measure.real, zmod2Measure_singleton]
      rw [hsum2]
      change (zmod2Measure.real {(0 : ZMod 2)} : ℂ) * ergodicAverage zmod2System (g m) (N l 0) 0 +
        (zmod2Measure.real {(1 : ZMod 2)} : ℂ) * ergodicAverage zmod2System (g m) (N l 1) 1 = _
      rw [h0, h1]; push_cast; rfl
    simp_rw [hint_eq]
    have hcomb := ((hpt 0).const_mul (1 / 2 : ℂ)).add ((hpt 1).const_mul (1 / 2 : ℂ))
    have hlim_eq :
        (1 / 2 : ℂ) * ((∏ i : Fin 3, g m i 1 + ∏ i : Fin 3, g m i 0) / 2) +
        (1 / 2 : ℂ) * ((∏ i : Fin 3, g m i 1 + ∏ i : Fin 3, g m i 0) / 2) =
        (∏ i : Fin 3, g m i 1 + ∏ i : Fin 3, g m i 0) / 2 := by ring
    rw [← hlim_eq]
    exact hcomb

/-- All four fields of `RelativePinskerInputs` hold simultaneously on `zmod2System`
with `pinsker i = ⊤`. -/
theorem zmod2_relativePinskerInputs :
    RelativePinskerInputs zmod2System zmod2DirFactor (fun _ => ⟨inferInstance, le_rfl⟩) where
  W_le i := le_of_eq (zmod2_comap_id)
  S_inv _ _ hs := ⟨zmod2Shift.measurable hs, zmod2Shift.symm.measurable hs⟩
  word_entropy_sublinear j ι _ _ b _ := by
    have hzero : ∀ H : ℕ,
        condShannonEntropy zmod2Measure (fun x (n : Fin H) => b ((zmod2System.S j)^[n.1] x))
          (zmod2DirFactor j).sigmaAlgebra = 0 := by
      intro H
      unfold condShannonEntropy
      have htop : (zmod2DirFactor j).sigmaAlgebra.ms = (inferInstance : MeasurableSpace (ZMod 2)) :=
        zmod2_comap_id
      rw [htop]
      have hterm : ∀ x : ZMod 2,
          (∑ a : Fin H → ι,
            Real.negMulLog (zmod2Measure[Set.indicator {y : ZMod 2 | (fun n : Fin H => b ((zmod2System.S j)^[n.1] y)) = a}
              (fun _ => (1 : ℝ)) | inferInstance] x)) = 0 := by
        intro x
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable Integrable.of_finite]
        by_cases hx : (fun n : Fin H => b ((zmod2System.S j)^[n.1] x)) = a
        · simp [hx, Real.negMulLog]
        · simp [hx, Real.negMulLog]
      simp [hterm]
    simp [hzero]
  martingale_diff_dense i g hg hcent ε hε := by
    have hg0 : g =ᵐ[zmod2Measure] 0 := by
      rwa [condExp_of_stronglyMeasurable le_rfl (measurable_of_finite _).stronglyMeasurable (hg.integrable one_le_two)] at hcent
    refine ⟨0, Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, ?_⟩
    have hsq : (fun x : ZMod 2 => (g x - ∑ r : Fin 0, (Fin.elim0 r : ZMod 2 → ℝ) x) ^ 2) =ᵐ[zmod2Measure]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hg0] with x hx
      simp [hx]
    rw [integral_congr_ae hsq, integral_zero]
    positivity

end SpectralErgodicAverages.Examples
