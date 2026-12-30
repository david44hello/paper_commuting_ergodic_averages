-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GaussianCocycles.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Non-vacuous concrete witnesses for `GaussianCocycles.Defs`

Verifies that `IsonormalGaussianField` and `GaussianCocycleFamily` are instantiated by concrete,
non-trivial objects: the standard real Gaussian field `N(0, 1)` on `Ω = ℝ` with `H = ℝ`, and
two distinct commuting base-dependent orthogonal cocycles `τ_0, τ_1` over `(Bool, uniform, not)`.
-/

@[expose] public section

namespace GaussianCocycles.Examples

open MeasureTheory ProbabilityTheory

/-- Standard 1-dimensional isonormal Gaussian field: `H = ℝ`, `Ω = ℝ`, `ρ = gaussianReal 0 1`,
`W v ω = v * ω`. -/
noncomputable def stdRealGaussianField :
    IsonormalGaussianField ℝ ℝ (gaussianReal 0 1) where
  W v ω := v * ω
  measurable_W v := measurable_const.mul measurable_id
  map_add v w ω := add_mul v w ω
  map_smul a v ω := mul_assoc a v ω
  isGaussian := by
    refine ⟨fun I => ?_⟩
    have hX : HasGaussianLaw (id : ℝ → ℝ) (gaussianReal 0 1) :=
      ⟨measurable_id.aemeasurable, by rw [Measure.map_id]; infer_instance⟩
    let L : ℝ →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i => (i : ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hL : HasGaussianLaw (fun ω => L (id ω)) (gaussianReal 0 1) :=
      hX.map L
    exact hL.congr (Filter.Eventually.of_forall fun ω => by
      ext i
      simp [L, Finset.restrict])
  centered v := by
    rw [integral_const_mul, integral_id_gaussianReal]
    ring
  cov_eq v w := by
    have hsq : ∫ ω : ℝ, ω * ω ∂(gaussianReal 0 1) = 1 := by
      have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
      rw [variance_eq_integral measurable_id.aemeasurable] at hv
      simpa [integral_id_gaussianReal, sq] using hv
    calc
      ∫ ω : ℝ, (v * ω) * (w * ω) ∂(gaussianReal 0 1)
          = (v * w) * ∫ ω : ℝ, ω * ω ∂(gaussianReal 0 1) := by
            rw [← integral_const_mul]
            congr 1; ext ω; ring
      _ = v * w := by rw [hsq, mul_one]
      _ = inner ℝ v w := by simp [mul_comm]
  generated := by
    apply le_antisymm
    · refine le_iSup_of_le (1 : ℝ) ?_
      have h1 : (fun ω : ℝ => (1 : ℝ) * ω) = id := by ext ω; exact one_mul ω
      rw [h1, MeasurableSpace.comap_id]
    · exact iSup_le fun v => (measurable_const.mul measurable_id).comap_le

/-- Uniform probability measure on `Bool`. -/
noncomputable def boolUniform : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

instance : IsProbabilityMeasure boolUniform := by
  constructor
  simp [boolUniform, mul_add, ENNReal.inv_two_add_inv_two]

/-- Invertible base map `not : Bool ≃ᵐ Bool`. -/
def boolNotEquiv : Bool ≃ᵐ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := Bool.not_not b
  right_inv b := Bool.not_not b
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

theorem boolNot_measurePreserving : MeasurePreserving boolNotEquiv boolUniform boolUniform := by
  refine ⟨boolNotEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply boolNotEquiv.measurable hs]
  have hs' : MeasurableSet (boolNotEquiv ⁻¹' s) := boolNotEquiv.measurable hs
  simp only [boolUniform, Measure.coe_smul, Measure.coe_add, Pi.smul_apply, Pi.add_apply,
    Measure.dirac_apply' _ hs', Measure.dirac_apply' _ hs, Set.mem_preimage]
  change (1 / 2 : ENNReal) • (s.indicator 1 false + s.indicator 1 true) =
    (1 / 2 : ENNReal) • (s.indicator 1 true + s.indicator 1 false)
  rw [add_comm]

/-- Sign-flip measurable equivalence on `ℝ`. -/
def realSignEquiv (neg : Bool) : ℝ ≃ᵐ ℝ :=
  if neg then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ

/-- Orthogonal operator `±id` on `ℝ`. -/
def realSignIso (neg : Bool) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if neg then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- Non-trivial commuting base-dependent Gaussian cocycle family (`k = 2`) over
`(Bool, boolUniform, not)`: `τ_0(z, ω) = (-1)^z ω` and `τ_1(z, ω) = (-1)^{!z} ω`. -/
noncomputable def boolSignFlipCocycle :
    GaussianCocycleFamily Bool boolUniform boolNotEquiv boolNot_measurePreserving
      ℝ ℝ (gaussianReal 0 1) stdRealGaussianField 2 where
  τ i z := realSignEquiv (if i = 0 then z else !z)
  measurable_τ i := by
    have heq : (fun p : Bool × ℝ => realSignEquiv (if i = 0 then p.1 else !p.1) p.2) =
        (fun p : Bool × ℝ => if (if i = 0 then p.1 else !p.1) = true then -p.2 else p.2) := by
      ext ⟨z, ω⟩
      fin_cases i <;> cases z <;> simp [realSignEquiv]
    rw [heq]
    have hset : MeasurableSet {p : Bool × ℝ | (if i = 0 then p.1 else !p.1) = true} :=
      ((measurable_of_countable (f := fun b : Bool => if i = 0 then b else !b)).comp
        measurable_fst) (MeasurableSet.singleton true)
    exact Measurable.ite hset measurable_snd.neg measurable_snd
  measurable_τ_symm i := by
    have heq : (fun p : Bool × ℝ => (realSignEquiv (if i = 0 then p.1 else !p.1)).symm p.2) =
        (fun p : Bool × ℝ => if (if i = 0 then p.1 else !p.1) = true then -p.2 else p.2) := by
      ext ⟨z, ω⟩
      fin_cases i <;> cases z <;> simp [realSignEquiv]
    rw [heq]
    have hset : MeasurableSet {p : Bool × ℝ | (if i = 0 then p.1 else !p.1) = true} :=
      ((measurable_of_countable (f := fun b : Bool => if i = 0 then b else !b)).comp
        measurable_fst) (MeasurableSet.singleton true)
    exact Measurable.ite hset measurable_snd.neg measurable_snd
  mp_τ i z := by
    fin_cases i <;> cases z <;> simp only [realSignEquiv, Bool.not_true, Bool.not_false]
    · exact MeasurePreserving.id _
    · refine ⟨measurable_neg, ?_⟩
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
    · refine ⟨measurable_neg, ?_⟩
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : NNReal))
    · exact MeasurePreserving.id _
  U i z := realSignIso (if i = 0 then z else !z)
  measurable_U i v := (measurable_of_countable _).stronglyMeasurable
  pullback_W i z v := Filter.Eventually.of_forall fun ω => by
    fin_cases i <;> cases z <;>
      simp [stdRealGaussianField, realSignEquiv, realSignIso]
  comm i j z ω := by
    fin_cases i <;> fin_cases j <;> cases z <;>
      simp [boolNotEquiv, realSignEquiv]

/-- The witness cocycle is genuinely base-dependent: `U_0(true) 1 ≠ U_0(false) 1`. -/
theorem boolSignFlipCocycle_nontrivial :
    boolSignFlipCocycle.U 0 true (1 : ℝ) ≠ boolSignFlipCocycle.U 0 false (1 : ℝ) := by
  have h1 : boolSignFlipCocycle.U 0 true (1 : ℝ) = -1 := by
    show realSignIso true 1 = -1
    simp [realSignIso]
  have h2 : boolSignFlipCocycle.U 0 false (1 : ℝ) = 1 := by
    show realSignIso false 1 = 1
    simp [realSignIso]
  rw [h1, h2]
  norm_num

end GaussianCocycles.Examples
