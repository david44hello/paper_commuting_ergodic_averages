-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Core
public import PoissonSuspensions.Phase
public import PoissonSuspensions.TestValue

/-!
# Convergence on the marked space

The marked products are products of `r` bounded functions along `r` commuting maps of the product of
the base, the marked configurations, the circle coordinates and the auxiliary Gaussian fields. So
`P(r)` applies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PoissonSuspensions

theorem norm_e (t : UnitAddCircle) : ‖e t‖ = 1 := Circle.norm_coe _

theorem measurable_e : Measurable e :=
  (continuous_subtype_val.comp AddCircle.continuous_toCircle).measurable

variable {Z Y Ξ H : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The factor of the slot `j` that depends on the base, the circle coordinates and the auxiliary
Gaussian fields. -/
noncomputable def slotFactor {k r : ℕ} {ρ : Measure Ξ} (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ) (D : Fin k → Set Z)
    (v : Fin k → H) (j : Fin r) (z : Z) (y : (ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ)) : ℂ :=
  if j.val = 0 then (∏ i, (D i).indicator 1 z) * e (-(y.1 0)) *
      Complex.exp (Complex.I *
        (((Real.sqrt 2)⁻¹ * ∑ p : Fin k × Fin k, W (v p.1) (y.2 p) : ℝ) : ℂ))
  else if j.val = 1 then e (y.1 0) * Complex.exp (Complex.I *
        (((Real.sqrt 2)⁻¹ * ∑ p : Fin k × Fin k, W (v p.2) (y.2 p) : ℝ) : ℂ))
  else 1

theorem norm_prod_indicator_le {k : ℕ} (D : Fin k → Set Z) (z : Z) :
    ‖∏ i, (D i).indicator (1 : Z → ℂ) z‖ ≤ 1 := by
  refine (norm_prod_le_pow zero_le_one fun i => ?_).trans (by rw [one_pow])
  by_cases h : z ∈ D i <;> simp [h]

theorem norm_exp_I_mul (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t

theorem norm_slotFactor_le {k r : ℕ} {ρ : Measure Ξ} (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ) (D : Fin k → Set Z)
    (v : Fin k → H) (j : Fin r) (z : Z) (y : (ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ)) :
    ‖slotFactor W D v j z y‖ ≤ 1 := by
  unfold slotFactor
  split_ifs
  · rw [norm_mul, norm_mul, norm_e, norm_exp_I_mul, mul_one, mul_one]
    exact norm_prod_indicator_le D z
  · rw [norm_mul, norm_e, norm_exp_I_mul, mul_one]
  · rw [norm_one]

theorem measurable_slotFactor {k r : ℕ} {ρ : Measure Ξ} (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ) {D : Fin k → Set Z}
    (hD : ∀ i, MeasurableSet (D i)) (v : Fin k → H) (j : Fin r) :
    Measurable fun x : Z × ((ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ)) =>
      slotFactor W D v j x.1 x.2 := by
  have hW : ∀ w : Fin k × Fin k → H, Measurable
      fun x : Z × ((ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ)) => Complex.exp (Complex.I *
        (((Real.sqrt 2)⁻¹ * ∑ p : Fin k × Fin k, W (w p) (x.2.2 p) : ℝ) : ℂ)) := by
    intro w
    refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).const_mul _)
    refine (Finset.measurable_fun_sum _ fun p _ => ?_).const_mul _
    exact (Lp.stronglyMeasurable (W (w p))).measurable.comp
      ((measurable_pi_apply p).comp (measurable_snd.comp measurable_snd))
  have hc : Measurable fun x : Z × ((ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ)) => x.2.1 0 :=
    (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
  have hd : Measurable fun x : Z × ((ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ)) =>
      ∏ i, (D i).indicator (1 : Z → ℂ) x.1 :=
    Finset.measurable_fun_prod _ fun i _ => (measurable_one.indicator (hD i)).comp measurable_fst
  unfold slotFactor
  split_ifs
  · exact (hd.mul (measurable_e.comp hc.neg)).mul (hW fun p => v p.1)
  · exact (measurable_e.comp hc).mul (hW fun p => v p.2)
  · exact measurable_const

/-- Only the first two slots carry such factors. -/
theorem prod_slotFactor {k r : ℕ} (h2 : 2 ≤ r) {ρ : Measure Ξ} (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ)
    (D : Fin k → Set Z) (v : Fin k → H) (z : Z)
    (y : Fin r → (ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ)) :
    ∏ j, slotFactor W D v j z (y j) =
      slotFactor W D v (⟨0, by omega⟩ : Fin r) z (y ⟨0, by omega⟩) *
        slotFactor W D v (⟨1, by omega⟩ : Fin r) z (y ⟨1, by omega⟩) := by
  refine Finset.prod_eq_mul _ _ (fun h => by simp at h) (fun j _ hj => ?_) (fun h => ?_) fun h => ?_
  · have h3 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
    have h4 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
    rw [slotFactor, ite_eq_right h3, ite_eq_right h4]
  · exact absurd (Finset.mem_univ _) h
  · exact absurd (Finset.mem_univ _) h

/-- The averages of the marked products converge for almost all base points, marked configurations
and values of the auxiliary Gaussian fields. -/
theorem ae_cesaroConverges_marked_products {ν : Measure Z} [IsProbabilityMeasure ν] {lam : Measure Y}
    [SigmaFinite lam] {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ} {R : Z → Z}
    (hR : MeasurePreserving R ν ν) {k r : ℕ} (h2 : 2 ≤ r) (hrk : r ≤ k) (hr : PointwiseTheorem r)
    {s : Fin k → Z → Y → Y} (hs : FiberSystem ν lam R s) {τ : Fin k → Z → Ξ → Ξ}
    (hτ : FiberSystem ν ρ R τ) {U : Fin k → Z → H ≃ₗᵢ[ℝ] H}
    (hU : ∀ i, ∀ᵐ z ∂ν, ∀ v : H, (fun ξ => W v (τ i z ξ)) =ᵐ[ρ] W (U i z v))
    {θ : Z → UnitAddCircle} (hθ : Measurable θ) {D : Fin k → Set Z}
    (hD : ∀ i, MeasurableSet (D i)) (v : Fin k → H) {a : Fin r → ℂ} {h : Fin k → Y → ℂ}
    {A : Fin k → Set Y} (hh : ∀ i, Measurable (h i)) (hhr : ∀ i, (Set.range (h i)).Finite)
    (hh1 : ∀ i y, ‖h i y‖ ≤ 1) (hA : ∀ i, MeasurableSet (A i)) (hhA : ∀ i y, y ∉ A i → h i y = 1)
    {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ j, 1 + 2 * ‖a j‖ ≤ C) {P' : Measure (Measure (Y × SlotMark k))}
    (hP' : IsPoissonLaw (lam.prod (uniformMark (SlotMark k))) P') (M : ℕ) :
    ∀ᵐ z ∂ν, ∀ᵐ ω ∂P', ∀ᵐ ξ ∂(Measure.pi fun _ : Fin k × Fin k => ρ), CesaroConverges fun n =>
      (((∏ i, (D i).indicator 1 (R^[n] z)) * e (n • θ (R^[n] z))) *
        ∏ j, slotTest hrk a h A M j (ω.map fun p : Y × SlotMark k =>
          (fiberIter R (s (p.2.index hrk j)) n z p.1, p.2))) *
        Complex.exp (Complex.I *
          ((pairExponent W (fun i n => pullbackVector R (U i) (v i) n z) n ξ : ℝ) : ℂ)) := by
  have := hP'.isProbabilityMeasure
  have sys1' := hs.marked (uniformMark (SlotMark k)) fun (j : Fin r) π => π.index hrk j
  have sys1 := sys1'.suspension hR hP'
  have sys2 := (fiberSystem_circleMap (ν := ν) hR.measurable hθ).reindex fun j : Fin r => decide (j.val = 1)
  have sys3 := hτ.pi (κ := Fin k × Fin k) fun (j : Fin r) p => if j.val = 1 then p.2 else p.1
  have sys := sys1.prod (sys2.prod sys3)
  have hΦm : ∀ j : Fin r, Measurable fun x : Z × (Measure (Y × SlotMark k) ×
      ((ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ))) =>
      slotTest hrk a h A M j x.2.1 * slotFactor W D v j x.1 x.2.2 := fun j =>
    ((measurable_slotTest hrk a h A hh hhr hA M j).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_slotFactor W hD v j).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hmain := hr.ae_cesaroConverges (fun j => sys.measurePreserving hR j)
    (fun i j => sys.ae_commute i j) hΦm fun j => ⟨C ^ M, fun x => by
      rw [norm_mul]
      calc _ ≤ C ^ M * 1 := mul_le_mul (norm_slotTest_le hrk a h A hh hhr hh1 hA hhA hC1 hC M j _)
            (norm_slotFactor_le W D v j _ _) (norm_nonneg _) (by positivity)
        _ = C ^ M := mul_one _⟩
  have hsusp : ∀ᵐ z ∂ν, ∀ᵐ ω ∂P', ∀ (n : ℕ) (j : Fin r), fiberIter R
      (fun z ω => (cut (lam.prod (uniformMark (SlotMark k))) ω).map
        fun p : Y × SlotMark k => (s (p.2.index hrk j) z p.1, p.2)) n z ω =
      ω.map fun p : Y × SlotMark k => (fiberIter R (s (p.2.index hrk j)) n z p.1, p.2) := by
    refine Measure.ae_ae_of_ae_prod (p := fun q => ∀ (n : ℕ) (j : Fin r), fiberIter R
      (fun z ω => (cut (lam.prod (uniformMark (SlotMark k))) ω).map
        fun p : Y × SlotMark k => (s (p.2.index hrk j) z p.1, p.2)) n q.1 q.2 =
      q.2.map fun p : Y × SlotMark k => (fiberIter R (s (p.2.index hrk j)) n q.1 p.1, p.2))
      (ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_)
    filter_upwards [fiberIter_suspension hR hP' sys1' j n] with q hq
    rw [hq]
    congr 1
    funext p
    exact fiberIter_marked (R := R) s (fun π : SlotMark k => π.index hrk j) n q.1 p
  have hfield := ae_all_iff.2 fun i => ae_field_fiberIter hR (W := W) (hτ.preserves i) (hU i)
  filter_upwards [Measure.ae_ae_of_ae_prod hmain, hsusp, hfield] with z h3 h4 h5
  filter_upwards [Measure.ae_ae_of_ae_prod h3, h4] with ω h6 h7
  obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod h6).exists
  have h8 : ∀ᵐ ξ ∂(Measure.pi fun _ : Fin k × Fin k => ρ), ∀ (n : ℕ) (p : Fin k × Fin k),
      W (v p.1) (fiberIter R (τ p.1) n z (ξ p)) =
          W (pullbackVector R (U p.1) (v p.1) n z) (ξ p) ∧
        W (v p.2) (fiberIter R (τ p.2) n z (ξ p)) =
          W (pullbackVector R (U p.2) (v p.2) n z) (ξ p) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun p => ?_
    exact (measurePreserving_eval (fun _ : Fin k × Fin k => ρ) p).quasiMeasurePreserving.ae
      ((h5 p.1 n (v p.1)).and (h5 p.2 n (v p.2)))
  filter_upwards [hw, h8] with ξ h9 h10
  refine (congrArg CesaroConverges (funext fun n => ?_)).mp h9
  have hiter : ∀ j : Fin r, fiberIter R (fun z (x : Measure (Y × SlotMark k) ×
      ((ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ))) =>
        ((cut (lam.prod (uniformMark (SlotMark k))) x.1).map
          (fun p : Y × SlotMark k => (s (p.2.index hrk j) z p.1, p.2)),
        (circleMap R θ (decide (j.val = 1)) z x.2.1,
          fun α : Fin k × Fin k => τ (if j.val = 1 then α.2 else α.1) z (x.2.2 α)))) n z (ω, w, ξ) =
      (ω.map (fun p : Y × SlotMark k => (fiberIter R (s (p.2.index hrk j)) n z p.1, p.2)),
        (fiberIter R (circleMap R θ (decide (j.val = 1))) n z w,
          fun α : Fin k × Fin k => fiberIter R (τ (if j.val = 1 then α.2 else α.1)) n z (ξ α))) := by
    intro j
    refine (fiberIter_prod (R := R)
      (fun z ω => (cut (lam.prod (uniformMark (SlotMark k))) ω).map
        (fun p : Y × SlotMark k => (s (p.2.index hrk j) z p.1, p.2)))
      (fun z (x : (ℕ → UnitAddCircle) × (Fin k × Fin k → Ξ)) =>
        (circleMap R θ (decide (j.val = 1)) z x.1,
          fun α : Fin k × Fin k => τ (if j.val = 1 then α.2 else α.1) z (x.2 α))) n z
      (ω, w, ξ)).trans ?_
    refine Prod.ext (h7 n j) ?_
    refine (fiberIter_prod (R := R) (circleMap R θ (decide (j.val = 1)))
      (fun z (x : Fin k × Fin k → Ξ) (α : Fin k × Fin k) =>
        τ (if j.val = 1 then α.2 else α.1) z (x α)) n z (w, ξ)).trans ?_
    exact Prod.ext rfl (fiberIter_pi (R := R)
      (fun α : Fin k × Fin k => τ (if j.val = 1 then α.2 else α.1)) n z ξ)
  refine (Finset.prod_congr rfl fun j _ => (by rw [skewMap_iterate, hiter j] : _ =
    slotTest hrk a h A M j (ω.map (fun p : Y × SlotMark k =>
      (fiberIter R (s (p.2.index hrk j)) n z p.1, p.2))) * slotFactor W D v j (R^[n] z)
        (fiberIter R (circleMap R θ (decide (j.val = 1))) n z w,
          fun α : Fin k × Fin k => fiberIter R (τ (if j.val = 1 then α.2 else α.1)) n z
            (ξ α)))).trans ?_
  rw [Finset.prod_mul_distrib, prod_slotFactor h2]
  have h11 : slotFactor W D v (⟨0, by omega⟩ : Fin r) (R^[n] z)
      (fiberIter R (circleMap R θ (decide (((⟨0, by omega⟩ : Fin r)).val = 1))) n z w,
        fun α : Fin k × Fin k => fiberIter R (τ (if ((⟨0, by omega⟩ : Fin r)).val = 1 then α.2
          else α.1)) n z (ξ α)) =
      (∏ i, (D i).indicator 1 (R^[n] z)) * e (-(fiberIter R (circleMap R θ false) n z w 0)) *
        Complex.exp (Complex.I * (((Real.sqrt 2)⁻¹ * ∑ p : Fin k × Fin k,
          W (pullbackVector R (U p.1) (v p.1) n z) (ξ p) : ℝ) : ℂ)) := by
    simp [slotFactor, fun p => (h10 n p).1]
  have h12 : slotFactor W D v (⟨1, by omega⟩ : Fin r) (R^[n] z)
      (fiberIter R (circleMap R θ (decide (((⟨1, by omega⟩ : Fin r)).val = 1))) n z w,
        fun α : Fin k × Fin k => fiberIter R (τ (if ((⟨1, by omega⟩ : Fin r)).val = 1 then α.2
          else α.1)) n z (ξ α)) =
      e (fiberIter R (circleMap R θ true) n z w 0) *
        Complex.exp (Complex.I * (((Real.sqrt 2)⁻¹ * ∑ p : Fin k × Fin k,
          W (pullbackVector R (U p.2) (v p.2) n z) (ξ p) : ℝ) : ℂ)) := by
    simp [slotFactor, fun p => (h10 n p).2]
  rw [h11, h12, ← circle_phase R θ n z w, pairExponent, Finset.sum_add_distrib, mul_add,
    Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

end PoissonSuspensions
