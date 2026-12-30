-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Fiber
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The phase coordinates

Independent uniform points `w_l`, `l ∈ ℕ`, of the circle with the shift, and a second map which also
adds `θ(R^l z)` to `w_l`. They commute, and the ratio of the characters of the zeroth coordinates
after `n` steps is `e(n θ(R^n z))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PoissonSuspensions

variable {Z : Type*} [MeasurableSpace Z]

/-- The law of independent uniform points of the circle, indexed by `ℕ`. -/
noncomputable def circleLaw : Measure (ℕ → UnitAddCircle) :=
  Measure.infinitePi fun _ => AddCircle.haarAddCircle

/-- The shift, combined with the addition of `θ(R^l z)` at every site `l` if `twist` is true. -/
noncomputable def circleMap (R : Z → Z) (θ : Z → UnitAddCircle) (twist : Bool) (z : Z)
    (w : ℕ → UnitAddCircle) : ℕ → UnitAddCircle :=
  fun l => w (l + 1) + bif twist then θ (R^[l + 1] z) else 0

instance : IsProbabilityMeasure circleLaw := by
  unfold circleLaw; infer_instance

private lemma measurePreserving_shift_add (c : ℕ → UnitAddCircle) :
    MeasurePreserving (fun (w : ℕ → UnitAddCircle) (l : ℕ) => w (l + 1) + c l)
      circleLaw circleLaw := by
  classical
  let f : (ℕ → UnitAddCircle) → (ℕ → UnitAddCircle) := fun w l => w (l + 1) + c l
  have hf : Measurable f := measurable_pi_iff.2 fun l =>
    (measurable_pi_apply (l + 1)).add measurable_const
  refine ⟨hf, ?_⟩
  change circleLaw.map f = Measure.infinitePi fun _ : ℕ => AddCircle.haarAddCircle
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  let t' : ℕ → Set UnitAddCircle := fun m => (fun x => x + c (m - 1)) ⁻¹' t (m - 1)
  have ht' : ∀ m ∈ s.image (· + 1), MeasurableSet (t' m) := fun m hm => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (measurable_add_const (c l)) (ht l hl)
  have hpre : f ⁻¹' Set.pi (↑s : Set ℕ) t = Set.pi (↑(s.image (· + 1)) : Set ℕ) t' := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image, f, t']
    constructor
    · rintro hw m ⟨l, hl, rfl⟩
      simpa using hw l hl
    · intro hw l hl
      simpa using hw (l + 1) ⟨l, hl, rfl⟩
  rw [Measure.map_apply hf (MeasurableSet.pi s.countable_toSet fun l hl => ht l hl), hpre, circleLaw,
    Measure.infinitePi_pi _ ht',
    Finset.prod_image fun a _ b _ h => Nat.succ_injective h]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [t', Nat.add_sub_cancel]
  exact measure_preimage_add_right _ _ _

/-- The two circle maps form a commuting system over `R`. -/
theorem fiberSystem_circleMap {ν : Measure Z} [IsProbabilityMeasure ν] {R : Z → Z}
    (hR : Measurable R) {θ : Z → UnitAddCircle} (hθ : Measurable θ) :
    FiberSystem ν circleLaw R (circleMap R θ) where
  measurable twist := by
    refine measurable_pi_iff.2 fun l => ?_
    have h1 : Measurable fun p : Z × (ℕ → UnitAddCircle) => p.2 (l + 1) :=
      (measurable_pi_apply (l + 1)).comp measurable_snd
    cases twist
    · exact h1.add measurable_const
    · exact h1.add ((hθ.comp (hR.iterate (l + 1))).comp measurable_fst)
  preserves twist := Filter.Eventually.of_forall fun z =>
    measurePreserving_shift_add fun l => bif twist then θ (R^[l + 1] z) else 0
  commute i j := Filter.Eventually.of_forall fun p => by
    ext l
    simp only [circleMap, ← Function.iterate_succ_apply]
    exact add_right_comm _ _ _

omit [MeasurableSpace Z] in
theorem fiberIter_circleMap_false (R : Z → Z) (θ : Z → UnitAddCircle) (n : ℕ) (z : Z)
    (w : ℕ → UnitAddCircle) (l : ℕ) : fiberIter R (circleMap R θ false) n z w l = w (l + n) := by
  induction n generalizing z w with
  | zero => rfl
  | succ n ih =>
    rw [fiberIter, ih]
    simp only [circleMap, Bool.cond_false, add_zero]
    rfl

omit [MeasurableSpace Z] in
theorem fiberIter_circleMap_true (R : Z → Z) (θ : Z → UnitAddCircle) (n : ℕ) (z : Z)
    (w : ℕ → UnitAddCircle) (l : ℕ) :
    fiberIter R (circleMap R θ true) n z w l = w (l + n) + n • θ (R^[l + n] z) := by
  induction n generalizing z w with
  | zero => simp [fiberIter]
  | succ n ih =>
    rw [fiberIter, ih]
    simp only [circleMap, Bool.cond_true, ← Function.iterate_succ_apply]
    rw [add_assoc, succ_nsmul']
    rfl

omit [MeasurableSpace Z] in
/-- After `n` steps the characters of the zeroth coordinates combine to the moving phase. -/
theorem circle_phase (R : Z → Z) (θ : Z → UnitAddCircle) (n : ℕ) (z : Z)
    (w : ℕ → UnitAddCircle) :
    e (-(fiberIter R (circleMap R θ false) n z w 0)) *
      e (fiberIter R (circleMap R θ true) n z w 0) = e (n • θ (R^[n] z)) := by
  have e_add : ∀ a b : UnitAddCircle, e (a + b) = e a * e b := fun a b => by
    simp [e, AddCircle.toCircle_add]
  rw [fiberIter_circleMap_false, fiberIter_circleMap_true, zero_add, ← e_add, neg_add_cancel_left]

end PoissonSuspensions
