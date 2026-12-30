-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PairVisits
public import PoissonSuspensions.Algebra

/-!
# Assigning particles to slots

Every particle carries a uniform random permutation `π` of the `k` indices. The slot `j < r` uses the
map with index `π(j)` and the factor `1 + a_j (h_{π(j)} - 1)`. If at most `r` of the numbers
`h_i(y_i)` differ from one, the mean of the product over the slots is `∏_i h_i(y_i)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

/-- The mark of a particle: a permutation of the `k` indices. -/
def SlotMark (k : ℕ) : Type := Equiv.Perm (Fin k)

namespace SlotMark

variable {k : ℕ}

noncomputable instance : Fintype (SlotMark k) := inferInstanceAs (Fintype (Equiv.Perm (Fin k)))
instance : Nonempty (SlotMark k) := ⟨(1 : Equiv.Perm (Fin k))⟩
instance : MeasurableSpace (SlotMark k) := ⊤
instance : DiscreteMeasurableSpace (SlotMark k) := ⟨fun _ => trivial⟩

/-- The index that the mark `π` assigns to the slot `j`. -/
def index {r : ℕ} (hrk : r ≤ k) (j : Fin r) (π : SlotMark k) : Fin k :=
  (show Equiv.Perm (Fin k) from π) (Fin.castLE hrk j)

end SlotMark

section Slots

variable {Y : Type*} {k r : ℕ} (hrk : r ≤ k) (a : Fin r → ℂ) (h : Fin k → Y → ℂ) (A : Fin k → Set Y)

/-- The factor of a marked particle in the slot `j`. -/
def slotValue (j : Fin r) (p : Y × SlotMark k) : ℂ :=
  1 + a j * (h (p.2.index hrk j) p.1 - 1)

/-- The marked particles which lie in the support of the slot `j`. -/
def slotSupport (j : Fin r) : Set (Y × SlotMark k) :=
  {p | p.1 ∈ A (p.2.index hrk j)}

theorem slotValue_eq_one (hA : ∀ i y, y ∉ A i → h i y = 1) {j : Fin r} {p : Y × SlotMark k}
    (hp : p ∉ slotSupport hrk A j) : slotValue hrk a h j p = 1 := by
  simp only [slotValue, hA _ _ hp, sub_self, mul_zero, add_zero]

theorem norm_slotValue_le (hh : ∀ i y, ‖h i y‖ ≤ 1) {C : ℝ} (hC : ∀ j, 1 + 2 * ‖a j‖ ≤ C) (j : Fin r)
    (p : Y × SlotMark k) : ‖slotValue hrk a h j p‖ ≤ C := by
  refine le_trans ?_ (hC j)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul]
  have h1 : ‖h (p.2.index hrk j) p.1 - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]; linarith [hh (p.2.index hrk j) p.1]
  nlinarith [norm_nonneg (a j)]

theorem finite_range_slotValue (hr : ∀ i, (Set.range (h i)).Finite) (j : Fin r) :
    (Set.range (slotValue hrk a h j)).Finite := by
  have h1 : (⋃ i, Set.range (h i)).Finite := Set.finite_iUnion hr
  refine (h1.image fun v => 1 + a j * (v - 1)).subset ?_
  rintro _ ⟨p, rfl⟩
  exact ⟨h (p.2.index hrk j) p.1, Set.mem_iUnion.2 ⟨_, Set.mem_range_self _⟩, rfl⟩

variable [MeasurableSpace Y]

theorem measurable_slotValue (hh : ∀ i, Measurable (h i)) (j : Fin r) :
    Measurable (slotValue hrk a h j) := by
  refine measurable_from_prod_countable_left fun π => ?_
  exact (((hh (π.index hrk j)).sub_const 1).const_mul (a j)).const_add 1

theorem measurableSet_slotSupport (hA : ∀ i, MeasurableSet (A i)) (j : Fin r) :
    MeasurableSet (slotSupport hrk A j) := by
  have h1 : slotSupport hrk A j = ⋃ π : SlotMark k, A (π.index hrk j) ×ˢ {π} := by
    ext p
    simp only [slotSupport, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun hp => ⟨p.2, hp, rfl⟩, fun ⟨π, hp, hπ⟩ => by rw [← hπ] at hp; exact hp⟩
  rw [h1]
  exact MeasurableSet.iUnion fun π => (hA _).prod (measurableSet_singleton π)

/-- The test function of the slot `j`: the product of the factors over all particles, set to zero if
more than `M` particles lie in the support. -/
noncomputable def slotTest (M : ℕ) (j : Fin r) (ω : Measure (Y × SlotMark k)) : ℂ :=
  open scoped Classical in
    if ω (slotSupport hrk A j) ≤ (M : ℝ≥0∞) then pointProduct (slotValue hrk a h j) ω else 0

theorem measurable_slotTest (hh : ∀ i, Measurable (h i)) (hr : ∀ i, (Set.range (h i)).Finite)
    (hA : ∀ i, MeasurableSet (A i)) (M : ℕ) (j : Fin r) : Measurable (slotTest hrk a h A M j) := by
  classical
  exact Measurable.ite (measurableSet_le (Measure.measurable_coe
    (measurableSet_slotSupport hrk A hA j)) measurable_const)
    (measurable_pointProduct (measurable_slotValue hrk a h hh j) (finite_range_slotValue hrk a h hr j))
    measurable_const

theorem norm_slotTest_le (hh : ∀ i, Measurable (h i)) (hr : ∀ i, (Set.range (h i)).Finite)
    (hh1 : ∀ i y, ‖h i y‖ ≤ 1) (hA : ∀ i, MeasurableSet (A i)) (hhA : ∀ i y, y ∉ A i → h i y = 1)
    {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ j, 1 + 2 * ‖a j‖ ≤ C) (M : ℕ) (j : Fin r)
    (ω : Measure (Y × SlotMark k)) : ‖slotTest hrk a h A M j ω‖ ≤ C ^ M := by
  classical
  unfold slotTest
  split_ifs with h1
  · have h2 : ω (slotSupport hrk A j) ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) h1
    refine (norm_pointProduct_le (measurable_slotValue hrk a h hh j)
      (finite_range_slotValue hrk a h hr j) hC1 (norm_slotValue_le hrk a h hh1 hC j)
      (measurableSet_slotSupport hrk A hA j) (fun p hp => slotValue_eq_one hrk a h A hhA hp) h2).trans
      (pow_le_pow_right₀ hC1 ?_)
    refine Nat.floor_le_of_le ?_
    have h3 := ENNReal.toReal_mono (ENNReal.natCast_ne_top M) h1
    simpa using h3
  · rw [norm_zero]; positivity

/-- At a time with at most `M` particles in the supports, the product of the slot tests is a finite
product over the particles. -/
theorem prod_slotTest (hh : ∀ i, Measurable (h i)) (hr : ∀ i, (Set.range (h i)).Finite)
    (hA : ∀ i, MeasurableSet (A i)) (hhA : ∀ i y, y ∉ A i → h i y = 1) {κ : ℕ∞} {x : ℕ → Y}
    {G : Fin k → Y → Y} {I : Finset ℕ} (hI : ∀ m, m ∈ I ↔ (m : ℕ∞) < κ ∧ ∃ i, G i (x m) ∈ A i)
    {M : ℕ} (hM : I.card ≤ M) (c : ℕ → SlotMark k) :
    ∏ j, slotTest hrk a h A M j (sumDirac κ fun m => (G ((c m).index hrk j) (x m), c m)) =
      ∏ m ∈ I, ∏ j, slotValue hrk a h j (G ((c m).index hrk j) (x m), c m) := by
  classical
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : sumDirac κ (fun m => (G ((c m).index hrk j) (x m), c m)) (slotSupport hrk A j) ≤
      (M : ℝ≥0∞) := by
    have h2 := (pointCount_sumDirac (κ := κ) (x := fun m => (G ((c m).index hrk j) (x m), c m))
      (measurableSet_slotSupport hrk A hA j)
      (I := I.filter fun m => G ((c m).index hrk j) (x m) ∈ A ((c m).index hrk j)) fun m => by
        rw [Finset.mem_filter, hI]
        exact ⟨fun hm => ⟨hm.1.1, hm.2⟩, fun hm => ⟨⟨hm.1, _, hm.2⟩, hm.2⟩⟩).1
    rw [h2]
    exact_mod_cast (Finset.card_filter_le _ _).trans hM
  rw [slotTest, ite_eq_left h1]
  refine pointProduct_sumDirac (measurable_slotValue hrk a h hh j) (finite_range_slotValue hrk a h hr j)
    (fun m hm => ((hI m).1 hm).1) fun m hm hm' => (hI m).2 ⟨hm, ?_⟩
  by_contra h3
  push Not at h3
  exact hm' (slotValue_eq_one hrk a h A hhA (h3 _))

/-- The mean over the marks, at a time at which no particle is needed in more than `r` slots. -/
theorem integral_prod_slotTest (ha : ∀ d : Fin k → ℂ,
      (Finset.univ.filter fun i => d i ≠ 0).card ≤ r →
      ((k.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k),
        ∏ j : Fin r, (1 + a j * d (π (Fin.castLE hrk j))) = ∏ i, (1 + d i))
    (hh : ∀ i, Measurable (h i)) (hr : ∀ i, (Set.range (h i)).Finite)
    (hA : ∀ i, MeasurableSet (A i)) (hhA : ∀ i y, y ∉ A i → h i y = 1) {κ : ℕ∞} {x : ℕ → Y}
    {G : Fin k → Y → Y} {I : Finset ℕ} (hI : ∀ m, m ∈ I ↔ (m : ℕ∞) < κ ∧ ∃ i, G i (x m) ∈ A i)
    {M : ℕ} (hM : I.card ≤ M)
    (hgood : ∀ m : ℕ, (m : ℕ∞) < κ → Set.ncard {i | G i (x m) ∈ A i} ≤ r) :
    ∫ c, ∏ j, slotTest hrk a h A M j (sumDirac κ fun m => (G ((c m).index hrk j) (x m), c m))
      ∂(Measure.infinitePi fun _ : ℕ => uniformMark (SlotMark k)) =
      ∏ m ∈ I, ∏ i, h i (G i (x m)) := by
  classical
  simp_rw [prod_slotTest hrk a h A hh hr hA hhA hI hM]
  rw [integral_prod_marks (uniformMark (SlotMark k)) I
    (Φ := fun m π => ∏ j, slotValue hrk a h j (G (π.index hrk j) (x m), π))
    fun _ => measurable_of_countable _]
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [integral_uniformMark]
  have h1 : (Finset.univ.filter fun i => h i (G i (x m)) - 1 ≠ 0).card ≤ r := by
    refine le_trans ?_ (hgood m ((hI m).1 hm).1)
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_le_card fun i hi => ?_
    rw [Set.mem_toFinset]
    by_contra h2
    exact (Finset.mem_filter.1 hi).2 (by rw [hhA i _ h2, sub_self])
  have h2 := ha (fun i => h i (G i (x m)) - 1) h1
  simp only [add_sub_cancel] at h2
  rw [← h2]
  have h3 : Fintype.card (SlotMark k) = k.factorial :=
    (Fintype.card_perm (α := Fin k)).trans (by rw [Fintype.card_fin])
  rw [h3]
  rfl

end Slots

end PoissonSuspensions
