-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Slots
public import PoissonSuspensions.Gaussian

/-!
# The argument for a fixed configuration of points

The base point and the points of the configuration are fixed here. If the averages of the marked
products converge for almost all marks and almost all values of the auxiliary Gaussian fields, and
the bad times have small density, then the averages of the original products converge for almost every
value of the Gaussian field.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

/-- A sequence has convergent averages if it is approximated by such sequences. -/
theorem cesaroConverges_of_approx {u : ℕ → ℂ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℂ, CesaroConverges v ∧
      ∀ᶠ N in atTop, realAverage (fun n => ‖u n - v n‖) N ≤ ε) : CesaroConverges u := by
  have h1 : ∀ᵐ _x ∂(Measure.dirac () : Measure Unit), CesaroConverges u := by
    refine ae_cesaroConverges_of_approx (u := fun _ => u) fun ε hε => ?_
    obtain ⟨v, hv, hv'⟩ := h ε hε
    refine ⟨fun _ => v, ae_of_all _ fun _ => hv, ?_⟩
    simp [hv']
  exact h1.exists.choose_spec

/-- A product of `r` numbers of norm at most `K`. -/
theorem norm_prod_le_pow {r : ℕ} {f : Fin r → ℂ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ j, ‖f j‖ ≤ K) :
    ‖∏ j, f j‖ ≤ K ^ r := by
  classical
  have h1 : ∀ s : Finset (Fin r), ‖∏ j ∈ s, f j‖ ≤ K ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, norm_mul, pow_succ']
      exact mul_le_mul (h b) ih (norm_nonneg _) hK
  simpa using h1 Finset.univ

section

variable {Y : Type*} [MeasurableSpace Y] {k r : ℕ}

/-- The points which lie in the supports of at least `m` indices. -/
def crowdedSet (G : Fin k → Y → Y) (A : Fin k → Set Y) (m : ℕ) : Set Y :=
  {y | m ≤ Set.ncard {i | G i y ∈ A i}}

theorem measurableSet_crowdedSet {G : Fin k → Y → Y} (hG : ∀ i, Measurable (G i))
    {A : Fin k → Set Y} (hA : ∀ i, MeasurableSet (A i)) (m : ℕ) :
    MeasurableSet (crowdedSet G A m) := by
  classical
  have h1 : ∀ y, Set.ncard {i | G i y ∈ A i} = ∑ i, if G i y ∈ A i then 1 else 0 := by
    intro y
    rw [Set.ncard_eq_toFinset_card', Finset.sum_boole]
    simp
  have h2 : Measurable fun y => ∑ i, if G i y ∈ A i then 1 else 0 :=
    Finset.measurable_fun_sum _ fun i _ =>
      Measurable.ite (hG i (hA i)) measurable_const measurable_const
  have h3 : crowdedSet G A m = {y | m ≤ ∑ i, if G i y ∈ A i then 1 else 0} := by
    ext y; simp only [crowdedSet, Set.mem_ofPred_eq, h1]
  rw [h3]
  exact measurableSet_le measurable_const h2

/-- The indicator of the bad times: one particle is needed in more than `r` slots, or more than `M`
particles lie in one of the supports. -/
noncomputable def badness (r : ℕ) (G : Fin k → Y → Y) (A : Fin k → Set Y) (M : ℕ) (ω : Measure Y) :
    ℝ :=
  open scoped Classical in (if ω (crowdedSet G A (r + 1)) = 0 then 0 else 1) +
    ∑ i, if M < pointCount ω (G i ⁻¹' A i) then 1 else 0

/-- One time step: the mean of the marked product agrees with the original product, up to the
badness. -/
theorem norm_sub_integral_le (hrk : r ≤ k) {a : Fin r → ℂ} (ha : ∀ d : Fin k → ℂ,
      (Finset.univ.filter fun i => d i ≠ 0).card ≤ r →
      ((k.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k),
        ∏ j : Fin r, (1 + a j * d (π (Fin.castLE hrk j))) = ∏ i, (1 + d i))
    {h : Fin k → Y → ℂ} {A : Fin k → Set Y} (hh : ∀ i, Measurable (h i))
    (hr : ∀ i, (Set.range (h i)).Finite) (hh1 : ∀ i y, ‖h i y‖ ≤ 1)
    (hA : ∀ i, MeasurableSet (A i)) (hhA : ∀ i y, y ∉ A i → h i y = 1) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ j, 1 + 2 * ‖a j‖ ≤ C) {κ : ℕ∞} {x : ℕ → Y} {G : Fin k → Y → Y}
    (hG : ∀ i, Measurable (G i)) (hfin : ∀ i, sumDirac κ x (G i ⁻¹' A i) ≠ ∞) (M : ℕ) :
    ‖(∏ i, pointProduct (h i) ((sumDirac κ x).map (G i))) -
      ∫ c, ∏ j, slotTest hrk a h A (k * M) j
        (sumDirac κ fun m => (G ((c m).index hrk j) (x m), c m))
        ∂(Measure.infinitePi fun _ : ℕ => uniformMark (SlotMark k))‖ ≤
      (1 + (C ^ (k * M)) ^ r) * badness r G A M (sumDirac κ x) := by
  classical
  have hV : ∀ i, MeasurableSet (G i ⁻¹' A i) := fun i => hG i (hA i)
  have hK : 0 ≤ (C ^ (k * M)) ^ r := by positivity
  have hsum0 : 0 ≤ ∑ i, if M < pointCount (sumDirac κ x) (G i ⁻¹' A i) then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hite0 : 0 ≤ if sumDirac κ x (crowdedSet G A (r + 1)) = 0 then (0 : ℝ) else 1 := by
    split_ifs <;> norm_num
  -- the trivial bound
  have hT : ‖∏ i, pointProduct (h i) ((sumDirac κ x).map (G i))‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_induction _ (fun t => 0 ≤ t ∧ t ≤ 1)
      (fun s t hs ht => ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩) ⟨zero_le_one, le_rfl⟩
      (fun i _ => ⟨norm_nonneg _, ?_⟩) |>.2
    refine (norm_pointProduct_le (hh i) (hr i) le_rfl (hh1 i) (hA i) (hhA i) ?_).trans
      (by rw [one_pow])
    rw [Measure.map_apply (hG i) (hA i)]
    exact hfin i
  have hE : ‖∫ c, ∏ j, slotTest hrk a h A (k * M) j
      (sumDirac κ fun m => (G ((c m).index hrk j) (x m), c m))
      ∂(Measure.infinitePi fun _ : ℕ => uniformMark (SlotMark k))‖ ≤ (C ^ (k * M)) ^ r := by
    refine (norm_integral_le_of_norm_le_const (C := (C ^ (k * M)) ^ r) (ae_of_all _ fun c => ?_)).trans
      (by simp)
    exact norm_prod_le_pow (by positivity) fun j =>
      norm_slotTest_le hrk a h A hh hr hh1 hA hhA hC1 hC _ j _
  have htriv : 1 ≤ badness r G A M (sumDirac κ x) → ‖(∏ i, pointProduct (h i)
      ((sumDirac κ x).map (G i))) - ∫ c, ∏ j, slotTest hrk a h A (k * M) j
        (sumDirac κ fun m => (G ((c m).index hrk j) (x m), c m))
        ∂(Measure.infinitePi fun _ : ℕ => uniformMark (SlotMark k))‖ ≤
      (1 + (C ^ (k * M)) ^ r) * badness r G A M (sumDirac κ x) := by
    intro hb
    refine (norm_sub_le _ _).trans ((add_le_add hT hE).trans ?_)
    exact le_mul_of_one_le_right (by positivity) hb
  by_cases h1 : sumDirac κ x (crowdedSet G A (r + 1)) = 0
  swap
  · refine htriv ?_
    rw [badness, ite_eq_right h1]
    linarith
  by_cases h2 : ∃ i, M < pointCount (sumDirac κ x) (G i ⁻¹' A i)
  · obtain ⟨i, hi⟩ := h2
    refine htriv ?_
    have h3 := Finset.single_le_sum
      (f := fun i => if M < pointCount (sumDirac κ x) (G i ⁻¹' A i) then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    have h4 : (1 : ℝ) ≤ ∑ i, if M < pointCount (sumDirac κ x) (G i ⁻¹' A i) then (1 : ℝ) else 0 :=
      le_trans (le_of_eq (ite_eq_left hi).symm) h3
    rw [badness]
    linarith
  -- a good time
  push Not at h2
  have hU : MeasurableSet (⋃ i, G i ⁻¹' A i) := MeasurableSet.iUnion hV
  have hUle : sumDirac κ x (⋃ i, G i ⁻¹' A i) ≤ ∑ i, sumDirac κ x (G i ⁻¹' A i) :=
    measure_iUnion_fintype_le _ _
  have hUfin : sumDirac κ x (⋃ i, G i ⁻¹' A i) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => hfin i) hUle
  obtain ⟨I, hI⟩ := exists_index_finset hU hUfin
  have hI' : ∀ m, m ∈ I ↔ (m : ℕ∞) < κ ∧ ∃ i, G i (x m) ∈ A i := fun m => by
    rw [hI, Set.mem_iUnion]; rfl
  have hcard : I.card ≤ k * M := by
    have h3 := (pointCount_sumDirac hU hI).1
    have h4 : ∀ i, sumDirac κ x (G i ⁻¹' A i) ≤ (M : ℝ≥0∞) := by
      intro i
      obtain ⟨J, hJ⟩ := exists_index_finset (hV i) (hfin i)
      have h5 := pointCount_sumDirac (hV i) hJ
      rw [h5.1]
      have h6 := h2 i
      rw [h5.2] at h6
      exact_mod_cast h6
    have h5 : (I.card : ℝ≥0∞) ≤ ((k * M : ℕ) : ℝ≥0∞) := by
      rw [← h3]
      refine hUle.trans ((Finset.sum_le_sum fun i _ => h4 i).trans ?_)
      simp
    exact_mod_cast h5
  have hgood : ∀ m : ℕ, (m : ℕ∞) < κ → Set.ncard {i | G i (x m) ∈ A i} ≤ r := by
    intro m hm
    have h3 := (sumDirac_eq_zero_iff (measurableSet_crowdedSet hG hA (r + 1))).1 h1 m hm
    exact Nat.lt_succ_iff.1 (not_le.1 h3)
  rw [integral_prod_slotTest hrk a h A ha hh hr hA hhA hI' hcard hgood, Finset.prod_comm]
  have h3 : ∀ i, pointProduct (h i) ((sumDirac κ x).map (G i)) = ∏ m ∈ I, h i (G i (x m)) := by
    intro i
    rw [sumDirac_map κ x (hG i)]
    refine pointProduct_sumDirac (hh i) (hr i) (fun m hm => ((hI' m).1 hm).1) fun m hm hm' => ?_
    refine (hI' m).2 ⟨hm, i, ?_⟩
    by_contra h4
    exact hm' (hhA i _ h4)
  simp_rw [h3]
  rw [sub_self, norm_zero, badness]
  positivity

end

section Core

variable {Y Ξ H : Type*} [MeasurableSpace Y] [MeasurableSpace Ξ] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {k r : ℕ}

/-- The auxiliary Gaussian exponent, with one independent field for each ordered pair of slots. -/
noncomputable def pairExponent {ρ : Measure Ξ} (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ) (u : Fin k → ℕ → H) (n : ℕ)
    (ξ : Fin k × Fin k → Ξ) : ℝ :=
  (Real.sqrt 2)⁻¹ * ∑ p : Fin k × Fin k, (W (u p.1 n) (ξ p) + W (u p.2 n) (ξ p))

theorem measurable_pairExponent {ρ : Measure Ξ} (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ) (u : Fin k → ℕ → H) (n : ℕ) :
    Measurable (pairExponent W u n) := by
  unfold pairExponent
  refine (Finset.measurable_fun_sum _ fun p _ => ?_).const_mul _
  exact ((Lp.stronglyMeasurable (W (u p.1 n))).measurable.comp (measurable_pi_apply p)).add
    ((Lp.stronglyMeasurable (W (u p.2 n))).measurable.comp (measurable_pi_apply p))

theorem ae_cesaroConverges_fixed_points (hrk : r ≤ k) {a : Fin r → ℂ} (ha : ∀ d : Fin k → ℂ,
      (Finset.univ.filter fun i => d i ≠ 0).card ≤ r →
      ((k.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k),
        ∏ j : Fin r, (1 + a j * d (π (Fin.castLE hrk j))) = ∏ i, (1 + d i))
    {h : Fin k → Y → ℂ} {A : Fin k → Set Y} (hh : ∀ i, Measurable (h i))
    (hr : ∀ i, (Set.range (h i)).Finite) (hh1 : ∀ i y, ‖h i y‖ ≤ 1)
    (hA : ∀ i, MeasurableSet (A i)) (hhA : ∀ i y, y ∉ A i → h i y = 1) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ j, 1 + 2 * ‖a j‖ ≤ C) {κ : ℕ∞} {x : ℕ → Y} {G : ℕ → Fin k → Y → Y}
    (hG : ∀ n i, Measurable (G n i)) (hfin : ∀ n i, sumDirac κ x (G n i ⁻¹' A i) ≠ ∞)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ᶠ N in atTop, (1 + (C ^ (k * M)) ^ r) *
      realAverage (fun n => badness r (G n) A M (sumDirac κ x)) N ≤ ε)
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ}
    (hW : ∀ v : H, ρ.map (W v) = gaussianReal 0 (‖v‖₊ ^ 2)) {w : ℕ → ℂ} (hw : ∀ n, ‖w n‖ ≤ 1)
    {u : Fin k → ℕ → H} {β : Fin k → ℝ} (hu : ∀ i n, ‖u i n‖ = β i)
    (hconv : ∀ M : ℕ, ∀ᵐ c ∂(Measure.infinitePi fun _ : ℕ => uniformMark (SlotMark k)),
      ∀ᵐ ξ ∂(Measure.pi fun _ : Fin k × Fin k => ρ), CesaroConverges fun n =>
        (w n * ∏ j, slotTest hrk a h A M j
          (sumDirac κ fun m => (G n ((c m).index hrk j) (x m), c m))) *
          Complex.exp (Complex.I * ((pairExponent W u n ξ : ℝ) : ℂ))) :
    ∀ᵐ ξ ∂ρ, CesaroConverges fun n =>
      (w n * ∏ i, pointProduct (h i) ((sumDirac κ x).map (G n i))) *
        Complex.exp (Complex.I * ((W (∑ i, u i n) ξ : ℝ) : ℂ)) := by
  classical
  let Q : Measure (ℕ → SlotMark k) := Measure.infinitePi fun _ : ℕ => uniformMark (SlotMark k)
  let T : ℕ → ℕ → (ℕ → SlotMark k) → ℂ := fun M n c => ∏ j, slotTest hrk a h A M j
    (sumDirac κ fun m => (G n ((c m).index hrk j) (x m), c m))
  have hTm : ∀ M n, Measurable (T M n) := by
    intro M n
    refine Finset.measurable_fun_prod _ fun j _ => (measurable_slotTest hrk a h A hh hr hA M j).comp ?_
    have h1 : ∀ m, Measurable fun π : SlotMark k => (G n (π.index hrk j) (x m), π) := fun m =>
      measurable_of_countable _
    have h2 : Measurable fun c : ℕ → SlotMark k =>
        (κ, fun m => (G n ((c m).index hrk j) (x m), c m)) :=
      measurable_const.prodMk (measurable_pi_iff.2 fun m => (h1 m).comp (measurable_pi_apply m))
    exact measurable_sumDirac.comp h2
  have hTb : ∀ M n c, ‖T M n c‖ ≤ (C ^ M) ^ r := by
    intro M n c
    exact norm_prod_le_pow (by positivity) fun j =>
      norm_slotTest_le hrk a h A hh hr hh1 hA hhA hC1 hC _ j _
  have hexp : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := fun t => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  -- integrate over the marks
  have h1 : ∀ M : ℕ, ∀ᵐ ξ ∂(Measure.pi fun _ : Fin k × Fin k => ρ), CesaroConverges fun n =>
      (w n * ∫ c, T M n c ∂Q) * Complex.exp (Complex.I * ((pairExponent W u n ξ : ℝ) : ℂ)) := by
    intro M
    have hms : MeasurableSet {p : (ℕ → SlotMark k) × (Fin k × Fin k → Ξ) | CesaroConverges fun n =>
        (w n * T M n p.1) * Complex.exp (Complex.I * ((pairExponent W u n p.2 : ℝ) : ℂ))} := by
      refine measurableSet_cesaroConverges fun n => ?_
      refine (((hTm M n).comp measurable_fst).const_mul _).mul (Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp ((measurable_pairExponent W u n).comp
          measurable_snd)).const_mul _))
    have h2 := (Measure.ae_ae_comm (μ := Q) (ν := Measure.pi fun _ : Fin k × Fin k => ρ)
      (p := fun c ξ => CesaroConverges fun n => (w n * T M n c) *
        Complex.exp (Complex.I * ((pairExponent W u n ξ : ℝ) : ℂ))) hms).1 (hconv M)
    filter_upwards [h2] with ξ h3
    have h4 := cesaroConverges_integral (C := (C ^ M) ^ r) (fun n =>
      (((hTm M n).const_mul (w n)).mul_const _).aestronglyMeasurable) (fun n =>
      ae_of_all _ fun c => ?_) h3
    · refine (congrArg CesaroConverges (funext fun n => ?_)).mp h4
      rw [integral_mul_const, integral_const_mul]
    · rw [norm_mul, hexp, mul_one, norm_mul]
      calc ‖w n‖ * ‖T M n c‖ ≤ 1 * (C ^ M) ^ r :=
            mul_le_mul (hw n) (hTb M n c) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
  -- pass to one Gaussian field
  have h2 : ∀ M : ℕ, ∀ᵐ ξ ∂ρ, CesaroConverges fun n => (w n * ∫ c, T M n c ∂Q) *
      Complex.exp (Complex.I * ((W (∑ i, u i n) ξ : ℝ) : ℂ)) := fun M =>
    ae_cesaroConverges_of_pairFields hW ⟨(C ^ M) ^ r, fun n => by
      rw [norm_mul]
      have h3 : ‖∫ c, T M n c ∂Q‖ ≤ (C ^ M) ^ r :=
        (norm_integral_le_of_norm_le_const (ae_of_all _ (hTb M n))).trans (by simp [Q])
      calc ‖w n‖ * ‖∫ c, T M n c ∂Q‖ ≤ 1 * (C ^ M) ^ r :=
            mul_le_mul (hw n) h3 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _⟩ hu (h1 M)
  filter_upwards [ae_all_iff.2 h2] with ξ h3
  refine cesaroConverges_of_approx fun ε hε => ?_
  obtain ⟨M, hM⟩ := hsmall ε hε
  refine ⟨_, h3 (k * M), hM.mono fun N hN => le_trans ?_ hN⟩
  have h5 : (1 + (C ^ (k * M)) ^ r) *
      realAverage (fun n => badness r (G n) A M (sumDirac κ x)) N = (N : ℝ)⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (1 + (C ^ (k * M)) ^ r) * badness r (G n) A M (sumDirac κ x) := by
    rw [realAverage, mul_left_comm, ← Finset.mul_sum]
  rw [h5, realAverage]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
  rw [← sub_mul, ← mul_sub, norm_mul, hexp, mul_one, norm_mul]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (hw n)) ?_
  exact norm_sub_integral_le hrk ha hh hr hh1 hA hhA hC1 hC (hG n) (hfin n) M

end Core

end PoissonSuspensions
