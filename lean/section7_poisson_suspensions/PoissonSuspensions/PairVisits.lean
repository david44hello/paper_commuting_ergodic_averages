-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Marking
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Simultaneous visits of one particle to two sets

Give every particle an independent fair mark. The event that no particle in `V_0 ∪ V_1` is marked
`true` is a product of an event for `V_0` and an event for `V_1`, and has conditional probability
`(1/2)^|V_0 ∪ V_1|`. It is compared with `(1/2)^(|V_0| + |V_1|)`. The averages of both converge, and
the difference is positive exactly at the times when `V_0 ∩ V_1` contains a particle.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open StatLean.TimeSeries.PointProcess

namespace PoissonSuspensions

/-! ### Configurations of points -/

section Points

variable {Y : Type*} [MeasurableSpace Y]

theorem exists_index_finset {κ : ℕ∞} {x : ℕ → Y} {B : Set Y} (hB : MeasurableSet B)
    (h : sumDirac κ x B ≠ ∞) : ∃ I : Finset ℕ, ∀ n, n ∈ I ↔ (n : ℕ∞) < κ ∧ x n ∈ B := by
  classical
  rw [sumDirac_apply κ x hB] at h
  have h1 := ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero
  refine ⟨h1.toFinset, fun n => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  by_cases h2 : (n : ℕ∞) < κ <;> by_cases h3 : x n ∈ B <;> simp [h2, h3]

theorem sumDirac_eq_zero_iff {κ : ℕ∞} {x : ℕ → Y} {B : Set Y} (hB : MeasurableSet B) :
    sumDirac κ x B = 0 ↔ ∀ n : ℕ, (n : ℕ∞) < κ → x n ∉ B := by
  classical
  rw [sumDirac_apply κ x hB, ENNReal.tsum_eq_zero]
  refine forall_congr' fun n => ?_
  by_cases h2 : (n : ℕ∞) < κ <;> by_cases h3 : x n ∈ B <;> simp [h2, h3]

theorem prod_pair_marks {κ : ℕ∞} {x : ℕ → Y} {V : Fin 2 → Set Y} (hV : ∀ i, MeasurableSet (V i))
    {I : Finset ℕ} (hI : ∀ n, n ∈ I ↔ (n : ℕ∞) < κ ∧ x n ∈ V 0 ∪ V 1) (c : ℕ → Bool) :
    (∏ i, open scoped Classical in
      if sumDirac κ (fun n => (x n, c n)) (V i ×ˢ {true}) = 0 then (1 : ℂ) else 0) =
      ∏ n ∈ I, if c n = false then (1 : ℂ) else 0 := by
  classical
  rw [Fin.prod_univ_two, Finset.prod_ite_zero]
  have h1 : ∀ i, sumDirac κ (fun n => (x n, c n)) (V i ×ˢ {true}) = 0 ↔
      ∀ n : ℕ, (n : ℕ∞) < κ → ¬ (x n ∈ V i ∧ c n = true) := by
    intro i
    rw [sumDirac_eq_zero_iff ((hV i).prod (measurableSet_singleton true))]
    simp only [Set.mem_prod, Set.mem_singleton_iff]
  have h2 : (sumDirac κ (fun n => (x n, c n)) (V 0 ×ˢ {true}) = 0 ∧
      sumDirac κ (fun n => (x n, c n)) (V 1 ×ˢ {true}) = 0) ↔ ∀ n ∈ I, c n = false := by
    rw [h1, h1]
    constructor
    · rintro ⟨h3, h4⟩ n hn
      obtain ⟨hn1, hn2⟩ := (hI n).1 hn
      rcases hn2 with hn2 | hn2
      · simpa using fun h5 => h3 n hn1 ⟨hn2, h5⟩
      · simpa using fun h5 => h4 n hn1 ⟨hn2, h5⟩
    · intro h3
      refine ⟨fun n hn h4 => ?_, fun n hn h4 => ?_⟩
      · have := h3 n ((hI n).2 ⟨hn, Or.inl h4.1⟩); simp [h4.2] at this
      · have := h3 n ((hI n).2 ⟨hn, Or.inr h4.1⟩); simp [h4.2] at this
  by_cases h3 : ∀ n ∈ I, c n = false
  · obtain ⟨h4, h5⟩ := h2.2 h3
    rw [ite_eq_left h4, ite_eq_left h5, ite_eq_left h3]; simp
  · rw [ite_eq_right h3]
    by_cases h4 : sumDirac κ (fun n => (x n, c n)) (V 0 ×ˢ {true}) = 0
    · have h5 : ¬ sumDirac κ (fun n => (x n, c n)) (V 1 ×ˢ {true}) = 0 := fun h5 => h3 (h2.1 ⟨h4, h5⟩)
      rw [ite_eq_right h5, mul_zero]
    · rw [ite_eq_right h4, zero_mul]

theorem integral_fairMark :
    ∫ b, (if b = false then (1 : ℂ) else 0) ∂(uniformMark Bool) = 2⁻¹ := by
  rw [integral_uniformMark]
  simp

theorem integral_pair_marks {κ : ℕ∞} {x : ℕ → Y} {V : Fin 2 → Set Y}
    (hV : ∀ i, MeasurableSet (V i)) (hfin : sumDirac κ x (V 0 ∪ V 1) ≠ ∞) :
    ∫ c, (∏ i, open scoped Classical in
      if sumDirac κ (fun n => (x n, c n)) (V i ×ˢ {true}) = 0 then (1 : ℂ) else 0)
        ∂(Measure.infinitePi fun _ : ℕ => uniformMark Bool) =
      (2⁻¹ : ℂ) ^ pointCount (sumDirac κ x) (V 0 ∪ V 1) := by
  classical
  obtain ⟨I, hI⟩ := exists_index_finset ((hV 0).union (hV 1)) hfin
  simp_rw [prod_pair_marks hV hI]
  rw [integral_prod_marks (uniformMark Bool) I (Φ := fun _ b => if b = false then (1 : ℂ) else 0)
    fun _ => measurable_of_countable _]
  rw [(pointCount_sumDirac ((hV 0).union (hV 1)) hI).2]
  simp [integral_fairMark]

end Points

/-! ### Measurability of convergence -/

theorem measurableSet_cesaroConverges {X : Type*} [MeasurableSpace X] {u : X → ℕ → ℂ}
    (hu : ∀ n, Measurable fun x => u x n) : MeasurableSet {x | CesaroConverges (u x)} := by
  refine measurableSet_exists_tendsto (f := fun N x => average (u x) N) fun N => ?_
  simp only [average]
  exact (Finset.measurable_fun_sum _ fun n _ => hu n).const_mul _

/-! ### Three elementary inequalities -/

theorem half_pow_sub {u a b j M : ℕ} (h : u + j = a + b) :
    0 ≤ (2⁻¹ : ℝ) ^ u - (2⁻¹ : ℝ) ^ (a + b) ∧
    (2⁻¹ : ℝ) ^ u - (2⁻¹ : ℝ) ^ (a + b) ≤ j ∧
    (j ≠ 0 → a ≤ M → b ≤ M → (2⁻¹ : ℝ) ^ (2 * M + 1) ≤ (2⁻¹ : ℝ) ^ u - (2⁻¹ : ℝ) ^ (a + b)) := by
  have h0 : (0 : ℝ) < 2⁻¹ := by norm_num
  have h1 : (2⁻¹ : ℝ) ≤ 1 := by norm_num
  have h2 : (2⁻¹ : ℝ) ^ (a + b) = (2⁻¹ : ℝ) ^ u * (2⁻¹ : ℝ) ^ j := by rw [← h, pow_add]
  have h3 : (2⁻¹ : ℝ) ^ u ≤ 1 := pow_le_one₀ h0.le h1
  have h4 : (2⁻¹ : ℝ) ^ j ≤ 1 := pow_le_one₀ h0.le h1
  have h5 : (0 : ℝ) < (2⁻¹ : ℝ) ^ u := pow_pos h0 _
  have h6 : (0 : ℝ) < (2⁻¹ : ℝ) ^ j := pow_pos h0 _
  refine ⟨by rw [h2]; nlinarith, ?_, fun hj ha hb => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [h2]; simp
    · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      rw [h2]; nlinarith
  · have h7 : (2⁻¹ : ℝ) ^ j ≤ 2⁻¹ := by
      calc (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one h0.le h1 (Nat.one_le_iff_ne_zero.2 hj)
        _ = 2⁻¹ := pow_one _
    have h8 : (2⁻¹ : ℝ) ^ (2 * M) ≤ (2⁻¹ : ℝ) ^ u := pow_le_pow_of_le_one h0.le h1 (by omega)
    rw [h2, pow_succ]; nlinarith

/-! ### Sets of points at the time `n` -/

section Sets

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {ν : Measure Z}
  [IsProbabilityMeasure ν] {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)} {R : Z → Z}

/-- The points whose `n`-th iterate over the base point `z` lies in `E`. -/
def timeSet (R : Z → Z) (s : Z → Y → Y) (E : Set (Z × Y)) (n : ℕ) (z : Z) : Set Y :=
  {y | (R^[n] z, fiberIter R s n z y) ∈ E}

omit [MeasurableSpace Y] in
theorem mem_timeSet {s : Z → Y → Y} {E : Set (Z × Y)} {n : ℕ} {z : Z} {y : Y} :
    y ∈ timeSet R s E n z ↔ (skewMap R s)^[n] (z, y) ∈ E := by
  rw [skewMap_iterate]; rfl

theorem measurableSet_timeSet_prod (hR : Measurable R) {s : Z → Y → Y}
    (hs : Measurable (Function.uncurry s)) {E : Set (Z × Y)} (hE : MeasurableSet E) (n : ℕ) :
    MeasurableSet {p : Z × Y | p.2 ∈ timeSet R s E n p.1} :=
  (((hR.iterate n).comp measurable_fst).prodMk (measurable_fiberIter hR hs n)) hE

/-- The count of a measurable family of sets, as a measurable function. -/
theorem measurable_pointCount_cut {V : Z → Set Y} (hV : MeasurableSet {p : Z × Y | p.2 ∈ V p.1}) :
    Measurable fun q : Z × Measure Y => pointCount (cut lam q.2) (V q.1) := by
  have h1 := measurable_cut_section (lam := lam) hV
  exact h1.ennreal_toReal.nat_floor

/-- Almost surely the counts of a measurable family of sets of bounded intensity are natural
numbers. -/
theorem IsPoissonLaw.ae_eq_pointCount_section (hP : IsPoissonLaw lam P) {V : Z → Set Y}
    (hV : MeasurableSet {p : Z × Y | p.2 ∈ V p.1}) (hfin : ∀ᵐ z ∂ν, lam (V z) ≠ ∞) :
    ∀ᵐ q ∂(ν.prod P), q.2 (V q.1) = (pointCount q.2 (V q.1) : ℝ≥0∞) := by
  have := hP.isProbabilityMeasure
  have h0 : ∀ᵐ q ∂(ν.prod P), cut lam q.2 = q.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq
  have hms : MeasurableSet {q : Z × Measure Y |
      cut lam q.2 (V q.1) = (pointCount (cut lam q.2) (V q.1) : ℝ≥0∞)} :=
    measurableSet_eq_fun (measurable_cut_section (lam := lam) hV)
      ((measurable_of_countable fun n : ℕ => (n : ℝ≥0∞)).comp (measurable_pointCount_cut hV))
  have h1 : ∀ᵐ q ∂(ν.prod P), cut lam q.2 (V q.1) = (pointCount (cut lam q.2) (V q.1) : ℝ≥0∞) := by
    rw [Measure.ae_prod_iff_ae_ae hms]
    filter_upwards [hfin] with z hz
    have hVz : MeasurableSet (V z) := measurable_prodMk_left hV
    filter_upwards [hP.ae_eq_pointCount hVz hz, hP.ae_cut_eq] with ω h2 h3
    rw [h3]; exact h2
  filter_upwards [h0, h1] with q h2 h3
  rwa [h2] at h3

/-- The expected count of a measurable family of sets. -/
theorem IsPoissonLaw.lintegral_section (hP : IsPoissonLaw lam P) {V : Z → Set Y}
    (hV : MeasurableSet {p : Z × Y | p.2 ∈ V p.1}) :
    ∫⁻ q, q.2 (V q.1) ∂(ν.prod P) = (ν.prod lam) {p : Z × Y | p.2 ∈ V p.1} := by
  have := hP.isProbabilityMeasure
  have h0 : ∀ᵐ q ∂(ν.prod P), cut lam q.2 = q.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq
  have h1 : ∫⁻ q, q.2 (V q.1) ∂(ν.prod P) = ∫⁻ q, cut lam q.2 (V q.1) ∂(ν.prod P) :=
    lintegral_congr_ae (h0.mono fun q hq => by simp only [hq])
  rw [h1, lintegral_prod (fun q : Z × Measure Y => cut lam q.2 (V q.1))
      (measurable_cut_section (lam := lam) hV).aemeasurable,
    Measure.prod_apply hV]
  refine lintegral_congr fun z => ?_
  have hVz : MeasurableSet (V z) := measurable_prodMk_left hV
  rw [lintegral_congr_ae (g := fun ω => ω (V z))
    (hP.ae_cut_eq.mono fun ω hω => by simp only [hω])]
  exact hP.lintegral_count hVz

end Sets

/-! ### Convergence of the two averages -/

section Averages

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] {ν : Measure Z}
  [IsProbabilityMeasure ν] {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)} {R : Z → Z}
  {s : Fin 2 → Z → Y → Y} {E : Fin 2 → Set (Z × Y)}

theorem ae_cesaroConverges_marked (h2 : PointwiseTheorem 2) (hR : MeasurePreserving R ν ν)
    {P' : Measure (Measure (Y × Bool))} (hP' : IsPoissonLaw (lam.prod (uniformMark Bool)) P')
    (hs : FiberSystem ν lam R s) (hE : ∀ i, MeasurableSet (E i)) :
    ∀ᵐ q ∂(ν.prod P'), CesaroConverges fun n => ∏ i, open scoped Classical in
      if q.2 (timeSet R (s i) (E i) n q.1 ×ˢ {true}) = 0 then (1 : ℂ) else 0 := by
  classical
  have := hP'.isProbabilityMeasure
  have hs' : FiberSystem ν (lam.prod (uniformMark Bool)) R
      fun (j : Fin 2) z (p : Y × Bool) => (s j z p.1, p.2) :=
    hs.marked (uniformMark Bool) fun j _ => j
  have hc := hs'.suspension hR hP'
  let G : Fin 2 → Set (Z × (Y × Bool)) := fun i => {p | (p.1, p.2.1) ∈ E i ∧ p.2.2 = true}
  have hG : ∀ i, MeasurableSet (G i) := by
    intro i
    have h3 : MeasurableSet {p : Z × (Y × Bool) | (p.1, p.2.1) ∈ E i} :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (hE i)
    have h4 : MeasurableSet {p : Z × (Y × Bool) | p.2.2 = true} :=
      (measurable_snd.comp measurable_snd) (measurableSet_singleton true)
    exact h3.inter h4
  have h3 := h2.ae_cesaroConverges (fun i => hc.measurePreserving hR i) (fun i j => hc.ae_commute i j)
    (f := fun i q => if cut (lam.prod (uniformMark Bool)) q.2 {y | (q.1, y) ∈ G i} = 0
      then (1 : ℂ) else 0)
    (fun i => Measurable.ite ((measurable_cut_section (hG i)) (measurableSet_singleton 0))
      measurable_const measurable_const)
    (fun i => ⟨1, fun q => by split_ifs <;> simp⟩)
  filter_upwards [h3, ae_all_iff.2 fun i => ae_forall_iterate_suspension hR hP' hs' i] with q h4 h5
  refine (congrArg CesaroConverges (funext fun n => Finset.prod_congr rfl fun i _ => ?_)).mp h4
  rw [(h5 i n).1]
  simp only
  have hm : Measurable (fiberIter R (fun z (p : Y × Bool) => (s i z p.1, p.2)) n q.1) :=
    (measurable_fiberIter hR.measurable (hs'.measurable i) n).of_uncurry_left
  have hset : fiberIter R (fun z (p : Y × Bool) => (s i z p.1, p.2)) n q.1 ⁻¹'
      {y | (R^[n] q.1, y) ∈ G i} = timeSet R (s i) (E i) n q.1 ×ˢ {true} := by
    ext p
    have h6 := fiberIter_marked (R := R) s (fun _ : Bool => i) n q.1 p
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h6, G, Set.mem_prod, Set.mem_singleton_iff,
      timeSet]
  have hsec : MeasurableSet {y : Y × Bool | (R^[n] q.1, y) ∈ G i} := measurable_prodMk_left (hG i)
  rw [(h5 i n).2, Measure.map_apply hm hsec, hset]

theorem ae_cesaroConverges_union [Nonempty Y] (h2 : PointwiseTheorem 2)
    (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P) (hs : FiberSystem ν lam R s)
    (hE : ∀ i, MeasurableSet (E i))
    (hfin : ∀ᵐ z ∂ν, ∀ i n, lam (timeSet R (s i) (E i) n z) ≠ ∞) :
    ∀ᵐ q ∂(ν.prod P), CesaroConverges fun n => (2⁻¹ : ℂ) ^
      pointCount q.2 (timeSet R (s 0) (E 0) n q.1 ∪ timeSet R (s 1) (E 1) n q.1) := by
  classical
  have := hP.isProbabilityMeasure
  obtain ⟨P', hP'⟩ := exists_isPoissonLaw (lam.prod (uniformMark Bool))
  have := hP'.isProbabilityMeasure
  have h3 := Measure.ae_ae_of_ae_prod (ae_cesaroConverges_marked h2 hR hP' hs hE)
  have hTm : ∀ i n, MeasurableSet {p : Z × Y | p.2 ∈ timeSet R (s i) (E i) n p.1} := fun i n =>
    measurableSet_timeSet_prod hR.measurable (hs.measurable i) (hE i) n
  have hUm : ∀ n, MeasurableSet {p : Z × Y | p.2 ∈
      timeSet R (s 0) (E 0) n p.1 ∪ timeSet R (s 1) (E 1) n p.1} := fun n =>
    (hTm 0 n).union (hTm 1 n)
  have hms : MeasurableSet {q : Z × Measure Y | CesaroConverges fun n => (2⁻¹ : ℂ) ^
      pointCount (cut lam q.2) (timeSet R (s 0) (E 0) n q.1 ∪ timeSet R (s 1) (E 1) n q.1)} :=
    measurableSet_cesaroConverges fun n =>
      (measurable_of_countable fun m : ℕ => (2⁻¹ : ℂ) ^ m).comp (measurable_pointCount_cut
        (V := fun z => timeSet R (s 0) (E 0) n z ∪ timeSet R (s 1) (E 1) n z) (hUm n))
  have h4 : ∀ᵐ q ∂(ν.prod P), CesaroConverges fun n => (2⁻¹ : ℂ) ^
      pointCount (cut lam q.2) (timeSet R (s 0) (E 0) n q.1 ∪ timeSet R (s 1) (E 1) n q.1) := by
    rw [Measure.ae_prod_iff_ae_ae hms]
    filter_upwards [h3, hfin] with z hz hzf
    have hV : ∀ i n, MeasurableSet (timeSet R (s i) (E i) n z) := fun i n =>
      measurable_prodMk_left (hTm i n)
    have hG : ∀ᵐ ω ∂P, cut lam ω = ω ∧
        ∀ n, ω (timeSet R (s 0) (E 0) n z ∪ timeSet R (s 1) (E 1) n z) ≠ ∞ := by
      filter_upwards [hP.ae_cut_eq, ae_all_iff.2 fun n => hP.ae_eq_pointCount
        ((hV 0 n).union (hV 1 n)) (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hzf 0 n, hzf 1 n⟩)
          (measure_union_le _ _))] with ω h5 h6
      exact ⟨h5, fun n => by rw [h6 n]; exact ENNReal.natCast_ne_top _⟩
    refine hP.ae_of_ae_marks hP' hz hG (measurable_prodMk_left hms) fun κ x h5 h6 => ?_
    simp only [h5.1]
    have h7 := cesaroConverges_integral (C := 1) (fun n => ?_) (fun n => ?_) h6
    · refine (congrArg CesaroConverges (funext fun n => ?_)).mp h7
      exact integral_pair_marks (V := fun i => timeSet R (s i) (E i) n z) (fun i => hV i n) (h5.2 n)
    · obtain ⟨I, hI⟩ := exists_index_finset ((hV 0 n).union (hV 1 n)) (h5.2 n)
      have h8 := fun c => prod_pair_marks (V := fun i => timeSet R (s i) (E i) n z)
        (fun i => hV i n) hI c
      simp_rw [h8]
      refine (Finset.measurable_fun_prod _ fun m _ => ?_).aestronglyMeasurable
      exact (measurable_of_countable fun b : Bool => if b = false then (1 : ℂ) else 0).comp
        (measurable_pi_apply m)
    · refine ae_of_all _ fun c => ?_
      rw [Fin.prod_univ_two]
      split_ifs <;> simp
  filter_upwards [h4, measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq] with q h5 h6
  simpa only [h6] using h5

theorem ae_cesaroConverges_sum (h2 : PointwiseTheorem 2) (hR : MeasurePreserving R ν ν)
    (hP : IsPoissonLaw lam P) (hs : FiberSystem ν lam R s) (hE : ∀ i, MeasurableSet (E i)) :
    ∀ᵐ q ∂(ν.prod P), CesaroConverges fun n => (2⁻¹ : ℂ) ^
      (pointCount q.2 (timeSet R (s 0) (E 0) n q.1) +
        pointCount q.2 (timeSet R (s 1) (E 1) n q.1)) := by
  have := hP.isProbabilityMeasure
  have hc := hs.suspension hR hP
  have h3 := h2.ae_cesaroConverges (fun i => hc.measurePreserving hR i) (fun i j => hc.ae_commute i j)
    (f := fun i q => (2⁻¹ : ℂ) ^ pointCount (cut lam q.2) {y | (q.1, y) ∈ E i})
    (fun i => (measurable_of_countable fun m : ℕ => (2⁻¹ : ℂ) ^ m).comp
      (measurable_pointCount_cut (V := fun z => {y | (z, y) ∈ E i}) (hE i)))
    (fun i => ⟨1, fun q => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by simp; norm_num)⟩)
  filter_upwards [h3, ae_all_iff.2 fun i => ae_forall_iterate_suspension hR hP hs i] with q h4 h5
  refine (congrArg CesaroConverges (funext fun n => ?_)).mp h4
  have h6 : ∀ i, pointCount (cut lam ((skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q).2)
      {y | (((skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q).1, y) ∈ E i} =
      pointCount q.2 (timeSet R (s i) (E i) n q.1) := by
    intro i
    rw [(h5 i n).1]
    simp only
    have hsec : MeasurableSet {y : Y | (R^[n] q.1, y) ∈ E i} := measurable_prodMk_left (hE i)
    rw [(h5 i n).2, pointCount, Measure.map_apply
      (measurable_fiberIter hR.measurable (hs.measurable i) n).of_uncurry_left hsec]
    rfl
  rw [Fin.prod_univ_two, h6, h6, pow_add]

end Averages

end PoissonSuspensions
