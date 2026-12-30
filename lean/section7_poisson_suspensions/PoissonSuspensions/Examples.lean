-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Paper.Statements

/-!
# Examples and an equivalent form of the hypothesis on the ratios

* `noCommonFiniteInvariantSet_iff`: the hypothesis on `I` in terms of the maps `S_i S_j⁻¹`.
* `three_copies`: three commuting maps of three copies of the integers. All hypotheses of Theorem 1
  hold, while for each pair of the maps there is a measurable set of positive finite measure that is
  invariant under the ratios.
* `three_copies_gaussian`: all hypotheses of Theorem 5 hold with a Gaussian field that is not zero
  and Gaussian fiber maps that are not all equal.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace PoissonSuspensions

/-! ### The hypothesis on the ratios -/

/-- If every `S_i` preserves `μ` and has a measurable inverse `Q_i` modulo null sets, then
`NoCommonFiniteInvariantSet` says that every measurable set of finite measure that is invariant
modulo null sets under all `S_i Q_j`, `i, j ∈ I`, is a null set. -/
theorem noCommonFiniteInvariantSet_iff {W ι : Type*} [MeasurableSpace W] {μ : Measure W}
    {S Q : ι → W → W} (hS : ∀ i, MeasurePreserving (S i) μ μ) (hQ : ∀ i, Measurable (Q i))
    (h1 : ∀ i, ∀ᵐ p ∂μ, Q i (S i p) = p) (h2 : ∀ i, ∀ᵐ p ∂μ, S i (Q i p) = p) (I : Finset ι) :
    NoCommonFiniteInvariantSet μ S I ↔ ∀ A : Set W, MeasurableSet A →
      (∀ i ∈ I, ∀ j ∈ I, (S i ∘ Q j) ⁻¹' A =ᵐ[μ] A) → μ A ≠ ∞ → μ A = 0 := by
  have key : ∀ (A : Set W) (i j : ι),
      (S i ⁻¹' A =ᵐ[μ] S j ⁻¹' A) ↔ ((S i ∘ Q j) ⁻¹' A =ᵐ[μ] A) := by
    intro A i j
    have h := comp_ratio_ae_eq_iff (S := S i) (hS j)
      (measurePreserving_of_ae_inverse (hS j) (hQ j) (h1 j)) (h1 j) (h2 j) fun p => p ∈ A
    constructor
    · intro h'
      have h3 := h.2 (h'.mem_iff.mono fun p hp => propext hp)
      filter_upwards [h3] with p hp
      exact Iff.of_eq hp
    · intro h'
      have h3 := h.1 (h'.mem_iff.mono fun p hp => propext hp)
      filter_upwards [h3] with p hp
      exact Iff.of_eq hp
  simp only [NoCommonFiniteInvariantSet, key]

/-! ### Three copies of the integers -/

/-- The map `s_i` moves the points of the copy `i` by one and fixes the other two copies. -/
def copyShift (i : Fin 3) (_ : Unit) (y : Fin 3 × ℤ) : Fin 3 × ℤ :=
  (y.1, y.2 + if i = y.1 then 1 else 0)

private lemma ae_unit_count_iff {p : Unit × (Fin 3 × ℤ) → Prop} :
    (∀ᵐ x ∂((Measure.dirac ()).prod (Measure.count : Measure (Fin 3 × ℤ))), p x) ↔
      ∀ y, p ((), y) := by
  rw [Measure.dirac_prod, ae_map_iff measurable_prodMk_left.aemeasurable MeasurableSet.of_discrete,
    Measure.ae_count_iff]

private lemma unit_count_apply (A : Set (Unit × (Fin 3 × ℤ))) :
    ((Measure.dirac ()).prod (Measure.count : Measure (Fin 3 × ℤ))) A =
      Measure.count (Prod.mk () ⁻¹' A) := by
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left MeasurableSet.of_discrete]

theorem isCocycleFamily_copyShift :
    IsCocycleFamily (Measure.dirac ()) (Measure.count : Measure (Fin 3 × ℤ)) id copyShift where
  measurable _ := Measurable.of_discrete
  preserves i := Eventually.of_forall fun z => by
    refine ⟨Measurable.of_discrete, Measure.ext fun A hA => ?_⟩
    rw [Measure.map_apply Measurable.of_discrete hA]
    have hset : copyShift i z ⁻¹' A =
        (fun y : Fin 3 × ℤ => (y.1, y.2 - if i = y.1 then 1 else 0)) '' A := by
      ext y
      constructor
      · intro hy
        exact ⟨copyShift i z y, hy, Prod.ext rfl (add_sub_cancel_right _ _)⟩
      · rintro ⟨y', hy', rfl⟩
        have h3 : copyShift i z (y'.1, y'.2 - if i = y'.1 then 1 else 0) = y' :=
          Prod.ext rfl (sub_add_cancel _ _)
        rw [Set.mem_preimage, h3]
        exact hy'
    rw [hset]
    refine Measure.count_injective_image ?_ A
    rintro ⟨c, m⟩ ⟨c', m'⟩ h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h
    dsimp only at h3 h4
    subst h3
    simpa using h4
  invertible i := by
    refine ⟨fun p => (p.1, (p.2.1, p.2.2 - if i = p.2.1 then 1 else 0)), Measurable.of_discrete,
      Eventually.of_forall fun p => ?_, Eventually.of_forall fun p => ?_⟩
    · exact Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _))
    · exact Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))
  commute i j := Eventually.of_forall fun p =>
    Prod.ext rfl (Prod.ext rfl (add_right_comm _ _ _))

/-- The three ratios have no common invariant set of positive finite measure. -/
theorem noCommonFiniteInvariantSet_copyShift (I : Finset (Fin 3)) (hI : I.card = 3) :
    NoCommonFiniteInvariantSet ((Measure.dirac ()).prod (Measure.count : Measure (Fin 3 × ℤ)))
      (fun i => skewMap id (copyShift i)) I := by
  have huniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
  intro A _ hinv hfin
  rw [unit_count_apply] at hfin ⊢
  have hfinite : (Prod.mk () ⁻¹' A : Set (Fin 3 × ℤ)).Finite :=
    Measure.count_apply_lt_top.1 (lt_top_iff_ne_top.2 hfin)
  have hstep : ∀ i j y, copyShift i () y ∈ (Prod.mk () ⁻¹' A : Set (Fin 3 × ℤ)) ↔
      copyShift j () y ∈ (Prod.mk () ⁻¹' A : Set (Fin 3 × ℤ)) := fun i j y =>
    ae_unit_count_iff.1 (hinv i (by simp [huniv]) j (by simp [huniv])).mem_iff y
  have hempty : (Prod.mk () ⁻¹' A : Set (Fin 3 × ℤ)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨c, m⟩ := y
    have hnext : ∀ m : ℤ, (c, m) ∈ (Prod.mk () ⁻¹' A : Set (Fin 3 × ℤ)) →
        (c, m + 1) ∈ (Prod.mk () ⁻¹' A : Set (Fin 3 × ℤ)) := by
      intro m hm
      have hne : c + 1 ≠ c := by
        fin_cases c <;> decide
      have h3 := (hstep c (c + 1) (c, m)).2 (by simpa [copyShift, hne] using hm)
      simpa [copyShift] using h3
    have hall : ∀ n : ℕ, (c, m + n) ∈ (Prod.mk () ⁻¹' A : Set (Fin 3 × ℤ)) := by
      intro n
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        have h3 := hnext _ ih
        rwa [add_assoc, ← Nat.cast_succ] at h3
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (c, m + (n : ℤ))) ?_ hall hfinite
    intro n n' h
    simpa using h
  rw [hempty, measure_empty]

/-- For each pair of the three maps there is a measurable set of positive finite measure that is
invariant under the ratios. So the hypothesis on pairs in place of triples fails in this example. -/
theorem not_noCommonFiniteInvariantSet_copyShift (I : Finset (Fin 3)) (hI : I.card = 2) :
    ¬ NoCommonFiniteInvariantSet
      ((Measure.dirac ()).prod (Measure.count : Measure (Fin 3 × ℤ)))
      (fun i => skewMap id (copyShift i)) I := by
  intro h
  obtain ⟨c, hc⟩ : ∃ c, c ∉ I := by
    by_contra hall
    have huniv : I = Finset.univ := Finset.eq_univ_of_forall fun c => not_not.1 fun hc => hall ⟨c, hc⟩
    rw [huniv] at hI
    simp at hI
  have hset : (Prod.mk () ⁻¹' {((), (c, (0 : ℤ)))} : Set (Fin 3 × ℤ)) = {(c, 0)} := by
    ext y
    simp
  have hfix : ∀ i ∈ I, ∀ y, copyShift i () y = (c, 0) ↔ y = (c, 0) := by
    rintro i hi ⟨c', m⟩
    have hne : i ≠ c := fun h => hc (h ▸ hi)
    constructor
    · intro h3
      obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      dsimp only at h4 h5
      subst h4
      simpa [hne] using h5
    · intro h3
      obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      subst h4 h5
      simp [copyShift, hne]
  have h3 := h {((), (c, 0))} MeasurableSet.of_discrete (fun i hi j hj => by
    refine (ae_unit_count_iff (p := fun x => x ∈ skewMap id (copyShift i) ⁻¹' {((), (c, 0))} ↔
      x ∈ skewMap id (copyShift j) ⁻¹' {((), (c, 0))})).2 fun y => ?_
    simp only [skewMap, id, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, true_and,
      hfix i hi y, hfix j hj y]) (by
    rw [unit_count_apply, hset, Measure.count_singleton]
    exact ENNReal.one_ne_top)
  rw [unit_count_apply, hset, Measure.count_singleton] at h3
  exact one_ne_zero h3

/-- Theorem 1 for the three maps `copyShift i`: all hypotheses hold. A Poisson law exists by
`exists_isPoissonLaw`. -/
theorem three_copies {P : Measure (Measure (Fin 3 × ℤ))} (hP : IsPoissonLaw Measure.count P)
    {θ : Unit → UnitAddCircle} {f : Fin 3 → Unit × Measure (Fin 3 × ℤ) → ℂ}
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ q ∂((Measure.dirac ()).prod P), CesaroConverges fun n =>
      e (n • θ (id^[n] q.1)) * ∏ i, f i ((suspension id (copyShift i))^[n] q) :=
  theorem_one (by norm_num) hP (MeasurePreserving.id _) isCocycleFamily_copyShift
    noCommonFiniteInvariantSet_copyShift Measurable.of_discrete hf hb

/-! ### A Gaussian field on the line -/

/-- The coordinate of the line has norm one in `L²` of the standard Gaussian measure. -/
theorem norm_toLp_id :
    ‖(memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).toLp id‖ = 1 := by
  set F := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).toLp id with hF
  have hsq : ⟪F, F⟫ = 1 := by
    rw [L2.inner_def]
    have hvar : Var[id; gaussianReal 0 1] = 1 := by simp [variance_id_gaussianReal]
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable
      (by simpa using integral_id_gaussianReal (μ := 0) (v := 1))] at hvar
    rw [← hvar]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).coeFn_toLp]
      with x hx
    rw [hF, hx]
    simp [sq]
  rw [real_inner_self_eq_norm_sq] at hsq
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg F) two_ne_zero).1 hsq

/-- The field `W(v)(ξ) = v ξ` on the line with the standard Gaussian measure. -/
noncomputable def lineField : ℝ →ₗᵢ[ℝ] Lp ℝ 2 (gaussianReal 0 1) :=
  LinearIsometry.toSpanSingleton ℝ _ norm_toLp_id

theorem lineField_ae (v : ℝ) : ∀ᵐ ξ ∂(gaussianReal 0 1), lineField v ξ = v * ξ := by
  have h3 : lineField v =
      v • (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).toLp id :=
    LinearIsometry.toSpanSingleton_apply _ _
  rw [h3]
  filter_upwards [Lp.coeFn_smul v ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2
      ENNReal.ofNat_ne_top).toLp id),
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).coeFn_toLp] with ξ h4 h5
  rw [h4, Pi.smul_apply, h5, smul_eq_mul, id]

theorem isIsonormalField_lineField : IsIsonormalField (gaussianReal 0 1) lineField where
  gaussian v := by
    have h3 : (lineField v : ℝ → ℝ) =ᵐ[gaussianReal 0 1] fun ξ => v * ξ := lineField_ae v
    rw [Measure.map_congr h3, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp
  generates A hA := by
    refine ⟨lineField 1 ⁻¹' A, ?_, ?_⟩
    · exact le_iSup (fun v : ℝ => MeasurableSpace.comap (lineField v) inferInstance) 1 _
        ⟨A, hA, rfl⟩
    · filter_upwards [lineField_ae 1] with ξ h3
      change ξ ∈ A ↔ lineField 1 ξ ∈ A
      rw [h3, one_mul]

/-- The first Gaussian fiber map is `ξ ↦ -ξ`, the other two are the identity. -/
def signMap (i : Fin 3) (_ : Unit) (ξ : ℝ) : ℝ := if i = 0 then -ξ else ξ

/-- The orthogonal operators of `signMap`. -/
noncomputable def signOperator (i : Fin 3) (_ : Unit) : ℝ ≃ₗᵢ[ℝ] ℝ :=
  if i = 0 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

private lemma measurable_signMap (i : Fin 3) : Measurable (Function.uncurry (signMap i)) := by
  by_cases h : i = 0
  · have h3 : Function.uncurry (signMap i) = fun p => -p.2 := by
      funext p
      simp [Function.uncurry, signMap, h]
    rw [h3]
    exact measurable_snd.neg
  · have h3 : Function.uncurry (signMap i) = Prod.snd := by
      funext p
      simp [Function.uncurry, signMap, h]
    rw [h3]
    exact measurable_snd

private lemma signMap_signMap (i : Fin 3) (z : Unit) (ξ : ℝ) : signMap i z (signMap i z ξ) = ξ := by
  by_cases h : i = 0 <;> simp [signMap, h]

theorem isGaussianCocycleFamily_signMap :
    IsGaussianCocycleFamily (Measure.dirac ()) (gaussianReal 0 1) id lineField signMap
      signOperator where
  measurable := measurable_signMap
  preserves i := Eventually.of_forall fun z => by
    by_cases h : i = 0
    · have h3 : signMap i z = fun ξ => -ξ := by
        funext ξ
        simp [signMap, h]
      rw [h3]
      exact ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
    · have h3 : signMap i z = id := by
        funext ξ
        simp [signMap, h]
      rw [h3]
      exact MeasurePreserving.id _
  invertible i :=
    ⟨skewMap id (signMap i), measurable_fst.prodMk (measurable_signMap i),
      Eventually.of_forall fun p => Prod.ext rfl (signMap_signMap i p.1 p.2),
      Eventually.of_forall fun p => Prod.ext rfl (signMap_signMap i p.1 p.2)⟩
  commute i j := Eventually.of_forall fun p => by
    refine Prod.ext rfl ?_
    by_cases h : i = 0 <;> by_cases h' : j = 0 <;> simp [skewMap, signMap, h, h']
  measurable_operator _ _ := fun _ _ => MeasurableSet.of_discrete
  intertwines i := Eventually.of_forall fun z v => by
    by_cases h : i = 0
    · have h3 : ∀ᵐ ξ ∂(gaussianReal 0 1), lineField v (-ξ) = v * -ξ :=
        (⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩ :
          MeasurePreserving (fun ξ : ℝ => -ξ) (gaussianReal 0 1)
            (gaussianReal 0 1)).quasiMeasurePreserving.ae (lineField_ae v)
      filter_upwards [h3, lineField_ae (-v)] with ξ h4 h5
      simp only [signMap, signOperator, h, ite_true, LinearIsometryEquiv.coe_neg]
      rw [h4, h5]
      ring
    · exact Eventually.of_forall fun ξ => by simp [signMap, signOperator, h]

/-- Theorem 5 for the three maps `copyShift i` and the Gaussian fiber maps `signMap i`: all
hypotheses hold. -/
theorem three_copies_gaussian {P : Measure (Measure (Fin 3 × ℤ))}
    (hP : IsPoissonLaw Measure.count P) {θ : Unit → UnitAddCircle}
    {f : Fin 3 → Unit × (Measure (Fin 3 × ℤ) × ℝ) → ℂ}
    (hf : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ x ∂((Measure.dirac ()).prod (P.prod (gaussianReal 0 1))), CesaroConverges fun n =>
      e (n • θ (id^[n] x.1)) * ∏ i, f i ((jointMap id (copyShift i) (signMap i))^[n] x) :=
  theorem_five (by norm_num) hP (MeasurePreserving.id _) isCocycleFamily_copyShift
    noCommonFiniteInvariantSet_copyShift isIsonormalField_lineField isGaussianCocycleFamily_signMap
    Measurable.of_discrete hf hb

end PoissonSuspensions
