-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Tests
public import PoissonSuspensions.Extension
public import PoissonSuspensions.Pair

/-!
# Convergence for all bounded functions

The general form of Theorem 5, from which the numbered results follow, and the case without a Gaussian
coordinate. In all statements `R` preserves the probability measure `ν` on `Z`,
`(Y, lam)` is a σ-finite measure space, `S_i (z, y) = (R z, s_{i,z} y)`, `i < k`, are commuting maps,
invertible modulo null sets, with fiber maps preserving `lam`, and `P` is the law of the Poisson
process of intensity `lam`. The spaces need not be standard.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PoissonSuspensions

variable {Z Y Ξ H : Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : Measure Z} [IsProbabilityMeasure ν]
  {lam : Measure Y} [SigmaFinite lam] {P : Measure (Measure Y)} {ρ : Measure Ξ}
  [IsProbabilityMeasure ρ] {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ} {R : Z → Z} {k r : ℕ} {s : Fin k → Z → Y → Y}
  {τ : Fin k → Z → Ξ → Ξ} {U : Fin k → Z → H ≃ₗᵢ[ℝ] H} {θ : Z → UnitAddCircle}

/-- The Gaussian field over the zero-dimensional space. -/
noncomputable def zeroField {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ) :
    EuclideanSpace ℝ (Fin 0) →ₗᵢ[ℝ] Lp ℝ 2 ρ where
  toLinearMap := 0
  norm_map' v := by rw [Subsingleton.elim v 0]; simp

theorem ae_cesaroConverges_joint [Nonempty Y] (h2 : 2 ≤ r) (hrk : r ≤ k) (hr : PointwiseTheorem r)
    (hP : IsPoissonLaw lam P) (hR : MeasurePreserving R ν ν) (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    (hW : IsIsonormalField ρ W)
    (hτs : FiberSystem ν ρ R τ)
    (hU : ∀ i, ∀ᵐ z ∂ν, ∀ v : H, (fun ξ => W v (τ i z ξ)) =ᵐ[ρ] W (U i z v)) (hθ : Measurable θ)
    {f : Fin k → Z × (Measure Y × Ξ) → ℂ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ x ∂(ν.prod (P.prod ρ)), CesaroConverges fun n =>
      e (n • θ (R^[n] x.1)) * ∏ i, f i ((jointMap R (s i) (τ i))^[n] x) := by
  have := hP.isProbabilityMeasure
  have hfs := hs.fiberSystem
  have sys := (hfs.suspension hR hP).prod hτs
  -- the joint maps agree almost everywhere with measurable maps
  have hiter : ∀ᵐ x ∂(ν.prod (P.prod ρ)), ∀ i n,
      (skewMap R (fun z (x : Measure Y × Ξ) => ((cut lam x.1).map (s i z), τ i z x.2)))^[n] x =
        (jointMap R (s i) (τ i))^[n] x := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun n => ?_
    have h3 : MeasurePreserving (fun x : Z × (Measure Y × Ξ) => (x.1, x.2.1)) (ν.prod (P.prod ρ))
        (ν.prod P) := (MeasurePreserving.id ν).prod measurePreserving_fst
    filter_upwards [h3.quasiMeasurePreserving.ae (fiberIter_suspension hR hP hfs i n)] with x h4
    rw [jointMap_iterate hR.measurable (hfs.measurable i)]
    refine (skewMap_iterate R _ n x.1 x.2).trans (Prod.ext rfl ?_)
    refine (fiberIter_prod (R := R) (fun z ω => (cut lam ω).map (s i z)) (τ i) n x.1 x.2).trans ?_
    exact Prod.ext h4 rfl
  have h3 := ae_cesaroConverges_of_dense (fun i => sys.measurePreserving hR i)
    (w := fun x n => e (n • θ (R^[n] x.1))) (fun x n => (norm_e _).le) (𝒯 := testFunctions Z lam W)
    (fun φ hφ => ⟨(measurable_of_mem_testFunctions hφ).1, 1, (measurable_of_mem_testFunctions hφ).2⟩)
    (fun g hg hgb ε hε => exists_mem_span_testFunctions hP hW hg hgb hε)
    (fun f hf => by
      filter_upwards [ae_cesaroConverges_testFunctions hP hW hR h2 hrk hr hs hI hτs hU hθ hf, hiter]
        with x h4 h5
      simpa only [h5] using h4) hf hb
  filter_upwards [h3, hiter] with x h4 h5
  simpa only [h5] using h4

/-- Theorem 5 for commuting measure-preserving Gaussian fiber maps, which need not be invertible. -/
theorem ae_cesaroConverges_joint_general (h2 : 2 ≤ r) (hrk : r ≤ k) (hr : PointwiseTheorem r)
    (hP : IsPoissonLaw lam P) (hR : MeasurePreserving R ν ν) (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    (hW : IsIsonormalField ρ W)
    (hτs : FiberSystem ν ρ R τ)
    (hU : ∀ i, ∀ᵐ z ∂ν, ∀ v : H, (fun ξ => W v (τ i z ξ)) =ᵐ[ρ] W (U i z v)) (hθ : Measurable θ)
    {f : Fin k → Z × (Measure Y × Ξ) → ℂ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ x ∂(ν.prod (P.prod ρ)), CesaroConverges fun n =>
      e (n • θ (R^[n] x.1)) * ∏ i, f i ((jointMap R (s i) (τ i))^[n] x) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  swap
  · exact ae_cesaroConverges_joint h2 hrk hr hP hR hs hI hW hτs hU hθ hf hb
  -- without points the statement is about the base and the Gaussian coordinate only
  have := hP.isProbabilityMeasure
  obtain ⟨P₁, hP₁⟩ := exists_isPoissonLaw (0 : Measure Unit)
  have := hP₁.isProbabilityMeasure
  have hz : ∀ p : Z × Unit → Prop, ∀ᵐ x ∂(ν.prod (0 : Measure Unit)), p x := fun p => by
    rw [Measure.prod_zero, ae_zero]; exact Filter.eventually_bot
  have hs₁ : IsCocycleFamily ν (0 : Measure Unit) R fun (_ : Fin k) (_ : Z) (y : Unit) => y :=
    { measurable := fun _ => measurable_snd
      preserves := fun _ => ae_of_all _ fun _ => MeasurePreserving.id _
      invertible := fun _ => ⟨id, measurable_id, hz _, hz _⟩
      commute := fun _ _ => hz _ }
  have hI₁ : ∀ I : Finset (Fin k), I.card = r + 1 → NoCommonFiniteInvariantSet
      (ν.prod (0 : Measure Unit)) (fun _ : Fin k => skewMap R fun (_ : Z) (y : Unit) => y) I :=
    fun I _ A _ _ _ => by rw [Measure.prod_zero]; rfl
  have h3 := ae_cesaroConverges_joint h2 hrk hr hP₁ hR hs₁ hI₁ hW hτs hU hθ
    (f := fun i x => f i (x.1, (0, x.2.2)))
    (fun i => (hf i).comp (measurable_fst.prodMk
      (measurable_const.prodMk (measurable_snd.comp measurable_snd))))
    (fun i => (hb i).imp fun C hC x => hC _)
  let Q : Z × Ξ → Prop := fun y => CesaroConverges fun n =>
    e (n • θ (R^[n] y.1)) * ∏ i, f i (R^[n] y.1, (0, fiberIter R (τ i) n y.1 y.2))
  have hQm : MeasurableSet {y | Q y} := by
    refine measurableSet_cesaroConverges fun n => ?_
    have hRn : Measurable fun y : Z × Ξ => R^[n] y.1 := (hR.measurable.iterate n).comp measurable_fst
    refine (measurable_e.comp ((continuous_nsmul n).measurable.comp (hθ.comp hRn))).mul
      (Finset.measurable_fun_prod _ fun i _ => (hf i).comp (hRn.prodMk (measurable_const.prodMk ?_)))
    exact measurable_fiberIter hR.measurable (hτs.measurable i) n
  have h4 : ∀ᵐ y ∂(ν.prod ρ), Q y := by
    rw [Measure.ae_prod_iff_ae_ae hQm]
    filter_upwards [Measure.ae_ae_of_ae_prod h3] with z h5
    obtain ⟨ω, hω⟩ := (Measure.ae_ae_of_ae_prod h5).exists
    filter_upwards [hω] with ξ h6
    refine (congrArg CesaroConverges (funext fun n => ?_)).mp h6
    have h7 : ∀ i, (jointMap R (fun (_ : Z) (y : Unit) => y) (τ i))^[n] (z, (ω, ξ)) =
        (R^[n] z, (ω.map (fiberIter R (fun (_ : Z) (y : Unit) => y) n z),
          fiberIter R (τ i) n z ξ)) := fun i =>
      jointMap_iterate hR.measurable measurable_snd (τ i) n (z, (ω, ξ))
    simp only [h7]
  have h5 : MeasurePreserving (fun x : Z × (Measure Y × Ξ) => (x.1, x.2.2)) (ν.prod (P.prod ρ))
      (ν.prod ρ) := (MeasurePreserving.id ν).prod measurePreserving_snd
  filter_upwards [h5.quasiMeasurePreserving.ae h4] with x h6
  refine (congrArg CesaroConverges (funext fun n => ?_)).mp h6
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [jointMap_iterate hR.measurable (hs.measurable i)]
  exact congrArg (f i) (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) rfl))

/-- The case without a Gaussian coordinate: Theorem 5 with a one-point Gaussian space. -/
theorem ae_cesaroConverges_suspension (h2 : 2 ≤ r) (hrk : r ≤ k) (hr : PointwiseTheorem r)
    (hP : IsPoissonLaw lam P) (hR : MeasurePreserving R ν ν) (hs : IsCocycleFamily ν lam R s)
    (hI : ∀ I : Finset (Fin k), I.card = r + 1 →
      NoCommonFiniteInvariantSet (ν.prod lam) (fun i => skewMap R (s i)) I)
    (hθ : Measurable θ) {f : Fin k → Z × Measure Y → ℂ} (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∀ᵐ q ∂(ν.prod P), CesaroConverges fun n =>
      e (n • θ (R^[n] q.1)) * ∏ i, f i ((suspension R (s i))^[n] q) := by
  -- Theorem 5 with a one-point Gaussian space
  have := hP.isProbabilityMeasure
  let ρ₀ : Measure Unit := Measure.dirac ()
  let W₀ : EuclideanSpace ℝ (Fin 0) →ₗᵢ[ℝ] Lp ℝ 2 ρ₀ := zeroField ρ₀
  have hW₀ : IsIsonormalField ρ₀ W₀ := by
    refine ⟨fun v => ?_, fun A _ => ?_⟩
    · have h3 : (W₀ v : Unit → ℝ) =ᵐ[ρ₀] fun _ => 0 := Lp.coeFn_zero ℝ 2 ρ₀
      rw [Measure.map_congr h3, Measure.map_const, Subsingleton.elim v 0]
      simp [ρ₀]
    · refine ⟨A, ?_, ae_of_all _ fun _ => Iff.rfl⟩
      rcases Set.eq_empty_or_nonempty A with h3 | h3
      · rw [h3]
        exact MeasurableSpace.measurableSet_empty _
      · have h4 : A = Set.univ := Set.eq_univ_of_forall fun a => by
          obtain ⟨b, hb⟩ := h3
          rwa [Subsingleton.elim a b]
        rw [h4]
        exact @MeasurableSet.univ Unit (⨆ v, MeasurableSpace.comap (W₀ v) inferInstance)
  have hτ₀ : FiberSystem ν ρ₀ R fun (_ : Fin k) (_ : Z) (ξ : Unit) => ξ :=
    { measurable := fun _ => measurable_snd
      preserves := fun _ => ae_of_all _ fun _ => MeasurePreserving.id _
      commute := fun _ _ => ae_of_all _ fun _ => rfl }
  have h3 := ae_cesaroConverges_joint_general h2 hrk hr hP hR hs hI hW₀ hτ₀
    (U := fun _ _ => LinearIsometryEquiv.refl ℝ _)
    (fun _ => ae_of_all _ fun _ v => ae_of_all _ fun _ => rfl) hθ
    (f := fun i x => f i (x.1, x.2.1))
    (fun i => (hf i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (fun i => (hb i).imp fun C hC x => hC _)
  have h4 : MeasurePreserving (fun q : Z × Measure Y => (q.1, (q.2, ()))) (ν.prod P)
      (ν.prod (P.prod ρ₀)) := by
    refine (MeasurePreserving.id ν).prod (g := fun ω : Measure Y => (ω, ())) ⟨?_, ?_⟩
    · exact measurable_id.prodMk measurable_const
    · exact (Measure.prod_dirac ()).symm
  filter_upwards [h4.quasiMeasurePreserving.ae h3] with q h5
  refine (congrArg CesaroConverges (funext fun n => ?_)).mp h5
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h6 := suspension_iterate hR.measurable (hs.measurable i) n q.1 q.2
  rw [jointMap_iterate hR.measurable (hs.measurable i)]
  exact congrArg (f i) h6.symm

end PoissonSuspensions
