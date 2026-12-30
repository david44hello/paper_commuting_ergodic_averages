-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs

@[expose] public section

/-!
# Section 5 (Part 1): Coupling along a path (Lemma 6 / `lem:path`)

Proves Lemma 6 from first principles (zero external axioms or hypotheses):
gluing `k - 1` copies of a selected joining `λ` conditionally independently along an arbitrary
color path `c_0, ..., c_{k-1}` yields an invariant joining with endpoints `A, B` of colors
`c_0, c_{k-1}` and an invariant `σ`-algebra `mC` containing `(w_A, w_B)` such that:
- `law(A, B) = μ ⊗_Z μ` (eq:path),
- `law(A | mC) = μ_{c_0, w_A}` and `law(B | mC) = μ_{c_{k-1}, w_B}` (eq:conditional),
- there is a bounded `mC ⊔ σ(B)`-measurable `L` with `E[f_{c_0}(A) L] ≠ 0`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace SpectralErgodicAverages

section BoundedTests

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

private lemma path_bconst (z : ℂ) :
    IsBoundedMeasurable (fun _ : α => z) :=
  ⟨measurable_const, ‖z‖, fun _ => le_rfl⟩

private lemma path_bcomp {p : β → ℂ} {D : α → β}
    (hp : IsBoundedMeasurable p) (hD : Measurable D) :
    IsBoundedMeasurable (fun x => p (D x)) := by
  obtain ⟨C, hC⟩ := hp.2
  exact ⟨hp.1.comp hD, C, fun x => hC (D x)⟩

private lemma path_bmul {p q : α → ℂ}
    (hp : IsBoundedMeasurable p) (hq : IsBoundedMeasurable q) :
    IsBoundedMeasurable (fun x => p x * q x) := by
  obtain ⟨C, hC⟩ := hp.2
  obtain ⟨D, hD⟩ := hq.2
  refine ⟨hp.1.mul hq.1, C * D, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))

private lemma path_bconj {p : α → ℂ} (hp : IsBoundedMeasurable p) :
    IsBoundedMeasurable (fun x => starRingEnd ℂ (p x)) := by
  obtain ⟨C, hC⟩ := hp.2
  refine ⟨?_, C, fun x => ?_⟩
  · exact Complex.continuous_conj.measurable.comp hp.1
  · simpa only [Complex.norm_conj] using hC x

private lemma path_bprod {ι : Type} (s : Finset ι) (p : ι → α → ℂ)
    (hp : ∀ i ∈ s, IsBoundedMeasurable (p i)) :
    IsBoundedMeasurable (fun x => ∏ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (path_bconst (α := α) 1)
  | @insert i s hi ih =>
      have h₁ := hp i (Finset.mem_insert_self i s)
      have h₂ := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.prod_insert hi] using path_bmul h₁ h₂

omit [MeasurableSpace α] in
private lemma path_bup {m n : MeasurableSpace α} (hm : m ≤ n)
    {p : α → ℂ} (hp : @IsBoundedMeasurable α m p) :
    @IsBoundedMeasurable α n p :=
  ⟨hp.1.mono hm le_rfl, hp.2⟩

private lemma path_bindicator {s : Set α} (hs : MeasurableSet s) :
    IsBoundedMeasurable (s.indicator (fun _ => (1 : ℂ))) := by
  refine ⟨measurable_const.indicator hs, 1, fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

private lemma path_map_integral {ν : Measure α} {μ : Measure β} {D : α → β}
    (hD : MeasurePreserving D ν μ) {p : β → ℂ} (hp : Measurable p) :
    (∫ x, p (D x) ∂ν) = ∫ y, p y ∂μ := by
  rw [← hD.map_eq, integral_map hD.measurable.aemeasurable hp.aestronglyMeasurable]

private lemma path_ae_pull {ν : Measure α} {μ : Measure β} {D : α → β}
    (hD : MeasurePreserving D ν μ) {P : β → Prop} (h : ∀ᵐ y ∂μ, P y) :
    ∀ᵐ x ∂ν, P (D x) := by
  have h' : ∀ᵐ y ∂ν.map D, P y := by
    rw [hD.map_eq]
    exact h
  exact ae_of_ae_map hD.measurable.aemeasurable h'

private lemma path_symm_mp {ν : Measure α} (T : α ≃ᵐ α)
    (hT : MeasurePreserving T ν ν) :
    MeasurePreserving T.symm ν ν := by
  refine ⟨T.symm.measurable, ?_⟩
  calc
    ν.map T.symm = (ν.map T).map T.symm := by rw [hT.map_eq]
    _ = ν.map (T.symm ∘ T) := Measure.map_map T.symm.measurable T.measurable
    _ = ν := by simp [Function.comp_def]

private lemma path_bkernel (κ : Kernel α β) [IsMarkovKernel κ]
    {p : β → ℂ} (hp : IsBoundedMeasurable p) :
    IsBoundedMeasurable (fun x => ∫ y, p y ∂κ x) := by
  obtain ⟨C, hC⟩ := hp.2
  refine ⟨?_, C, fun x => ?_⟩
  · apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_kernel
    exact hp.1.stronglyMeasurable
  calc
    ‖∫ y, p y ∂κ x‖ ≤ ∫ y, ‖p y‖ ∂κ x := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : β, C ∂κ x :=
      integral_mono hp.integrable.norm (integrable_const _) hC
    _ = C := by simp

private noncomputable def path_avg [StandardBorelSpace α] [Nonempty α]
    (ν : Measure α) [IsProbabilityMeasure ν] (D : α → β) (p : α → ℂ) : β → ℂ :=
  fun y => ∫ x, p x ∂condDistrib id D ν y

private lemma path_bavg [StandardBorelSpace α] [Nonempty α]
    (ν : Measure α) [IsProbabilityMeasure ν] (D : α → β)
    {p : α → ℂ} (hp : IsBoundedMeasurable p) :
    IsBoundedMeasurable (path_avg ν D p) :=
  path_bkernel (condDistrib id D ν) hp

private def PathRep (ν : Measure α) (μ : Measure β) (D : α → β)
    (p : α → ℂ) (r : β → ℂ) : Prop :=
  ∀ q : β → ℂ, IsBoundedMeasurable q →
    (∫ x, p x * q (D x) ∂ν) = ∫ y, r y * q y ∂μ

private lemma path_avg_rep [StandardBorelSpace α] [Nonempty α]
    {ν : Measure α} [IsProbabilityMeasure ν] {μ : Measure β}
    {D : α → β} (hD : MeasurePreserving D ν μ)
    {p : α → ℂ} (hp : IsBoundedMeasurable p) :
    PathRep ν μ D p (path_avg ν D p) := by
  intro q hq
  let F : β × α → ℂ := fun z => p z.2 * q z.1
  have hF : IsBoundedMeasurable F :=
    path_bmul (path_bcomp hp measurable_snd) (path_bcomp hq measurable_fst)
  have hmap : Measurable (fun x : α => (D x, id x)) :=
    hD.measurable.prodMk measurable_id
  have hdist :
      (ν.map D) ⊗ₘ condDistrib id D ν = ν.map (fun x => (D x, id x)) :=
    compProd_map_condDistrib hD.measurable.aemeasurable aemeasurable_id
  calc
    (∫ x, p x * q (D x) ∂ν) =
        ∫ z, F z ∂ν.map (fun x => (D x, id x)) := by
          rw [integral_map hmap.aemeasurable hF.1.aestronglyMeasurable]
          rfl
    _ = ∫ z, F z ∂((ν.map D) ⊗ₘ condDistrib id D ν) := by rw [hdist]
    _ = ∫ y, ∫ x, F (y, x) ∂condDistrib id D ν y ∂ν.map D := by
          exact Measure.integral_compProd hF.integrable
    _ = ∫ y, path_avg ν D p y * q y ∂μ := by
          rw [hD.map_eq]
          simp only [F, path_avg, integral_mul_const]

private lemma path_rep_dual {γ : Type} [MeasurableSpace γ]
    {ν : Measure α} {η : Measure γ} {μ : Measure β}
    {B : α → β} {A : γ → β}
    {p : α → ℂ} {q : γ → ℂ} {r s : β → ℂ}
    (hr : IsBoundedMeasurable r) (hs : IsBoundedMeasurable s)
    (hp : PathRep ν μ B p r) (hq : PathRep η μ A q s) :
    (∫ x, p x * s (B x) ∂ν) = ∫ y, r (A y) * q y ∂η := by
  rw [hp s hs]
  calc
    (∫ x, r x * s x ∂μ) = ∫ x, s x * r x ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => mul_comm _ _
    _ = ∫ y, q y * r (A y) ∂η := (hq r hr).symm
    _ = ∫ y, r (A y) * q y ∂η := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => mul_comm _ _

private lemma path_rep_rotate {ν : Measure α} {μ : Measure β}
    {B : α → β} {p : α → ℂ} {r : β → ℂ}
    {U : α ≃ᵐ α} {S : β ≃ᵐ β}
    (hB : Measurable B) (hU : MeasurePreserving U ν ν)
    (hS : MeasurePreserving S μ μ) (hsemi : ∀ x, B (U x) = S (B x))
    (hp : IsBoundedMeasurable p) (hr : IsBoundedMeasurable r)
    (hrep : PathRep ν μ B p r) :
    PathRep ν μ B (fun x => p (U x)) (fun y => r (S y)) := by
  intro q hq
  have hq' := path_bcomp hq S.symm.measurable
  calc
    (∫ x, p (U x) * q (B x) ∂ν) =
        ∫ x, p (U x) * q (S.symm (B (U x))) ∂ν := by
          simp only [hsemi, MeasurableEquiv.symm_apply_apply]
    _ = ∫ x, p x * q (S.symm (B x)) ∂ν :=
      path_map_integral hU (path_bmul hp (path_bcomp hq' hB)).1
    _ = ∫ y, r y * q (S.symm y) ∂μ := hrep _ hq'
    _ = ∫ y, r (S y) * q (S.symm (S y)) ∂μ :=
      (path_map_integral hS (path_bmul hr hq').1).symm
    _ = ∫ y, r (S y) * q y ∂μ := by simp

end BoundedTests

private lemma path_meas_generated {E F : Type} {m : MeasurableSpace E}
    {R : Set (Set F)} {f : E → F}
    (h : ∀ s ∈ R, MeasurableSet[m] (f ⁻¹' s)) :
    Measurable[m, MeasurableSpace.generateFrom R] f := by
  let : MeasurableSpace E := m
  apply measurable_generateFrom
  exact fun s hs => h s hs

section ConditionalTests

variable {α : Type} [mα : MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν]

private lemma path_ce_left (m : SubSigmaAlgebra α)
    {p q : α → ℂ} (hp : StronglyMeasurable[m.ms] p)
    (hi : Integrable (fun x => p x * q x) ν) (hq : Integrable q ν) :
    (∫ x, p x * q x ∂ν) = ∫ x, p x * ν[q | m.ms] x ∂ν := by
  have he :
      ν[(fun x => p x * q x) | m.ms] =ᵐ[ν]
        fun x => p x * ν[q | m.ms] x :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      (f := p) (g := q) hp hi hq
  calc
    (∫ x, p x * q x ∂ν) = ∫ x, ν[(fun y => p y * q y) | m.ms] x ∂ν :=
      (integral_condExp m.le).symm
    _ = ∫ x, p x * ν[q | m.ms] x ∂ν := integral_congr_ae he

private lemma path_ce_mul (m : SubSigmaAlgebra α)
    {p q : α → ℂ} (hp : Integrable p ν)
    (hq : @IsBoundedMeasurable α m.ms q) :
    (∫ x, p x * q x ∂ν) = ∫ x, ν[p | m.ms] x * q x ∂ν := by
  have hq' := path_bup m.le hq
  obtain ⟨C, hC⟩ := hq'.2
  have hi : Integrable (fun x => p x * q x) ν := by
    apply (hp.norm.mul_const C).mono'
    · exact hp.aestronglyMeasurable.mul hq'.1.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  have hi' : Integrable (fun x => q x * p x) ν := by
    simpa only [mul_comm] using hi
  simpa only [mul_comm] using
    (path_ce_left m (p := q) (q := p) hq.1.stronglyMeasurable hi' hp)

private lemma path_ce_pair (m : SubSigmaAlgebra α)
    {p q : α → ℂ} (_hp : IsBoundedMeasurable p) (hq : IsBoundedMeasurable q) :
    (∫ x, ν[p | m.ms] x * q x ∂ν) =
      ∫ x, ν[p | m.ms] x * ν[q | m.ms] x ∂ν := by
  have hpm : StronglyMeasurable[m.ms] (ν[p | m.ms]) := stronglyMeasurable_condExp
  have hpi : Integrable (ν[p | m.ms]) ν := integrable_condExp
  obtain ⟨C, hC⟩ := hq.2
  have hi : Integrable (fun x => ν[p | m.ms] x * q x) ν := by
    apply (hpi.norm.mul_const C).mono'
    · exact hpi.aestronglyMeasurable.mul hq.1.aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  exact path_ce_left m hpm hi hq.integrable

omit [IsProbabilityMeasure ν] in
private lemma path_set_test {s : Set α} (hs : MeasurableSet s)
    (p : α → ℂ) :
    (∫ x, p x * s.indicator (fun _ => (1 : ℂ)) x ∂ν) =
      ∫ x in s, p x ∂ν := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

private lemma path_test_unique {p q : α → ℂ}
    (hp : Integrable p ν) (hq : Integrable q ν)
    (h : ∀ g : α → ℂ, IsBoundedMeasurable g →
      (∫ x, p x * g x ∂ν) = ∫ x, q x * g x ∂ν) :
    p =ᵐ[ν] q := by
  have he : p =ᵐ[ν] ν[q | mα] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq le_rfl hq
      (fun s _ _ => hp.integrableOn) ?_ hp.aestronglyMeasurable
    intro s hs _
    rw [← path_set_test hs p, ← path_set_test hs q]
    exact h _ (path_bindicator hs)
  have hq' : q =ᵐ[ν] ν[q | mα] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq le_rfl hq
      (fun s _ _ => hq.integrableOn) ?_ hq.aestronglyMeasurable
    exact fun _ _ _ => rfl
  exact he.trans hq'.symm

private lemma path_extend_tests (m : SubSigmaAlgebra α)
    (R : Set (Set α)) (hgen : m.ms = MeasurableSpace.generateFrom R)
    (hpi : IsPiSystem R) (hu : Set.univ ∈ R)
    {p q : α → ℂ} (hp : IsBoundedMeasurable p) (hq : IsBoundedMeasurable q)
    (h : ∀ s ∈ R, (∫ x in s, p x ∂ν) = ∫ x in s, q x ∂ν) :
    ∀ g : α → ℂ, @IsBoundedMeasurable α m.ms g →
      (∫ x, p x * g x ∂ν) = ∫ x, q x * g x ∂ν := by
  have hall : ∀ s : Set α, MeasurableSet[m.ms] s →
      (∫ x in s, p x ∂ν) = ∫ x in s, q x ∂ν := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic s hs => exact h s hs
    | compl s hs ih =>
        have hs' := m.le _ hs
        have ht : (∫ x, p x ∂ν) = ∫ x, q x ∂ν := by
          simpa using h _ hu
        have hp' := integral_add_compl hs' (hp.integrable (μ := ν))
        have hq' := integral_add_compl hs' (hq.integrable (μ := ν))
        rw [ih, ht] at hp'
        exact add_left_cancel (hp'.trans hq'.symm)
    | iUnion f hd hm ih =>
        have hm' : ∀ n, MeasurableSet (f n) := fun n => m.le _ (hm n)
        rw [integral_iUnion hm' hd hp.integrable.integrableOn,
          integral_iUnion hm' hd hq.integrable.integrableOn]
        exact tsum_congr ih
  have he : ν[p | m.ms] =ᵐ[ν] ν[q | m.ms] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq m.le hq.integrable
      (fun s _ _ => integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs _
    rw [setIntegral_condExp m.le hp.integrable hs]
    exact hall s hs
  intro g hg
  rw [path_ce_mul m hp.integrable hg, path_ce_mul m hq.integrable hg]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end ConditionalTests

section Ratios

variable {k : ℕ} {X : Type} [mX : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)

omit [IsProbabilityMeasure μ] in
private lemma path_ratio_mp (i j : Fin k) :
    MeasurePreserving (ratioMap sys i j) μ μ :=
  (sys.measurePreserving i).comp (path_symm_mp _ (sys.measurePreserving j))

omit [IsProbabilityMeasure μ] in
private lemma path_inv_comm (i j : Fin k) (x : X) :
    (sys.S i).symm (sys.S j x) = sys.S j ((sys.S i).symm x) := by
  apply (sys.S i).injective
  rw [MeasurableEquiv.apply_symm_apply, sys.comm,
    MeasurableEquiv.apply_symm_apply]

omit [IsProbabilityMeasure μ] in
private lemma path_ratio_comm_S (i j l : Fin k) (x : X) :
    ratioMap sys i j (sys.S l x) = sys.S l (ratioMap sys i j x) := by
  change sys.S i ((sys.S j).symm (sys.S l x)) =
    sys.S l (sys.S i ((sys.S j).symm x))
  rw [path_inv_comm, sys.comm]

omit [IsProbabilityMeasure μ] in
private lemma path_ratio_comm (i j u v : Fin k) (x : X) :
    ratioMap sys i j (ratioMap sys u v x) =
      ratioMap sys u v (ratioMap sys i j x) := by
  have h : ratioMap sys i j ((sys.S v).symm x) =
      (sys.S v).symm (ratioMap sys i j x) := by
    apply (sys.S v).injective
    rw [MeasurableEquiv.apply_symm_apply, ← path_ratio_comm_S,
      MeasurableEquiv.apply_symm_apply]
  change ratioMap sys i j (sys.S u ((sys.S v).symm x)) =
    sys.S u ((sys.S v).symm (ratioMap sys i j x))
  rw [path_ratio_comm_S, h]

omit [IsProbabilityMeasure μ] in
private lemma path_ratio_meas (i j u v : Fin k) :
    Measurable[(pairInvFactor sys u v).ms, (pairInvFactor sys u v).ms]
      (ratioMap sys i j) := by
  intro s hs
  change MeasurableSet s ∧ ratioMap sys u v ⁻¹' s = s at hs
  refine ⟨hs.1.preimage (ratioMap sys i j).measurable, ?_⟩
  ext x
  change ratioMap sys i j (ratioMap sys u v x) ∈ s ↔ ratioMap sys i j x ∈ s
  rw [path_ratio_comm]
  exact Set.ext_iff.mp hs.2 (ratioMap sys i j x)

omit [IsProbabilityMeasure μ] in
private lemma path_common_le (i j : Fin k) (hij : i ≠ j) :
    (commonFactor sys).ms ≤ (pairInvFactor sys i j).ms := by
  exact inf_le_left.trans
    (iInf_le_of_le i (iInf_le_of_le j (iInf_le _ hij)))

omit [IsProbabilityMeasure μ] in
private lemma path_inv_point {u v : Fin k} {p : X → ℂ}
    (hp : Measurable[(pairInvFactor sys u v).ms] p) (x : X) :
    p (ratioMap sys u v x) = p x := by
  have hs := hp (measurableSet_singleton (p x))
  change MeasurableSet (p ⁻¹' {p x}) ∧
    ratioMap sys u v ⁻¹' (p ⁻¹' {p x}) = p ⁻¹' {p x} at hs
  have hx : x ∈ ratioMap sys u v ⁻¹' (p ⁻¹' {p x}) := by
    rw [hs.2]
    exact rfl
  exact hx

private lemma path_ce_commute (u v i j : Fin k)
    {p : X → ℂ} (hp : IsBoundedMeasurable p)
    (hinv : ∀ᵐ x ∂μ, p (ratioMap sys i j x) = p x) :
    ∀ᵐ x ∂μ, μ[p | (pairInvFactor sys u v).ms] (ratioMap sys i j x) =
      μ[p | (pairInvFactor sys u v).ms] x := by
  let m := pairInvFactor sys u v
  let T := ratioMap sys i j
  let e := μ[p | m.ms]
  have hT : MeasurePreserving T μ μ := path_ratio_mp sys i j
  have hTm : Measurable[m.ms, m.ms] T := path_ratio_meas sys i j u v
  have hTm' : Measurable[m.ms, m.ms] T.symm := path_ratio_meas sys j i u v
  have hem : StronglyMeasurable[m.ms] e := stronglyMeasurable_condExp
  have hei : Integrable e μ := integrable_condExp
  have hei' : Integrable (e ∘ T) μ := by
    have him : Integrable e (μ.map T) := by
      rw [hT.map_eq]
      exact hei
    exact (integrable_map_measure him.aestronglyMeasurable
      hT.measurable.aemeasurable).mp him
  have he : (fun x => e (T x)) =ᵐ[μ] μ[p | m.ms] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq m.le hp.integrable
      (fun s _ _ => hei'.integrableOn) ?_
      (hem.comp_measurable hTm).aestronglyMeasurable
    intro s hs _
    let t := T.symm ⁻¹' s
    have ht : MeasurableSet[m.ms] t := hTm' hs
    have hs' := m.le _ hs
    have ht' := m.le _ ht
    have hi : ∀ (g : X → ℂ), Measurable g →
        (∫ x in s, g (T x) ∂μ) = ∫ x in t, g x ∂μ := by
      intro g hg
      rw [← integral_indicator hs', ← integral_indicator ht']
      have hmap := path_map_integral hT (hg.indicator ht')
      convert hmap using 1
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ s
      · have hx' : T x ∈ t := by simpa [t] using hx
        simp [hx, hx']
      · have hx' : T x ∉ t := by simpa [t] using hx
        simp [hx, hx']
    calc
      (∫ x in s, e (T x) ∂μ) = ∫ x in t, e x ∂μ :=
        hi e (hem.measurable.mono m.le le_rfl)
      _ = ∫ x in t, p x ∂μ := setIntegral_condExp m.le hp.integrable ht
      _ = ∫ x in s, p (T x) ∂μ := (hi p hp.1).symm
      _ = ∫ x in s, p x ∂μ := integral_congr_ae (ae_restrict_of_ae hinv)
  exact he

omit [IsProbabilityMeasure μ] in
private lemma path_strict_common {p : X → ℂ} (hp : IsBoundedMeasurable p)
    (hinv : ∀ i j : Fin k, ∀ᵐ x ∂μ, p (ratioMap sys i j x) = p x) :
    AEStronglyMeasurable[(commonFactor sys).ms] p μ := by
  let G : Set X := {x | ∀ i j : Fin k, p (ratioMap sys i j x) = p x}
  have hG : MeasurableSet G := by
    have he : G = ⋂ i : Fin k, ⋂ j : Fin k,
        {x | p (ratioMap sys i j x) = p x} := by
      ext x
      simp [G]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_eq_fun (hp.1.comp (ratioMap sys i j).measurable) hp.1
  have hGa : ∀ᵐ x ∂μ, x ∈ G := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hinv i j
  let step : Set X → Set X :=
    fun s => s ∩ ⋂ i : Fin k, ⋂ j : Fin k, ratioMap sys i j ⁻¹' s
  let E : ℕ → Set X := fun n => step^[n] G
  have hE0 : E 0 = G := rfl
  have hEs : ∀ n, E (n + 1) = step (E n) := by
    intro n
    exact Function.iterate_succ_apply' step n G
  have hEm : ∀ n, MeasurableSet (E n) := by
    intro n
    induction n with
    | zero => exact hG
    | succ n ih =>
        rw [hEs]
        exact ih.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          ih.preimage (ratioMap sys i j).measurable)
  have hEa : ∀ n, ∀ᵐ x ∂μ, x ∈ E n := by
    intro n
    induction n with
    | zero => exact hGa
    | succ n ih =>
        rw [hEs]
        have h' : ∀ᵐ x ∂μ, ∀ i j : Fin k, ratioMap sys i j x ∈ E n :=
          ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
            path_ae_pull (path_ratio_mp sys i j) ih
        filter_upwards [ih, h'] with x hx hx'
        exact ⟨hx, mem_iInter.mpr fun i => mem_iInter.mpr fun j => hx' i j⟩
  let H := ⋂ n, E n
  have hHm : MeasurableSet H := MeasurableSet.iInter hEm
  have hHa : ∀ᵐ x ∂μ, x ∈ H := by
    filter_upwards [ae_all_iff.mpr hEa] with x hx
    exact mem_iInter.mpr hx
  have hforward : ∀ i j : Fin k, ∀ x ∈ H, ratioMap sys i j x ∈ H := by
    intro i j x hx
    apply mem_iInter.mpr
    intro n
    have hn := mem_iInter.mp hx (n + 1)
    rw [hEs] at hn
    exact mem_iInter.mp (mem_iInter.mp hn.2 i) j
  have hiff : ∀ i j : Fin k, ∀ x, ratioMap sys i j x ∈ H ↔ x ∈ H := by
    intro i j x
    constructor
    · intro hx
      have h := hforward j i _ hx
      change sys.S j ((sys.S i).symm (sys.S i ((sys.S j).symm x))) ∈ H at h
      simpa using h
    · exact hforward i j x
  let p' := H.indicator p
  have hp' : Measurable p' := hp.1.indicator hHm
  have hp'inv : ∀ i j : Fin k, ∀ x, p' (ratioMap sys i j x) = p' x := by
    intro i j x
    by_cases hx : x ∈ H
    · have hx' := (hiff i j x).2 hx
      have h₀ := mem_iInter.mp hx 0
      rw [hE0] at h₀
      simp only [p', Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      exact h₀ i j
    · have hx' := mt (hiff i j x).1 hx
      simp [p', hx, hx']
  have hm : MeasurableSpace.comap p' (inferInstance : MeasurableSpace ℂ) ≤
      (commonFactor sys).ms := by
    refine le_inf (le_iInf fun i => le_iInf fun j => le_iInf fun _ => ?_)
      hp'.comap_le
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hp' hs, ?_⟩
    ext x
    change p' (ratioMap sys i j x) ∈ s ↔ p' x ∈ s
    rw [hp'inv]
  have hp'm : Measurable[(commonFactor sys).ms] p' := by
    intro s hs
    exact hm _ ⟨s, hs, rfl⟩
  refine ⟨p', hp'm.stronglyMeasurable, ?_⟩
  filter_upwards [hHa] with x hx
  exact (Set.indicator_of_mem hx p).symm

end Ratios

section Links

variable {k : ℕ} {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}

private def PathFiber {Ω : Type} [MeasurableSpace Ω]
    (ν : Measure Ω) (C : SubSigmaAlgebra Ω) (D : Ω → X)
    {i : Fin k} (F : DirectionalFactor sys i) : Prop :=
  ∀ (h : X → ℂ) (g : Ω → ℂ), IsBoundedMeasurable h →
    @IsBoundedMeasurable Ω C.ms g →
    (∫ ω, h (D ω) * g ω ∂ν) =
      ∫ ω, (∫ x, h x ∂F.fiberLaw (F.proj (D ω))) * g ω ∂ν

private structure PathLink (W : ∀ i : Fin k, DirectionalFactor sys i)
    (a b : Fin k) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  [sb : StandardBorelSpace Ω]
  [ne : Nonempty Ω]
  ν : Measure Ω
  [prob : IsProbabilityMeasure ν]
  U : Ω ≃ᵐ Ω
  A : Ω → X
  B : Ω → X
  C : SubSigmaAlgebra Ω
  inv : MeasurePreserving U ν ν
  mpA : MeasurePreserving A ν μ
  mpB : MeasurePreserving B ν μ
  semiA : ∀ ω, A (U ω) = sys.S a (A ω)
  semiB : ∀ ω, B (U ω) = sys.S b (B ω)
  invC : ∀ s : Set Ω, MeasurableSet[C.ms] s →
    MeasurableSet[C.ms] (U ⁻¹' s) ∧ MeasurableSet[C.ms] (U.symm ⁻¹' s)
  baseA : Measurable[C.ms, (W a).instMS] ((W a).proj ∘ A)
  baseB : Measurable[C.ms, (W b).instMS] ((W b).proj ∘ B)
  fiberA : PathFiber ν C A (W a)
  fiberB : PathFiber ν C B (W b)

attribute [local instance] PathLink.ms PathLink.sb PathLink.ne PathLink.prob

private def PathTransfer {a b : Fin k} (P : PathLink W a b) : Prop :=
  ∀ p : X → ℂ, IsBoundedMeasurable p →
    ∃ r : X → ℂ, IsBoundedMeasurable r ∧
      PathRep P.ν μ P.B (fun ω => p (P.A ω)) r ∧
      r =ᵐ[μ] μ[p | (pairInvFactor sys a b).ms]

private def PathCorrect {a b : Fin k} (P : PathLink W a b)
    (D : Fin k → Prop) : Prop :=
  ∀ p : X → ℂ, IsBoundedMeasurable p →
    ∃ r : X → ℂ, IsBoundedMeasurable r ∧
      PathRep P.ν μ P.B (fun ω => p (P.A ω)) r ∧
      (∀ i, D i → ∀ᵐ x ∂μ, r (sys.S i x) = r (sys.S a x)) ∧
      (∀ s : Set X, MeasurableSet[(commonFactor sys).ms] s →
        (∫ x in s, r x ∂μ) = ∫ x in s, p x ∂μ)

private noncomputable def path_omit (b : Fin k) (t : Fin k → X → ℂ)
    (y : Fin k → X) : ℂ :=
  ∏ i ∈ Finset.univ.erase b, t i (y i)

omit [StandardBorelSpace X] [Nonempty X] in
private lemma path_bomit (b : Fin k) {t : Fin k → X → ℂ}
    (ht : ∀ i, IsBoundedMeasurable (t i)) :
    IsBoundedMeasurable (path_omit b t) :=
  path_bprod (Finset.univ.erase b) (fun i (y : Fin k → X) => t i (y i))
    (fun i _ => path_bcomp (ht i)
      (show Measurable (fun y : Fin k → X => y i) from measurable_pi_apply i))

omit mX [StandardBorelSpace X] [Nonempty X] in
private lemma path_omit_mul (b : Fin k) (t : Fin k → X → ℂ) (y : Fin k → X) :
    path_omit b t y * t b (y b) = ∏ i : Fin k, t i (y i) := by
  exact Finset.prod_erase_mul _ _ (Finset.mem_univ b)

private def PathSlice {a b : Fin k} (P : PathLink W a b)
    (lam : SelectedJoining sys W) : Prop :=
  ∀ t : Fin k → X → ℂ, (∀ i, IsBoundedMeasurable (t i)) →
    ∃ M : P.Ω → ℂ, @IsBoundedMeasurable P.Ω P.C.ms M ∧
      ∀ q : X → ℂ, IsBoundedMeasurable q →
        (∫ ω, (t a (P.A ω) * M ω) * q (P.B ω) ∂P.ν) =
          ∫ y, path_omit b t y * q (y b) ∂lam.law

private def PathHot {a b : Fin k} (P : PathLink W a b)
    (lam : SelectedJoining sys W) (u : X → ℂ) : Prop :=
  ∃ (M : P.Ω → ℂ) (t : Fin k → X → ℂ),
    @IsBoundedMeasurable P.Ω P.C.ms M ∧
    (∀ i, IsBoundedMeasurable (t i)) ∧
    (∀ q : X → ℂ, IsBoundedMeasurable q →
      (∫ ω, (u (P.A ω) * M ω) * q (P.B ω) ∂P.ν) =
        ∫ y, path_omit b t y * q (y b) ∂lam.law) ∧
    (∫ y : Fin k → X, ∏ i : Fin k, t i (y i) ∂lam.law) ≠ 0

private lemma path_fiber_rep {Ω : Type} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    {C : SubSigmaAlgebra Ω} {D : Ω → X} {i : Fin k}
    (F : DirectionalFactor sys i) (hD : MeasurePreserving D ν μ)
    (hf : PathFiber ν C D F)
    {g : Ω → ℂ} (hg : @IsBoundedMeasurable Ω C.ms g) :
    ∃ r : F.Y → ℂ, IsBoundedMeasurable r ∧
      PathRep ν μ D g (fun x => r (F.proj x)) := by
  let d := path_avg ν D g
  have hg' := path_bup C.le hg
  have hd : IsBoundedMeasurable d := path_bavg ν D hg'
  have hdrep : PathRep ν μ D g d := path_avg_rep hD hg'
  let r := path_avg μ F.proj d
  have hr : IsBoundedMeasurable r := path_bavg μ F.proj hd
  have hπ : MeasurePreserving F.proj μ (μ.map F.proj) :=
    ⟨F.measurable_proj, rfl⟩
  have hrrep : PathRep μ (μ.map F.proj) F.proj d r := path_avg_rep hπ hd
  refine ⟨r, hr, ?_⟩
  intro p hp
  let e := path_avg μ F.proj p
  have he : IsBoundedMeasurable e := path_bavg μ F.proj hp
  have herep : PathRep μ (μ.map F.proj) F.proj p e := path_avg_rep hπ hp
  calc
    (∫ ω, g ω * p (D ω) ∂ν) = ∫ ω, p (D ω) * g ω ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_comm _ _
    _ = ∫ ω, e (F.proj (D ω)) * g ω ∂ν := hf p g hp hg
    _ = ∫ ω, g ω * e (F.proj (D ω)) ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => mul_comm _ _
    _ = ∫ x, d x * e (F.proj x) ∂μ := hdrep _ (path_bcomp he F.measurable_proj)
    _ = ∫ x, r (F.proj x) * p x ∂μ := path_rep_dual hr he hrrep herep

private lemma path_transfer_of_square {a b : Fin k} (P : PathLink W a b)
    (hsq : IsRelIndepSquare (P.ν.map (fun ω => (P.A ω, P.B ω))) μ
      (pairInvFactor sys a b)) :
    PathTransfer P := by
  intro p hp
  let r := path_avg P.ν P.B (fun ω => p (P.A ω))
  have hpa := path_bcomp hp P.mpA.measurable
  have hr : IsBoundedMeasurable r := path_bavg _ _ hpa
  have hrep : PathRep P.ν μ P.B (fun ω => p (P.A ω)) r :=
    path_avg_rep P.mpB hpa
  refine ⟨r, hr, hrep, ?_⟩
  apply path_test_unique hr.integrable integrable_condExp
  intro q hq
  rw [← hrep q hq, path_ce_pair _ hp hq, ← hsq p q hp hq]
  have hm := P.mpA.measurable.prodMk P.mpB.measurable
  have hf := (path_bmul (path_bcomp hp (measurable_fst (β := X)))
    (path_bcomp hq (measurable_snd (α := X)))).1
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma path_transfer_eq {a b : Fin k} {p r : X → ℂ}
    (he : r =ᵐ[μ] μ[p | (pairInvFactor sys a b).ms]) :
    ∀ᵐ x ∂μ, r (sys.S b x) = r (sys.S a x) := by
  let e := μ[p | (pairInvFactor sys a b).ms]
  have hm : Measurable[(pairInvFactor sys a b).ms] e :=
    stronglyMeasurable_condExp.measurable
  filter_upwards [path_ae_pull (sys.measurePreserving b) he,
    path_ae_pull (sys.measurePreserving a) he] with x hb ha
  rw [hb, ha]
  have h := path_inv_point sys hm (sys.S b x)
  change e (sys.S a ((sys.S b).symm (sys.S b x))) = e (sys.S b x) at h
  rw [MeasurableEquiv.symm_apply_apply] at h
  exact h.symm

omit [StandardBorelSpace X] [Nonempty X] in
private lemma path_transfer_set {a b : Fin k} (hab : a ≠ b)
    {p r : X → ℂ} (hp : IsBoundedMeasurable p)
    (he : r =ᵐ[μ] μ[p | (pairInvFactor sys a b).ms])
    (s : Set X) (hs : MeasurableSet[(commonFactor sys).ms] s) :
    (∫ x in s, r x ∂μ) = ∫ x in s, p x ∂μ := by
  calc
    (∫ x in s, r x ∂μ) =
        ∫ x in s, μ[p | (pairInvFactor sys a b).ms] x ∂μ :=
      integral_congr_ae (ae_restrict_of_ae he)
    _ = ∫ x in s, p x ∂μ :=
      setIntegral_condExp (pairInvFactor sys a b).le hp.integrable
        (path_common_le sys a b hab _ hs)

omit [StandardBorelSpace X] [Nonempty X] in
private lemma path_transfer_preserves {a b : Fin k} {p r : X → ℂ}
    (hp : IsBoundedMeasurable p)
    (he : r =ᵐ[μ] μ[p | (pairInvFactor sys a b).ms])
    (i j : Fin k)
    (h : ∀ᵐ x ∂μ, p (sys.S i x) = p (sys.S j x)) :
    ∀ᵐ x ∂μ, r (sys.S i x) = r (sys.S j x) := by
  have hi : ∀ᵐ x ∂μ, p (ratioMap sys i j x) = p x := by
    filter_upwards [path_ae_pull (path_symm_mp _ (sys.measurePreserving j)) h]
      with x hx
    change p (sys.S i ((sys.S j).symm x)) = p x
    simpa using hx
  have hc := path_ce_commute sys a b i j hp hi
  have hr : ∀ᵐ x ∂μ, r (ratioMap sys i j x) = r x := by
    filter_upwards [path_ae_pull (path_ratio_mp sys i j) he, he, hc] with x h₁ h₂ h₃
    exact h₁.trans (h₃.trans h₂.symm)
  filter_upwards [path_ae_pull (sys.measurePreserving j) hr] with x hx
  change r (sys.S i ((sys.S j).symm (sys.S j x))) = r (sys.S j x) at hx
  simpa using hx

private lemma path_correct_edge {a b : Fin k} (P : PathLink W a b)
    (hab : a ≠ b) (hP : PathTransfer P) :
    PathCorrect P (fun i => i = a ∨ i = b) := by
  intro p hp
  obtain ⟨r, hr, hrep, he⟩ := hP p hp
  refine ⟨r, hr, hrep, ?_, path_transfer_set hab hp he⟩
  intro i hi
  rcases hi with rfl | rfl
  · exact Eventually.of_forall fun _ => rfl
  · exact path_transfer_eq he

private lemma path_correct_square {a b : Fin k} (P : PathLink W a b)
    {D : Fin k → Prop} (hP : PathCorrect P D) (hD : ∀ i, D i) :
    IsRelIndepSquare (P.ν.map (fun ω => (P.A ω, P.B ω))) μ (commonFactor sys) := by
  intro p q hp hq
  obtain ⟨r, hr, hrep, hi, hs⟩ := hP p hp
  have hinv : ∀ i j : Fin k, ∀ᵐ x ∂μ, r (ratioMap sys i j x) = r x := by
    intro i j
    have hij : ∀ᵐ x ∂μ, r (sys.S i x) = r (sys.S j x) := by
      filter_upwards [hi i (hD i), hi j (hD j)] with x h₁ h₂
      exact h₁.trans h₂.symm
    filter_upwards [path_ae_pull (path_symm_mp _ (sys.measurePreserving j)) hij]
      with x hx
    change r (sys.S i ((sys.S j).symm x)) = r x
    simpa using hx
  have he : r =ᵐ[μ] μ[p | (commonFactor sys).ms] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (commonFactor sys).le hp.integrable
      (fun s _ _ => hr.integrable.integrableOn) ?_ (path_strict_common sys hr hinv)
    exact fun s h _ => hs s h
  have hm := P.mpA.measurable.prodMk P.mpB.measurable
  have hf : Measurable (fun z : X × X => p z.1 * q z.2) :=
    (hp.1.comp measurable_fst).mul (hq.1.comp measurable_snd)
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  change (∫ ω, p (P.A ω) * q (P.B ω) ∂P.ν) = _
  rw [hrep q hq, ← path_ce_pair _ hp hq]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end Links

attribute [local instance] PathLink.ms PathLink.sb PathLink.ne PathLink.prob

section SingleEdge

variable {k : ℕ} {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    (W : ∀ i : Fin k, DirectionalFactor sys i)

private def path_base (y : Fin k → X) : ∀ i : Fin k, (W i).Y :=
  fun i => (W i).proj (y i)

omit [IsProbabilityMeasure μ] in
private lemma path_base_meas : Measurable (path_base W) := by
  apply Measurable.of_eval
  intro i
  have hi : Measurable (fun y : Fin k → X => y i) := measurable_pi_apply i
  exact (W i).measurable_proj.comp hi

private def path_side (a b : Fin k) : Finset (Fin k) :=
  (Finset.univ.erase b).erase a

private lemma path_side_left (a b : Fin k) : a ∉ path_side a b := by
  simp [path_side]

private lemma path_side_right (a b : Fin k) : b ∉ path_side a b := by
  simp [path_side]

private def path_rect (I : Finset (Fin k)) (s : Set (∀ i : Fin k, (W i).Y))
    (t : Fin k → Set X) : Set (Fin k → X) :=
  {y | path_base W y ∈ s ∧ ∀ i ∈ I, y i ∈ t i}

private def path_rects (I : Finset (Fin k)) : Set (Set (Fin k → X)) :=
  {r | ∃ (s : Set (∀ i : Fin k, (W i).Y)) (t : Fin k → Set X),
    MeasurableSet s ∧ (∀ i, MeasurableSet (t i)) ∧ r = path_rect W I s t}

omit [IsProbabilityMeasure μ] in
private lemma path_rect_meas (I : Finset (Fin k)) {r : Set (Fin k → X)}
    (hr : r ∈ path_rects W I) : MeasurableSet r := by
  obtain ⟨s, t, hs, ht, rfl⟩ := hr
  have he : path_rect W I s t =
      path_base W ⁻¹' s ∩ ⋂ i ∈ I, (fun y : Fin k → X => y i) ⁻¹' t i := by
    ext y
    simp [path_rect]
  rw [he]
  exact (hs.preimage (path_base_meas W)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (ht i).preimage (measurable_pi_apply i))

omit [IsProbabilityMeasure μ] in
private lemma path_rect_pi (I : Finset (Fin k)) : IsPiSystem (path_rects W I) := by
  rintro _ ⟨s, t, hs, ht, rfl⟩ _ ⟨u, v, hu, hv, rfl⟩ _
  refine ⟨s ∩ u, fun i => t i ∩ v i, hs.inter hu,
    fun i => (ht i).inter (hv i), ?_⟩
  ext y
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨h₁, h₃⟩, fun i hi => ⟨h₂ i hi, h₄ i hi⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨⟨h₁, fun i hi => (h₃ i hi).1⟩, ⟨h₂, fun i hi => (h₃ i hi).2⟩⟩

omit [IsProbabilityMeasure μ] in
private lemma path_rect_univ (I : Finset (Fin k)) :
    Set.univ ∈ path_rects W I := by
  refine ⟨Set.univ, fun _ => Set.univ, MeasurableSet.univ,
    fun _ => MeasurableSet.univ, ?_⟩
  ext y
  simp [path_rect]

private def path_edge_C (I : Finset (Fin k)) : SubSigmaAlgebra (Fin k → X) where
  ms := MeasurableSpace.generateFrom (path_rects W I)
  le := MeasurableSpace.generateFrom_le fun _ hr => path_rect_meas W I hr

omit [IsProbabilityMeasure μ] in
private lemma path_edge_base (I : Finset (Fin k)) (i : Fin k) :
    Measurable[(path_edge_C W I).ms, (W i).instMS]
      (fun y : Fin k → X => (W i).proj (y i)) := by
  intro s hs
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨(fun w : (∀ j : Fin k, (W j).Y) => w i) ⁻¹' s,
    fun _ => Set.univ, hs.preimage (measurable_pi_apply i),
    fun _ => MeasurableSet.univ, ?_⟩
  ext y
  simp [path_rect, path_base]

omit [IsProbabilityMeasure μ] in
private lemma path_edge_side (I : Finset (Fin k)) (i : Fin k) (hi : i ∈ I) :
    Measurable[(path_edge_C W I).ms, mX] (fun y : Fin k → X => y i) := by
  intro s hs
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨Set.univ, fun j => if j = i then s else Set.univ,
    MeasurableSet.univ, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · simpa [hji] using hs
    · simp [hji]
  · ext y
    constructor
    · intro hy
      refine ⟨Set.mem_univ _, fun j hj => ?_⟩
      by_cases hji : j = i
      · subst j
        simpa using hy
      · simp [hji]
    · intro hy
      simpa using hy.2 i hi

private def path_edge_U (sys : CommutingSystem k X μ) :
    (Fin k → X) ≃ᵐ (Fin k → X) where
  toFun y i := sys.S i (y i)
  invFun y i := (sys.S i).symm (y i)
  left_inv y := by funext i; simp
  right_inv y := by funext i; simp
  measurable_toFun := by
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun y : Fin k → X => y i) := measurable_pi_apply i
    exact (sys.S i).measurable.comp hi
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun y : Fin k → X => y i) := measurable_pi_apply i
    exact (sys.S i).symm.measurable.comp hi

omit [IsProbabilityMeasure μ] in
private lemma path_edge_inv_aux (I : Finset (Fin k))
    (V : Fin k → X ≃ᵐ X) (R : ∀ i, (W i).Y ≃ᵐ (W i).Y)
    (h : ∀ i x, (W i).proj (V i x) = R i ((W i).proj x)) :
    Measurable[(path_edge_C W I).ms, (path_edge_C W I).ms]
      (fun y : Fin k → X => fun i => V i (y i)) := by
  refine path_meas_generated (m := (path_edge_C W I).ms)
    (R := path_rects W I) ?_
  rintro _ ⟨s, t, hs, ht, rfl⟩
  apply MeasurableSpace.measurableSet_generateFrom
  let T : (∀ i, (W i).Y) → (∀ i, (W i).Y) := fun w i => R i (w i)
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun w : (∀ j, (W j).Y) => w i) :=
      measurable_pi_apply i
    exact (R i).measurable.comp hi
  refine ⟨T ⁻¹' s, fun i => V i ⁻¹' t i, hs.preimage hT,
    fun i => (ht i).preimage (V i).measurable, ?_⟩
  ext y
  have he : path_base W (fun i => V i (y i)) = T (path_base W y) := by
    funext i
    exact h i (y i)
  change (path_base W (fun i => V i (y i)) ∈ s ∧ ∀ i ∈ I, V i (y i) ∈ t i) ↔
    (T (path_base W y) ∈ s ∧ ∀ i ∈ I, V i (y i) ∈ t i)
  rw [he]

omit [IsProbabilityMeasure μ] in
private lemma path_edge_inv (I : Finset (Fin k)) (s : Set (Fin k → X))
    (hs : MeasurableSet[(path_edge_C W I).ms] s) :
    MeasurableSet[(path_edge_C W I).ms] (path_edge_U sys ⁻¹' s) ∧
    MeasurableSet[(path_edge_C W I).ms] ((path_edge_U sys).symm ⁻¹' s) := by
  constructor
  · exact path_edge_inv_aux W I sys.S (fun i => (W i).T)
      (fun i => (W i).semiconj) hs
  · refine path_edge_inv_aux W I (fun i => (sys.S i).symm)
      (fun i => (W i).T.symm) ?_ hs
    intro i x
    apply (W i).T.injective
    rw [← (W i).semiconj, MeasurableEquiv.apply_symm_apply,
      MeasurableEquiv.apply_symm_apply]

omit [IsProbabilityMeasure μ] in
private lemma path_rect_indicator (I : Finset (Fin k))
    (s : Set (∀ i, (W i).Y)) (t : Fin k → Set X) (y : Fin k → X) :
    (path_rect W I s t).indicator (fun _ => (1 : ℂ)) y =
      s.indicator (fun _ => (1 : ℂ)) (path_base W y) *
        ∏ i ∈ I, (t i).indicator (fun _ => (1 : ℂ)) (y i) := by
  classical
  by_cases hs : path_base W y ∈ s
  · by_cases ht : ∀ i ∈ I, y i ∈ t i
    · have hr : y ∈ path_rect W I s t := ⟨hs, ht⟩
      rw [Set.indicator_of_mem hr, Set.indicator_of_mem hs]
      have he : (∏ i ∈ I, (t i).indicator (fun _ => (1 : ℂ)) (y i)) = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        exact Set.indicator_of_mem (ht i hi) _
      simp [he]
    · have hr : y ∉ path_rect W I s t := fun h => ht h.2
      push Not at ht
      obtain ⟨i, hi, hni⟩ := ht
      have he : (∏ j ∈ I, (t j).indicator (fun _ => (1 : ℂ)) (y j)) = 0 :=
        Finset.prod_eq_zero hi (Set.indicator_of_notMem hni _)
      simp [hr, he]
  · have hr : y ∉ path_rect W I s t := fun h => hs h.1
    simp [hr, hs]

private lemma path_edge_product_fiber (lam : SelectedJoining sys W)
    (I : Finset (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (ha : a ∉ I) (hb : b ∉ I)
    (p : X → ℂ) (hp : IsBoundedMeasurable p)
    (t : Fin k → X → ℂ) (ht : ∀ i, IsBoundedMeasurable (t i))
    (g : (∀ i, (W i).Y) → ℂ) (hg : IsBoundedMeasurable g) :
    (∫ y, p (y a) * (g (path_base W y) * ∏ i ∈ I, t i (y i)) ∂lam.law) =
      ∫ y, (∫ x, p x ∂(W a).fiberLaw ((W a).proj (y a))) *
        (g (path_base W y) * ∏ i ∈ I, t i (y i)) ∂lam.law := by
  classical
  let t' : Fin k → X → ℂ := fun i => if i = a then p else t i
  have ht' : ∀ i, IsBoundedMeasurable (t' i) := by
    intro i
    by_cases hi : i = a
    · simpa [t', hi] using hp
    · simpa [t', hi] using ht i
  have hI : I ≠ Finset.univ := by
    intro h
    exact hb (h.symm ▸ Finset.mem_univ b)
  have hIa : insert a I ≠ Finset.univ := by
    intro h
    have h' : b ∈ insert a I := by rw [h]; exact Finset.mem_univ b
    exact hb ((Finset.mem_insert.mp h').resolve_left (Ne.symm hab))
  let e : (W a).Y → ℂ := fun w => ∫ x, p x ∂(W a).fiberLaw w
  have he : IsBoundedMeasurable e := path_bkernel (condDistrib id (W a).proj μ) hp
  let g' : (∀ i, (W i).Y) → ℂ := fun w => e (w a) * g w
  have hg' : IsBoundedMeasurable g' :=
    path_bmul (path_bcomp he (measurable_pi_apply a)) hg
  have hprod : ∀ y : Fin k → X,
      (∏ i ∈ I, t' i (y i)) = ∏ i ∈ I, t i (y i) := by
    intro y
    apply Finset.prod_congr rfl
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [t', hia]
  have hprod' : ∀ y : Fin k → X,
      (∏ i ∈ I, (∫ x, t' i x ∂(W i).fiberLaw ((W i).proj (y i)))) =
        ∏ i ∈ I, (∫ x, t i x ∂(W i).fiberLaw ((W i).proj (y i))) := by
    intro y
    apply Finset.prod_congr rfl
    intro i hi
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    simp [t', hia]
  calc
    (∫ y, p (y a) * (g (path_base W y) * ∏ i ∈ I, t i (y i)) ∂lam.law) =
        ∫ y, g (path_base W y) * ∏ i ∈ insert a I, t' i (y i) ∂lam.law := by
          apply integral_congr_ae
          filter_upwards with y
          rw [Finset.prod_insert ha, hprod]
          simp only [t', ite_true]
          ring
    _ = ∫ y, g (path_base W y) *
          ∏ i ∈ insert a I, (∫ x, t' i x ∂(W i).fiberLaw ((W i).proj (y i)))
            ∂lam.law :=
      lam.proper_subset_fiber_law _ hIa t' (fun i _ => ht' i) g hg.1 hg.2
    _ = ∫ y, g' (path_base W y) *
          ∏ i ∈ I, (∫ x, t i x ∂(W i).fiberLaw ((W i).proj (y i))) ∂lam.law := by
          apply integral_congr_ae
          filter_upwards with y
          rw [Finset.prod_insert ha, hprod']
          simp only [t', ite_true, g', e, path_base]
          ring
    _ = ∫ y, g' (path_base W y) * ∏ i ∈ I, t i (y i) ∂lam.law :=
      (lam.proper_subset_fiber_law _ hI t (fun i _ => ht i) g' hg'.1 hg'.2).symm
    _ = ∫ y, (∫ x, p x ∂(W a).fiberLaw ((W a).proj (y a))) *
          (g (path_base W y) * ∏ i ∈ I, t i (y i)) ∂lam.law := by
          apply integral_congr_ae
          filter_upwards with y
          simp only [g', e, path_base, mul_assoc]

private lemma path_edge_fiber (lam : SelectedJoining sys W)
    (I : Finset (Fin k)) (a b : Fin k) (hab : a ≠ b)
    (ha : a ∉ I) (hb : b ∉ I) :
    PathFiber lam.law (path_edge_C W I) (fun y => y a) (W a) := by
  intro p g hp hg
  let e : (W a).Y → ℂ := fun w => ∫ x, p x ∂(W a).fiberLaw w
  have he : IsBoundedMeasurable e := path_bkernel (condDistrib id (W a).proj μ) hp
  have hcoord : Measurable (fun y : Fin k → X => y a) := measurable_pi_apply a
  have hp' := path_bcomp hp hcoord
  have he' := path_bcomp he ((W a).measurable_proj.comp hcoord)
  refine path_extend_tests (path_edge_C W I) (path_rects W I) rfl
    (path_rect_pi W I) (path_rect_univ W I) hp' he' ?_ g hg
  rintro _ ⟨s, t, hs, ht, rfl⟩
  have hr : MeasurableSet (path_rect W I s t) :=
    path_rect_meas W I ⟨s, t, hs, ht, rfl⟩
  rw [← path_set_test hr, ← path_set_test hr]
  simp only [path_rect_indicator]
  exact path_edge_product_fiber W lam I a b hab ha hb p hp
    (fun i => (t i).indicator (fun _ => (1 : ℂ)))
    (fun i => path_bindicator (ht i))
    (s.indicator (fun _ => (1 : ℂ))) (path_bindicator hs)

private lemma path_single_edge (lam : SelectedJoining sys W)
    (hpair : lam.HasPairMarginals) (a b : Fin k) (hab : a ≠ b) :
    ∃ P : PathLink W a b, PathTransfer P ∧ PathSlice P lam := by
  let I := path_side a b
  let P : PathLink W a b :=
    { Ω := Fin k → X
      ν := lam.law
      U := path_edge_U sys
      A := fun y => y a
      B := fun y => y b
      C := path_edge_C W I
      inv := lam.invariant
      mpA := ⟨measurable_pi_apply a, lam.marginal a⟩
      mpB := ⟨measurable_pi_apply b, lam.marginal b⟩
      semiA := fun _ => rfl
      semiB := fun _ => rfl
      invC := path_edge_inv W I
      baseA := path_edge_base W I a
      baseB := path_edge_base W I b
      fiberA := path_edge_fiber W lam I a b hab
        (path_side_left a b) (path_side_right a b)
      fiberB := path_edge_fiber W lam I b a hab.symm
        (path_side_right a b) (path_side_left a b) }
  refine ⟨P, path_transfer_of_square P (hpair a b hab), ?_⟩
  intro t ht
  let M : (Fin k → X) → ℂ := fun y => ∏ i ∈ I, t i (y i)
  have hM : @IsBoundedMeasurable (Fin k → X) (path_edge_C W I).ms M :=
    @path_bprod (Fin k → X) (path_edge_C W I).ms (Fin k) I
      (fun i y => t i (y i)) (fun i hi =>
        @path_bcomp (Fin k → X) X (path_edge_C W I).ms mX
          (t i) (fun y => y i) (ht i) (path_edge_side W I i hi))
  refine ⟨M, hM, ?_⟩
  intro q _
  change (∫ y, (t a (y a) * M y) * q (y b) ∂lam.law) = _
  apply integral_congr_ae
  filter_upwards with y
  have ha : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩
  have he : t a (y a) * M y = path_omit b t y :=
    Finset.mul_prod_erase _ (fun i => t i (y i)) ha
  rw [he]

end SingleEdge

section Gluing

variable {α β X : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace X] [StandardBorelSpace α] [Nonempty α]
    [StandardBorelSpace β] [Nonempty β]

private def PathGlueLaw (ν : Measure α) (η : Measure β) (μ : Measure X)
    (B : α → X) (A : β → X) (ρ : Measure (α × β)) : Prop :=
  (∀ (p : α → ℂ) (q : β → ℂ) (r : X → ℂ),
    IsBoundedMeasurable p → IsBoundedMeasurable q → IsBoundedMeasurable r →
    PathRep ν μ B p r →
    (∫ z, p z.1 * q z.2 ∂ρ) = ∫ y, r (A y) * q y ∂η) ∧
  (∀ (p : α → ℂ) (q : β → ℂ) (s : X → ℂ),
    IsBoundedMeasurable p → IsBoundedMeasurable q → IsBoundedMeasurable s →
    PathRep η μ A q s →
    (∫ z, p z.1 * q z.2 ∂ρ) = ∫ x, p x * s (B x) ∂ν)

private lemma path_glue_law {ν : Measure α} [IsProbabilityMeasure ν]
    {η : Measure β} [IsProbabilityMeasure η]
    {μ : Measure X} {B : α → X} {A : β → X}
    (hB : MeasurePreserving B ν μ) (hA : MeasurePreserving A η μ) :
    ∃ ρ : Measure (α × β), IsProbabilityMeasure ρ ∧ PathGlueLaw ν η μ B A ρ := by
  let κ := (condDistrib id A η).comap B hB.measurable
  let ρ := ν ⊗ₘ κ
  have hbase : ∀ (p : α → ℂ) (q : β → ℂ),
      IsBoundedMeasurable p → IsBoundedMeasurable q →
      (∫ z, p z.1 * q z.2 ∂ρ) = ∫ x, p x * path_avg η A q (B x) ∂ν := by
    intro p q hp hq
    have hi : Integrable (fun z : α × β => p z.1 * q z.2) ρ :=
      (path_bmul (path_bcomp hp measurable_fst) (path_bcomp hq measurable_snd)).integrable
    change (∫ z, p z.1 * q z.2 ∂ν ⊗ₘ κ) = _
    rw [Measure.integral_compProd hi]
    apply integral_congr_ae
    filter_upwards with x
    rw [integral_const_mul]
    rfl
  refine ⟨ρ, inferInstance, ?_, ?_⟩
  · intro p q r hp hq hr hrep
    rw [hbase p q hp hq]
    exact path_rep_dual hr (path_bavg η A hq) hrep (path_avg_rep hA hq)
  · intro p q s hp hq hs hrep
    rw [hbase p q hp hq]
    have hr := path_bavg ν B hp
    have hpr := path_avg_rep hB hp
    exact (path_rep_dual hr (path_bavg η A hq) hpr (path_avg_rep hA hq)).trans
      (path_rep_dual hr hs hpr hrep).symm

private lemma path_measure_ext {γ : Type} [MeasurableSpace γ]
    {ν η : Measure γ} [IsProbabilityMeasure ν] [IsProbabilityMeasure η]
    (h : ∀ p : γ → ℂ, IsBoundedMeasurable p →
      (∫ x, p x ∂ν) = ∫ x, p x ∂η) :
    ν = η := by
  ext s hs
  have he := h _ (path_bindicator hs)
  rw [integral_indicator hs, integral_indicator hs] at he
  simp only [setIntegral_const] at he
  have hr : (ν s).toReal = (η s).toReal := by
    simpa [Measure.real] using congrArg Complex.re he
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν s) (measure_ne_top η s)).mp hr

private lemma path_map_prob {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {ξ : Measure E} [IsProbabilityMeasure ξ] {D : E → F}
    (hD : Measurable D) : IsProbabilityMeasure (ξ.map D) := by
  constructor
  rw [Measure.map_apply hD MeasurableSet.univ, Set.preimage_univ, measure_univ]

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma path_glue_marginals {ν : Measure α} [IsProbabilityMeasure ν]
    {η : Measure β} [IsProbabilityMeasure η]
    {μ : Measure X} {B : α → X} {A : β → X}
    (hB : MeasurePreserving B ν μ) (hA : MeasurePreserving A η μ)
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (h : PathGlueLaw ν η μ B A ρ) :
    MeasurePreserving Prod.fst ρ ν ∧ MeasurePreserving Prod.snd ρ η := by
  have hone : ∀ {γ : Type} [MeasurableSpace γ] {ξ : Measure γ} {D : γ → X},
      MeasurePreserving D ξ μ →
      PathRep ξ μ D (fun _ => 1) (fun _ => 1) := by
    intro γ _ ξ D hD q hq
    simpa using path_map_integral hD hq.1
  constructor
  · refine ⟨measurable_fst, ?_⟩
    let : IsProbabilityMeasure (ρ.map Prod.fst) :=
      path_map_prob measurable_fst
    apply path_measure_ext
    intro p hp
    rw [integral_map measurable_fst.aemeasurable hp.1.aestronglyMeasurable]
    simpa using h.2 p (fun _ => 1) (fun _ => 1) hp
      (path_bconst 1) (path_bconst 1) (hone hA)
  · refine ⟨measurable_snd, ?_⟩
    let : IsProbabilityMeasure (ρ.map Prod.snd) :=
      path_map_prob measurable_snd
    apply path_measure_ext
    intro q hq
    rw [integral_map measurable_snd.aemeasurable hq.1.aestronglyMeasurable]
    simpa using h.1 (fun _ => 1) q (fun _ => 1)
      (path_bconst 1) hq (path_bconst 1) (hone hB)

omit [StandardBorelSpace β] [Nonempty β] in
private lemma path_glue_invariant {ν : Measure α} [IsProbabilityMeasure ν]
    {η : Measure β} [IsProbabilityMeasure η]
    {μ : Measure X} {B : α → X} {A : β → X}
    (hB : MeasurePreserving B ν μ) (hA : MeasurePreserving A η μ)
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    (h : PathGlueLaw ν η μ B A ρ)
    (U : α ≃ᵐ α) (V : β ≃ᵐ β) (S : X ≃ᵐ X)
    (hU : MeasurePreserving U ν ν) (hV : MeasurePreserving V η η)
    (hS : MeasurePreserving S μ μ)
    (hu : ∀ x, B (U x) = S (B x)) (hv : ∀ y, A (V y) = S (A y)) :
    MeasurePreserving (U.prodCongr V) ρ ρ := by
  let T := U.prodCongr V
  have ht : ∀ (p : α → ℂ) (q : β → ℂ),
      IsBoundedMeasurable p → IsBoundedMeasurable q →
      (∫ z, p z.1 * q z.2 ∂ρ.map T) = ∫ z, p z.1 * q z.2 ∂ρ := by
    intro p q hp hq
    let r := path_avg ν B p
    have hr : IsBoundedMeasurable r := path_bavg ν B hp
    have hrep : PathRep ν μ B p r := path_avg_rep hB hp
    have hrot := path_rep_rotate hB.measurable hU hS hu hp hr hrep
    have hf : Measurable (fun z : α × β => p z.1 * q z.2) :=
      (hp.1.comp measurable_fst).mul (hq.1.comp measurable_snd)
    rw [integral_map T.measurable.aemeasurable hf.aestronglyMeasurable]
    change (∫ z, p (U z.1) * q (V z.2) ∂ρ) = _
    rw [h.1 _ _ _ (path_bcomp hp U.measurable) (path_bcomp hq V.measurable)
      (path_bcomp hr S.measurable) hrot, h.1 _ _ _ hp hq hr hrep]
    have hm : Measurable (fun y => r (A y) * q y) :=
      (hr.1.comp hA.measurable).mul hq.1
    simpa only [hv] using path_map_integral hV hm
  refine ⟨T.measurable, ?_⟩
  let : IsProbabilityMeasure (ρ.map T) :=
    path_map_prob T.measurable
  apply Measure.ext_prod
  intro s t hs ht'
  have he := ht _ _ (path_bindicator hs) (path_bindicator ht')
  have hind : (fun z : α × β =>
      s.indicator (fun _ => (1 : ℂ)) z.1 * t.indicator (fun _ => (1 : ℂ)) z.2) =
      (s ×ˢ t).indicator (fun _ => (1 : ℂ)) := by
    funext z
    by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ t <;>
      simp [Set.indicator, hx, hy]
  rw [hind, integral_indicator (hs.prod ht'), integral_indicator (hs.prod ht')] at he
  simp only [setIntegral_const] at he
  have hr : ((ρ.map T) (s ×ˢ t)).toReal = (ρ (s ×ˢ t)).toReal := by
    simpa [Measure.real] using congrArg Complex.re he
  exact (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (ρ.map T) _) (measure_ne_top ρ _)).mp hr

private def path_product_rects (C : SubSigmaAlgebra α) (D : SubSigmaAlgebra β) :
    Set (Set (α × β)) :=
  {r | ∃ s : Set α, ∃ t : Set β, MeasurableSet[C.ms] s ∧
    MeasurableSet[D.ms] t ∧ r = s ×ˢ t}

private def path_product_C (C : SubSigmaAlgebra α) (D : SubSigmaAlgebra β) :
    SubSigmaAlgebra (α × β) where
  ms := MeasurableSpace.generateFrom (path_product_rects C D)
  le := by
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨s, t, hs, ht, rfl⟩
    exact (C.le _ hs).prod (D.le _ ht)

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma path_product_pi (C : SubSigmaAlgebra α) (D : SubSigmaAlgebra β) :
    IsPiSystem (path_product_rects C D) := by
  rintro _ ⟨s, t, hs, ht, rfl⟩ _ ⟨u, v, hu, hv, rfl⟩ _
  refine ⟨s ∩ u, t ∩ v, hs.inter hu, ht.inter hv, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_prod]
  tauto

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma path_product_univ (C : SubSigmaAlgebra α) (D : SubSigmaAlgebra β) :
    Set.univ ∈ path_product_rects C D := by
  exact ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma path_product_fst (C : SubSigmaAlgebra α) (D : SubSigmaAlgebra β) :
    Measurable[(path_product_C C D).ms, C.ms] Prod.fst := by
  intro s hs
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨s, Set.univ, hs, MeasurableSet.univ, ?_⟩
  ext z
  simp

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma path_product_snd (C : SubSigmaAlgebra α) (D : SubSigmaAlgebra β) :
    Measurable[(path_product_C C D).ms, D.ms] Prod.snd := by
  intro t ht
  apply MeasurableSpace.measurableSet_generateFrom
  refine ⟨Set.univ, t, MeasurableSet.univ, ht, ?_⟩
  ext z
  simp

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma path_product_inv_aux (C : SubSigmaAlgebra α) (D : SubSigmaAlgebra β)
    {U : α → α} {V : β → β}
    (hU : Measurable[C.ms, C.ms] U) (hV : Measurable[D.ms, D.ms] V) :
    Measurable[(path_product_C C D).ms, (path_product_C C D).ms]
      (fun z : α × β => (U z.1, V z.2)) := by
  refine path_meas_generated (m := (path_product_C C D).ms)
    (R := path_product_rects C D) ?_
  rintro _ ⟨s, t, hs, ht, rfl⟩
  apply MeasurableSpace.measurableSet_generateFrom
  exact ⟨U ⁻¹' s, V ⁻¹' t, hU hs, hV ht, rfl⟩

omit [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β] in
private lemma path_product_extend (C : SubSigmaAlgebra α) (D : SubSigmaAlgebra β)
    {ρ : Measure (α × β)} [IsProbabilityMeasure ρ]
    {p q : α × β → ℂ} (hp : IsBoundedMeasurable p) (hq : IsBoundedMeasurable q)
    (h : ∀ (g : α → ℂ) (l : β → ℂ),
      @IsBoundedMeasurable α C.ms g → @IsBoundedMeasurable β D.ms l →
      (∫ z, p z * (g z.1 * l z.2) ∂ρ) =
        ∫ z, q z * (g z.1 * l z.2) ∂ρ) :
    ∀ g : α × β → ℂ, @IsBoundedMeasurable (α × β) (path_product_C C D).ms g →
      (∫ z, p z * g z ∂ρ) = ∫ z, q z * g z ∂ρ := by
  refine path_extend_tests _ _ rfl (path_product_pi C D)
    (path_product_univ C D) hp hq ?_
  rintro _ ⟨s, t, hs, ht, rfl⟩
  have hm := (C.le _ hs).prod (D.le _ ht)
  rw [← path_set_test hm p, ← path_set_test hm q]
  have hind : (s ×ˢ t).indicator (fun _ => (1 : ℂ)) =
      (fun z : α × β =>
        s.indicator (fun _ => (1 : ℂ)) z.1 * t.indicator (fun _ => (1 : ℂ)) z.2) := by
    funext z
    by_cases hx : z.1 ∈ s <;> by_cases hy : z.2 ∈ t <;>
      simp [Set.indicator, hx, hy]
  rw [hind]
  exact h _ _ (@path_bindicator α C.ms s hs) (@path_bindicator β D.ms t ht)

end Gluing

section Paste

variable {k : ℕ} {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}
    {a b d : Fin k}

private lemma path_paste_fiber_left (P : PathLink W a b) (Q : PathLink W b d)
    {ρ : Measure (P.Ω × Q.Ω)} [IsProbabilityMeasure ρ]
    (h : PathGlueLaw P.ν Q.ν μ P.B Q.A ρ) :
    PathFiber ρ (path_product_C P.C Q.C) (fun z => P.A z.1) (W a) := by
  intro p g hp hg
  let e : (W a).Y → ℂ := fun w => ∫ x, p x ∂(W a).fiberLaw w
  have he : IsBoundedMeasurable e := path_bkernel (condDistrib id (W a).proj μ) hp
  let p₁ : P.Ω → ℂ := fun x => p (P.A x)
  let p₂ : P.Ω → ℂ := fun x => e ((W a).proj (P.A x))
  have hp₁ : IsBoundedMeasurable p₁ := path_bcomp hp P.mpA.measurable
  have hp₂ : IsBoundedMeasurable p₂ :=
    path_bcomp he ((W a).measurable_proj.comp P.mpA.measurable)
  refine path_product_extend P.C Q.C (path_bcomp hp₁ measurable_fst)
    (path_bcomp hp₂ measurable_fst) ?_ g hg
  intro u v hu hv
  obtain ⟨r, hr, hrep⟩ := path_fiber_rep (W b) Q.mpA Q.fiberA hv
  have hr' := path_bcomp hr (W b).measurable_proj
  have hu' := path_bup P.C.le hu
  have hv' := path_bup Q.C.le hv
  have hru : @IsBoundedMeasurable P.Ω P.C.ms
      (fun x => u x * r ((W b).proj (P.B x))) :=
    @path_bmul P.Ω P.C.ms _ _ hu
      (@path_bcomp P.Ω (W b).Y P.C.ms (W b).instMS _ _ hr P.baseB)
  calc
    (∫ z, p₁ z.1 * (u z.1 * v z.2) ∂ρ) =
        ∫ z, (p₁ z.1 * u z.1) * v z.2 ∂ρ := by simp only [mul_assoc]
    _ = ∫ x, (p₁ x * u x) * r ((W b).proj (P.B x)) ∂P.ν :=
      h.2 _ _ _ (path_bmul hp₁ hu') hv' hr' hrep
    _ = ∫ x, p₁ x * (u x * r ((W b).proj (P.B x))) ∂P.ν := by
      simp only [mul_assoc]
    _ = ∫ x, p₂ x * (u x * r ((W b).proj (P.B x))) ∂P.ν :=
      P.fiberA p _ hp hru
    _ = ∫ x, (p₂ x * u x) * r ((W b).proj (P.B x)) ∂P.ν := by
      simp only [mul_assoc]
    _ = ∫ z, (p₂ z.1 * u z.1) * v z.2 ∂ρ :=
      (h.2 _ _ _ (path_bmul hp₂ hu') hv' hr' hrep).symm
    _ = ∫ z, p₂ z.1 * (u z.1 * v z.2) ∂ρ := by simp only [mul_assoc]

private lemma path_paste_fiber_right (P : PathLink W a b) (Q : PathLink W b d)
    {ρ : Measure (P.Ω × Q.Ω)} [IsProbabilityMeasure ρ]
    (h : PathGlueLaw P.ν Q.ν μ P.B Q.A ρ) :
    PathFiber ρ (path_product_C P.C Q.C) (fun z => Q.B z.2) (W d) := by
  intro p g hp hg
  let e : (W d).Y → ℂ := fun w => ∫ x, p x ∂(W d).fiberLaw w
  have he : IsBoundedMeasurable e := path_bkernel (condDistrib id (W d).proj μ) hp
  let p₁ : Q.Ω → ℂ := fun y => p (Q.B y)
  let p₂ : Q.Ω → ℂ := fun y => e ((W d).proj (Q.B y))
  have hp₁ : IsBoundedMeasurable p₁ := path_bcomp hp Q.mpB.measurable
  have hp₂ : IsBoundedMeasurable p₂ :=
    path_bcomp he ((W d).measurable_proj.comp Q.mpB.measurable)
  refine path_product_extend P.C Q.C (path_bcomp hp₁ measurable_snd)
    (path_bcomp hp₂ measurable_snd) ?_ g hg
  intro u v hu hv
  obtain ⟨r, hr, hrep⟩ := path_fiber_rep (W b) P.mpB P.fiberB hu
  have hr' := path_bcomp hr (W b).measurable_proj
  have hu' := path_bup P.C.le hu
  have hv' := path_bup Q.C.le hv
  have hrv : @IsBoundedMeasurable Q.Ω Q.C.ms
      (fun y => r ((W b).proj (Q.A y)) * v y) :=
    @path_bmul Q.Ω Q.C.ms _ _
      (@path_bcomp Q.Ω (W b).Y Q.C.ms (W b).instMS _ _ hr Q.baseA) hv
  calc
    (∫ z, p₁ z.2 * (u z.1 * v z.2) ∂ρ) =
        ∫ z, u z.1 * (p₁ z.2 * v z.2) ∂ρ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun _ => mul_left_comm _ _ _
    _ = ∫ y, r ((W b).proj (Q.A y)) * (p₁ y * v y) ∂Q.ν :=
      h.1 _ _ _ hu' (path_bmul hp₁ hv') hr' hrep
    _ = ∫ y, p₁ y * (r ((W b).proj (Q.A y)) * v y) ∂Q.ν := by
          apply integral_congr_ae
          exact Eventually.of_forall fun _ => mul_left_comm _ _ _
    _ = ∫ y, p₂ y * (r ((W b).proj (Q.A y)) * v y) ∂Q.ν :=
      Q.fiberB p _ hp hrv
    _ = ∫ y, r ((W b).proj (Q.A y)) * (p₂ y * v y) ∂Q.ν := by
          apply integral_congr_ae
          exact Eventually.of_forall fun _ => mul_left_comm _ _ _
    _ = ∫ z, u z.1 * (p₂ z.2 * v z.2) ∂ρ :=
      (h.1 _ _ _ hu' (path_bmul hp₂ hv') hr' hrep).symm
    _ = ∫ z, p₂ z.2 * (u z.1 * v z.2) ∂ρ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun _ => mul_left_comm _ _ _

private def PathPasted (P : PathLink W a b) (Q : PathLink W b d)
    (R : PathLink W a d) (l : R.Ω → P.Ω) (r : R.Ω → Q.Ω) : Prop :=
  Measurable[R.C.ms, P.C.ms] l ∧
  Measurable[R.C.ms, Q.C.ms] r ∧
  (∀ z, R.A z = P.A (l z)) ∧
  (∀ z, R.B z = Q.B (r z)) ∧
  ∀ (p : P.Ω → ℂ) (q : Q.Ω → ℂ) (s : X → ℂ),
    IsBoundedMeasurable p → IsBoundedMeasurable q → IsBoundedMeasurable s →
    PathRep P.ν μ P.B p s →
    (∫ z, p (l z) * q (r z) ∂R.ν) = ∫ y, s (Q.A y) * q y ∂Q.ν

private lemma path_paste (P : PathLink W a b) (Q : PathLink W b d) :
    ∃ (R : PathLink W a d) (l : R.Ω → P.Ω) (r : R.Ω → Q.Ω),
      PathPasted P Q R l r := by
  obtain ⟨ρ, hρ, hglue⟩ := path_glue_law P.mpB Q.mpA
  let : IsProbabilityMeasure ρ := hρ
  obtain ⟨hfst, hsnd⟩ := path_glue_marginals P.mpB Q.mpA hglue
  have hinv := path_glue_invariant P.mpB Q.mpA hglue P.U Q.U (sys.S b)
    P.inv Q.inv (sys.measurePreserving b) P.semiB Q.semiA
  have hleft : Measurable[P.C.ms, P.C.ms] P.U :=
    fun _ hs => (P.invC _ hs).1
  have hleft' : Measurable[P.C.ms, P.C.ms] P.U.symm :=
    fun _ hs => (P.invC _ hs).2
  have hright : Measurable[Q.C.ms, Q.C.ms] Q.U :=
    fun _ hs => (Q.invC _ hs).1
  have hright' : Measurable[Q.C.ms, Q.C.ms] Q.U.symm :=
    fun _ hs => (Q.invC _ hs).2
  let R : PathLink W a d :=
    { Ω := P.Ω × Q.Ω
      ν := ρ
      U := P.U.prodCongr Q.U
      A := fun z => P.A z.1
      B := fun z => Q.B z.2
      C := path_product_C P.C Q.C
      inv := hinv
      mpA := P.mpA.comp hfst
      mpB := Q.mpB.comp hsnd
      semiA := fun z => P.semiA z.1
      semiB := fun z => Q.semiB z.2
      invC := fun _ hs =>
        ⟨path_product_inv_aux P.C Q.C hleft hright hs,
          path_product_inv_aux P.C Q.C hleft' hright' hs⟩
      baseA := P.baseA.comp (path_product_fst P.C Q.C)
      baseB := Q.baseB.comp (path_product_snd P.C Q.C)
      fiberA := path_paste_fiber_left P Q hglue
      fiberB := path_paste_fiber_right P Q hglue }
  exact ⟨R, Prod.fst, Prod.snd, path_product_fst P.C Q.C,
    path_product_snd P.C Q.C, fun _ => rfl, fun _ => rfl, hglue.1⟩

private lemma path_paste_correct {P : PathLink W a b} {Q : PathLink W b d}
    {R : PathLink W a d} {l : R.Ω → P.Ω} {r : R.Ω → Q.Ω}
    (hglue : PathPasted P Q R l r)
    {D : Fin k → Prop} (hP : PathCorrect P D)
    (hb : D b) (hbd : b ≠ d) (hQ : PathTransfer Q) :
    PathCorrect R (fun i => D i ∨ i = d) := by
  obtain ⟨_, _, hA, hB, hglue⟩ := hglue
  intro p hp
  obtain ⟨s, hs, hsrep, hsi, hss⟩ := hP p hp
  obtain ⟨t, ht, htrep, hte⟩ := hQ s hs
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · intro q hq
    simp only [hA, hB]
    exact (hglue _ _ _ (path_bcomp hp P.mpA.measurable)
      (path_bcomp hq Q.mpB.measurable) hs hsrep).trans (htrep q hq)
  · intro i hi
    rcases hi with hi | rfl
    · exact path_transfer_preserves hs hte i a (hsi i hi)
    · have h₁ := path_transfer_eq hte
      have h₂ := path_transfer_preserves hs hte b a (hsi b hb)
      filter_upwards [h₁, h₂] with x hx hy
      exact hx.trans hy
  · intro s' hs'
    exact (path_transfer_set hbd hs hte s' hs').trans (hss s' hs')

end Paste

section Nonvanishing

variable {k : ℕ} {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}
    {a b d : Fin k}

omit [StandardBorelSpace X] [Nonempty X] in
private lemma path_norm_nonzero {p q : X → ℂ}
    (hp : IsBoundedMeasurable p)
    (hn : (∫ x, p x * q x ∂μ) ≠ 0) :
    (∫ x, p x * starRingEnd ℂ (p x) ∂μ) ≠ 0 := by
  intro hz
  have hi : Integrable (fun x => ‖p x‖ ^ 2) μ := by
    simpa only [norm_mul, Complex.norm_conj, pow_two] using
      ((path_bmul hp (path_bconj hp)).integrable (μ := μ)).norm
  have he : (∫ x, ‖p x‖ ^ 2 ∂μ) = 0 := by
    have hc : (∫ x, ((‖p x‖ ^ 2 : ℝ) : ℂ) ∂μ) = 0 := by
      convert hz using 1
      apply integral_congr_ae
      filter_upwards with x
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal] at hc
    exact_mod_cast hc
  have ha : ∀ᵐ x ∂μ, ‖p x‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp he
  apply hn
  calc
    (∫ x, p x * q x ∂μ) = ∫ _ : X, (0 : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ha] with x hx
      have hpx : p x = 0 := by simpa using hx
      simp [hpx]
    _ = 0 := by simp

private lemma path_conj_correlation {lam : SelectedJoining sys W}
    {t : Fin k → X → ℂ} {s : X → ℂ}
    (hs : IsBoundedMeasurable s)
    (ht : ∀ i, IsBoundedMeasurable (t i))
    (hrep : PathRep lam.law μ (fun y => y b) (path_omit b t) s)
    (hn : (∫ y : Fin k → X, ∏ i : Fin k, t i (y i) ∂lam.law) ≠ 0) :
    (∫ y, s (y b) * starRingEnd ℂ (path_omit b t y) ∂lam.law) ≠ 0 := by
  have hn' : (∫ x, s x * t b x ∂μ) ≠ 0 := by
    rw [← hrep _ (ht b)]
    simpa only [path_omit_mul] using hn
  have hpos := path_norm_nonzero hs hn'
  have he := hrep _ (path_bconj hs)
  intro hz
  have hz' : (∫ y, path_omit b t y * starRingEnd ℂ (s (y b)) ∂lam.law) = 0 := by
    calc
      (∫ y, path_omit b t y * starRingEnd ℂ (s (y b)) ∂lam.law) =
          ∫ y, starRingEnd ℂ (s (y b) * starRingEnd ℂ (path_omit b t y)) ∂lam.law := by
            apply integral_congr_ae
            filter_upwards with y
            simp [map_mul, mul_comm]
      _ = starRingEnd ℂ
          (∫ y, s (y b) * starRingEnd ℂ (path_omit b t y) ∂lam.law) := by
            exact integral_conj
      _ = 0 := by rw [hz, map_zero]
  exact hpos (he.symm.trans hz')

private lemma path_hot_edge (lam : SelectedJoining sys W)
    (P : PathLink W a b) (hP : PathSlice P lam)
    (f : Fin k → X → ℂ) (hf : ∀ i, IsBoundedMeasurable (f i))
    (hnz : (∫ y : Fin k → X, ∏ i : Fin k, f i (y i) ∂lam.law) ≠ 0) :
    PathHot P lam (f a) := by
  obtain ⟨M, hM, he⟩ := hP f hf
  exact ⟨M, f, hM, hf, he, hnz⟩

private lemma path_paste_hot {P : PathLink W a b} {Q : PathLink W b d}
    {R : PathLink W a d} {l : R.Ω → P.Ω} {r : R.Ω → Q.Ω}
    {lam : SelectedJoining sys W} {u : X → ℂ}
    (hglue : PathPasted P Q R l r)
    (hu : IsBoundedMeasurable u)
    (hP : PathHot P lam u) (hQ : PathSlice Q lam) :
    PathHot R lam u := by
  classical
  obtain ⟨hl, hr, hA, hB, hglue⟩ := hglue
  obtain ⟨M, t, hM, ht, htest, hn⟩ := hP
  let p : P.Ω → ℂ := fun x => u (P.A x) * M x
  have hp : IsBoundedMeasurable p :=
    path_bmul (path_bcomp hu P.mpA.measurable) (path_bup P.C.le hM)
  let s := path_avg P.ν P.B p
  have hs : IsBoundedMeasurable s := path_bavg P.ν P.B hp
  have hrep : PathRep P.ν μ P.B p s := path_avg_rep P.mpB hp
  have hsingle : PathRep lam.law μ (fun y => y b) (path_omit b t) s := by
    intro q hq
    exact (htest q hq).symm.trans (hrep q hq)
  let t' : Fin k → X → ℂ :=
    fun i => if i = b then s else fun x => starRingEnd ℂ (t i x)
  have ht' : ∀ i, IsBoundedMeasurable (t' i) := by
    intro i
    by_cases hi : i = b
    · simpa [t', hi] using hs
    · simpa [t', hi] using path_bconj (ht i)
  have htb : t' b = s := by simp [t']
  have homit : ∀ y, path_omit b t' y = starRingEnd ℂ (path_omit b t y) := by
    intro y
    unfold path_omit
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hib := (Finset.mem_erase.mp hi).1
    simp [t', hib]
  have hn' : (∫ y : Fin k → X, ∏ i : Fin k, t' i (y i) ∂lam.law) ≠ 0 := by
    have hne := path_conj_correlation hs ht hsingle hn
    have he : (∫ y : Fin k → X, ∏ i : Fin k, t' i (y i) ∂lam.law) =
        ∫ y, s (y b) * starRingEnd ℂ (path_omit b t y) ∂lam.law := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← path_omit_mul b t' y, homit, htb, mul_comm]
    rw [he]
    exact hne
  obtain ⟨N, hN, hslice⟩ := hQ t' ht'
  let K : R.Ω → ℂ := fun z => M (l z) * N (r z)
  have hK : @IsBoundedMeasurable R.Ω R.C.ms K :=
    @path_bmul R.Ω R.C.ms _ _
      (@path_bcomp R.Ω P.Ω R.C.ms P.C.ms _ _ hM hl)
      (@path_bcomp R.Ω Q.Ω R.C.ms Q.C.ms _ _ hN hr)
  refine ⟨K, t', hK, ht', ?_, hn'⟩
  intro q hq
  let v : Q.Ω → ℂ := fun y => N y * q (Q.B y)
  have hv : IsBoundedMeasurable v :=
    path_bmul (path_bup Q.C.le hN) (path_bcomp hq Q.mpB.measurable)
  calc
    (∫ z, (u (R.A z) * K z) * q (R.B z) ∂R.ν) =
        ∫ z, p (l z) * v (r z) ∂R.ν := by
          simp only [hA, hB, K, p, v, mul_assoc]
    _ = ∫ y, s (Q.A y) * v y ∂Q.ν := hglue p v s hp hv hs hrep
    _ = ∫ y, (t' b (Q.A y) * N y) * q (Q.B y) ∂Q.ν := by
          simp only [htb, v, mul_assoc]
    _ = ∫ y, path_omit d t' y * q (y d) ∂lam.law := hslice q hq

private lemma path_hot_finish {P : PathLink W a b}
    {lam : SelectedJoining sys W} {u : X → ℂ}
    (hP : PathHot P lam u) :
    ∃ L : P.Ω → ℂ,
      Measurable[P.C.ms ⊔ MeasurableSpace.comap P.B mX] L ∧
      (∃ C : ℝ, ∀ ω, ‖L ω‖ ≤ C) ∧
      (∫ ω, u (P.A ω) * L ω ∂P.ν) ≠ 0 := by
  obtain ⟨M, t, hM, ht, htest, hn⟩ := hP
  let m := P.C.ms ⊔ MeasurableSpace.comap P.B mX
  have hM' : @IsBoundedMeasurable P.Ω m M := path_bup le_sup_left hM
  have hB : Measurable[m, mX] P.B := by
    intro s hs
    exact (show MeasurableSpace.comap P.B mX ≤ m from le_sup_right) _
      ⟨s, hs, rfl⟩
  have ht' : @IsBoundedMeasurable P.Ω m (fun ω => t b (P.B ω)) :=
    @path_bcomp P.Ω X m mX _ _ (ht b) hB
  let L : P.Ω → ℂ := fun ω => M ω * t b (P.B ω)
  have hL : @IsBoundedMeasurable P.Ω m L :=
    @path_bmul P.Ω m _ _ hM' ht'
  refine ⟨L, hL.1, hL.2, ?_⟩
  have he := htest (t b) (ht b)
  simp only [path_omit_mul] at he
  intro hz
  apply hn
  rw [← he]
  simpa only [L, mul_assoc] using hz

end Nonvanishing

section PathInduction

variable {k : ℕ} {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {μ : Measure X} [IsProbabilityMeasure μ]
    {sys : CommutingSystem k X μ}
    {W : ∀ i : Fin k, DirectionalFactor sys i}

private lemma path_induction (hk : 3 ≤ k)
    (lam : SelectedJoining sys W) (hpair : lam.HasPairMarginals)
    (f : Fin k → X → ℂ) (hf : ∀ i, IsBoundedMeasurable (f i))
    (hnz : (∫ y : Fin k → X, ∏ i : Fin k, f i (y i) ∂lam.law) ≠ 0)
    (c : Fin k ≃ Fin k) (n : ℕ) (hn : n + 1 < k) :
    ∃ P : PathLink W (c ⟨0, by omega⟩) (c ⟨n + 1, hn⟩),
      PathCorrect P (fun i => (c.symm i).val ≤ n + 1) ∧
      PathHot P lam (f (c ⟨0, by omega⟩)) := by
  induction n with
  | zero =>
      let a := c ⟨0, by omega⟩
      let b := c ⟨1, by omega⟩
      have hab : a ≠ b := by
        intro he
        have h := c.injective he
        have h' := congrArg Fin.val h
        change (0 : ℕ) = 1 at h'
        omega
      obtain ⟨P, htransfer, hslice⟩ := path_single_edge W lam hpair a b hab
      refine ⟨P, ?_, path_hot_edge lam P hslice f hf hnz⟩
      have hcorrect := path_correct_edge P hab htransfer
      intro p hp
      obtain ⟨r, hr, hrep, hi, hs⟩ := hcorrect p hp
      refine ⟨r, hr, hrep, ?_, hs⟩
      intro i hii
      apply hi i
      have hcases : (c.symm i).val = 0 ∨ (c.symm i).val = 1 := by omega
      rcases hcases with h | h
      · left
        change i = c _
        rw [← c.apply_symm_apply i]
        exact congrArg c (Fin.ext h)
      · right
        change i = c _
        rw [← c.apply_symm_apply i]
        exact congrArg c (Fin.ext h)
  | succ n ih =>
      have hn' : n + 1 < k := by omega
      obtain ⟨P, hP, hhot⟩ := ih hn'
      let b := c ⟨n + 1, hn'⟩
      let d := c ⟨n.succ + 1, hn⟩
      have hbd : b ≠ d := by
        intro he
        have h := congrArg Fin.val (c.injective he)
        change n + 1 = n.succ + 1 at h
        omega
      obtain ⟨Q, hQ, hslice⟩ := path_single_edge W lam hpair b d hbd
      obtain ⟨R, l, r, hglue⟩ := path_paste P Q
      have hb : (c.symm b).val ≤ n + 1 := by simp [b]
      have hcorrect := path_paste_correct hglue hP hb hbd hQ
      refine ⟨R, ?_, path_paste_hot hglue (hf _) hhot hslice⟩
      intro p hp
      obtain ⟨s, hs, hrep, hi, hset⟩ := hcorrect p hp
      refine ⟨s, hs, hrep, ?_, hset⟩
      intro i hii
      apply hi i
      by_cases h : (c.symm i).val ≤ n + 1
      · exact Or.inl h
      · right
        have he : (c.symm i).val = n.succ + 1 := by omega
        change i = c _
        rw [← c.apply_symm_apply i]
        exact congrArg c (Fin.ext he)

end PathInduction

/-- **Lemma 6 (`lem:path`, §5)**:
Path coupling of `k - 1` copies of a selected joining `lam` with pair marginals (2)
along an arbitrary ordering `c : Fin k ≃ Fin k` of all `k` colors. -/
theorem lemma_6_path_coupling
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (hpair : lam.HasPairMarginals)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (hnz : (∫ y : Fin k → X, ∏ i : Fin k, f i (y i) ∂lam.law) ≠ 0)
    (c : Fin k ≃ Fin k) :
    let c0 : Fin k := c ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk⟩
    let clast : Fin k :=
      c ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk) Nat.one_pos⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
      (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (U : Ω ≃ᵐ Ω) (A B : Ω → X) (mC : SubSigmaAlgebra Ω) (L : Ω → ℂ),
      MeasurePreserving U ν ν ∧
      Measurable A ∧ Measurable B ∧
      (∀ ω : Ω, A (U ω) = sys.S c0 (A ω)) ∧
      (∀ ω : Ω, B (U ω) = sys.S clast (B ω)) ∧
      ν.map A = μ ∧ ν.map B = μ ∧
      (∀ s : Set Ω, MeasurableSet[mC.ms] s →
        MeasurableSet[mC.ms] (U ⁻¹' s) ∧ MeasurableSet[mC.ms] (U.symm ⁻¹' s)) ∧
      MeasurableSpace.comap ((W c0).proj ∘ A) (W c0).instMS ≤ mC.ms ∧
      MeasurableSpace.comap ((W clast).proj ∘ B) (W clast).instMS ≤ mC.ms ∧
      IsRelIndepSquare (ν.map (fun ω => (A ω, B ω))) μ (commonFactor sys) ∧
      (∀ (h : X → ℂ) (g : Ω → ℂ), IsBoundedMeasurable h →
        Measurable[mC.ms] g → (∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) →
        (∫ ω, h (A ω) * g ω ∂ν) =
          ∫ ω, (∫ x, h x ∂((W c0).fiberLaw ((W c0).proj (A ω)))) * g ω ∂ν) ∧
      (∀ (h : X → ℂ) (g : Ω → ℂ), IsBoundedMeasurable h →
        Measurable[mC.ms] g → (∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) →
        (∫ ω, h (B ω) * g ω ∂ν) =
          ∫ ω, (∫ x, h x ∂((W clast).fiberLaw ((W clast).proj (B ω)))) * g ω ∂ν) ∧
      Measurable[mC.ms ⊔ MeasurableSpace.comap B mX] L ∧
      (∃ C : ℝ, ∀ ω : Ω, ‖L ω‖ ≤ C) ∧
      (∫ ω : Ω, f c0 (A ω) * L ω ∂ν) ≠ 0 := by
  let c0 : Fin k := c ⟨0, by omega⟩
  let clast : Fin k := c ⟨k - 1, by omega⟩
  have hn : k - 2 + 1 < k := by omega
  have hpath := path_induction hk lam hpair f hf hnz c (k - 2) hn
  have hlast : c ⟨k - 2 + 1, hn⟩ = clast := by
    apply congrArg c
    apply Fin.ext
    change k - 2 + 1 = k - 1
    omega
  rw [hlast] at hpath
  obtain ⟨P, hcorrect, hhot⟩ := hpath
  have hall : ∀ i : Fin k, (c.symm i).val ≤ k - 2 + 1 := by
    intro i
    have hi := (c.symm i).isLt
    omega
  have hsq := path_correct_square P hcorrect hall
  obtain ⟨L, hLm, hLb, hLn⟩ := path_hot_finish hhot
  refine ⟨P.Ω, P.ms, P.sb, P.ne, P.ν, P.prob, P.U, P.A, P.B, P.C, L,
    P.inv, P.mpA.measurable, P.mpB.measurable, P.semiA, P.semiB,
    P.mpA.map_eq, P.mpB.map_eq, P.invC, P.baseA.comap_le, P.baseB.comap_le,
    hsq, ?_, ?_, hLm, hLb, hLn⟩
  · intro h g hh hg hgb
    exact P.fiberA h g hh ⟨hg, hgb⟩
  · intro h g hh hg hgb
    exact P.fiberB h g hh ⟨hg, hgb⟩

end SpectralErgodicAverages
