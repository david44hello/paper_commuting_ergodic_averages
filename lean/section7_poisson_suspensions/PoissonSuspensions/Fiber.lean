-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PoissonPoints
public import PoissonSuspensions.Cut
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Families of fiber maps over a common base

`FiberSystem ν φ R c` says that the maps `(z, x) ↦ (R z, c_i(z) x)` preserve `ν × φ` fiber by fiber
and commute modulo null sets. This file constructs the systems used in the proof: relatively
independent products, marked intensity spaces and Poisson suspensions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PoissonSuspensions

variable {Z : Type*} [MeasurableSpace Z]

/-- Commuting measure-preserving fiber maps over the base map `R`. -/
structure FiberSystem {ι F : Type*} [MeasurableSpace F] (ν : Measure Z) (φ : Measure F)
    (R : Z → Z) (c : ι → Z → F → F) : Prop where
  measurable : ∀ i, Measurable (Function.uncurry (c i))
  preserves : ∀ i, ∀ᵐ z ∂ν, MeasurePreserving (c i z) φ φ
  commute : ∀ i j, ∀ᵐ p ∂(ν.prod φ), c i (R p.1) (c j p.1 p.2) = c j (R p.1) (c i p.1 p.2)

/-- The second coordinate of the `n`-th iterate of `(z, x) ↦ (R z, c_z x)`. -/
def fiberIter {F : Type*} (R : Z → Z) (c : Z → F → F) : ℕ → Z → F → F
  | 0, _, x => x
  | n + 1, z, x => fiberIter R c n (R z) (c z x)

theorem skewMap_iterate {F : Type*} (R : Z → Z) (c : Z → F → F) (n : ℕ) (z : Z) (x : F) :
    (skewMap R c)^[n] (z, x) = (R^[n] z, fiberIter R c n z x) := by
  induction n generalizing z x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (R z) (c z x)

theorem measurable_fiberIter {F : Type*} [MeasurableSpace F] {R : Z → Z} (hR : Measurable R)
    {c : Z → F → F} (hc : Measurable (Function.uncurry c)) (n : ℕ) :
    Measurable (Function.uncurry (fiberIter R c n)) := by
  induction n with
  | zero => exact measurable_snd
  | succ n ih => exact ih.comp ((hR.comp measurable_fst).prodMk hc)

variable {ν : Measure Z} [IsProbabilityMeasure ν] {R : Z → Z}

section General

variable {ι F G : Type*} [MeasurableSpace F] [MeasurableSpace G] {φ : Measure F} {ψ : Measure G}

theorem FiberSystem.measurePreserving [SFinite φ] (hR : MeasurePreserving R ν ν)
    {c : ι → Z → F → F} (h : FiberSystem ν φ R c) (i : ι) :
    MeasurePreserving (skewMap R (c i)) (ν.prod φ) (ν.prod φ) :=
  hR.skew_product (h.measurable i) ((h.preserves i).mono fun _ hz => hz.map_eq)

theorem FiberSystem.ae_commute {c : ι → Z → F → F} (h : FiberSystem ν φ R c) (i j : ι) :
    ∀ᵐ p ∂(ν.prod φ),
      skewMap R (c i) (skewMap R (c j) p) = skewMap R (c j) (skewMap R (c i) p) := by
  filter_upwards [h.commute i j] with p hp
  exact Prod.ext rfl hp

theorem FiberSystem.fiberIter_measurePreserving (hR : MeasurePreserving R ν ν)
    {c : ι → Z → F → F} (h : FiberSystem ν φ R c) (i : ι) (n : ℕ) :
    ∀ᵐ z ∂ν, MeasurePreserving (fiberIter R (c i) n z) φ φ := by
  induction n with
  | zero => exact ae_of_all _ fun _ => MeasurePreserving.id φ
  | succ n ih =>
    filter_upwards [h.preserves i, hR.quasiMeasurePreserving.ae ih] with z hz hz'
    exact hz'.comp hz

theorem IsCocycleFamily.fiberSystem {c : ι → Z → F → F}
    (h : IsCocycleFamily ν φ R c) : FiberSystem ν φ R c where
  measurable := h.measurable
  preserves := h.preserves
  commute i j := (h.commute i j).mono fun _ hp => congrArg Prod.snd hp

/-- Change of the index set. -/
theorem FiberSystem.reindex {κ : Type*} {c : ι → Z → F → F} (h : FiberSystem ν φ R c)
    (σ : κ → ι) : FiberSystem ν φ R fun j => c (σ j) where
  measurable j := h.measurable (σ j)
  preserves j := h.preserves (σ j)
  commute i j := h.commute (σ i) (σ j)

/-- Relatively independent product of two systems. -/
theorem FiberSystem.prod [IsProbabilityMeasure φ] [IsProbabilityMeasure ψ]
    {c : ι → Z → F → F} {d : ι → Z → G → G}
    (h : FiberSystem ν φ R c) (h' : FiberSystem ν ψ R d) :
    FiberSystem ν (φ.prod ψ) R fun i z (x : F × G) => (c i z x.1, d i z x.2) where
  measurable i := by
    have h1 : Measurable fun p : Z × F × G => c i p.1 p.2.1 :=
      (h.measurable i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun p : Z × F × G => d i p.1 p.2.2 :=
      (h'.measurable i).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    exact h1.prodMk h2
  preserves i := by
    filter_upwards [h.preserves i, h'.preserves i] with z hz hz'
    exact hz.prod hz'
  commute i j := by
    have p1 : MeasurePreserving (fun p : Z × F × G => (p.1, p.2.1)) (ν.prod (φ.prod ψ))
        (ν.prod φ) := (MeasurePreserving.id ν).prod measurePreserving_fst
    have p2 : MeasurePreserving (fun p : Z × F × G => (p.1, p.2.2)) (ν.prod (φ.prod ψ))
        (ν.prod ψ) := (MeasurePreserving.id ν).prod measurePreserving_snd
    filter_upwards [p1.quasiMeasurePreserving.ae (h.commute i j),
      p2.quasiMeasurePreserving.ae (h'.commute i j)] with p hp hp'
    exact Prod.ext hp hp'

theorem fiberIter_prod (c : Z → F → F) (d : Z → G → G) (n : ℕ) (z : Z) (x : F × G) :
    fiberIter R (fun z (x : F × G) => (c z x.1, d z x.2)) n z x =
      (fiberIter R c n z x.1, fiberIter R d n z x.2) := by
  induction n generalizing z x with
  | zero => rfl
  | succ n ih => exact ih (R z) _

/-- Finitely many independent copies, where the map used in the copy `α` by the index `j` is
`c (σ j α)`. -/
theorem FiberSystem.pi {κ κ' : Type*} [Fintype κ] [IsProbabilityMeasure φ] {c : ι → Z → F → F}
    (h : FiberSystem ν φ R c) (σ : κ' → κ → ι) :
    FiberSystem ν (Measure.pi fun _ : κ => φ) R
      fun j z (x : κ → F) α => c (σ j α) z (x α) where
  measurable j := by
    refine measurable_pi_iff.2 fun α => ?_
    exact (h.measurable (σ j α)).comp
      (measurable_fst.prodMk ((measurable_pi_apply α).comp measurable_snd))
  preserves j := by
    filter_upwards [ae_all_iff.2 fun α => h.preserves (σ j α)] with z hz
    exact measurePreserving_pi _ _ hz
  commute i j := by
    have key : ∀ α, ∀ᵐ p ∂(ν.prod (Measure.pi fun _ : κ => φ)),
        c (σ i α) (R p.1) (c (σ j α) p.1 (p.2 α)) = c (σ j α) (R p.1) (c (σ i α) p.1 (p.2 α)) := by
      intro α
      have p1 : MeasurePreserving (fun p : Z × (κ → F) => (p.1, p.2 α))
          (ν.prod (Measure.pi fun _ : κ => φ)) (ν.prod φ) :=
        (MeasurePreserving.id ν).prod (measurePreserving_eval (fun _ : κ => φ) α)
      exact p1.quasiMeasurePreserving.ae (h.commute (σ i α) (σ j α))
    filter_upwards [ae_all_iff.2 key] with p hp
    exact funext hp

theorem fiberIter_pi {κ : Type*} (c : κ → Z → F → F) (n : ℕ) (z : Z) (x : κ → F) :
    fiberIter R (fun z (x : κ → F) α => c α z (x α)) n z x =
      fun α => fiberIter R (c α) n z (x α) := by
  induction n generalizing z x with
  | zero => rfl
  | succ n ih => exact ih (R z) _

end General

section Marks

variable {ι κ Y C : Type*} [MeasurableSpace Y] [MeasurableSpace C] [Countable C]
  [MeasurableSingletonClass C] {lam : Measure Y} [SigmaFinite lam] (γ : Measure C)
  [IsProbabilityMeasure γ]

/-- Marks are carried by the points, and the mark selects the map. -/
theorem FiberSystem.marked {s : ι → Z → Y → Y} (h : FiberSystem ν lam R s) (σ : κ → C → ι) :
    FiberSystem ν (lam.prod γ) R fun j z (p : Y × C) => (s (σ j p.2) z p.1, p.2) where
  measurable j := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_snd)
    have h1 : Measurable fun q : (Z × Y) × C => s (σ j q.2) q.1.1 q.1.2 :=
      measurable_from_prod_countable_left fun c => h.measurable (σ j c)
    exact h1.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  preserves j := by
    filter_upwards [ae_all_iff.2 fun c : C => h.preserves (σ j c)] with z hz
    have hm : Measurable fun q : C × Y => s (σ j q.1) z q.2 :=
      measurable_from_prod_countable_right fun c => (hz c).measurable
    have h1 : MeasurePreserving (fun q : C × Y => (q.1, s (σ j q.1) z q.2)) (γ.prod lam)
        (γ.prod lam) :=
      (MeasurePreserving.id γ).skew_product (g := fun c y => s (σ j c) z y) hm
        (ae_of_all _ fun c => (hz c).map_eq)
    exact (Measure.measurePreserving_swap.comp h1).comp Measure.measurePreserving_swap
  commute i j := by
    have p1 : MeasurePreserving (fun p : Z × Y × C => (p.1, p.2.1)) (ν.prod (lam.prod γ))
        (ν.prod lam) := (MeasurePreserving.id ν).prod measurePreserving_fst
    filter_upwards [ae_all_iff.2 fun c : C =>
      p1.quasiMeasurePreserving.ae (h.commute (σ i c) (σ j c))] with p hp
    exact Prod.ext (hp p.2.2) rfl

theorem fiberIter_marked (s : ι → Z → Y → Y) (σ : C → ι) (n : ℕ) (z : Z) (p : Y × C) :
    fiberIter R (fun z (p : Y × C) => (s (σ p.2) z p.1, p.2)) n z p =
      (fiberIter R (s (σ p.2)) n z p.1, p.2) := by
  induction n generalizing z p with
  | zero => rfl
  | succ n ih => exact ih (R z) _

end Marks

section Suspension

variable {ι Y : Type*} [MeasurableSpace Y] {lam : Measure Y} [SigmaFinite lam]
  {P : Measure (Measure Y)}

/-- The configurations have almost surely no point in a null set of the product space. -/
theorem IsPoissonLaw.ae_section_eq_zero (hP : IsPoissonLaw lam P) {B : Set (Z × Y)}
    (hB : (ν.prod lam) B = 0) : ∀ᵐ q ∂(ν.prod P), q.2 {y | (q.1, y) ∈ B} = 0 := by
  have := hP.isProbabilityMeasure
  obtain ⟨B', hBB', hB', hB'0⟩ := exists_measurable_superset_of_null hB
  have hms : MeasurableSet {q : Z × Measure Y | cut lam q.2 {y | (q.1, y) ∈ B'} = 0} :=
    measurable_cut_section hB' (measurableSet_singleton 0)
  have h1 : ∀ᵐ q ∂(ν.prod P), cut lam q.2 {y | (q.1, y) ∈ B'} = 0 := by
    rw [Measure.ae_prod_iff_ae_ae hms]
    filter_upwards [Measure.measure_ae_null_of_prod_null hB'0] with z hz
    have hsec : MeasurableSet {y | (z, y) ∈ B'} := measurable_prodMk_left hB'
    have h2 : ∫⁻ ω, ω {y | (z, y) ∈ B'} ∂P = 0 := (hP.lintegral_count hsec).trans hz
    have h3 := (lintegral_eq_zero_iff (Measure.measurable_coe hsec)).1 h2
    filter_upwards [h3, hP.ae_cut_eq] with ω hω hω'
    rw [hω']; exact hω
  have h2 : ∀ᵐ q ∂(ν.prod P), cut lam q.2 = q.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq
  filter_upwards [h1, h2] with q hq hq'
  rw [hq'] at hq
  exact measure_mono_null (fun y hy => hBB' hy) hq

/-- The Poisson suspensions of a system of fiber maps form a system of fiber maps. -/
theorem FiberSystem.suspension (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P)
    {s : ι → Z → Y → Y} (h : FiberSystem ν lam R s) :
    FiberSystem ν P R fun i z ω => (cut lam ω).map (s i z) := by
  have := hP.isProbabilityMeasure
  have hmeas : ∀ i, Measurable (Function.uncurry fun z ω => (cut lam ω).map (s i z)) := by
    intro i
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hsec : ∀ z, Measurable (s i z) := fun z => (h.measurable i).of_uncurry_left
    have h1 := measurable_cut_section (lam := lam) (h.measurable i hA)
    have h2 : (fun q : Z × Measure Y => Function.uncurry (fun z ω => (cut lam ω).map (s i z)) q A) =
        fun q => cut lam q.2 {y | (q.1, y) ∈ Function.uncurry (s i) ⁻¹' A} := by
      funext q
      exact Measure.map_apply (hsec q.1) hA
    rw [h2]
    exact h1
  have hpres : ∀ i, ∀ᵐ z ∂ν, MeasurePreserving (fun ω => (cut lam ω).map (s i z)) P P := by
    intro i
    filter_upwards [h.preserves i] with z hz
    refine (hP.measurePreserving_map hP hz).congr ((hmeas i).of_uncurry_left) ?_
    filter_upwards [hP.ae_cut_eq] with ω hω
    rw [hω]
  refine ⟨hmeas, hpres, fun i j => ?_⟩
  have hsk : ∀ i, MeasurePreserving (skewMap R fun z ω => (cut lam ω).map (s i z)) (ν.prod P)
      (ν.prod P) := fun i =>
    hR.skew_product (hmeas i) ((hpres i).mono fun _ hz => hz.map_eq)
  have hcut : ∀ᵐ q ∂(ν.prod P), cut lam q.2 = q.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq
  have hsec : ∀ i z, Measurable (s i z) := fun i z => (h.measurable i).of_uncurry_left
  filter_upwards [hcut, (hsk i).quasiMeasurePreserving.ae hcut,
    (hsk j).quasiMeasurePreserving.ae hcut, hP.ae_section_eq_zero (h.commute i j)] with q h1 h2 h3 h4
  simp only [skewMap] at h2 h3
  rw [h2, h3, h1, Measure.map_map (hsec _ _) (hsec _ _), Measure.map_map (hsec _ _) (hsec _ _)]
  exact Measure.map_congr h4

/-- The iterates of the suspensions are the images under the iterated fiber maps. -/
theorem fiberIter_suspension (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P)
    {s : ι → Z → Y → Y} (h : FiberSystem ν lam R s) (i : ι) (n : ℕ) :
    ∀ᵐ q ∂(ν.prod P), fiberIter R (fun z ω => (cut lam ω).map (s i z)) n q.1 q.2 =
      q.2.map (fiberIter R (s i) n q.1) := by
  have := hP.isProbabilityMeasure
  have hcut : ∀ᵐ q ∂(ν.prod P), cut lam q.2 = q.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq
  induction n with
  | zero => exact ae_of_all _ fun q => (Measure.map_id (μ := q.2)).symm
  | succ n ih =>
    filter_upwards [hcut, ((h.suspension hR hP).measurePreserving hR i).quasiMeasurePreserving.ae ih]
      with q h1 h2
    refine Eq.trans h2 ?_
    simp only [skewMap]
    rw [h1, Measure.map_map (measurable_fiberIter hR.measurable (h.measurable i) n).of_uncurry_left
      (h.measurable i).of_uncurry_left]
    rfl

/-- Along almost every orbit the modified suspensions are the images of the configuration under the
iterated fiber maps, and all these configurations are unchanged by `cut`. -/
theorem ae_forall_iterate_suspension (hR : MeasurePreserving R ν ν) (hP : IsPoissonLaw lam P)
    {s : ι → Z → Y → Y} (h : FiberSystem ν lam R s) (i : ι) :
    ∀ᵐ q ∂(ν.prod P), ∀ n, (skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q =
        (R^[n] q.1, q.2.map (fiberIter R (s i) n q.1)) ∧
      cut lam (q.2.map (fiberIter R (s i) n q.1)) = q.2.map (fiberIter R (s i) n q.1) := by
  have := hP.isProbabilityMeasure
  have hcut : ∀ᵐ q ∂(ν.prod P), cut lam q.2 = q.2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hP.ae_cut_eq
  refine ae_all_iff.2 fun n => ?_
  filter_upwards [fiberIter_suspension hR hP h i n,
    (((h.suspension hR hP).measurePreserving hR i).iterate n).quasiMeasurePreserving.ae hcut]
    with q h1 h2
  have h3 : (skewMap R fun z ω => (cut lam ω).map (s i z))^[n] q =
      (R^[n] q.1, q.2.map (fiberIter R (s i) n q.1)) := by
    rw [show q = (q.1, q.2) from rfl, skewMap_iterate]
    exact Prod.ext rfl h1
  refine ⟨h3, ?_⟩
  rw [h3] at h2
  exact h2

/-- The iterates of the suspension as defined in the statements. -/
theorem suspension_iterate {s : Z → Y → Y} (hR : Measurable R)
    (hs : Measurable (Function.uncurry s)) (n : ℕ) (z : Z) (ω : Measure Y) :
    (PoissonSuspensions.suspension R s)^[n] (z, ω) = (R^[n] z, ω.map (fiberIter R s n z)) := by
  induction n generalizing z ω with
  | zero => exact Prod.ext rfl (Measure.map_id (μ := ω)).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine (ih (R z) (ω.map (s z))).trans (Prod.ext rfl ?_)
    exact Measure.map_map (measurable_fiberIter hR hs n).of_uncurry_left hs.of_uncurry_left

end Suspension

end PoissonSuspensions
