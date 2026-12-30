-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GaussianCocycles.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic

/-!
# Moving-phase averages and Cesàro-L¹ approximation

This file provides:
1. Basic algebraic identities for `eCircle` on `CircleT = AddCircle (1 : ℝ)`.
2. `singleMap_movingPhase_ae_converges`: a.e. convergence of single-map moving-phase averages
   `(1 / N) ∑_{n=1}^N e(n θ(R^n z)) F(R^n z)` deduced directly from `GXZTheorem1_1` via the
   shift-translation product `Z × (ℤ → CircleT)`.
3. `IsCesaroMovingPhaseApprox`: closure of moving-phase Cesàro-L¹ approximable sequences under
   scalar multiplication, addition, finite sums, products, powers, and composition with
   `Complex.exp` on a bounded disk (via Taylor polynomials).
4. `ae_converges_of_cesaro_approx`: transfer of a.e. convergence of averages under limiting upper
   Cesàro-L¹ approximation.
-/

@[expose] public section

namespace GaussianCocycles

open MeasureTheory Filter Topology Complex

/-! ## Basic properties of `eCircle` -/

lemma eCircle_zero : eCircle 0 = 1 := by
  simp [eCircle]

lemma eCircle_add (a b : CircleT) : eCircle (a + b) = eCircle a * eCircle b := by
  simp [eCircle, AddCircle.fourier_apply, AddCircle.toCircle_add]

lemma eCircle_neg (a : CircleT) : eCircle (-a) = (eCircle a)⁻¹ := by
  simp [eCircle, AddCircle.fourier_apply, AddCircle.toCircle_neg]

lemma eCircle_mul_neg (a : CircleT) : eCircle a * eCircle (-a) = 1 := by
  rw [← eCircle_add, add_neg_cancel, eCircle_zero]

lemma norm_eCircle (a : CircleT) : ‖eCircle a‖ = 1 := by
  simp [eCircle, AddCircle.fourier_apply]

lemma continuous_eCircle : Continuous eCircle :=
  (AddCircle.fourier (T := (1 : ℝ)) (1 : ℤ)).continuous

lemma measurable_eCircle : Measurable eCircle :=
  continuous_eCircle.measurable

lemma eCircle_zsmul_add (n : ℤ) (a b : CircleT) :
    eCircle (n • (a + b)) = eCircle (n • a) * eCircle (n • b) := by
  rw [smul_add, eCircle_add]

lemma eCircle_zsmul_zero (n : ℤ) : eCircle (n • (0 : CircleT)) = 1 := by
  rw [smul_zero, eCircle_zero]

/-! ## Single-map moving-phase convergence from `GXZTheorem1_1` -/

/-- For a commuting probability-preserving pair `S, Q` on `(X, μ)`, `GXZTheorem1_1` implies
almost-everywhere convergence of complex-valued bilinear averages for bounded measurable
`F, G : X → ℂ`. -/
theorem gxz_complex_of_bounded
    (hGXZ : GXZTheorem1_1)
    {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {S Q : X → X}
    (hS : MeasurePreserving S μ μ) (hQ : MeasurePreserving Q μ μ)
    (hcomm : ∀ x : X, S (Q x) = Q (S x))
    {F G : X → ℂ} (hF : IsBoundedMeasurable F) (hG : IsBoundedMeasurable G) :
    ∀ᵐ x ∂μ, ∃ L : ℂ,
      Tendsto (fun N : ℕ =>
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, F (S^[n] x) * G (Q^[n] x))
        atTop (𝓝 L) := by
  have hmem : ∀ (u : X → ℝ), Measurable u → (∃ C : ℝ, ∀ x, |u x| ≤ C) → MemLp u ⊤ μ := by
    intro u hu ⟨C, hC⟩
    exact memLp_top_of_bound hu.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  rcases hF with ⟨hFm, CF, hCF⟩
  rcases hG with ⟨hGm, CG, hCG⟩
  have hFr : MemLp (fun x => (F x).re) ⊤ μ :=
    hmem _ (Complex.continuous_re.measurable.comp hFm)
      ⟨CF, fun x => (Complex.abs_re_le_norm (F x)).trans (hCF x)⟩
  have hFi : MemLp (fun x => (F x).im) ⊤ μ :=
    hmem _ (Complex.continuous_im.measurable.comp hFm)
      ⟨CF, fun x => (Complex.abs_im_le_norm (F x)).trans (hCF x)⟩
  have hGr : MemLp (fun x => (G x).re) ⊤ μ :=
    hmem _ (Complex.continuous_re.measurable.comp hGm)
      ⟨CG, fun x => (Complex.abs_re_le_norm (G x)).trans (hCG x)⟩
  have hGi : MemLp (fun x => (G x).im) ⊤ μ :=
    hmem _ (Complex.continuous_im.measurable.comp hGm)
      ⟨CG, fun x => (Complex.abs_im_le_norm (G x)).trans (hCG x)⟩
  have htop : (⊤ : ENNReal)⁻¹ + (⊤ : ENNReal)⁻¹ ≤ 1 := by simp
  have h1 := hGXZ X μ S Q hS hQ hcomm ⊤ ⊤ le_top le_top htop _ _ hFr hGr
  have h2 := hGXZ X μ S Q hS hQ hcomm ⊤ ⊤ le_top le_top htop _ _ hFi hGi
  have h3 := hGXZ X μ S Q hS hQ hcomm ⊤ ⊤ le_top le_top htop _ _ hFr hGi
  have h4 := hGXZ X μ S Q hS hQ hcomm ⊤ ⊤ le_top le_top htop _ _ hFi hGr
  filter_upwards [h1, h2, h3, h4] with x ⟨L1, hL1⟩ ⟨L2, hL2⟩ ⟨L3, hL3⟩ ⟨L4, hL4⟩
  refine ⟨((L1 - L2 : ℝ) : ℂ) + Complex.I * ((L3 + L4 : ℝ) : ℂ), ?_⟩
  have hre : Tendsto (fun N : ℕ =>
      (((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F (S^[n] x)).re * (G (Q^[n] x)).re -
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F (S^[n] x)).im * (G (Q^[n] x)).im : ℝ) : ℂ))
      atTop (𝓝 ((L1 - L2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hL1.sub hL2)
  have him : Tendsto (fun N : ℕ =>
      Complex.I * (((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F (S^[n] x)).re * (G (Q^[n] x)).im +
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F (S^[n] x)).im * (G (Q^[n] x)).re : ℝ) : ℂ))
      atTop (𝓝 (Complex.I * ((L3 + L4 : ℝ) : ℂ))) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hL3.add hL4))
  refine (hre.add him).congr fun N => ?_
  push_cast
  simp only [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [mul_left_comm Complex.I ((N : ℂ)⁻¹), ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  apply Complex.ext <;> simp <;> ring

private abbrev PhaseSpace := ℤ → CircleT

private def phaseShift : PhaseSpace →+ PhaseSpace where
  toFun w j := w (j + 1)
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma measurable_phaseShift : Measurable phaseShift := by
  change Measurable (fun w : PhaseSpace => fun j : ℤ => w (j + 1))
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply (j + 1)

private def phaseOrbit {Z : Type} [MeasurableSpace Z] (R : Z ≃ᵐ Z) : ℤ → Z → Z
  | Int.ofNat n => R^[n]
  | Int.negSucc n => R.symm^[n + 1]

private lemma phaseOrbit_measurable {Z : Type} [MeasurableSpace Z]
    (R : Z ≃ᵐ Z) (j : ℤ) : Measurable (phaseOrbit R j) := by
  cases j with
  | ofNat n => exact R.measurable.iterate n
  | negSucc n => exact R.symm.measurable.iterate (n + 1)

private lemma phaseOrbit_step {Z : Type} [MeasurableSpace Z]
    (R : Z ≃ᵐ Z) (j : ℤ) (z : Z) :
    phaseOrbit R (j + 1) z = phaseOrbit R j (R z) := by
  cases j with
  | ofNat n =>
    change R^[n + 1] z = R^[n] (R z)
    exact Function.iterate_succ_apply R n z
  | negSucc n =>
    change phaseOrbit R (Int.negSucc n + 1) z = R.symm^[n + 1] (R z)
    rw [Function.iterate_succ_apply, R.symm_apply_apply]
    cases n with
    | zero =>
      rfl
    | succ n =>
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      rfl

private lemma phase_translation_preimage
    (m : Measure PhaseSpace) [Measure.IsAddLeftInvariant m]
    (a : PhaseSpace) (s : Set PhaseSpace) (hs : MeasurableSet s) :
    m ((fun w => a + w) ⁻¹' s) = m s := by
  have h : MeasurePreserving (fun w => a + w) m m :=
    measurePreserving_add_left m a
  rw [← Measure.map_apply h.measurable hs, h.map_eq]

private lemma phaseShift_preserving
    (m : Measure PhaseSpace) [IsProbabilityMeasure m] [Measure.IsAddLeftInvariant m] :
    MeasurePreserving phaseShift m m := by
  refine ⟨measurable_phaseShift, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_phaseShift hs]
  let A : Set (PhaseSpace × PhaseSpace) :=
    (fun p => p.1 + phaseShift p.2) ⁻¹' s
  have hA : MeasurableSet A :=
    (measurable_fst.add (measurable_phaseShift.comp measurable_snd)) hs
  have hleft (x : PhaseSpace) :
      m (Prod.mk x ⁻¹' A) = m (phaseShift ⁻¹' s) := by
    let a : PhaseSpace := fun j => x (j - 1)
    have ha : phaseShift a = x := by
      funext j
      change x (j + 1 - 1) = x j
      simp
    calc
      m (Prod.mk x ⁻¹' A) =
          m ((fun w => a + w) ⁻¹' (phaseShift ⁻¹' s)) := by
            apply congrArg m
            ext w
            change x + phaseShift w ∈ s ↔ phaseShift (a + w) ∈ s
            rw [map_add, ha]
      _ = m (phaseShift ⁻¹' s) :=
        phase_translation_preimage m a _ (measurable_phaseShift hs)
  have hright (w : PhaseSpace) :
      m ((fun x => (x, w)) ⁻¹' A) = m s := by
    calc
      m ((fun x => (x, w)) ⁻¹' A) =
          m ((fun x => phaseShift w + x) ⁻¹' s) := by
            apply congrArg m
            ext x
            change x + phaseShift w ∈ s ↔ phaseShift w + x ∈ s
            rw [add_comm]
      _ = m s := phase_translation_preimage m _ _ hs
  calc
    m (phaseShift ⁻¹' s) = (m.prod m) A := by
      rw [Measure.prod_apply hA]
      simp only [hleft, lintegral_const, measure_univ, mul_one]
    _ = m s := by
      rw [Measure.prod_apply_symm hA]
      simp only [hright, lintegral_const, measure_univ, mul_one]

private lemma phaseTranslation_preserving
    {Z : Type} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (m : Measure PhaseSpace) [IsProbabilityMeasure m] [Measure.IsAddLeftInvariant m]
    (t : Z → PhaseSpace) (ht : Measurable t) :
    MeasurePreserving (fun p : Z × PhaseSpace => (p.1, t p.1 + p.2))
      (ν.prod m) (ν.prod m) := by
  have hb : Measurable (fun p : Z × PhaseSpace => (p.1, t p.1 + p.2)) :=
    measurable_fst.prodMk ((ht.comp measurable_fst).add measurable_snd)
  refine ⟨hb, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hb hs, Measure.prod_apply (hb hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro z
  change m ((fun w => t z + w) ⁻¹' (Prod.mk z ⁻¹' s)) = m (Prod.mk z ⁻¹' s)
  exact phase_translation_preimage m (t z) _ ((measurable_const.prodMk measurable_id) hs)

/-- **Single-map moving-phase convergence from `GXZTheorem1_1`**:
For an invertible probability-preserving system `(Z, ν, R)`, measurable `θ : Z → ℝ/ℤ`, and
bounded measurable `F : Z → ℂ`, the moving-phase averages
`(1 / N) ∑_{n=1}^N e(n θ(R^n z)) F(R^n z)` converge `ν`-almost everywhere. -/
theorem singleMap_movingPhase_ae_converges
    (hGXZ : GXZTheorem1_1)
    {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    (θ : Z → CircleT) (hθ : Measurable θ)
    (F : Z → ℂ) (hF : IsBoundedMeasurable F) :
    ∀ᵐ z ∂ν, ∃ L : ℂ,
      Tendsto (fun N : ℕ =>
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          eCircle ((n : ℤ) • θ (R^[n] z)) * F (R^[n] z))
        atTop (𝓝 L) := by
  let m₀ : Measure PhaseSpace := Measure.addHaar
  let m : Measure PhaseSpace := (m₀ Set.univ)⁻¹ • m₀
  have hm₀ : m₀ Set.univ ≠ 0 :=
    ne_of_gt (isOpen_univ.measure_pos m₀ Set.univ_nonempty)
  have hm₀' : m₀ Set.univ ≠ ⊤ := measure_ne_top m₀ Set.univ
  letI : IsProbabilityMeasure m := by
    constructor
    change ((m₀ Set.univ)⁻¹ • m₀) Set.univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hm₀ hm₀']
  letI : Measure.IsAddLeftInvariant m := by
    unfold m m₀
    infer_instance
  let t : Z → PhaseSpace := fun z j => θ (phaseOrbit R j z)
  have ht : Measurable t := by
    unfold t
    apply measurable_pi_lambda
    intro j
    exact hθ.comp (phaseOrbit_measurable R j)
  have ht0 (z : Z) : t z 0 = θ z := by
    rfl
  have hstep (z : Z) : phaseShift (t z) = t (R z) := by
    funext j
    change θ (phaseOrbit R (j + 1) z) = θ (phaseOrbit R j (R z))
    rw [phaseOrbit_step]
  let Q : Z × PhaseSpace → Z × PhaseSpace :=
    fun p => (R p.1, phaseShift p.2)
  let B : Z × PhaseSpace → Z × PhaseSpace :=
    fun p => (p.1, t p.1 + p.2)
  let S : Z × PhaseSpace → Z × PhaseSpace := B ∘ Q
  have hQ : MeasurePreserving Q (ν.prod m) (ν.prod m) := by
    exact hR.prod (phaseShift_preserving m)
  have hB : MeasurePreserving B (ν.prod m) (ν.prod m) :=
    phaseTranslation_preserving ν m t ht
  have hS : MeasurePreserving S (ν.prod m) (ν.prod m) :=
    hB.comp hQ
  have hcomm (p : Z × PhaseSpace) : S (Q p) = Q (S p) := by
    change (R (R p.1), t (R (R p.1)) + phaseShift (phaseShift p.2)) =
      (R (R p.1), phaseShift (t (R p.1) + phaseShift p.2))
    rw [map_add, hstep]
  have hit (n : ℕ) (p : Z × PhaseSpace) :
      (S^[n] p).1 = R^[n] p.1 ∧
      (S^[n] p).2 = (n : ℤ) • t (R^[n] p.1) + (Q^[n] p).2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      change R (S^[n] p).1 = R (R^[n] p.1) ∧
        t (R (S^[n] p).1) + phaseShift (S^[n] p).2 =
          ((n + 1 : ℕ) : ℤ) • t (R (R^[n] p.1)) + phaseShift (Q^[n] p).2
      rw [ih.1, ih.2, map_add, map_zsmul, hstep, Nat.cast_succ, add_smul, one_smul]
      exact ⟨rfl, by abel⟩
  let U : Z × PhaseSpace → ℂ := fun p => F p.1 * eCircle (p.2 0)
  let V : Z × PhaseSpace → ℂ := fun p => eCircle (-(p.2 0))
  have hev : Measurable (fun p : Z × PhaseSpace => p.2 0) :=
    (measurable_pi_apply (0 : ℤ)).comp measurable_snd
  have hU : IsBoundedMeasurable U := by
    obtain ⟨C, hC⟩ := hF.2
    refine ⟨(hF.1.comp measurable_fst).mul (measurable_eCircle.comp hev), C, ?_⟩
    intro p
    change ‖F p.1 * eCircle (p.2 0)‖ ≤ C
    rw [norm_mul, norm_eCircle, mul_one]
    exact hC p.1
  have hV : IsBoundedMeasurable V := by
    refine ⟨measurable_eCircle.comp hev.neg, 1, fun p => ?_⟩
    exact (norm_eCircle _).le
  have hterm (n : ℕ) (p : Z × PhaseSpace) :
      U (S^[n] p) * V (Q^[n] p) =
        eCircle ((n : ℤ) • θ (R^[n] p.1)) * F (R^[n] p.1) := by
    change F (S^[n] p).1 * eCircle ((S^[n] p).2 0) *
      eCircle (-((Q^[n] p).2 0)) = _
    rw [(hit n p).1, (hit n p).2, Pi.add_apply, Pi.smul_apply, ht0, eCircle_add]
    calc
      _ = (eCircle ((n : ℤ) • θ (R^[n] p.1)) * F (R^[n] p.1)) *
          (eCircle ((Q^[n] p).2 0) * eCircle (-((Q^[n] p).2 0))) := by ring
      _ = _ := by rw [eCircle_mul_neg, mul_one]
  have hx := gxz_complex_of_bounded hGXZ hS hQ hcomm hU hV
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with z hz
  obtain ⟨w, L, hL⟩ := hz.exists
  refine ⟨L, hL.congr fun N => ?_⟩
  apply congrArg (fun a : ℂ => (N : ℂ)⁻¹ * a)
  exact Finset.sum_congr rfl fun n _ => hterm n (z, w)

/-! ## Moving-phase Cesàro-L¹ approximation algebra -/

/-- A single finite moving-phase sum `∑_{a < m} b_a(R^n z) e(n α_a(R^n z))` with bounded
measurable coefficients `b_a : Z → ℂ` and measurable circle frequencies `α_a : Z → ℝ/ℤ`. -/
structure FiniteMovingPhaseSum (Z : Type*) [MeasurableSpace Z] where
  len : ℕ
  coeff : Fin len → Z → ℂ
  freq : Fin len → Z → CircleT
  bounded_coeff : ∀ a : Fin len, IsBoundedMeasurable (coeff a)
  measurable_freq : ∀ a : Fin len, Measurable (freq a)

/-- Evaluation of a `FiniteMovingPhaseSum` at step `n` and base point `z`. -/
noncomputable def FiniteMovingPhaseSum.eval {Z : Type*} [MeasurableSpace Z]
    (R : Z → Z) (P : FiniteMovingPhaseSum Z) (n : ℕ) (z : Z) : ℂ :=
  ∑ a : Fin P.len, P.coeff a (R^[n] z) * eCircle ((n : ℤ) • P.freq a (R^[n] z))

/-- Limiting upper Cesàro-L¹ error between two sequences `C, D : ℕ → Z → ℂ` at base point `z`. -/
noncomputable def cesaroL1Limsup {Z : Type*} (C D : ℕ → Z → ℂ) (z : Z) : ℝ :=
  Filter.limsup
    (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ‖C n z - D n z‖)
    atTop

/-- `C : ℕ → Z → ℂ` is approximable in limiting upper Cesàro-L¹ mean `ν`-a.e. by a countable
sequence of finite moving-phase sums `P : ℕ → FiniteMovingPhaseSum Z`. -/
def IsCesaroMovingPhaseApprox {Z : Type*} [MeasurableSpace Z]
    (R : Z → Z) (ν : Measure Z) (C : ℕ → Z → ℂ) : Prop :=
  ∃ P : ℕ → FiniteMovingPhaseSum Z,
    ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
      ∀ᶠ N : ℕ in atTop,
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ‖C n z - (P m).eval R n z‖ < ε

private lemma phase_eval_bound {Z : Type*} [MeasurableSpace Z]
    (R : Z → Z) (P : FiniteMovingPhaseSum Z) :
    ∃ K : ℝ, 0 < K ∧ ∀ n z, ‖P.eval R n z‖ ≤ K := by
  choose Cs hCs using fun a : Fin P.len => (P.bounded_coeff a).2
  let K := ∑ a : Fin P.len, max (Cs a) 0
  have hK : 0 ≤ K :=
    Finset.sum_nonneg fun a _ => le_max_right _ _
  refine ⟨K + 1, by linarith, fun n z => ?_⟩
  calc
    ‖P.eval R n z‖ ≤ ∑ a : Fin P.len,
        ‖P.coeff a (R^[n] z) * eCircle ((n : ℤ) • P.freq a (R^[n] z))‖ :=
      norm_sum_le _ _
    _ ≤ K := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_mul, norm_eCircle, mul_one]
      exact (hCs a _).trans (le_max_left _ _)
    _ ≤ K + 1 := by linarith

/-- Bridge from `ℝ`-valued `Filter.limsup` convergence (for uniformly bounded sequences) to
`IsCesaroMovingPhaseApprox`. -/
theorem isCesaroMovingPhaseApprox_of_limsup_tendsto_zero {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} {C : ℕ → Z → ℂ} {P : ℕ → FiniteMovingPhaseSum Z}
    (hC_bdd : ∃ M : ℝ, ∀ n z, ‖C n z‖ ≤ M)
    (hlim : ∀ᵐ z ∂ν, Tendsto (fun m : ℕ => cesaroL1Limsup C (fun n z => (P m).eval R n z) z)
      atTop (𝓝 0)) :
    IsCesaroMovingPhaseApprox R ν C := by
  refine ⟨P, ?_⟩
  filter_upwards [hlim] with z hz ε hε
  obtain ⟨M, hM⟩ := hC_bdd
  have hlt : ∀ᶠ m in atTop, cesaroL1Limsup C (fun n z => (P m).eval R n z) z < ε :=
    hz.eventually (gt_mem_nhds hε)
  obtain ⟨m, hm⟩ := hlt.exists
  refine ⟨m, ?_⟩
  obtain ⟨K, _, hK⟩ := phase_eval_bound R (P m)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ‖C n z - (P m).eval R n z‖) := by
    refine ⟨max M 0 + max K 0, Filter.eventually_map.2 (Filter.Eventually.of_forall fun N => ?_)⟩
    by_cases hN : N = 0
    · subst hN; simp; positivity
    · have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
      have hcard : (Finset.Icc 1 N).card = N := by simp
      calc
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ‖C n z - (P m).eval R n z‖
            ≤ ((N : ℝ)⁻¹) * ∑ _n ∈ Finset.Icc 1 N, (max M 0 + max K 0) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
              exact (norm_sub_le _ _).trans
                (add_le_add ((hM n z).trans (le_max_left _ _)) ((hK n z).trans (le_max_left _ _)))
        _ = max M 0 + max K 0 := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
  exact Filter.eventually_lt_of_limsup_lt hm hbdd

/-- Constant sequences are moving-phase approximable. -/
theorem isCesaroMovingPhaseApprox_const {Z : Type*} [MeasurableSpace Z]
    (R : Z → Z) (ν : Measure Z) (c : ℂ) :
    IsCesaroMovingPhaseApprox R ν (fun _ _ => c) := by
  refine ⟨fun _ =>
    { len := 1
      coeff := fun _ _ => c
      freq := fun _ _ => 0
      bounded_coeff := fun _ => ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩
      measurable_freq := fun _ => measurable_const }, ?_⟩
  refine Filter.Eventually.of_forall fun z ε hε => ⟨0, Filter.Eventually.of_forall fun N => ?_⟩
  have hterm : ∀ n : ℕ,
      c - (∑ _a : Fin 1, c * eCircle ((n : ℤ) • (0 : CircleT))) = 0 := fun n => by
    rw [Fin.sum_univ_one, eCircle_zsmul_zero, mul_one, sub_self]
  change ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
    ‖c - ∑ _a : Fin 1, c * eCircle ((n : ℤ) • (0 : CircleT))‖ < ε
  simpa [eCircle_zero, hterm] using hε

private lemma phase_pack {Z : Type*} [MeasurableSpace Z]
    {ι : Type} [Fintype ι] (R : Z → Z)
    (b : ι → Z → ℂ) (a : ι → Z → CircleT)
    (hb : ∀ i, IsBoundedMeasurable (b i))
    (ha : ∀ i, Measurable (a i)) :
    ∃ P : FiniteMovingPhaseSum Z, ∀ n z,
      P.eval R n z = ∑ i : ι, b i (R^[n] z) * eCircle ((n : ℤ) • a i (R^[n] z)) := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨
    { len := Fintype.card ι
      coeff := fun i => b (e i)
      freq := fun i => a (e i)
      bounded_coeff := fun i => hb (e i)
      measurable_freq := fun i => ha (e i) }, ?_⟩
  intro n z
  exact Equiv.sum_comp e
    (fun i => b i (R^[n] z) * eCircle ((n : ℤ) • a i (R^[n] z)))

private lemma phase_add_repr {Z : Type*} [MeasurableSpace Z]
    (R : Z → Z) (P Q : FiniteMovingPhaseSum Z) :
    ∃ A : FiniteMovingPhaseSum Z, ∀ n z,
      A.eval R n z = P.eval R n z + Q.eval R n z := by
  obtain ⟨A, hA⟩ := phase_pack R
    (Sum.elim P.coeff Q.coeff) (Sum.elim P.freq Q.freq)
    (by
      rintro (i | j)
      · exact P.bounded_coeff i
      · exact Q.bounded_coeff j)
    (by
      rintro (i | j)
      · exact P.measurable_freq i
      · exact Q.measurable_freq j)
  refine ⟨A, fun n z => ?_⟩
  rw [hA, Fintype.sum_sum_type]
  rfl

private lemma phase_bounded_mul {Z : Type*} [MeasurableSpace Z]
    {f g : Z → ℂ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (fun z => f z * g z) := by
  obtain ⟨A, hA⟩ := hf.2
  obtain ⟨B, hB⟩ := hg.2
  refine ⟨hf.1.mul hg.1, max A 0 * max B 0, fun z => ?_⟩
  rw [norm_mul]
  exact mul_le_mul ((hA z).trans (le_max_left _ _)) ((hB z).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

private lemma phase_mul_repr {Z : Type*} [MeasurableSpace Z]
    (R : Z → Z) (P Q : FiniteMovingPhaseSum Z) :
    ∃ A : FiniteMovingPhaseSum Z, ∀ n z,
      A.eval R n z = P.eval R n z * Q.eval R n z := by
  obtain ⟨A, hA⟩ := phase_pack R
    (fun ij : Fin P.len × Fin Q.len => fun z => P.coeff ij.1 z * Q.coeff ij.2 z)
    (fun ij : Fin P.len × Fin Q.len => fun z => P.freq ij.1 z + Q.freq ij.2 z)
    (fun ij => phase_bounded_mul (P.bounded_coeff ij.1) (Q.bounded_coeff ij.2))
    (fun ij => (P.measurable_freq ij.1).add (Q.measurable_freq ij.2))
  refine ⟨A, fun n z => ?_⟩
  rw [hA, Fintype.sum_prod_type]
  unfold FiniteMovingPhaseSum.eval
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [eCircle_zsmul_add]
  ring

private lemma phase_mean_two (N : ℕ) (u v w : ℕ → ℝ) (L K : ℝ)
    (h : ∀ n, w n ≤ u n * L + v n * K) :
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, w n ≤
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n) * L +
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, v n) * K := by
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (u n * L + v n * K) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => h n) (by positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      ring

private lemma phase_approx_binary {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} {C₁ C₂ : ℕ → Z → ℂ}
    (op : ℂ → ℂ → ℂ)
    (hrepr : ∀ P Q : FiniteMovingPhaseSum Z,
      ∃ A : FiniteMovingPhaseSum Z, ∀ n z,
        A.eval R n z = op (P.eval R n z) (Q.eval R n z))
    (hbound : ∃ L : ℝ, 0 < L ∧ ∀ P : FiniteMovingPhaseSum Z,
      ∃ K : ℝ, 0 < K ∧ ∀ n z (y : ℂ),
        ‖op (C₁ n z) (C₂ n z) - op (P.eval R n z) y‖ ≤
          ‖C₁ n z - P.eval R n z‖ * L + ‖C₂ n z - y‖ * K)
    (h1 : IsCesaroMovingPhaseApprox R ν C₁)
    (h2 : IsCesaroMovingPhaseApprox R ν C₂) :
    IsCesaroMovingPhaseApprox R ν (fun n z => op (C₁ n z) (C₂ n z)) := by
  classical
  obtain ⟨P, hP⟩ := h1
  obtain ⟨Q, hQ⟩ := h2
  obtain ⟨L, hL, hLK⟩ := hbound
  choose A hA using fun i j : ℕ => hrepr (P i) (Q j)
  refine ⟨fun m => A (Nat.unpair m).1 (Nat.unpair m).2, ?_⟩
  filter_upwards [hP, hQ] with z hp hq ε hε
  obtain ⟨i, hi⟩ := hp ((ε / 2) / L) (by positivity)
  obtain ⟨K, hK, hest⟩ := hLK (P i)
  obtain ⟨j, hj⟩ := hq ((ε / 2) / K) (by positivity)
  refine ⟨Nat.pair i j, ?_⟩
  simp only [Nat.unpair_pair, hA]
  filter_upwards [hi, hj] with N hNi hNj
  have hi' := (lt_div_iff₀ hL).mp hNi
  have hj' := (lt_div_iff₀ hK).mp hNj
  have hle := phase_mean_two N
    (fun n => ‖C₁ n z - (P i).eval R n z‖)
    (fun n => ‖C₂ n z - (Q j).eval R n z‖)
    (fun n => ‖op (C₁ n z) (C₂ n z) -
      op ((P i).eval R n z) ((Q j).eval R n z)‖)
    L K (fun n => hest n z ((Q j).eval R n z))
  exact hle.trans_lt (by linarith)

/-- Closure of `IsCesaroMovingPhaseApprox` under addition (for uniformly bounded sequences). -/
theorem isCesaroMovingPhaseApprox_add {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} {C₁ C₂ : ℕ → Z → ℂ}
    (h1 : IsCesaroMovingPhaseApprox R ν C₁)
    (h2 : IsCesaroMovingPhaseApprox R ν C₂) :
    IsCesaroMovingPhaseApprox R ν (fun n z => C₁ n z + C₂ n z) := by
  refine phase_approx_binary (· + ·) (phase_add_repr R) ?_ h1 h2
  refine ⟨1, zero_lt_one, fun P => ⟨1, zero_lt_one, fun n z y => ?_⟩⟩
  rw [mul_one, mul_one, show C₁ n z + C₂ n z - (P.eval R n z + y) =
    (C₁ n z - P.eval R n z) + (C₂ n z - y) by ring]
  exact norm_add_le _ _

private lemma phase_approx_mul_right_bounded {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} {C₁ C₂ : ℕ → Z → ℂ}
    (hB2 : ∃ M₂ : ℝ, ∀ n z, ‖C₂ n z‖ ≤ M₂)
    (h1 : IsCesaroMovingPhaseApprox R ν C₁)
    (h2 : IsCesaroMovingPhaseApprox R ν C₂) :
    IsCesaroMovingPhaseApprox R ν (fun n z => C₁ n z * C₂ n z) := by
  obtain ⟨M, hM⟩ := hB2
  refine phase_approx_binary (· * ·) (phase_mul_repr R) ?_ h1 h2
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun P => ?_⟩
  obtain ⟨K, hK, hPK⟩ := phase_eval_bound R P
  refine ⟨K, hK, fun n z y => ?_⟩
  calc
    ‖C₁ n z * C₂ n z - P.eval R n z * y‖ =
        ‖(C₁ n z - P.eval R n z) * C₂ n z + (C₂ n z - y) * P.eval R n z‖ := by
          congr 1
          ring
    _ ≤ ‖(C₁ n z - P.eval R n z) * C₂ n z‖ +
        ‖(C₂ n z - y) * P.eval R n z‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, norm_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left ((hM n z).trans (le_max_left _ _)) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hPK n z) (norm_nonneg _))

/-- Closure of `IsCesaroMovingPhaseApprox` under scalar multiplication. -/
theorem isCesaroMovingPhaseApprox_const_mul {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} (c : ℂ) {C : ℕ → Z → ℂ}
    (h : IsCesaroMovingPhaseApprox R ν C) :
    IsCesaroMovingPhaseApprox R ν (fun n z => c * C n z) := by
  have he : (fun n z => c * C n z) = (fun n z => C n z * c) := by
    funext n z
    exact mul_comm _ _
  rw [he]
  exact phase_approx_mul_right_bounded
    ⟨‖c‖, fun _ _ => le_rfl⟩ h (isCesaroMovingPhaseApprox_const R ν c)

/-- Closure of `IsCesaroMovingPhaseApprox` under pointwise product when one factor is uniformly
bounded and the approximating sums of the other are uniformly bounded (or both factors are
uniformly bounded). -/
theorem isCesaroMovingPhaseApprox_mul {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} {C₁ C₂ : ℕ → Z → ℂ}
    (hB1 : ∃ M₁ : ℝ, ∀ n z, ‖C₁ n z‖ ≤ M₁)
    (hB2 : ∃ M₂ : ℝ, ∀ n z, ‖C₂ n z‖ ≤ M₂)
    (h1 : IsCesaroMovingPhaseApprox R ν C₁)
    (h2 : IsCesaroMovingPhaseApprox R ν C₂) :
    IsCesaroMovingPhaseApprox R ν (fun n z => C₁ n z * C₂ n z) := by
  exact phase_approx_mul_right_bounded hB2 h1 h2

private lemma phase_approx_pow {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} {C : ℕ → Z → ℂ}
    (hB : ∃ M : ℝ, ∀ n z, ‖C n z‖ ≤ M)
    (hC : IsCesaroMovingPhaseApprox R ν C) (r : ℕ) :
    IsCesaroMovingPhaseApprox R ν (fun n z => C n z ^ r) := by
  induction r with
  | zero =>
    simpa only [pow_zero] using isCesaroMovingPhaseApprox_const R ν 1
  | succ r ih =>
    simpa only [pow_succ] using phase_approx_mul_right_bounded hB ih hC

private noncomputable def phaseTaylor (d : ℕ) (w : ℂ) : ℂ :=
  ∑ r ∈ Finset.range d, w ^ r / (r.factorial : ℂ)

private lemma phase_approx_taylor {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} {C : ℕ → Z → ℂ}
    (hB : ∃ M : ℝ, ∀ n z, ‖C n z‖ ≤ M)
    (hC : IsCesaroMovingPhaseApprox R ν C) (d : ℕ) :
    IsCesaroMovingPhaseApprox R ν (fun n z => phaseTaylor d (C n z)) := by
  induction d with
  | zero =>
    simpa [phaseTaylor] using isCesaroMovingPhaseApprox_const R ν 0
  | succ d ih =>
    have hr := isCesaroMovingPhaseApprox_const_mul
      ((d.factorial : ℂ)⁻¹) (phase_approx_pow hB hC d)
    have he (w : ℂ) :
        phaseTaylor (d + 1) w = phaseTaylor d w + (d.factorial : ℂ)⁻¹ * w ^ d := by
      unfold phaseTaylor
      rw [Finset.sum_range_succ, div_eq_mul_inv, mul_comm (w ^ d)]
    simp only [he]
    exact isCesaroMovingPhaseApprox_add ih hr

private lemma phase_complex_exp_sum (w : ℂ) :
    HasSum (fun r : ℕ => w ^ r / (r.factorial : ℂ)) (Complex.exp w) := by
  first
  | exact Complex.hasSum_pow_div_factorial w
  | rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp w
  | rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp ℂ w
  | rw [Complex.exp_eq_tsum_div]
    exact (Complex.summable_pow_div_factorial w).hasSum

private lemma phase_real_exp_sum (M : ℝ) :
    HasSum (fun r : ℕ => M ^ r / (r.factorial : ℝ)) (Real.exp M) := by
  first
  | exact Real.hasSum_pow_div_factorial M
  | rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp M
  | rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ M
  | rw [Real.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial M).hasSum

private lemma phase_taylor_uniform (M ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, ∀ w : ℂ, ‖w‖ ≤ M → ‖Complex.exp w - phaseTaylor d w‖ < ε := by
  let q : ℕ → ℝ := fun d => ∑ r ∈ Finset.range d, M ^ r / (r.factorial : ℝ)
  have hq : Tendsto q atTop (𝓝 (Real.exp M)) :=
    (phase_real_exp_sum M).tendsto_sum_nat
  have ht : Tendsto (fun d => Real.exp M - q d) atTop
      (𝓝 (Real.exp M - Real.exp M)) :=
    tendsto_const_nhds.sub hq
  rw [sub_self] at ht
  obtain ⟨d, hd⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨d, fun w hw => ?_⟩
  let p : ℕ → ℂ := fun D => phaseTaylor D w
  have hp : Tendsto p atTop (𝓝 (Complex.exp w)) :=
    (phase_complex_exp_sum w).tendsto_sum_nat
  have hpt : Tendsto (fun D => ‖p D - p d‖) atTop
      (𝓝 ‖Complex.exp w - p d‖) :=
    (hp.sub tendsto_const_nhds).norm
  have hqt : Tendsto (fun D => q D - q d) atTop (𝓝 (Real.exp M - q d)) :=
    hq.sub tendsto_const_nhds
  have hle : ‖Complex.exp w - p d‖ ≤ Real.exp M - q d := by
    refine le_of_tendsto_of_tendsto hpt hqt ?_
    filter_upwards [eventually_ge_atTop d] with D hD
    change ‖(∑ r ∈ Finset.range D, w ^ r / (r.factorial : ℂ)) -
        (∑ r ∈ Finset.range d, w ^ r / (r.factorial : ℂ))‖ ≤
      (∑ r ∈ Finset.range D, M ^ r / (r.factorial : ℝ)) -
        (∑ r ∈ Finset.range d, M ^ r / (r.factorial : ℝ))
    have hsub : Finset.range d ⊆ Finset.range D := Finset.range_mono hD
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right,
      ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_div, norm_pow, show ‖(r.factorial : ℂ)‖ = (r.factorial : ℝ) by simp]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg w) hw r) (by positivity)
  exact hle.trans_lt hd

private lemma phase_mean_uniform_error (N : ℕ) (hN : 1 ≤ N)
    (a b c : ℕ → ℂ) (δ : ℝ) (h : ∀ n, ‖a n - b n‖ ≤ δ) :
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖a n - c n‖ ≤
      δ + (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖b n - c n‖ := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : (Finset.Icc 1 N).card = N := by simp
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (δ + ‖b n - c n‖) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
      have htri : ‖a n - c n‖ ≤ ‖a n - b n‖ + ‖b n - c n‖ := by
        simpa only [dist_eq_norm] using dist_triangle (a n) (b n) (c n)
      exact htri.trans (add_le_add_left (h n) _)
    _ = _ := by
      rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, hcard,
        nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne']

/-- Composition with `Complex.exp` on a bounded disk: if `‖C n z‖ ≤ M` uniformly and `C` is
moving-phase Cesàro-L¹ approximable, then `fun n z => Complex.exp (C n z)` is also moving-phase
Cesàro-L¹ approximable (proved by polynomial Taylor approximation of `exp`). -/
theorem isCesaroMovingPhaseApprox_exp {Z : Type*} [MeasurableSpace Z]
    {R : Z → Z} {ν : Measure Z} {C : ℕ → Z → ℂ}
    (hB : ∃ M : ℝ, ∀ n z, ‖C n z‖ ≤ M)
    (hC : IsCesaroMovingPhaseApprox R ν C) :
    IsCesaroMovingPhaseApprox R ν (fun n z => Complex.exp (C n z)) := by
  classical
  have hT := phase_approx_taylor hB hC
  unfold IsCesaroMovingPhaseApprox at hT
  choose P hP using hT
  obtain ⟨M, hM⟩ := hB
  refine ⟨fun m => P (Nat.unpair m).1 (Nat.unpair m).2, ?_⟩
  filter_upwards [ae_all_iff.2 hP] with z hz ε hε
  obtain ⟨d, hd⟩ := phase_taylor_uniform M (ε / 2) (by positivity)
  obtain ⟨j, hj⟩ := hz d (ε / 2) (by positivity)
  refine ⟨Nat.pair d j, ?_⟩
  simp only [Nat.unpair_pair]
  filter_upwards [hj, eventually_ge_atTop (1 : ℕ)] with N hNj hN
  have hle := phase_mean_uniform_error N hN
    (fun n => Complex.exp (C n z))
    (fun n => phaseTaylor d (C n z))
    (fun n => (P d j).eval R n z)
    (ε / 2) (fun n => (hd (C n z) (hM n z)).le)
  exact hle.trans_lt (by linarith)

private lemma phase_weighted_mean_dist (N : ℕ)
    (a b h : ℕ → ℂ) (K : ℝ) (hK : ∀ n, ‖h n‖ ≤ K) :
    dist ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, a n * h n)
      ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, b n * h n) ≤
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖a n - b n‖) * K := by
  have hnorm : ‖(N : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by simp
  rw [dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, hnorm]
  calc
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖a n * h n - b n * h n‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ‖a n - b n‖ * K := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hK n) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

private lemma phase_limit_of_approx (A : ℕ → ℂ) (B : ℕ → ℕ → ℂ)
    (hB : ∀ m, ∃ L : ℂ, Tendsto (B m) atTop (𝓝 L))
    (hclose : ∀ δ : ℝ, 0 < δ → ∃ m, ∀ᶠ N in atTop, dist (A N) (B m N) < δ) :
    ∃ L : ℂ, Tendsto A atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := hclose (ε / 3) (by positivity)
  obtain ⟨L, hL⟩ := hB m
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hm
  obtain ⟨N₂, hN₂⟩ :=
    Metric.cauchySeq_iff.1 hL.cauchySeq (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun i hi j hj => ?_⟩
  have hi₁ := hN₁ i ((le_max_left _ _).trans hi)
  have hj₁ := hN₁ j ((le_max_left _ _).trans hj)
  have hij := hN₂ i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
  have ht₁ := dist_triangle (A i) (B m i) (A j)
  have ht₂ := dist_triangle (B m i) (B m j) (A j)
  rw [dist_comm (B m j) (A j)] at ht₂
  linarith

/-- Transfer of almost-everywhere convergence of averages under limiting upper Cesàro-L¹
approximation when the remaining factor `H n ζ` is uniformly bounded. -/
theorem ae_converges_of_cesaro_approx {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    {μ : Measure X} {R : Z → Z} {base : X → Z} {ν : Measure Z}
    (hmp : MeasurePreserving base μ ν)
    {C : ℕ → Z → ℂ} {P : ℕ → FiniteMovingPhaseSum Z}
    (happrox : ∀ᵐ z ∂ν, ∀ ε : ℝ, 0 < ε → ∃ m : ℕ,
      ∀ᶠ N : ℕ in atTop,
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ‖C n z - (P m).eval R n z‖ < ε)
    {H : ℕ → X → ℂ} (hH : ∃ K : ℝ, ∀ n ζ, ‖H n ζ‖ ≤ K)
    (hconv : ∀ m : ℕ, ∀ᵐ ζ ∂μ, ∃ L : ℂ,
      Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        (P m).eval R n (base ζ) * H n ζ) atTop (𝓝 L)) :
    ∀ᵐ ζ ∂μ, ∃ L : ℂ,
      Tendsto (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        C n (base ζ) * H n ζ) atTop (𝓝 L) := by
  obtain ⟨K, hK⟩ := hH
  let K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hmp.quasiMeasurePreserving.ae happrox, ae_all_iff.2 hconv] with ζ hz hζ
  let A : ℕ → ℂ := fun N =>
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, C n (base ζ) * H n ζ
  let B : ℕ → ℕ → ℂ := fun m N =>
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (P m).eval R n (base ζ) * H n ζ
  refine phase_limit_of_approx A B hζ ?_
  intro δ hδ
  obtain ⟨m, hm⟩ := hz (δ / K') (by positivity)
  refine ⟨m, ?_⟩
  filter_upwards [hm] with N hN
  have hle := phase_weighted_mean_dist N
    (fun n => C n (base ζ))
    (fun n => (P m).eval R n (base ζ))
    (fun n => H n ζ) K'
    (fun n => (hK n ζ).trans (le_max_left _ _))
  exact hle.trans_lt ((lt_div_iff₀ hK').mp hN)

end GaussianCocycles
