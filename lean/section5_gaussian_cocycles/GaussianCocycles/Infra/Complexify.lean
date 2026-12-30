-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Complexification of a real Hilbert space

Defines `Complexify H` as a type copy of `WithLp 2 (H × H)` equipped with the complex scalar
multiplication `(a + b i) • (x, y) = (a • x - b • y, a • y + b • x)` and Hermitian inner product
`⟪(x₁, y₁), (x₂, y₂)⟫_ℂ = (⟪x₁, x₂⟫ + ⟪y₁, y₂⟫) + i (⟪x₁, y₂⟫ - ⟪y₁, x₂⟫)`.
-/

@[expose] public section

namespace GaussianCocycles

open Complex

/-- The complexification `H ⊗_ℝ ℂ` of a real Hilbert space `H`, represented as a type copy of
`WithLp 2 (H × H)` so `NormedAddCommGroup`, `CompleteSpace`, and `SeparableSpace` are inherited. -/
def Complexify (H : Type*) : Type _ := WithLp 2 (H × H)

namespace Complexify

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable instance : NormedAddCommGroup (Complexify H) :=
  inferInstanceAs (NormedAddCommGroup (WithLp 2 (H × H)))

noncomputable instance : NormedSpace ℝ (Complexify H) :=
  inferInstanceAs (NormedSpace ℝ (WithLp 2 (H × H)))

instance [CompleteSpace H] : CompleteSpace (Complexify H) :=
  inferInstanceAs (CompleteSpace (WithLp 2 (H × H)))

instance [TopologicalSpace.SeparableSpace H] : TopologicalSpace.SeparableSpace (Complexify H) :=
  inferInstanceAs (TopologicalSpace.SeparableSpace (WithLp 2 (H × H)))

/-- Real part of `u : Complexify H`. -/
def re (u : Complexify H) : H := (WithLp.ofLp u).1

/-- Imaginary part of `u : Complexify H`. -/
def im (u : Complexify H) : H := (WithLp.ofLp u).2

/-- Constructor `mk x y` for `Complexify H`. -/
def mk (x y : H) : Complexify H := WithLp.toLp 2 (x, y)

@[ext]
lemma ext {u v : Complexify H} (hre : u.re = v.re) (him : u.im = v.im) : u = v :=
  (WithLp.equiv 2 (H × H)).injective (Prod.ext hre him)

@[simp] lemma mk_re (x y : H) : (mk x y).re = x := rfl
@[simp] lemma mk_im (x y : H) : (mk x y).im = y := rfl
@[simp] lemma zero_re : (0 : Complexify H).re = 0 := rfl
@[simp] lemma zero_im : (0 : Complexify H).im = 0 := rfl
@[simp] lemma add_re (u v : Complexify H) : (u + v).re = u.re + v.re := rfl
@[simp] lemma add_im (u v : Complexify H) : (u + v).im = u.im + v.im := rfl
@[simp] lemma neg_re (u : Complexify H) : (-u).re = -u.re := rfl
@[simp] lemma neg_im (u : Complexify H) : (-u).im = -u.im := rfl
@[simp] lemma sub_re (u v : Complexify H) : (u - v).re = u.re - v.re := rfl
@[simp] lemma sub_im (u v : Complexify H) : (u - v).im = u.im - v.im := rfl
@[simp] lemma smul_real_re (r : ℝ) (u : Complexify H) : (r • u).re = r • u.re := rfl
@[simp] lemma smul_real_im (r : ℝ) (u : Complexify H) : (r • u).im = r • u.im := rfl

lemma norm_sq_eq (u : Complexify H) : ‖u‖ ^ 2 = ‖u.re‖ ^ 2 + ‖u.im‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (u : WithLp 2 (H × H))

instance : SMul ℂ (Complexify H) :=
  ⟨fun c u => mk (c.re • u.re - c.im • u.im) (c.re • u.im + c.im • u.re)⟩

@[simp] lemma smul_complex_re (c : ℂ) (u : Complexify H) :
    (c • u).re = c.re • u.re - c.im • u.im := rfl
@[simp] lemma smul_complex_im (c : ℂ) (u : Complexify H) :
    (c • u).im = c.re • u.im + c.im • u.re := rfl

instance : Module ℂ (Complexify H) where
  one_smul u := Complexify.ext (by simp) (by simp)
  mul_smul a b u := Complexify.ext
    (by
      simp only [smul_complex_re, smul_complex_im, Complex.mul_re, Complex.mul_im,
        smul_sub, smul_add, sub_smul, add_smul, mul_smul]
      abel)
    (by
      simp only [smul_complex_re, smul_complex_im, Complex.mul_re, Complex.mul_im,
        smul_sub, smul_add, sub_smul, add_smul, mul_smul]
      abel)
  smul_zero a := Complexify.ext (by simp) (by simp)
  smul_add a u v := Complexify.ext
    (by simp only [smul_complex_re, add_re, add_im, smul_add]; abel)
    (by simp only [smul_complex_im, add_re, add_im, smul_add]; abel)
  add_smul a b u := Complexify.ext
    (by simp only [smul_complex_re, add_re, Complex.add_re, Complex.add_im, add_smul]; abel)
    (by simp only [smul_complex_im, add_im, Complex.add_re, Complex.add_im, add_smul]; abel)
  zero_smul u := Complexify.ext (by simp) (by simp)

instance : IsScalarTower ℝ ℂ (Complexify H) where
  smul_assoc r c u := Complexify.ext
    (by
      have hre : (r • c).re = r * c.re := Complex.smul_re r c
      have him : (r • c).im = r * c.im := Complex.smul_im r c
      simp only [smul_complex_re, smul_real_re, hre, him, smul_sub, mul_smul])
    (by
      have hre : (r • c).re = r * c.re := Complex.smul_re r c
      have him : (r • c).im = r * c.im := Complex.smul_im r c
      simp only [smul_complex_im, smul_real_im, hre, him, smul_add, mul_smul])

/-- Complex inner product on `Complexify H` (conjugate-linear in first argument, linear in second). -/
noncomputable def innerC (u v : Complexify H) : ℂ :=
  ⟨inner ℝ u.re v.re + inner ℝ u.im v.im, inner ℝ u.re v.im - inner ℝ u.im v.re⟩

noncomputable instance : Inner ℂ (Complexify H) := ⟨innerC⟩

lemma inner_re_eq (u v : Complexify H) :
    (inner ℂ u v).re = inner ℝ u.re v.re + inner ℝ u.im v.im := rfl

lemma inner_im_eq (u v : Complexify H) :
    (inner ℂ u v).im = inner ℝ u.re v.im - inner ℝ u.im v.re := rfl

noncomputable instance : InnerProductSpace ℂ (Complexify H) where
  norm_smul_le c u := by
    apply le_of_eq
    have hsq : ‖c • u‖ ^ 2 = (‖c‖ * ‖u‖) ^ 2 := by
      rw [norm_sq_eq, mul_pow, norm_sq_eq, smul_complex_re, smul_complex_im]
      rw [norm_sub_sq_real, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
        real_inner_comm u.im u.re]
      have hc : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hc]
      ring
    exact (sq_eq_sq₀ (norm_nonneg (c • u)) (mul_nonneg (norm_nonneg c) (norm_nonneg u))).1 hsq
  norm_sq_eq_re_inner u := by
    change ‖u‖ ^ 2 = (inner ℂ u u).re
    rw [norm_sq_eq, inner_re_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  conj_inner_symm u v := by
    apply Complex.ext
    · simp [inner_re_eq, real_inner_comm]
    · simp [inner_im_eq, real_inner_comm]
  add_left u v w := by
    apply Complex.ext
    · simp [inner_re_eq, inner_add_left]; ring
    · simp [inner_im_eq, inner_add_left]; ring
  smul_left u v c := by
    apply Complex.ext
    · simp [inner_re_eq, inner_im_eq, inner_sub_left, inner_add_left, inner_smul_left]; ring
    · simp [inner_re_eq, inner_im_eq, inner_sub_left, inner_add_left, inner_smul_left]; ring

/-- Canonical real embedding `v ↦ (v, 0)` into `Complexify H`. -/
noncomputable def ofReal : H →ₗᵢ[ℝ] Complexify H where
  toFun v := mk v 0
  map_add' _ _ := Complexify.ext (by simp) (by simp)
  map_smul' _ _ := Complexify.ext (by simp) (by simp)
  norm_map' v := by
    have hsq : ‖mk v (0 : H)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq, mk_re, mk_im, norm_zero]; ring
    exact (sq_eq_sq₀ (norm_nonneg (mk v (0 : H))) (norm_nonneg v)).1 hsq

@[simp] lemma ofReal_re (v : H) : (ofReal v).re = v := rfl
@[simp] lemma ofReal_im (v : H) : (ofReal v).im = 0 := rfl

lemma inner_ofReal (v w : H) :
    inner ℂ (ofReal v) (ofReal w) = ((inner ℝ v w : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [inner_re_eq]
  · simp [inner_im_eq]

/-- Complex conjugation `(x, y) ↦ (x, -y)` on `Complexify H`. -/
def conj (u : Complexify H) : Complexify H := mk u.re (-u.im)

@[simp] lemma conj_re (u : Complexify H) : (conj u).re = u.re := rfl
@[simp] lemma conj_im (u : Complexify H) : (conj u).im = -u.im := rfl

lemma conj_ofReal (v : H) : conj (ofReal v) = ofReal v :=
  Complexify.ext rfl (by simp)

lemma conj_add (u v : Complexify H) : conj (u + v) = conj u + conj v :=
  Complexify.ext rfl (by simp only [conj_im, add_im]; abel)

lemma conj_smul (c : ℂ) (u : Complexify H) : conj (c • u) = (starRingEnd ℂ c) • conj u :=
  Complexify.ext
    (by simp only [conj_re, smul_complex_re, Complex.conj_re, Complex.conj_im, conj_im,
        neg_smul, smul_neg, neg_neg])
    (by simp only [conj_im, smul_complex_im, Complex.conj_re, Complex.conj_im, conj_re,
        neg_add, smul_neg, neg_smul])

lemma continuous_re : Continuous (re : Complexify H → H) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H H)

lemma continuous_im : Continuous (im : Complexify H → H) :=
  continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H H)

lemma continuous_conj : Continuous (conj : Complexify H → Complexify H) :=
  (WithLp.prod_continuous_toLp 2 H H).comp (continuous_re.prodMk continuous_im.neg)

lemma eq_ofReal_of_conj_eq {u : Complexify H} (h : conj u = u) : u = ofReal u.re := by
  have him : -u.im = u.im := congrArg Complexify.im h
  have h0 : u.im = 0 := by
    have h2 : u.im + u.im = 0 := by
      calc u.im + u.im = -u.im + u.im := by rw [him]
        _ = 0 := neg_add_cancel _
    have h3 : (2 : ℝ) • u.im = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.1 h3).resolve_left (by norm_num)
  exact Complexify.ext rfl h0

/-- Lift an orthogonal operator `V : H ≃ₗᵢ[ℝ] H` to a unitary operator on `Complexify H`. -/
noncomputable def liftIso (V : H ≃ₗᵢ[ℝ] H) : Complexify H ≃ₗᵢ[ℂ] Complexify H where
  toFun u := mk (V u.re) (V u.im)
  invFun u := mk (V.symm u.re) (V.symm u.im)
  left_inv u := Complexify.ext (by simp) (by simp)
  right_inv u := Complexify.ext (by simp) (by simp)
  map_add' u v := Complexify.ext (by simp) (by simp)
  map_smul' c u := Complexify.ext (by simp) (by simp)
  norm_map' u := by
    have hsq : ‖mk (V u.re) (V u.im)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq, mk_re, mk_im, V.norm_map, V.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg (mk (V u.re) (V u.im))) (norm_nonneg u)).1 hsq

@[simp] lemma liftIso_ofReal (V : H ≃ₗᵢ[ℝ] H) (v : H) :
    liftIso V (ofReal v) = ofReal (V v) :=
  Complexify.ext rfl (by simp [liftIso])

lemma liftIso_conj (V : H ≃ₗᵢ[ℝ] H) (u : Complexify H) :
    liftIso V (conj u) = conj (liftIso V u) :=
  Complexify.ext rfl (by simp [liftIso])

/-- `liftIso` as a group homomorphism `(H ≃ₗᵢ[ℝ] H) →* (Complexify H ≃ₗᵢ[ℂ] Complexify H)`. -/
noncomputable def liftIsoHom : (H ≃ₗᵢ[ℝ] H) →* (Complexify H ≃ₗᵢ[ℂ] Complexify H) where
  toFun := liftIso
  map_one' := by ext u; rfl; rfl
  map_mul' _ _ := by ext u; rfl; rfl

lemma liftIso_zpow_ofReal (V : H ≃ₗᵢ[ℝ] H) (n : ℤ) (v : H) :
    (liftIso V ^ n) (ofReal v) = ofReal ((V ^ n) v) := by
  have h : liftIso V ^ n = liftIso (V ^ n) := (liftIsoHom.map_zpow V n).symm
  rw [h, liftIso_ofReal]

omit [InnerProductSpace ℝ H] in
lemma stronglyMeasurable_mk {Z : Type*} [MeasurableSpace Z] {f g : Z → H}
    (hf : MeasureTheory.StronglyMeasurable f) (hg : MeasureTheory.StronglyMeasurable g) :
    MeasureTheory.StronglyMeasurable (fun z => mk (f z) (g z)) :=
  (WithLp.prod_continuous_toLp 2 H H).comp_stronglyMeasurable (hf.prodMk hg)

end Complexify

end GaussianCocycles
