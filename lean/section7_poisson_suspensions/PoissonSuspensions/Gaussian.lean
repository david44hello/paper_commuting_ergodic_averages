-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.PairVisits
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Regression on a common Gaussian field

Independent copies of a Gaussian field, indexed by pairs of slots as in the work of Paik and Shmalo,
replace the exponential of one field evaluated at a sum of `k` vectors.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PoissonSuspensions

/-! ### Laws with the same characteristic function -/

section Laws

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsFiniteMeasure P] [IsFiniteMeasure P']

/-- Two random vectors with the same characteristic function have the same law. -/
theorem map_eq_of_integral_exp_eq {ι : Type*} [Fintype ι] {g : Ω → ι → ℝ} {g' : Ω' → ι → ℝ}
    (hg : Measurable g) (hg' : Measurable g')
    (h : ∀ t : ι → ℝ, ∫ ω, Complex.exp (Complex.I * ((∑ i, t i * g ω i : ℝ) : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * ((∑ i, t i * g' ω i : ℝ) : ℂ)) ∂P') :
    P.map g = P'.map g' := by
  classical
  have key : ∀ (L : StrongDual ℝ (ι → ℝ)) (x : ι → ℝ), L x = ∑ i, L (Pi.single i 1) * x i := by
    intro L x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsingle : Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hsingle, map_smul, smul_eq_mul, mul_comm]
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hmeas : ∀ μ : Measure (ι → ℝ),
      AEStronglyMeasurable (fun v => Complex.exp ((L v : ℂ) * Complex.I)) μ := fun μ =>
    (by fun_prop : Continuous fun v : ι → ℝ => Complex.exp ((L v : ℂ) * Complex.I)).aestronglyMeasurable
  rw [charFunDual_apply, charFunDual_apply, integral_map hg.aemeasurable (hmeas _),
    integral_map hg'.aemeasurable (hmeas _)]
  have hexp : ∀ x : ι → ℝ, Complex.exp ((L x : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((∑ i, L (Pi.single i 1) * x i : ℝ) : ℂ)) := fun x => by
    rw [← key L x, mul_comm]
  simp only [hexp]
  exact h fun i => L (Pi.single i 1)

/-- Two random families have the same law if the values at `1` of the characteristic functions of
all their finite linear combinations agree. -/
theorem map_eq_of_forall_finset {ι : Type*} {g : Ω → ι → ℝ} {g' : Ω' → ι → ℝ}
    (hg : Measurable g) (hg' : Measurable g')
    (h : ∀ (J : Finset ι) (t : ι → ℝ),
      ∫ ω, Complex.exp (Complex.I * ((∑ n ∈ J, t n * g ω n : ℝ) : ℂ)) ∂P =
        ∫ ω, Complex.exp (Complex.I * ((∑ n ∈ J, t n * g' ω n : ℝ) : ℂ)) ∂P') :
    P.map g = P'.map g' := by
  classical
  have hfin : ∀ J : Finset ι, (P.map g).map J.restrict = (P'.map g').map J.restrict := by
    intro J
    have hJ : Measurable (J.restrict (π := fun _ => ℝ)) := J.measurable_restrict
    rw [Measure.map_map hJ hg, Measure.map_map hJ hg']
    refine map_eq_of_integral_exp_eq (hJ.comp hg) (hJ.comp hg') fun t => ?_
    have hs : ∀ y : ι → ℝ, ∑ i : J, t i * y i =
        ∑ n ∈ J, (if hn : n ∈ J then t ⟨n, hn⟩ else 0) * y n := by
      intro y
      rw [← Finset.sum_coe_sort J]
      exact Finset.sum_congr rfl fun i _ => by simp
    have hJt := h J fun n => if hn : n ∈ J then t ⟨n, hn⟩ else 0
    simp only [← hs] at hJt
    exact hJt
  exact IsProjectiveLimit.unique (P := fun J => (P.map g).map J.restrict) (fun _ => rfl)
    fun J => (hfin J).symm

end Laws

variable {Ξ H : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Linear combinations of the field -/

section Field

variable {ρ : Measure Ξ} (W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ)

theorem ae_smul_field (c : ℝ) (v : H) : (fun ξ => c * W v ξ) =ᵐ[ρ] W (c • v) := by
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (W v)] with ξ hξ
  rw [hξ]
  rfl

theorem ae_add_field {v w : H} {φ ψ : Ξ → ℝ} (h : φ =ᵐ[ρ] W v) (h' : ψ =ᵐ[ρ] W w) :
    (fun ξ => φ ξ + ψ ξ) =ᵐ[ρ] W (v + w) := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (W v) (W w), h, h'] with ξ h1 h2 h3
  rw [h1, h2, h3]
  rfl

theorem ae_sum_field {ι : Type*} (J : Finset ι) (t : ι → ℝ) (v : ι → H) :
    (fun ξ => ∑ n ∈ J, t n * W (v n) ξ) =ᵐ[ρ] W (∑ n ∈ J, t n • v n) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, map_zero]
    exact (Lp.coeFn_zero ℝ 2 ρ).symm
  | insert n J hn ih =>
    simp only [Finset.sum_insert hn]
    exact ae_add_field W (ae_smul_field W (t n) (v n)) ih

variable {W}

theorem integral_exp_field (hW : ∀ v : H, ρ.map (W v) = gaussianReal 0 (‖v‖₊ ^ 2)) {x : H}
    {φ : Ξ → ℝ} (h : φ =ᵐ[ρ] W x) :
    ∫ ξ, Complex.exp (Complex.I * (φ ξ : ℂ)) ∂ρ = Complex.exp ((-(‖x‖ ^ 2 / 2) : ℝ) : ℂ) := by
  have hchar : charFun (ρ.map (W x)) 1 = Complex.exp ((-(‖x‖ ^ 2 / 2) : ℝ) : ℂ) := by
    rw [hW, charFun_gaussianReal]
    congr 1
    push_cast
    simp
  rw [← hchar, charFun_apply_real, integral_map (Lp.stronglyMeasurable _).measurable.aemeasurable
    (by fun_prop : Continuous fun y : ℝ =>
      Complex.exp (((1 : ℝ) : ℂ) * (y : ℂ) * Complex.I)).aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [h] with ξ hξ
  rw [hξ, Complex.ofReal_one, one_mul, mul_comm]

theorem integral_exp_sum_field [IsProbabilityMeasure ρ]
    (hW : ∀ v : H, ρ.map (W v) = gaussianReal 0 (‖v‖₊ ^ 2)) {κ : Type*} [Fintype κ]
    {x : κ → H} {φ : κ → Ξ → ℝ} (h : ∀ p, φ p =ᵐ[ρ] W (x p)) :
    ∫ ξ, Complex.exp (Complex.I * ((∑ p, φ p (ξ p) : ℝ) : ℂ)) ∂(Measure.pi fun _ : κ => ρ) =
      Complex.exp ((-((∑ p, ‖x p‖ ^ 2) / 2) : ℝ) : ℂ) := by
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod fun p ξ => Complex.exp (Complex.I * (φ p ξ : ℂ)),
    Finset.prod_congr rfl fun p _ => integral_exp_field hW (h p), ← Complex.exp_sum,
    ← Complex.ofReal_sum, Finset.sum_neg_distrib, Finset.sum_div]

end Field

/-- `∑_{i,l} ‖x_i + x_l‖² = 2k ∑_i ‖x_i‖² + 2 ‖∑_i x_i‖²`. -/
theorem sum_norm_add_sq {k : ℕ} (x : Fin k → H) :
    ∑ p : Fin k × Fin k, ‖x p.1 + x p.2‖ ^ 2 =
      2 * (k * ∑ i, ‖x i‖ ^ 2) + 2 * ‖∑ i, x i‖ ^ 2 := by
  have hinner : ‖∑ i, x i‖ ^ 2 = ∑ i, ∑ l, ⟪x i, x l⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_sum _ _ _
  rw [Fintype.sum_prod_type, hinner]
  simp only [norm_add_sq_real, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Let `(ξ_{il})` be independent copies of the field `W`, one for each ordered pair of slots. If
the averages of
`a n * exp (i / √2 * ∑_{i,l} (W(u_{i,n})(ξ_{il}) + W(u_{l,n})(ξ_{il})))`
converge almost surely, where `‖u_{i,n}‖` does not depend on `n`, then so do the averages of
`a n * exp (i W(∑_i u_{i,n}))`. The two exponents have covariances
`k ∑_i ⟪u_{i,n}, u_{i,m}⟫ + ⟪∑_i u_{i,n}, ∑_i u_{i,m}⟫` and `⟪∑_i u_{i,n}, ∑_i u_{i,m}⟫`. -/
theorem ae_cesaroConverges_of_pairFields {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {W : H →ₗᵢ[ℝ] Lp ℝ 2 ρ} (hW : ∀ v : H, ρ.map (W v) = gaussianReal 0 (‖v‖₊ ^ 2))
    {k : ℕ} {a : ℕ → ℂ} (ha : ∃ C : ℝ, ∀ n, ‖a n‖ ≤ C) {u : Fin k → ℕ → H} {β : Fin k → ℝ}
    (hu : ∀ i n, ‖u i n‖ = β i)
    (h : ∀ᵐ ξ ∂(Measure.pi fun _ : Fin k × Fin k => ρ), CesaroConverges fun n =>
      a n * Complex.exp (Complex.I *
        (((Real.sqrt 2)⁻¹ * ∑ p : Fin k × Fin k, (W (u p.1 n) (ξ p) + W (u p.2 n) (ξ p)) : ℝ) :
          ℂ))) :
    ∀ᵐ ξ ∂ρ, CesaroConverges fun n =>
      a n * Complex.exp (Complex.I * ((W (∑ i, u i n) ξ : ℝ) : ℂ)) := by
  obtain ⟨C, hC⟩ := ha
  have hWm : ∀ v, Measurable (W v) := fun v => (Lp.stronglyMeasurable (W v)).measurable
  set c : ℝ := (Real.sqrt 2)⁻¹ with hc
  have hc2 : c ^ 2 = 1 / 2 := by
    rw [hc, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set d : ℝ := Real.sqrt k with hd
  have hd2 : d ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  set G : (Fin k × Fin k → Ξ) → ℕ → ℝ := fun ξ n =>
    c * ∑ p : Fin k × Fin k, (W (u p.1 n) (ξ p) + W (u p.2 n) (ξ p)) with hG
  set G' : Ξ × (Fin k → Ξ) → ℕ → ℝ := fun q n =>
    W (∑ i, u i n) q.1 + ∑ i, d * W (u i n) (q.2 i) with hG'
  have hGm : Measurable G := by
    refine measurable_pi_iff.2 fun n => (Finset.measurable_fun_sum _ fun p _ => ?_).const_mul _
    exact ((hWm _).comp (measurable_pi_apply p)).add ((hWm _).comp (measurable_pi_apply p))
  have hGm' : Measurable G' := by
    refine measurable_pi_iff.2 fun n => ((hWm _).comp measurable_fst).add
      (Finset.measurable_fun_sum _ fun i _ => ?_)
    exact ((hWm _).comp ((measurable_pi_apply i).comp measurable_snd)).const_mul _
  -- the two sequences have the same law
  have hlaw : (Measure.pi fun _ : Fin k × Fin k => ρ).map G =
      (ρ.prod (Measure.pi fun _ : Fin k => ρ)).map G' := by
    refine map_eq_of_forall_finset hGm hGm' fun J t => ?_
    have h1 : ∀ ξ, ∑ n ∈ J, t n * G ξ n = ∑ p : Fin k × Fin k,
        (∑ n ∈ J, (c * t n) * W (u p.1 n) (ξ p) + ∑ n ∈ J, (c * t n) * W (u p.2 n) (ξ p)) := by
      intro ξ
      simp only [hG, Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => by ring
    have h2 : ∀ q, ∑ n ∈ J, t n * G' q n = ∑ n ∈ J, t n * W (∑ i, u i n) q.1 +
        ∑ i, ∑ n ∈ J, (d * t n) * W (u i n) (q.2 i) := by
      intro q
      simp only [hG', mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => by ring
    have hleft : ∫ ξ, Complex.exp (Complex.I * ((∑ n ∈ J, t n * G ξ n : ℝ) : ℂ))
        ∂(Measure.pi fun _ : Fin k × Fin k => ρ) =
          Complex.exp ((-((∑ p : Fin k × Fin k, ‖∑ n ∈ J, (c * t n) • u p.1 n +
            ∑ n ∈ J, (c * t n) • u p.2 n‖ ^ 2) / 2) : ℝ) : ℂ) := by
      have hae : ∀ p : Fin k × Fin k, (fun ξ => ∑ n ∈ J, (c * t n) * W (u p.1 n) ξ +
          ∑ n ∈ J, (c * t n) * W (u p.2 n) ξ) =ᵐ[ρ]
            W (∑ n ∈ J, (c * t n) • u p.1 n + ∑ n ∈ J, (c * t n) • u p.2 n) := fun p =>
        ae_add_field W (ae_sum_field W J (fun n => c * t n) (u p.1))
          (ae_sum_field W J (fun n => c * t n) (u p.2))
      rw [← integral_exp_sum_field hW hae]
      exact integral_congr_ae (Eventually.of_forall fun ξ => by simp only [h1 ξ])
    have hone : ∫ ξ, Complex.exp (Complex.I * ((∑ n ∈ J, t n * W (∑ i, u i n) ξ : ℝ) : ℂ)) ∂ρ =
        Complex.exp ((-(‖∑ n ∈ J, t n • ∑ i, u i n‖ ^ 2 / 2) : ℝ) : ℂ) :=
      integral_exp_field hW (ae_sum_field W J t fun n => ∑ i, u i n)
    have hmany : ∫ ζ, Complex.exp (Complex.I *
        ((∑ i, ∑ n ∈ J, (d * t n) * W (u i n) (ζ i) : ℝ) : ℂ)) ∂(Measure.pi fun _ : Fin k => ρ) =
        Complex.exp ((-((∑ i, ‖∑ n ∈ J, (d * t n) • u i n‖ ^ 2) / 2) : ℝ) : ℂ) := by
      have hae : ∀ i : Fin k, (fun ξ => ∑ n ∈ J, (d * t n) * W (u i n) ξ) =ᵐ[ρ]
          W (∑ n ∈ J, (d * t n) • u i n) := fun i => ae_sum_field W J (fun n => d * t n) (u i)
      exact integral_exp_sum_field hW hae
    have hright : ∫ q, Complex.exp (Complex.I * ((∑ n ∈ J, t n * G' q n : ℝ) : ℂ))
        ∂(ρ.prod (Measure.pi fun _ : Fin k => ρ)) =
          Complex.exp ((-(‖∑ n ∈ J, t n • ∑ i, u i n‖ ^ 2 / 2) : ℝ) : ℂ) *
            Complex.exp ((-((∑ i, ‖∑ n ∈ J, (d * t n) • u i n‖ ^ 2) / 2) : ℝ) : ℂ) := by
      rw [← hone, ← hmany, ← integral_prod_mul]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      dsimp only
      rw [h2 q, Complex.ofReal_add, mul_add, Complex.exp_add]
    rw [hleft, hright, ← Complex.exp_add, ← Complex.ofReal_add]
    congr 2
    rw [sum_norm_add_sq fun i => ∑ n ∈ J, (c * t n) • u i n]
    have hscale : ∀ (e : ℝ) (i : Fin k), ∑ n ∈ J, (e * t n) • u i n = e • ∑ n ∈ J, t n • u i n := by
      intro e i
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ => mul_smul _ _ _
    have hsum : ∑ n ∈ J, t n • ∑ i, u i n = ∑ i, ∑ n ∈ J, t n • u i n := by
      simp only [Finset.smul_sum]
      exact Finset.sum_comm
    simp only [hscale, hsum, ← Finset.smul_sum, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc2,
      hd2, ← Finset.mul_sum]
    ring
  -- transport of the convergence
  have hset : MeasurableSet {y : ℕ → ℝ | CesaroConverges fun n =>
      a n * Complex.exp (Complex.I * (y n : ℂ))} := by
    refine measurableSet_cesaroConverges (u := fun (y : ℕ → ℝ) n =>
      a n * Complex.exp (Complex.I * (y n : ℂ))) fun n => ?_
    fun_prop
  have hprod : ∀ᵐ q ∂(ρ.prod (Measure.pi fun _ : Fin k => ρ)), CesaroConverges fun n =>
      a n * Complex.exp (Complex.I * (G' q n : ℂ)) := by
    refine (ae_map_iff hGm'.aemeasurable hset).1 ?_
    rw [← hlaw]
    exact (ae_map_iff hGm.aemeasurable hset).2 h
  -- integration over the additional fields
  set b : ℝ := -((∑ i, (d * β i) ^ 2) / 2) with hb
  filter_upwards [Measure.ae_ae_of_ae_prod hprod] with ξ hξ
  have hterm : ∀ n, ∫ ζ, a n * Complex.exp (Complex.I * (G' (ξ, ζ) n : ℂ))
      ∂(Measure.pi fun _ : Fin k => ρ) =
        a n * Complex.exp (Complex.I * ((W (∑ i, u i n) ξ : ℝ) : ℂ)) * Complex.exp (b : ℂ) := by
    intro n
    simp only [hG', Complex.ofReal_add, mul_add, Complex.exp_add, ← mul_assoc]
    rw [integral_const_mul, integral_exp_sum_field hW (φ := fun i ξ => d * W (u i n) ξ) fun i =>
      ae_smul_field W d (u i n)]
    simp only [norm_smul, hu, hb, mul_pow, Real.norm_eq_abs, sq_abs]
  have hconv := cesaroConverges_integral (γ := Measure.pi fun _ : Fin k => ρ)
    (u := fun ζ n => a n * Complex.exp (Complex.I * (G' (ξ, ζ) n : ℂ))) (C := C) (fun n => by
      have hm : Measurable fun ζ => G' (ξ, ζ) n :=
        (measurable_pi_apply n).comp (hGm'.comp measurable_prodMk_left)
      exact (by fun_prop : Measurable fun ζ =>
        a n * Complex.exp (Complex.I * (G' (ξ, ζ) n : ℂ))).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun ζ => by
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hC n) hξ
  simp only [hterm] at hconv
  obtain ⟨L, hL⟩ := hconv
  refine ⟨L * (Complex.exp (b : ℂ))⁻¹, (hL.mul_const _).congr fun N => ?_⟩
  simp only [average, ← Finset.sum_mul]
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

end PoissonSuspensions
