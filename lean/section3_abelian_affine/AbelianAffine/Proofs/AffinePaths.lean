-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import AbelianAffine.Proofs.Weyl
public import AbelianAffine.Proofs.Recurrence
public import AbelianAffine.Proofs.CompactAbelianTools
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.PSeries

/-!
# Affine Paths, Recurrence Groups, Transport, Quotient Labels, and Transient Pieces (§3.1–3.2)

Develops the algebraic and measurable framework for the induction on recurrence order `k`:
* `AffineChar G`: continuous affine circle-valued functions `χ(x) * c` on `G`, with
  `AddCommGroup` structure and pullback automorphisms `AffineChar.pullback`.
* `InRecurrenceStep` and `InRecurrence`: recurrence groups `R_j(y; b)` and `R_j(y)`.
* `VerticalAffineMap`, `CommutingVerticalFamily`, `fiberIter`, `transportPath`.
* `OrderKConvergence` (`(I1)`) and `OrderKStepOne`.
* Base case `orderKStepOne_zero_of_Q`, step-one reduction `orderK_of_stepOne`,
  scalar polynomial representation `scalar_killed_eq_evalPoly`,
  lower-order criterion `mem_lower_of_char_vanishes_on_ap`,
  transient-piece vanishing `transient_pieces_tendsto_zero`,
  and final deduction `thm_3_fullabelian_of_orderK`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Classical

namespace AbelianAffine

/-! ### 1. Continuous affine circle-valued functions `AffineChar G` -/

/-- Continuous affine circle-valued function `x ↦ χ(x) * c` on an abelian topological group `G`,
written additively as an `AddCommGroup` (corresponding to `χ(x) + c` in additive circle notation). -/
@[ext]
structure AffineChar (G : Type*) [AddCommGroup G] [TopologicalSpace G] where
  char : PontryaginDual (Multiplicative G)
  const : Circle

namespace AffineChar

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

instance : Zero (AffineChar G) := ⟨⟨1, 1⟩⟩
instance : Add (AffineChar G) := ⟨fun p q => ⟨p.char * q.char, p.const * q.const⟩⟩
instance : Neg (AffineChar G) := ⟨fun p => ⟨p.char⁻¹, p.const⁻¹⟩⟩
instance : Sub (AffineChar G) := ⟨fun p q => ⟨p.char / q.char, p.const / q.const⟩⟩

@[simp] lemma zero_char : (0 : AffineChar G).char = 1 := rfl
@[simp] lemma zero_const : (0 : AffineChar G).const = 1 := rfl
@[simp] lemma add_char (p q : AffineChar G) : (p + q).char = p.char * q.char := rfl
@[simp] lemma add_const (p q : AffineChar G) : (p + q).const = p.const * q.const := rfl
@[simp] lemma neg_char (p : AffineChar G) : (-p).char = p.char⁻¹ := rfl
@[simp] lemma neg_const (p : AffineChar G) : (-p).const = p.const⁻¹ := rfl
@[simp] lemma sub_char (p q : AffineChar G) : (p - q).char = p.char / q.char := rfl
@[simp] lemma sub_const (p q : AffineChar G) : (p - q).const = p.const / q.const := rfl

instance : AddCommGroup (AffineChar G) where
  add_assoc a b c := by ext <;> simp [mul_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [div_eq_mul_inv]
  add_comm a b := by ext <;> simp [mul_comm]

/-- Complex evaluation `e(p(x)) = (χ(x) * c : ℂ)`. -/
def eval (p : AffineChar G) (x : G) : ℂ :=
  ((p.char (Multiplicative.ofAdd x) * p.const : Circle) : ℂ)

lemma eval_zero (x : G) : (0 : AffineChar G).eval x = 1 := by
  simp [eval]

lemma eval_add (p q : AffineChar G) (x : G) : (p + q).eval x = p.eval x * q.eval x := by
  have hm : ((p.char * q.char) (Multiplicative.ofAdd x) : ℂ) =
      (p.char (Multiplicative.ofAdd x) : ℂ) * (q.char (Multiplicative.ofAdd x) : ℂ) := by
    change ((p.char (Multiplicative.ofAdd x) * q.char (Multiplicative.ofAdd x) : Circle) : ℂ) = _
    exact Circle.coe_mul _ _
  simp only [eval, add_char, add_const, Circle.coe_mul, hm]
  ring

lemma eval_neg (p : AffineChar G) (x : G) : (-p).eval x = starRingEnd ℂ (p.eval x) := by
  have hi : (p.char⁻¹ (Multiplicative.ofAdd x) : Circle) = (p.char (Multiplicative.ofAdd x))⁻¹ := rfl
  simp only [eval, neg_char, neg_const, hi]
  have h1 : ((p.char (Multiplicative.ofAdd x))⁻¹ * p.const⁻¹ : Circle) =
      (p.char (Multiplicative.ofAdd x) * p.const)⁻¹ := by
    rw [mul_inv, mul_comm]
  rw [h1, Circle.coe_inv_eq_conj]

lemma norm_eval (p : AffineChar G) (x : G) : ‖p.eval x‖ = 1 := by
  simp [eval]

/-- Predicate that `p` is scalar (trivial character part). -/
def isScalar (p : AffineChar G) : Prop := p.char = 1

/-- Continuous monoid hom on `Multiplicative G` induced by `A : G ≃ₜ+ G`. -/
def autToMulHom [IsTopologicalAddGroup G] (A : G ≃ₜ+ G) :
    Multiplicative G →ₜ* Multiplicative G where
  toFun x := Multiplicative.ofAdd (A (Multiplicative.toAdd x))
  map_one' := by
    change Multiplicative.ofAdd (A 0) = Multiplicative.ofAdd 0
    rw [map_zero]
  map_mul' x y := by
    change Multiplicative.ofAdd (A (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add, ofAdd_add]
  continuous_toFun := A.continuous

/-- Pullback of an `AffineChar` by an affine map `x ↦ a + A x` (`A : G ≃ₜ+ G`). -/
def pullback [IsTopologicalAddGroup G] (a : G) (A : G ≃ₜ+ G) : AffineChar G ≃+ AffineChar G where
  toFun p :=
    { char := PontryaginDual.map (autToMulHom A) p.char
      const := p.const * p.char (Multiplicative.ofAdd a) }
  invFun p :=
    { char := PontryaginDual.map (autToMulHom A.symm) p.char
      const := p.const * (p.char (Multiplicative.ofAdd (A.symm a)))⁻¹ }
  left_inv p := by
    ext x
    · change (p.char (Multiplicative.ofAdd (A (A.symm (Multiplicative.toAdd x)))) : ℂ) = _
      simp
    · change (p.const * p.char (Multiplicative.ofAdd a) *
        (p.char (Multiplicative.ofAdd (A (A.symm a))))⁻¹ : ℂ) = _
      simp
  right_inv p := by
    ext x
    · change (p.char (Multiplicative.ofAdd (A.symm (A (Multiplicative.toAdd x)))) : ℂ) = _
      simp
    · change (p.const * (p.char (Multiplicative.ofAdd (A.symm a)))⁻¹ *
        p.char (Multiplicative.ofAdd (A.symm a)) : ℂ) = _
      simp
  map_add' p q := by
    ext x
    · change ((p.char * q.char) (Multiplicative.ofAdd (A (Multiplicative.toAdd x))) : ℂ) =
        ((p.char (Multiplicative.ofAdd (A (Multiplicative.toAdd x))) : Circle) *
         (q.char (Multiplicative.ofAdd (A (Multiplicative.toAdd x))) : Circle) : ℂ)
      rfl
    · simp only [add_const, add_char]
      change ((p.const * q.const * (p.char (Multiplicative.ofAdd a) * q.char (Multiplicative.ofAdd a)) : Circle) : ℂ) =
        ((p.const * p.char (Multiplicative.ofAdd a) * (q.const * q.char (Multiplicative.ofAdd a)) : Circle) : ℂ)
      simp only [Circle.coe_mul]; ring

lemma pullback_eval [IsTopologicalAddGroup G] (a : G) (A : G ≃ₜ+ G) (p : AffineChar G) (x : G) :
    (pullback a A p).eval x = p.eval (a + A x) := by
  simp only [eval, pullback, AddEquiv.coe_mk, Equiv.coe_fn_mk, PontryaginDual.map_apply,
    autToMulHom, Circle.coe_mul]
  change (p.char (Multiplicative.ofAdd (A x)) : ℂ) *
    ((p.const : ℂ) * (p.char (Multiplicative.ofAdd a) : ℂ)) =
    (p.char (Multiplicative.ofAdd (a + A x)) : ℂ) * (p.const : ℂ)
  rw [ofAdd_add, map_mul, Circle.coe_mul]
  ring

lemma pullback_isScalar [IsTopologicalAddGroup G] (a : G) (A : G ≃ₜ+ G) (p : AffineChar G)
    (hp : p.isScalar) : pullback a A p = p := by
  ext x
  · change (p.char (Multiplicative.ofAdd (A (Multiplicative.toAdd x))) : ℂ) = (p.char x : ℂ)
    rw [hp]; rfl
  · change (p.const * p.char (Multiplicative.ofAdd a) : ℂ) = (p.const : ℂ)
    rw [hp]; simp

end AffineChar

/-! ### 2. Recurrence operators and groups `R_j(y; b)` -/

/-- Step-`b` difference operator `(T^b - B^b) p (t) = p (t + b) - B^[b] (p t)`. -/
def diffPow {M : Type*} [AddCommGroup M] (b : ℕ) (B : M ≃+ M) (p : ℤ → M) : ℤ → M :=
  fun t => p (t + (b : ℤ)) - B^[b] (p t)

/-- Product of step-`b` difference operators `∏_{i=1}^j (T^b - B_i^b) p`. -/
def diffPowProd {M : Type*} [AddCommGroup M] (b : ℕ) :
    {j : ℕ} → (Fin j → M ≃+ M) → (ℤ → M) → (ℤ → M)
  | 0, _, p => p
  | _ + 1, B, p => diffPow b (B 0) (diffPowProd b (fun i => B i.succ) p)

/-- Iterated scalar difference `(T^b - 1)^r` on `ℤ → Circle` (written multiplicatively). -/
def scalarDiffPow (b : ℕ) : ℕ → (ℤ → Circle) → (ℤ → Circle)
  | 0, c => c
  | r + 1, c => fun t => scalarDiffPow b r c (t + (b : ℤ)) * (scalarDiffPow b r c t)⁻¹

/-- Membership in `R_j(y; b)` at degree parameter `d`: `∏_{i=1}^j (T^b - B_i^b) p` is scalar
and, on each residue mod `b`, polynomial of degree `≤ d - j` (degree `≤ -1` means identically `0`). -/
def InRecurrenceStep {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (d b : ℕ) {j : ℕ} (B : Fin j → AffineChar G ≃+ AffineChar G)
    (p : ℤ → AffineChar G) : Prop :=
  let q := diffPowProd b B p
  (∀ t, (q t).isScalar) ∧
  (if j ≤ d then scalarDiffPow b (d - j + 1) (fun t => (q t).const) = fun _ => 1
   else q = 0)

/-- Membership in `R_j(y) = ⋃_{b ≥ 1} R_j(y; b)`. -/
def InRecurrence {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (d : ℕ) {j : ℕ} (B : Fin j → AffineChar G ≃+ AffineChar G)
    (p : ℤ → AffineChar G) : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ InRecurrenceStep d b B p

/-! ### 3. Vertical affine families, fiber iterates, and transport -/

/-- A vertical affine map `(z, x) ↦ (z, trans z + aut z x)` over `Z`. -/
structure VerticalAffineMap (Z : Type*) [MeasurableSpace Z]
    (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] where
  trans : Z → G
  aut : Z → (G ≃ₜ+ G)
  measurable_trans : Measurable trans
  measurable_aut_apply : Measurable (fun p : Z × G => aut p.1 p.2)
  measurable_aut_symm_apply : Measurable (fun p : Z × G => (aut p.1).symm p.2)

/-- Underlying transformation `(z, x) ↦ (z, trans z + aut z x)`. -/
def VerticalAffineMap.toFun {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (D : VerticalAffineMap Z G) : Z × G → Z × G :=
  fun p => (p.1, D.trans p.1 + D.aut p.1 p.2)

/-- Pullback automorphisms `B_i(y)` on `AffineChar G` induced by vertical maps `D_i`. -/
def verticalPullbacks {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] {k : ℕ} (D : Fin k → VerticalAffineMap Z G) (y : Z) :
    Fin k → AffineChar G ≃+ AffineChar G :=
  fun i => AffineChar.pullback ((D i).trans y) ((D i).aut y)

/-- Pointwise commuting family of `S` and vertical affine maps `D_i` on all of `Z × G`
(after discarding an invariant null set). -/
def CommutingVerticalFamily {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] {k : ℕ} (S : AffineSkewProduct R G)
    (D : Fin k → VerticalAffineMap Z G) : Prop :=
  (∀ i j p, (D i).toFun ((D j).toFun p) = (D j).toFun ((D i).toFun p)) ∧
  (∀ i p, S.toFun ((D i).toFun p) = (D i).toFun (S.toFun p))

/-- Measurability of a path family `p : Z → ℤ → AffineChar G`: for each `t : ℤ`,
`(z, x) ↦ (p z t).eval x` is jointly measurable. -/
def MeasurablePath {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    (p : Z → ℤ → AffineChar G) : Prop :=
  ∀ t : ℤ, Measurable (fun q : Z × G => (p q.1 t).eval q.2)

/-- Integer iterate of a measurable equivalence `R : Z ≃ᵐ Z`. -/
def intIter {Z : Type*} [MeasurableSpace Z] (R : Z ≃ᵐ Z) : ℤ → Z → Z
  | (n : ℕ), z => R^[n] z
  | Int.negSucc n, z => R.symm^[n + 1] z

/-- `n`-step fiber affine map `(a_{y, n}, A_{y, n})` of `S` for `n : ℕ`. -/
def fiberIterNat {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (S : AffineSkewProduct R G) : ℕ → Z → G × (G ≃ₜ+ G)
  | 0, _ => (0, ContinuousAddEquiv.refl G)
  | n + 1, y =>
    let (a, A) := fiberIterNat S n y
    (S.trans (R^[n] y) + S.aut (R^[n] y) a, A.trans (S.aut (R^[n] y)))

/-- Two-sided `h`-step fiber affine map `(a_{y, h}, A_{y, h})` of `S` for `h : ℤ`. -/
def fiberIter {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (S : AffineSkewProduct R G) : ℤ → Z → G × (G ≃ₜ+ G)
  | (n : ℕ), y => fiberIterNat S n y
  | Int.negSucc n, y =>
    let y' := R.symm^[n + 1] y
    let (a, A) := fiberIterNat S (n + 1) y'
    (-(A.symm a), A.symm)

/-- Transport operator `(P_{y, h} p)(t) = pullback(L_{y, h})(p(t + h))`. -/
def transportPath {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (S : AffineSkewProduct R G) (y : Z) (h : ℤ)
    (p : ℤ → AffineChar G) : ℤ → AffineChar G :=
  let (a, A) := fiberIter S h y
  fun t => AffineChar.pullback a A (p (t + h))

/-! ### 4. Induction statements `(I1)` and step-one form -/

/-- Induction hypothesis `(I1)` at degree `d` and recurrence order `k`. -/
def OrderKConvergence (d k : ℕ) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (_ : MeasurePreserving R ν ν)
    (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (_ : CharacterSeparation G)
    (S : AffineSkewProduct R G)
    (D : Fin k → VerticalAffineMap Z G)
    (_ : CommutingVerticalFamily S D)
    (p : Z → ℤ → AffineChar G)
    (_ : MeasurablePath p)
    (_ : ∀ y, InRecurrence d (verticalPullbacks D y) (p y))
    (a : Z → ℂ) (_ : Measurable a) (_ : ∀ z, ‖a z‖ ≤ 1),
    ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        let qn := S.toFun^[n] q
        a qn.1 * (p qn.1 (n : ℤ)).eval qn.2)
      Filter.atTop (𝓝 L)

/-- Step-one form of `(I1)`: same as `OrderKConvergence d k` restricted to `InRecurrenceStep d 1`. -/
def OrderKStepOne (d k : ℕ) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (_ : MeasurePreserving R ν ν)
    (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (_ : CharacterSeparation G)
    (S : AffineSkewProduct R G)
    (D : Fin k → VerticalAffineMap Z G)
    (_ : CommutingVerticalFamily S D)
    (p : Z → ℤ → AffineChar G)
    (_ : MeasurablePath p)
    (_ : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (a : Z → ℂ) (_ : Measurable a) (_ : ∀ z, ‖a z‖ ≤ 1),
    ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        let qn := S.toFun^[n] q
        a qn.1 * (p qn.1 (n : ℤ)).eval qn.2)
      Filter.atTop (𝓝 L)

/-! ### 5. Key theorems of §3.1–3.2 -/

private lemma all_int_of_step (P : ℤ → Prop) (t₀ : ℤ) (h₀ : P t₀)
    (h : ∀ t, P (t + 1) ↔ P t) : ∀ t, P t := by
  have hp : ∀ n : ℕ, P (t₀ + (n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (h _).2 ih
  have hn : ∀ n : ℕ, P (t₀ - (n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa using h₀
    | succ n ih =>
      apply (h _).1
      rw [Nat.cast_succ]
      convert ih using 1 <;> ring
  intro t
  by_cases ht : t₀ ≤ t
  · have he : t₀ + ((t - t₀).toNat : ℤ) = t := by omega
    exact he ▸ hp (t - t₀).toNat
  · have he : t₀ - ((t₀ - t).toNat : ℤ) = t := by omega
    exact he ▸ hn (t₀ - t).toNat

private lemma scalarDiff_front (b r : ℕ) (c : ℤ → Circle) :
    scalarDiffPow b r (scalarDiffPow b 1 c) = scalarDiffPow b (r + 1) c := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext t
    rw [scalarDiffPow, ih]
    rfl

private def phaseLift (z : Circle) : ℝ :=
  Complex.arg (z : ℂ) / (2 * Real.pi)

private lemma phaseLift_spec (z : Circle) : ePhase (phaseLift z) = (z : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.pi_ne_zero
  have he :
      2 * (Real.pi : ℂ) * Complex.I * (↑(phaseLift z) : ℂ) =
        (Complex.arg (z : ℂ) : ℂ) * Complex.I := by
    unfold phaseLift
    push_cast
    field_simp
    <;> ring
  unfold ePhase
  rw [he]
  simpa using Complex.norm_mul_exp_arg_mul_I (z : ℂ)

private def newtonBasis : ℕ → ℤ → ℝ
  | 0, _ => 1
  | j + 1, t =>
    ((t : ℝ) - (j : ℝ)) * newtonBasis j t / ((j : ℝ) + 1)

private lemma newtonBasis_zero (j : ℕ) : newtonBasis (j + 1) 0 = 0 := by
  induction j with
  | zero => simp [newtonBasis]
  | succ j ih =>
    rw [newtonBasis, ih]
    simp

private lemma newtonBasis_step (j : ℕ) (t : ℤ) :
    newtonBasis (j + 1) (t + 1) = newtonBasis (j + 1) t + newtonBasis j t := by
  induction j with
  | zero => simp [newtonBasis]
  | succ j ih =>
    have h (i : ℕ) (s : ℤ) :
        newtonBasis (i + 1) s =
          ((s : ℝ) - (i : ℝ)) * newtonBasis i s / ((i : ℝ) + 1) := by
      rw [newtonBasis]
    rw [h (j + 1) (t + 1), h (j + 1) t, ih, h j t]
    push_cast
    have h₁ : (j : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    <;> ring

private lemma newtonBasis_coeff (j n : ℕ) (hj : j < n) :
    ∃ a : Fin n → ℝ, ∀ t : ℤ,
      newtonBasis j t = ∑ i : Fin n, a i * (t : ℝ) ^ i.val := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
      intro t
      rw [Fin.sum_univ_succ]
      simp [newtonBasis]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a, ha⟩ := ih n (by omega)
      obtain ⟨b, hb⟩ := ih (n + 1) (by omega)
      let c : Fin (n + 1) → ℝ := Fin.cons 0 a
      have hmul (t : ℤ) :
          ∑ i : Fin (n + 1), c i * (t : ℝ) ^ i.val =
            (t : ℝ) * newtonBasis j t := by
        rw [Fin.sum_univ_succ, ha, Finset.mul_sum]
        simp only [c, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, Fin.val_succ]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      refine ⟨fun i => (c i - (j : ℝ) * b i) / ((j : ℝ) + 1), ?_⟩
      intro t
      calc
        newtonBasis (j + 1) t =
            ((t : ℝ) * newtonBasis j t - (j : ℝ) * newtonBasis j t) /
              ((j : ℝ) + 1) := by
                rw [newtonBasis, sub_mul]
        _ = ((∑ i : Fin (n + 1), c i * (t : ℝ) ^ i.val) -
              (j : ℝ) * ∑ i : Fin (n + 1), b i * (t : ℝ) ^ i.val) /
              ((j : ℝ) + 1) := by rw [hmul, ← hb]
        _ = _ := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          ring

private def newtonValue (n : ℕ) (c : ℤ → Circle) (t : ℤ) : ℝ :=
  ∑ j : Fin n, phaseLift (scalarDiffPow 1 j.val c 0) * newtonBasis j.val t

private lemma newtonValue_zero (n : ℕ) (c : ℤ → Circle) :
    newtonValue (n + 1) c 0 = phaseLift (c 0) := by
  unfold newtonValue
  rw [Fin.sum_univ_succ]
  simp [newtonBasis_zero, scalarDiffPow, newtonBasis]

private lemma newtonValue_step (n : ℕ) (c : ℤ → Circle) (t : ℤ) :
    newtonValue (n + 1) c (t + 1) =
      newtonValue n (scalarDiffPow 1 1 c) t + newtonValue (n + 1) c t := by
  unfold newtonValue
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := n)
    (f := fun j : Fin (n + 1) =>
      phaseLift (scalarDiffPow 1 j.val c 0) * newtonBasis j.val t)]
  simp only [Fin.val_zero, Fin.val_succ, newtonBasis_step, scalarDiff_front,
    mul_add, Finset.sum_add_distrib]
  have h (s : ℤ) : newtonBasis 0 s = 1 := by rw [newtonBasis]
  rw [h (t + 1), h t]
  ring

private lemma scalar_newton (n : ℕ) (c : ℤ → Circle)
    (hc : scalarDiffPow 1 n c = fun _ => 1) :
    ∀ t : ℤ, (c t : ℂ) = ePhase (newtonValue n c t) := by
  induction n generalizing c with
  | zero =>
    change c = (fun _ => 1) at hc
    subst c
    intro t
    simp [newtonValue, ePhase_zero]
  | succ n ih =>
    let c' := scalarDiffPow 1 1 c
    have hc' : scalarDiffPow 1 n c' = fun _ => 1 := by
      rw [show c' = scalarDiffPow 1 1 c from rfl, scalarDiff_front]
      exact hc
    have hd := ih c' hc'
    apply all_int_of_step (fun t => (c t : ℂ) = ePhase (newtonValue (n + 1) c t)) 0
    · rw [newtonValue_zero, phaseLift_spec]
    intro t
    have he : (c (t + 1) : ℂ) = (c' t : ℂ) * (c t : ℂ) := by
      rw [← Circle.coe_mul]
      congr 1
      change c (t + 1) = c (t + (↑(1 : ℕ) : ℤ)) * (c t)⁻¹ * c t
      simp [mul_assoc]
    have hn : ePhase (newtonValue n c' t) ≠ 0 := Complex.exp_ne_zero _
    change (c (t + 1) : ℂ) = ePhase (newtonValue (n + 1) c (t + 1)) ↔ _
    rw [he, hd, newtonValue_step, ePhase_add]
    constructor
    · exact mul_left_cancel₀ hn
    · exact congrArg (fun z : ℂ => ePhase (newtonValue n c' t) * z)

private def basisMatrix (d : ℕ) (j : Fin (d + 1)) : Fin (d + 1) → ℝ :=
  Classical.choose (newtonBasis_coeff j.val (d + 1) j.isLt)

private lemma basisMatrix_spec (d : ℕ) (j : Fin (d + 1)) (t : ℤ) :
    newtonBasis j.val t =
      ∑ i : Fin (d + 1), basisMatrix d j i * (t : ℝ) ^ i.val :=
  Classical.choose_spec (newtonBasis_coeff j.val (d + 1) j.isLt) t

private def scalarCoeffs (d : ℕ) (c : ℤ → Circle) (i : Fin (d + 1)) : ℝ :=
  ∑ j : Fin (d + 1), phaseLift (scalarDiffPow 1 j.val c 0) * basisMatrix d j i

private lemma scalarCoeffs_spec (d : ℕ) (c : ℤ → Circle)
    (hc : scalarDiffPow 1 (d + 1) c = fun _ => 1) (t : ℤ) :
    (c t : ℂ) = ePhase (evalPoly (scalarCoeffs d c) t) := by
  rw [scalar_newton (d + 1) c hc]
  congr 1
  unfold newtonValue evalPoly scalarCoeffs
  simp only [basisMatrix_spec d, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Any scalar circle sequence killed by `(T - 1)^{r + 1}` is represented by a real polynomial
of degree at most `r` via `ePhase (evalPoly α t)`. -/
theorem scalar_killed_eq_evalPoly (r : ℕ) (c : ℤ → Circle)
    (hc : scalarDiffPow 1 (r + 1) c = fun _ => 1) :
    ∃ α : Fin (r + 1) → ℝ, ∀ t : ℤ, (c t : ℂ) = ePhase (evalPoly α t) := by
  exact ⟨scalarCoeffs r c, scalarCoeffs_spec r c hc⟩

private lemma measurable_phaseLift {Z : Type*} [MeasurableSpace Z]
    (f : Z → Circle) (hf : Measurable (fun z => (f z : ℂ))) :
    Measurable (fun z => phaseLift (f z)) := by
  unfold phaseLift
  exact (Complex.measurable_arg.comp hf).div_const _

private lemma measurable_scalarDiff {Z : Type*} [MeasurableSpace Z]
    (b r : ℕ) (c : Z → ℤ → Circle)
    (hc : ∀ t, Measurable (fun z => (c z t : ℂ))) (t : ℤ) :
    Measurable (fun z => (scalarDiffPow b r (c z) t : ℂ)) := by
  induction r generalizing t with
  | zero => exact hc t
  | succ r ih =>
    simp only [scalarDiffPow, Circle.coe_mul, Circle.coe_inv_eq_conj]
    have hstar : Measurable (starRingEnd ℂ) :=
      (show Continuous (starRingEnd ℂ) from continuous_star).measurable
    exact (ih (t + (b : ℤ))).mul (hstar.comp (ih t))

private lemma measurable_scalarCoeffs {Z : Type*} [MeasurableSpace Z]
    (d : ℕ) (c : Z → ℤ → Circle)
    (hc : ∀ t, Measurable (fun z => (c z t : ℂ))) (i : Fin (d + 1)) :
    Measurable (fun z => scalarCoeffs d (c z) i) := by
  unfold scalarCoeffs
  apply Finset.measurable_fun_sum
  intro j _
  exact (measurable_phaseLift _ (measurable_scalarDiff 1 j.val c hc 0)).mul_const _

private lemma evalPoly_split {d : ℕ} (α : Fin (d + 1) → ℝ) (n : ℕ) :
    evalPoly α (n : ℤ) = α 0 + evalMovingPhase (fun j => α j.succ) n := by
  unfold evalPoly evalMovingPhase
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, Int.cast_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

private lemma affine_eval_at_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (p : AffineChar G) : p.eval 0 = (p.const : ℂ) := by
  simp [AffineChar.eval]

private lemma affine_eval_scalar {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (p : AffineChar G) (hp : p.isScalar) (x : G) :
    p.eval x = (p.const : ℂ) := by
  unfold AffineChar.isScalar at hp
  simp [AffineChar.eval, hp]

private lemma skew_iter_fst {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (S : AffineSkewProduct R G) (n : ℕ) (q : Z × G) :
    (S.toFun^[n] q).1 = R^[n] q.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg R ih

/-- Base case `k = 0`: `Q(d)` implies `OrderKStepOne d 0`. -/
theorem orderKStepOne_zero_of_Q (d : ℕ) (hd : 1 ≤ d) :
    ScalarConvergenceProp d → OrderKStepOne d 0 := by
  intro hQ Z _ _ ν _ R hR G _ _ _ _ _ _ _ _ mG _ _ hSep S D hcomm p hp hrec a ha hab
  let c : Z → ℤ → Circle := fun y t => (p y t).const
  have hscalar (y : Z) (t : ℤ) : (p y t).isScalar := by
    exact (hrec y).1 t
  have hkill (y : Z) : scalarDiffPow 1 (d + 1) (c y) = fun _ => 1 := by
    simpa [InRecurrenceStep, diffPowProd, c] using (hrec y).2
  have hcm (t : ℤ) : Measurable (fun y => (c y t : ℂ)) := by
    have ht : Measurable (fun y : Z => (p y t).eval 0) :=
      (hp t).comp (measurable_id.prodMk measurable_const)
    simpa only [affine_eval_at_zero, c] using ht
  let α : Fin (d + 1) → Z → ℝ := fun i y => scalarCoeffs d (c y) i
  have hα (i : Fin (d + 1)) : Measurable (α i) :=
    measurable_scalarCoeffs d c hcm i
  let a' : Z → ℂ := fun y => a y * ePhase (α 0 y)
  let θ : Fin d → Z → ℝ := fun j => α j.succ
  have ha' : Measurable a' := ha.mul (measurable_ePhase.comp (hα 0))
  have hb' : ∀ y, ‖a' y‖ ≤ 1 := by
    intro y
    simpa [a', norm_mul, norm_ePhase] using hab y
  have hconv := hQ Z ν R hR a' ha' ⟨1, hb'⟩ θ (fun j => hα j.succ)
  have hproj : MeasurePreserving (Prod.fst : Z × G → Z) (ν.prod mG) ν := by
    refine ⟨measurable_fst, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    have he : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set G) := by
      ext q
      simp
    rw [he, Measure.prod_prod]
    simp
  filter_upwards [hproj.quasiMeasurePreserving.ae hconv] with q hq
  obtain ⟨L, hL⟩ := hq
  refine ⟨L, ?_⟩
  apply hL.congr'
  filter_upwards with N
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  rw [affine_eval_scalar _ (hscalar _ _), skew_iter_fst]
  change a' (R^[n] q.1) *
      ePhase (evalMovingPhase (fun j => θ j (R^[n] q.1)) n) =
    a (R^[n] q.1) * (c (R^[n] q.1) (n : ℤ) : ℂ)
  rw [scalarCoeffs_spec d _ (hkill _), evalPoly_split, ePhase_add]
  exact mul_assoc _ _ _

private lemma affine_ext_eval {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {p q : AffineChar G} (h : ∀ x : G, p.eval x = q.eval x) : p = q := by
  have hc : p.const = q.const := by
    apply Subtype.ext
    simpa only [affine_eval_at_zero] using h 0
  apply AffineChar.ext
  · ext x
    have he := h (Multiplicative.toAdd x)
    unfold AffineChar.eval at he
    rw [hc] at he
    have he' :
        p.char x * q.const = q.char x * q.const := by
      apply Subtype.ext
      exact he
    exact congrArg (fun z : Circle => (z : ℂ)) (mul_right_cancel he')
  · exact hc

private lemma iterate_map_sub {M : Type*} [AddCommGroup M] (A : M ≃+ M)
    (n : ℕ) (x y : M) : A^[n] (x - y) = A^[n] x - A^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, map_sub]

private lemma iterate_map_zero {M : Type*} [AddCommGroup M] (A : M ≃+ M)
    (n : ℕ) : A^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma diffPowProd_zero {M : Type*} [AddCommGroup M]
    (b : ℕ) {k : ℕ} (B : Fin k → M ≃+ M) :
    diffPowProd b B 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diffPowProd, ih]
    funext t
    simp [diffPow, iterate_map_zero]

private lemma diffPowProd_sub {M : Type*} [AddCommGroup M]
    (b : ℕ) {k : ℕ} (B : Fin k → M ≃+ M) (f g : ℤ → M) :
    diffPowProd b B (f - g) = diffPowProd b B f - diffPowProd b B g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diffPowProd, diffPowProd, diffPowProd, ih]
    funext t
    simp only [diffPow, Pi.sub_apply, iterate_map_sub]
    abel

private lemma scalarDiff_one (b r : ℕ) :
    scalarDiffPow b r (fun _ => 1) = fun _ => 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext t
    simp [scalarDiffPow, ih]

private lemma recurrence_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (d b : ℕ) {k : ℕ} (B : Fin k → AffineChar G ≃+ AffineChar G) :
    InRecurrenceStep d b B 0 := by
  unfold InRecurrenceStep
  simp [diffPowProd_zero, AffineChar.isScalar, scalarDiff_one]

private lemma scalarDiff_restrict (b r : ℕ) (s : ℤ) (c : ℤ → Circle) :
    scalarDiffPow 1 r (fun t => c ((b : ℤ) * t + s)) =
      fun t => scalarDiffPow b r c ((b : ℤ) * t + s) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext t
    rw [scalarDiffPow, ih, scalarDiffPow]
    dsimp only
    rw [show (b : ℤ) * (t + ↑(1 : ℕ)) + s =
      (b : ℤ) * t + s + (b : ℤ) by push_cast; ring]

private lemma diffPowProd_restrict {M : Type*} [AddCommGroup M]
    (b : ℕ) (s : ℤ) {k : ℕ} (B C : Fin k → M ≃+ M)
    (hC : ∀ i x, C i x = (B i)^[b] x) (f : ℤ → M) :
    diffPowProd 1 C (fun t => f ((b : ℤ) * t + s)) =
      fun t => diffPowProd b B f ((b : ℤ) * t + s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diffPowProd, ih (fun i => B i.succ) (fun i => C i.succ)
      (fun i => hC i.succ)]
    funext t
    rw [diffPowProd]
    simp only [diffPow, Function.iterate_one, hC, Nat.cast_one]
    rw [show (b : ℤ) * (t + 1) + s = (b : ℤ) * t + s + (b : ℤ) by ring]

private lemma recurrence_restrict {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {d b k : ℕ} (s : ℤ) (B C : Fin k → AffineChar G ≃+ AffineChar G)
    (hC : ∀ i x, C i x = (B i)^[b] x) (f : ℤ → AffineChar G)
    (hf : InRecurrenceStep d b B f) :
    InRecurrenceStep d 1 C (fun t => f ((b : ℤ) * t + s)) := by
  unfold InRecurrenceStep at hf ⊢
  dsimp only at hf ⊢
  rw [diffPowProd_restrict b s B C hC f]
  refine ⟨fun t => hf.1 _, ?_⟩
  by_cases h : k ≤ d
  · rw [if_pos h]
    have he := hf.2
    rw [if_pos h] at he
    rw [scalarDiff_restrict b _ s (fun t => (diffPowProd b B f t).const), he]
  · rw [if_neg h]
    have he := hf.2
    rw [if_neg h] at he
    rw [he]
    rfl

private lemma measurablePath_sub {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    {p q : Z → ℤ → AffineChar G} (hp : MeasurablePath p) (hq : MeasurablePath q) :
    MeasurablePath (fun y t => p y t - q y t) := by
  intro t
  simp only [sub_eq_add_neg, AffineChar.eval_add, AffineChar.eval_neg]
  have hstar : Measurable (starRingEnd ℂ) :=
    (show Continuous (starRingEnd ℂ) from continuous_star).measurable
  exact (hp t).mul (hstar.comp (hq t))

private lemma measurablePath_pullback {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (D : VerticalAffineMap Z G) (b : ℕ) {p : Z → ℤ → AffineChar G}
    (hp : MeasurablePath p) :
    MeasurablePath (fun y t =>
      (AffineChar.pullback (D.trans y) (D.aut y))^[b] (p y t)) := by
  induction b with
  | zero => exact hp
  | succ b ih =>
    intro t
    simp only [Function.iterate_succ_apply', AffineChar.pullback_eval]
    exact (ih t).comp (measurable_fst.prodMk
      ((D.measurable_trans.comp measurable_fst).add D.measurable_aut_apply))

private lemma measurablePath_prod {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (b : ℕ) {k : ℕ} (D : Fin k → VerticalAffineMap Z G)
    {p : Z → ℤ → AffineChar G} (hp : MeasurablePath p) :
    MeasurablePath (fun y => diffPowProd b (verticalPullbacks D y) (p y)) := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    let D' : Fin k → VerticalAffineMap Z G := fun i => D i.succ
    let q : Z → ℤ → AffineChar G :=
      fun y => diffPowProd b (verticalPullbacks D' y) (p y)
    have hq : MeasurablePath q := ih D'
    exact measurablePath_sub
      (p := fun y t => q y (t + (b : ℤ)))
      (q := fun y t =>
        (AffineChar.pullback ((D 0).trans y) ((D 0).aut y))^[b] (q y t))
      (fun t => hq _) (measurablePath_pullback (D 0) b hq)

private lemma measurable_scalar_set {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (p : Z → AffineChar G)
    (hp : Measurable (fun q : Z × G => (p q.1).eval q.2)) :
    MeasurableSet {y | (p y).isScalar} := by
  letI : Countable (PontryaginDual (Multiplicative G)) :=
    countable_pontryaginDual
  have hex (χ : PontryaginDual (Multiplicative G)) :
      ∃ x : G, χ = 1 ∨ χ (Multiplicative.ofAdd x) ≠ 1 := by
    by_cases h : χ = 1
    · exact ⟨0, Or.inl h⟩
    · by_contra hn
      push_neg at hn
      apply h
      ext x
      have he := (hn (Multiplicative.toAdd x)).2
      exact congrArg (fun z : Circle => (z : ℂ)) he
  choose x hx using hex
  have he : {y | (p y).isScalar} =
      ⋂ χ : PontryaginDual (Multiplicative G),
        {y | (p y).eval (x χ) = (p y).eval 0} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro hy χ
      rw [affine_eval_scalar _ hy, affine_eval_scalar _ hy]
    · intro hy
      rcases hx (p y).char with h | h
      · exact h
      · exfalso
        apply h
        have hy' := hy (p y).char
        rw [affine_eval_at_zero] at hy'
        have hm :
            (p y).char (Multiplicative.ofAdd (x (p y).char)) * (p y).const =
              1 * (p y).const := by
          rw [one_mul]
          apply Subtype.ext
          exact hy'
        exact mul_right_cancel hm
  rw [he]
  apply MeasurableSet.iInter
  intro χ
  exact measurableSet_eq_fun
    (hp.comp (measurable_id.prodMk measurable_const))
    (hp.comp (measurable_id.prodMk measurable_const))

private lemma measurable_path_const {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G]
    {p : Z → ℤ → AffineChar G} (hp : MeasurablePath p) (t : ℤ) :
    Measurable (fun y => ((p y t).const : ℂ)) := by
  have hi : Measurable (fun y : Z => (y, (0 : G))) :=
    measurable_id.prodMk measurable_const
  have he := (hp t).comp hi
  change Measurable (fun y : Z => (p y t).eval 0) at he
  simpa only [affine_eval_at_zero] using he

set_option maxHeartbeats 1200000 in
private lemma measurable_recurrence_step {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d b : ℕ) {k : ℕ} (D : Fin k → VerticalAffineMap Z G)
    {p : Z → ℤ → AffineChar G} (hp : MeasurablePath p) :
    MeasurableSet {y | InRecurrenceStep d b (verticalPullbacks D y) (p y)} := by
  let q := fun y => diffPowProd b (verticalPullbacks D y) (p y)
  have hq : MeasurablePath q := measurablePath_prod b D hp
  have hs : MeasurableSet {y | ∀ t, (q y t).isScalar} := by
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun t =>
      measurable_scalar_set (fun y => q y t) (hq t)
  have hc (t : ℤ) : Measurable (fun y => ((q y t).const : ℂ)) :=
    measurable_path_const hq t
  have hkill (r : ℕ) :
      MeasurableSet {y | scalarDiffPow b r (fun t => (q y t).const) = fun _ => 1} := by
    have he : {y | scalarDiffPow b r (fun t => (q y t).const) = fun _ => 1} =
        ⋂ t : ℤ, {y | (scalarDiffPow b r (fun t => (q y t).const) t : ℂ) = 1} := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h t
        rw [h]
        simp
      · intro h
        funext t
        apply Subtype.ext
        simpa using h t
    rw [he]
    exact MeasurableSet.iInter fun t =>
      measurableSet_eq_fun
        (measurable_scalarDiff b r (fun y s => (q y s).const) hc t) measurable_const
  by_cases hk : k ≤ d
  · have he : {y | InRecurrenceStep d b (verticalPullbacks D y) (p y)} =
        {y | ∀ t, (q y t).isScalar} ∩
        {y | scalarDiffPow b (d - k + 1) (fun t => (q y t).const) = fun _ => 1} := by
      ext y
      simp [InRecurrenceStep, q, hk]
    rw [he]
    exact hs.inter (hkill _)
  · have he : {y | InRecurrenceStep d b (verticalPullbacks D y) (p y)} =
        {y | ∀ t, (q y t).isScalar} ∩
        {y | scalarDiffPow b 0 (fun t => (q y t).const) = fun _ => 1} := by
      ext y
      simp only [InRecurrenceStep, if_neg hk, Set.mem_setOf_eq, Set.mem_inter_iff,
        scalarDiffPow]
      change ((∀ t, (q y t).isScalar) ∧ q y = 0) ↔
        ((∀ t, (q y t).isScalar) ∧ (fun t => (q y t).const) = fun _ => 1)
      constructor
      · rintro ⟨h, hq'⟩
        exact ⟨h, by rw [hq']; rfl⟩
      · rintro ⟨h, hq'⟩
        refine ⟨h, ?_⟩
        funext t
        exact AffineChar.ext (h t) (congrFun hq' t)
    rw [he]
    exact hs.inter (hkill 0)

private lemma measurable_recurrence {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (d : ℕ) {k : ℕ} (D : Fin k → VerticalAffineMap Z G)
    {p : Z → ℤ → AffineChar G} (hp : MeasurablePath p) :
    MeasurableSet {y | InRecurrence d (verticalPullbacks D y) (p y)} := by
  have he : {y | InRecurrence d (verticalPullbacks D y) (p y)} =
      ⋃ b : ℕ, {y | InRecurrenceStep d (b + 1) (verticalPullbacks D y) (p y)} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, InRecurrence]
    constructor
    · rintro ⟨b, hb, h⟩
      cases b with
      | zero => omega
      | succ b => exact ⟨b, h⟩
    · rintro ⟨b, h⟩
      exact ⟨b + 1, by omega, h⟩
  rw [he]
  exact MeasurableSet.iUnion fun b => measurable_recurrence_step d (b + 1) D hp

private lemma exists_skew_power {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (S : AffineSkewProduct R G) (b : ℕ) :
    ∃ (T : Z ≃ᵐ Z) (U : AffineSkewProduct T G),
      (⇑T = R^[b]) ∧ U.toFun = S.toFun^[b] := by
  induction b with
  | zero =>
    let U : AffineSkewProduct (MeasurableEquiv.refl Z) G :=
      { trans := fun _ => 0
        aut := fun _ => ContinuousAddEquiv.refl G
        measurable_trans := measurable_const
        measurable_aut_apply := measurable_snd
        measurable_aut_symm_apply := measurable_snd }
    refine ⟨MeasurableEquiv.refl Z, U, rfl, ?_⟩
    funext q
    simp [U, AffineSkewProduct.toFun]
  | succ b ih =>
    obtain ⟨T, U, hT, hU⟩ := ih
    let V : AffineSkewProduct (T.trans R) G :=
      { trans := fun y => S.trans (T y) + S.aut (T y) (U.trans y)
        aut := fun y => (U.aut y).trans (S.aut (T y))
        measurable_trans := (S.measurable_trans.comp T.measurable).add
          (S.measurable_aut_apply.comp (T.measurable.prodMk U.measurable_trans))
        measurable_aut_apply := S.measurable_aut_apply.comp
          ((T.measurable.comp measurable_fst).prodMk U.measurable_aut_apply)
        measurable_aut_symm_apply := U.measurable_aut_symm_apply.comp
          (measurable_fst.prodMk (S.measurable_aut_symm_apply.comp
            ((T.measurable.comp measurable_fst).prodMk measurable_snd))) }
    refine ⟨T.trans R, V, ?_, ?_⟩
    · funext y
      change R (T y) = _
      rw [hT, Function.iterate_succ_apply']
    · funext q
      rw [Function.iterate_succ_apply', ← hU]
      apply Prod.ext
      · rfl
      · change S.trans (T q.1) + S.aut (T q.1) (U.trans q.1) +
            S.aut (T q.1) (U.aut q.1 q.2) =
          S.trans (T q.1) + S.aut (T q.1) (U.trans q.1 + U.aut q.1 q.2)
        rw [map_add, add_assoc]

private lemma exists_vertical_power {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (D : VerticalAffineMap Z G) (b : ℕ) :
    ∃ E : VerticalAffineMap Z G, E.toFun = D.toFun^[b] ∧
      ∀ y p, AffineChar.pullback (E.trans y) (E.aut y) p =
        (AffineChar.pullback (D.trans y) (D.aut y))^[b] p := by
  induction b with
  | zero =>
    let E : VerticalAffineMap Z G :=
      { trans := fun _ => 0
        aut := fun _ => ContinuousAddEquiv.refl G
        measurable_trans := measurable_const
        measurable_aut_apply := measurable_snd
        measurable_aut_symm_apply := measurable_snd }
    refine ⟨E, ?_, ?_⟩
    · funext q
      simp [E, VerticalAffineMap.toFun]
    · intro y p
      apply affine_ext_eval
      intro x
      simp [E, AffineChar.pullback_eval]
  | succ b ih =>
    obtain ⟨E, hE, hp⟩ := ih
    let F : VerticalAffineMap Z G :=
      { trans := fun y => D.trans y + D.aut y (E.trans y)
        aut := fun y => (E.aut y).trans (D.aut y)
        measurable_trans := D.measurable_trans.add
          (D.measurable_aut_apply.comp (measurable_id.prodMk E.measurable_trans))
        measurable_aut_apply := D.measurable_aut_apply.comp
          (measurable_fst.prodMk E.measurable_aut_apply)
        measurable_aut_symm_apply := E.measurable_aut_symm_apply.comp
          (measurable_fst.prodMk D.measurable_aut_symm_apply) }
    refine ⟨F, ?_, ?_⟩
    · funext q
      rw [Function.iterate_succ_apply', ← hE]
      apply Prod.ext
      · rfl
      · change D.trans q.1 + D.aut q.1 (E.trans q.1) +
            D.aut q.1 (E.aut q.1 q.2) =
          D.trans q.1 + D.aut q.1 (E.trans q.1 + E.aut q.1 q.2)
        rw [map_add, add_assoc]
    · intro y p
      rw [Function.iterate_succ_apply, ← hp]
      apply affine_ext_eval
      intro x
      rw [AffineChar.pullback_eval, AffineChar.pullback_eval, AffineChar.pullback_eval]
      change p.eval (D.trans y + D.aut y (E.trans y) + D.aut y (E.aut y x)) =
        p.eval (D.trans y + D.aut y (E.trans y + E.aut y x))
      rw [map_add, add_assoc]

private def pathAverage {Z G : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G]
    (S : AffineSkewProduct R G) (p : Z → ℤ → AffineChar G)
    (a : Z → ℂ) (q : Z × G) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
    let qn := S.toFun^[n] q
    a qn.1 * (p qn.1 (n : ℤ)).eval qn.2

private lemma pathAverage_add {Z G : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G]
    (S : AffineSkewProduct R G) (p : Z → ℤ → AffineChar G)
    (a a' : Z → ℂ) (q : Z × G) (N : ℕ) :
    pathAverage S p (a + a') q N =
      pathAverage S p a q N + pathAverage S p a' q N := by
  simp only [pathAverage, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

private lemma finite_tendsto_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℂ) (L : ι → ℂ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop (α := ℕ)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma bounded_div_nat_tendsto_zero (w : ℕ → ℂ) (C : ℝ)
    (hw : ∀ n, ‖w n‖ ≤ C) :
    Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * w n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm (a := fun n : ℕ => (n : ℝ)⁻¹ * C)
  · intro n
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hw n) (by positivity)
  · simpa using ht.mul_const C

private lemma sum_Icc_one_eq_range (w : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, w i =
      (∑ i ∈ Finset.range (n + 1), w i) - w 0 := by
  have he : insert 0 (Finset.Icc 1 n) = Finset.range (n + 1) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [eq_sub_iff_add_eq, add_comm, ← Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 n), he]

private lemma residue_sum_identity (b : ℕ) (u : ℕ → ℂ) (N : ℕ) :
    (∑ r : Fin b, ∑ n ∈ Finset.Icc 1 N, u (b * n + r.val)) =
      (∑ i ∈ Finset.range (b * (N + 1)), u i) -
      ∑ i ∈ Finset.range b, u i := by
  let s := fun n => ∑ i ∈ Finset.range n, u i
  have hblock (n : ℕ) :
      ∑ r : Fin b, u (b * n + r.val) = s (b * (n + 1)) - s (b * n) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => u (b * n + r))]
    unfold s
    rw [Nat.mul_succ, Finset.sum_range_add]
    abel
  have htel (n : ℕ) :
      ∑ i ∈ Finset.range n, (s (b * (i + 1)) - s (b * i)) =
        s (b * n) - s 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      abel
  rw [Finset.sum_comm]
  simp only [hblock]
  rw [sum_Icc_one_eq_range, htel]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  change s (b * (N + 1)) - s 0 - (s b - s 0) = s (b * (N + 1)) - s b
  abel

private lemma residue_sum_error (b : ℕ) (hb : 1 ≤ b) (u : ℕ → ℂ)
    (hu : ∀ n, ‖u n‖ ≤ 1) (N : ℕ) :
    ‖(∑ n ∈ Finset.Icc 1 N, u n) -
      ∑ r : Fin b, ∑ n ∈ Finset.Icc 1 (N / b), u (b * n + r.val)‖ ≤
        3 * (b : ℝ) := by
  let s := fun n => ∑ i ∈ Finset.range n, u i
  have hgap (m l : ℕ) : ‖s (m + l) - s m‖ ≤ (l : ℝ) := by
    unfold s
    rw [Finset.sum_range_add, add_sub_cancel_left]
    calc
      _ ≤ ∑ i ∈ Finset.range l, ‖u (m + i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range l, (1 : ℝ) := Finset.sum_le_sum fun i _ => hu _
      _ = _ := by simp
  have hsmall : ‖s b - u 0‖ ≤ (b : ℝ) := by
    have h₁ := hgap 1 (b - 1)
    rw [show 1 + (b - 1) = b by omega] at h₁
    have hs : s 1 = u 0 := by simp [s]
    rw [hs] at h₁
    exact h₁.trans (by exact_mod_cast Nat.sub_le b 1)
  let m := b * (N / b)
  have hrem : N % b < b := Nat.mod_lt _ hb
  have hm : m + (N % b + 1) = N + 1 := by
    have h := Nat.mod_add_div N b
    unfold m
    omega
  have h₁ := hgap m (N % b + 1)
  rw [hm] at h₁
  have h₂ := hgap m b
  have h₃ : ‖s (N + 1) - s m‖ ≤ (b : ℝ) :=
    h₁.trans (by exact_mod_cast hrem)
  rw [sum_Icc_one_eq_range, residue_sum_identity, Nat.mul_succ]
  change ‖s (N + 1) - u 0 - (s (m + b) - s b)‖ ≤ _
  rw [show s (N + 1) - u 0 - (s (m + b) - s b) =
    (s (N + 1) - s m) - (s (m + b) - s m) + (s b - u 0) by abel]
  refine (norm_add_le _ _).trans ?_
  have h₄ := norm_sub_le (s (N + 1) - s m) (s (m + b) - s m)
  linarith

private lemma combine_residue_averages (b : ℕ) (hb : 1 ≤ b) (u : ℕ → ℂ)
    (hu : ∀ n, ‖u n‖ ≤ 1)
    (h : ∀ r : Fin b, ∃ L : ℂ, Tendsto
      (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u (b * n + r.val))
      atTop (𝓝 L)) :
    ∃ L : ℂ, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n)
      atTop (𝓝 L) := by
  choose L hL using h
  let v (r : Fin b) (N : ℕ) :=
    (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u (b * n + r.val)
  let w (N : ℕ) :=
    ∑ r : Fin b, ∑ n ∈ Finset.Icc 1 N, u (b * n + r.val)
  have hsum : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * w N) atTop
      (𝓝 (∑ r : Fin b, L r)) := by
    have ht := finite_tendsto_sum Finset.univ v L (fun r _ => hL r)
    simpa only [v, w, Finset.mul_sum] using ht
  have hd : Tendsto (fun N : ℕ => N / b) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n * b)] with N hN
    exact (Nat.le_div_iff_mul_le hb).2 hN
  have hrem : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ((N % b : ℕ) : ℂ))
      atTop (𝓝 0) := by
    apply bounded_div_nat_tendsto_zero _ (b : ℝ)
    intro N
    rw [Complex.norm_natCast]
    exact_mod_cast (Nat.mod_lt N hb).le
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hratio : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ((N / b : ℕ) : ℂ))
      atTop (𝓝 ((1 : ℂ) / b)) := by
    have ht := ((tendsto_const_nhds (x := (1 : ℂ))).sub hrem).div_const (b : ℂ)
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hm : ((N % b : ℕ) : ℂ) + (b : ℂ) * ((N / b : ℕ) : ℂ) = (N : ℂ) := by
      exact_mod_cast Nat.mod_add_div N b
    field_simp
    linear_combination -hm
  have hw : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * w (N / b)) atTop
      (𝓝 ((1 / (b : ℂ)) * ∑ r : Fin b, L r)) := by
    apply (hratio.mul (hsum.comp hd)).congr'
    filter_upwards [hd.eventually (eventually_ge_atTop 1)] with N hN
    have hn : ((N / b : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (show N / b ≠ 0 by omega)
    dsimp only [Function.comp_apply]
    field_simp
  have herr := bounded_div_nat_tendsto_zero
    (fun N => (∑ n ∈ Finset.Icc 1 N, u n) - w (N / b))
    (3 * (b : ℝ)) (residue_sum_error b hb u hu)
  refine ⟨(1 / (b : ℂ)) * ∑ r : Fin b, L r, ?_⟩
  have ht := hw.add herr
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with N
  ring

private lemma fixed_step_convergence {d k : ℕ} (hOne : OrderKStepOne d k)
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    (S : AffineSkewProduct R G) (D : Fin k → VerticalAffineMap Z G)
    (hcomm : CommutingVerticalFamily S D) (b : ℕ) (hb : 1 ≤ b)
    (p : Z → ℤ → AffineChar G) (hp : MeasurablePath p)
    (hrec : ∀ y, InRecurrenceStep d b (verticalPullbacks D y) (p y))
    (a : Z → ℂ) (ha : Measurable a) (hab : ∀ y, ‖a y‖ ≤ 1) :
    ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Tendsto (pathAverage S p a q) atTop (𝓝 L) := by
  obtain ⟨T, U, hT, hU⟩ := exists_skew_power S b
  have hT' : MeasurePreserving T ν ν := by
    rw [hT]
    exact hR.iterate b
  choose E hE hBE using fun i => exists_vertical_power (D i) b
  have hcomm' : CommutingVerticalFamily U E := by
    constructor
    · intro i j q
      rw [hE, hE]
      have hc : Function.Commute (D i).toFun (D j).toFun := hcomm.1 i j
      exact ((hc.iterate_left b).iterate_right b) q
    · intro i q
      rw [hU, hE]
      have hc : Function.Commute S.toFun (D i).toFun := hcomm.2 i
      exact ((hc.iterate_left b).iterate_right b) q
  let pr : Fin b → Z → ℤ → AffineChar G :=
    fun r y t => p y ((b : ℤ) * t + (r.val : ℤ))
  have hpr (r : Fin b) : MeasurablePath (pr r) := fun t => hp _
  have hr (r : Fin b) (y : Z) :
      InRecurrenceStep d 1 (verticalPullbacks E y) (pr r y) :=
    recurrence_restrict (r.val : ℤ) (verticalPullbacks D y) (verticalPullbacks E y)
      (fun i x => hBE i y x) (p y) (hrec y)
  have hS : MeasurePreserving S.toFun (ν.prod mG) (ν.prod mG) :=
    measurePreserving_affineSkew hR S
  have hres (r : Fin b) :
      ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Tendsto
        (pathAverage U (pr r) a (S.toFun^[r.val] q)) atTop (𝓝 L) := by
    exact (hS.iterate r.val).quasiMeasurePreserving.ae
      (hOne Z ν T hT' G mG hSep U E hcomm' (pr r) (hpr r) (hr r) a ha hab)
  filter_upwards [ae_all_iff.2 hres] with q hq
  let u : ℕ → ℂ := fun n =>
    a (S.toFun^[n] q).1 * (p (S.toFun^[n] q).1 (n : ℤ)).eval (S.toFun^[n] q).2
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    simpa [u, norm_mul, AffineChar.norm_eval] using hab (S.toFun^[n] q).1
  apply combine_residue_averages b hb u hu
  intro r
  obtain ⟨L, hL⟩ := hq r
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards with N
  unfold pathAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have he : U.toFun^[n] (S.toFun^[r.val] q) = S.toFun^[b * n + r.val] q := by
    rw [hU, Function.iterate_add_apply, Function.iterate_mul]
  dsimp only [pr, u]
  rw [he, Nat.cast_add, Nat.cast_mul]

open scoped ENNReal

private lemma ae_birkhoff_approximation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → Ω)
    (hT : MeasurePreserving T μ μ)
    (u : Ω → ℕ → ℂ) (v : ℕ → Ω → ℕ → ℂ)
    (g : ℕ → Ω → ℝ) (hm : ∀ j, Measurable (g j))
    (hn : ∀ j q, 0 ≤ g j q)
    (hb : ∀ j, ∃ M : ℝ, ∀ q, g j q ≤ M)
    (hs : Tendsto (fun j => ∫⁻ q, ENNReal.ofReal (g j q) ∂μ) atTop (𝓝 0))
    (he : ∀ j q N, ‖u q N - v j q N‖ ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g j (T^[n] q)) :
    ∀ᵐ q ∂μ, ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ N in atTop, ‖u q N - v j q N‖ < ε := by
  let A (j : ℕ) (q : Ω) (N : ℕ) := ENNReal.ofReal
    ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g j (T^[n] q))
  let H (j : ℕ) (q : Ω) := limsup (A j q) atTop
  have hmA (j N : ℕ) : Measurable (fun q => A j q N) := by
    unfold A
    apply Measurable.ennreal_ofReal
    apply Measurable.const_mul
    apply Finset.measurable_fun_sum
    intro n _
    exact (hm j).comp (hT.measurable.iterate n)
  have hmH (j : ℕ) : Measurable (H j) := by
    change Measurable (fun q => limsup (A j q) atTop)
    simp only [limsup_eq_iInf_iSup_of_nat]
    apply Measurable.iInf
    intro M
    apply Measurable.iSup
    intro N
    apply Measurable.iSup
    intro _
    exact hmA j N
  have hmI : Measurable (fun q => ⨅ j, H j q) :=
    Measurable.iInf hmH
  have hI : (∫⁻ q, ⨅ j, H j q ∂μ) = 0 := by
    refine le_antisymm ?_ bot_le
    apply ge_of_tendsto hs
    filter_upwards with j
    exact (lintegral_mono (fun q => iInf_le (fun i => H i q) j)).trans
      (lintegral_limsup_birkhoff_le μ T hT (g j) (hm j) (hn j) (hb j))
  filter_upwards [(lintegral_eq_zero_iff hmI).1 hI] with q hq
  intro ε hε
  have ht : (⨅ j, H j q) < ENNReal.ofReal ε := by
    change (⨅ j, H j q) = 0 at hq
    rw [hq]
    exact ENNReal.ofReal_pos.2 hε
  obtain ⟨j, hj⟩ := iInf_lt_iff.mp ht
  change limsup (A j q) atTop < _ at hj
  rw [limsup_eq_iInf_iSup_of_nat] at hj
  obtain ⟨M, hM⟩ := iInf_lt_iff.mp hj
  refine ⟨j, ?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN
  have hN' : A j q N < ENNReal.ofReal ε :=
    lt_of_le_of_lt (le_iSup_of_le N (le_iSup (fun (_ : N ≥ M) => A j q N) hN)) hM
  exact lt_of_le_of_lt (he j q N) ((ENNReal.ofReal_lt_ofReal_iff hε).1 hN')

private lemma converges_of_eventual_approx (u : ℕ → ℂ) (v : ℕ → ℕ → ℂ)
    (hclose : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ N in atTop, ‖u N - v j N‖ < ε)
    (hconv : ∀ j, ∃ L : ℂ, Tendsto (v j) atTop (𝓝 L)) :
    ∃ L : ℂ, Tendsto u atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := hclose (ε / 4) (by positivity)
  obtain ⟨L, hL⟩ := hconv j
  have hnear : ∀ᶠ n in atTop, dist (u n) L < ε / 2 := by
    filter_upwards [hj, Metric.tendsto_nhds.1 hL (ε / 4) (by positivity)] with n hn hn'
    rw [← dist_eq_norm] at hn
    exact lt_of_le_of_lt (dist_triangle _ (v j n) _) (by linarith)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hnear
  refine ⟨M, ?_⟩
  intro n hn m hm
  have hn' := hM n hn
  have hm' := hM m hm
  rw [dist_comm] at hm'
  exact lt_of_le_of_lt (dist_triangle _ L _) (by linarith)

private lemma path_mask_close
    {Z : Type} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (S : AffineSkewProduct R G) (p : Z → ℤ → AffineChar G)
    (a : Z → ℂ) (ha : Measurable a) (hab : ∀ y, ‖a y‖ ≤ 1)
    (F : ℕ → Set Z) (hF : ∀ j, MeasurableSet (F j))
    (hmono : Monotone F) (hcover : ∀ y, a y ≠ 0 → ∃ j, y ∈ F j) :
    ∀ᵐ q ∂(ν.prod mG), ∀ ε : ℝ, 0 < ε → ∃ j, ∀ᶠ N in atTop,
      ‖pathAverage S p a q N - pathAverage S p ((F j).indicator a) q N‖ < ε := by
  let g (j : ℕ) (q : Z × G) := ‖a q.1 - (F j).indicator a q.1‖
  have hm (j : ℕ) : Measurable (g j) :=
    ((ha.comp measurable_fst).sub ((ha.indicator (hF j)).comp measurable_fst)).norm
  have hn (j : ℕ) (q : Z × G) : 0 ≤ g j q := norm_nonneg _
  have hb (j : ℕ) (q : Z × G) : g j q ≤ 1 := by
    by_cases h : q.1 ∈ F j
    · simp [g, Set.indicator_of_mem h]
    · simpa [g, Set.indicator_of_notMem h] using hab q.1
  have hs : Tendsto (fun j => ∫⁻ q, ENNReal.ofReal (g j q) ∂(ν.prod mG))
      atTop (𝓝 0) := by
    have hlim : ∀ᵐ q ∂(ν.prod mG),
        Tendsto (fun j => ENNReal.ofReal (g j q)) atTop (𝓝 ((fun _ : Z × G => (0 : ℝ≥0∞)) q)) := by
      filter_upwards with q
      by_cases h : a q.1 = 0
      · apply tendsto_const_nhds.congr'
        filter_upwards with j
        by_cases hj : q.1 ∈ F j
        · simp [g, Set.indicator_of_mem hj]
        · simp [g, Set.indicator_of_notMem hj, h]
      · obtain ⟨j, hj⟩ := hcover q.1 h
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop j] with i hi
        simp [g, Set.indicator_of_mem (hmono hi hj)]
    have ht := tendsto_lintegral_of_dominated_convergence
      (μ := ν.prod mG) (F := fun j q => ENNReal.ofReal (g j q))
      (f := fun _ => 0) (fun _ => 1)
      (fun j => (hm j).ennreal_ofReal)
      (fun j => Eventually.of_forall fun q => by
        simpa using ENNReal.ofReal_le_ofReal (hb j q))
      (by simp) hlim
    simpa using ht
  refine ae_birkhoff_approximation (ν.prod mG) S.toFun
    (measurePreserving_affineSkew hR S)
    (pathAverage S p a) (fun j => pathAverage S p ((F j).indicator a))
    g hm hn (fun j => ⟨1, hb j⟩) hs ?_
  intro j q N
  unfold pathAverage
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro n _
  dsimp only
  rw [← sub_mul, norm_mul, AffineChar.norm_eval, mul_one]

private lemma path_mask_approximation
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (S : AffineSkewProduct R G) (p : Z → ℤ → AffineChar G)
    (hp : MeasurablePath p) (a : Z → ℂ) (ha : Measurable a)
    (hab : ∀ y, ‖a y‖ ≤ 1)
    (E : ℕ → Set Z) (hE : ∀ j, MeasurableSet (E j))
    (hcover : ∀ y, ∃ j, y ∈ E j)
    (hpiece : ∀ (j : ℕ) (F : Set Z), MeasurableSet F → F ⊆ E j →
      ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ,
        Tendsto (pathAverage S p (F.indicator a) q) atTop (𝓝 L)) :
    ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Tendsto (pathAverage S p a q) atTop (𝓝 L) := by
  let F : ℕ → Set Z := fun j => {y | ∃ i : ℕ, i < j ∧ y ∈ E i}
  have hzero : F 0 = ∅ := by ext y; simp [F]
  have hsucc (j : ℕ) : F (j + 1) = F j ∪ E j := by
    ext y
    simp only [F, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨i, hi, hy⟩
      by_cases h : i = j
      · exact Or.inr (h ▸ hy)
      · exact Or.inl ⟨i, by omega, hy⟩
    · rintro (⟨i, hi, hy⟩ | hy)
      · exact ⟨i, by omega, hy⟩
      · exact ⟨j, by omega, hy⟩
  have hF (j : ℕ) : MeasurableSet (F j) := by
    induction j with
    | zero => rw [hzero]; exact MeasurableSet.empty
    | succ j ih => rw [hsucc]; exact ih.union (hE j)
  have hm : Monotone F := by
    intro i j hij y hy
    obtain ⟨n, hn, hny⟩ := hy
    exact ⟨n, lt_of_lt_of_le hn hij, hny⟩
  have hc (y : Z) (_ : a y ≠ 0) : ∃ j, y ∈ F j := by
    obtain ⟨j, hj⟩ := hcover y
    exact ⟨j + 1, j, by omega, hj⟩
  have hconv (j : ℕ) :
      ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ,
        Tendsto (pathAverage S p ((F j).indicator a) q) atTop (𝓝 L) := by
    induction j with
    | zero =>
      filter_upwards with q
      refine ⟨0, ?_⟩
      have hfun : pathAverage S p ((F 0).indicator a) q = fun _ => 0 := by
        funext N
        simp [hzero, pathAverage]
      rw [hfun]
      exact tendsto_const_nhds
    | succ j ih =>
      have hd := hpiece j (E j \ F j) ((hE j).diff (hF j)) Set.diff_subset
      have he : (F (j + 1)).indicator a =
          (F j).indicator a + (E j \ F j).indicator a := by
        rw [hsucc]
        funext y
        by_cases h₁ : y ∈ F j <;> by_cases h₂ : y ∈ E j <;>
          simp [Set.indicator, h₁, h₂]
      filter_upwards [ih, hd] with q hq hq'
      obtain ⟨L, hL⟩ := hq
      obtain ⟨L', hL'⟩ := hq'
      refine ⟨L + L', ?_⟩
      rw [he]
      exact (hL.add hL').congr' (Eventually.of_forall fun N =>
        (pathAverage_add S p _ _ q N).symm)
  filter_upwards [path_mask_close ν R hR mG S p a ha hab F hF hm hc,
    ae_all_iff.2 hconv] with q hq hq'
  exact converges_of_eventual_approx _ (fun j => pathAverage S p ((F j).indicator a) q)
    hq hq'

/-- Step-one reduction at any order `k`: `OrderKStepOne d k` implies `OrderKConvergence d k`. -/
theorem orderK_of_stepOne (d k : ℕ) :
    OrderKStepOne d k → OrderKConvergence d k := by
  intro hOne Z _ _ ν _ R hR G _ _ _ _ _ _ _ _ mG _ _ hSep S D hcomm p hp hrec a ha hab
  let E : ℕ → Set Z :=
    fun j => {y | InRecurrenceStep d (j + 1) (verticalPullbacks D y) (p y)}
  have hE (j : ℕ) : MeasurableSet (E j) :=
    measurable_recurrence_step d (j + 1) D hp
  have hcover (y : Z) : ∃ j, y ∈ E j := by
    obtain ⟨b, hb, h⟩ := hrec y
    cases b with
    | zero => omega
    | succ j => exact ⟨j, h⟩
  apply path_mask_approximation ν R hR mG S p hp a ha hab E hE hcover
  intro j F hF hFE
  let p' : Z → ℤ → AffineChar G := fun y => if y ∈ F then p y else 0
  have hp' : MeasurablePath p' := by
    intro t
    have he : (fun q : Z × G => (p' q.1 t).eval q.2) =
        fun q : Z × G => if q.1 ∈ F then (p q.1 t).eval q.2 else 1 := by
      funext q
      by_cases h : q.1 ∈ F <;> simp [p', h, AffineChar.eval_zero]
    rw [he]
    exact Measurable.ite (hF.preimage measurable_fst) (hp t) measurable_const
  have hrec' (y : Z) :
      InRecurrenceStep d (j + 1) (verticalPullbacks D y) (p' y) := by
    by_cases h : y ∈ F
    · simp only [p', if_pos h]
      exact hFE h
    · simp only [p', if_neg h]
      exact recurrence_zero _ _ _
  have hb' (y : Z) : ‖F.indicator a y‖ ≤ 1 := by
    by_cases h : y ∈ F
    · simpa [Set.indicator_of_mem h] using hab y
    · simp [Set.indicator_of_notMem h]
  have hconv := fixed_step_convergence hOne ν R hR mG hSep S D hcomm
    (j + 1) (by omega) p' hp' hrec' (F.indicator a) (ha.indicator hF) hb'
  filter_upwards [hconv] with q hq
  obtain ⟨L, hL⟩ := hq
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards with N
  unfold pathAverage
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  by_cases h : (S.toFun^[n] q).1 ∈ F
  · simp [p', h]
  · simp [Set.indicator_of_notMem h]

private lemma diffPow_commute {M : Type*} [AddCommGroup M] (a b : ℕ)
    (A B : M ≃+ M) (hc : ∀ x, A (B x) = B (A x)) (f : ℤ → M) :
    diffPow a A (diffPow b B f) = diffPow b B (diffPow a A f) := by
  have h : Function.Commute A B := hc
  have hh := (h.iterate_left a).iterate_right b
  funext t
  simp only [diffPow, iterate_map_sub]
  rw [hh (f t), show t + (a : ℤ) + b = t + (b : ℤ) + a by ring]
  abel

private lemma diffPow_prod_commute {M : Type*} [AddCommGroup M] (a b : ℕ)
    (A : M ≃+ M) {k : ℕ} (B : Fin k → M ≃+ M)
    (hc : ∀ i x, A (B i x) = B i (A x)) (f : ℤ → M) :
    diffPow a A (diffPowProd b B f) = diffPowProd b B (diffPow a A f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diffPowProd, diffPowProd, diffPow_commute a b A (B 0) (hc 0),
      ih (fun i => B i.succ) (fun i => hc i.succ)]

private lemma diffPowProd_last {M : Type*} [AddCommGroup M] (b : ℕ)
    {k : ℕ} (B : Fin (k + 1) → M ≃+ M) (f : ℤ → M) :
    diffPowProd b B f =
      diffPowProd b (fun i : Fin k => B i.castSucc) (diffPow b (B (Fin.last k)) f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (diffPow b (B 0)) (ih (fun i => B i.succ))

private def plainDiff {M : Type*} [AddCommGroup M] (b : ℕ) (f : ℤ → M) : ℤ → M :=
  fun t => f (t + (b : ℤ)) - f t

private def scalarFlat {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (b : ℕ) : ℕ → (ℤ → AffineChar G) → Prop
  | 0, f => f = 0
  | r + 1, f => (∀ t, (f t).isScalar) ∧ scalarFlat b r (plainDiff b f)

private lemma scalarFlat_scalar {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {b r : ℕ} {f : ℤ → AffineChar G} (hf : scalarFlat b r f) :
    ∀ t, (f t).isScalar := by
  cases r with
  | zero =>
    change f = 0 at hf
    subst f
    intro t
    rfl
  | succ r => exact hf.1

private lemma scalarFlat_iff {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (b r : ℕ) (f : ℤ → AffineChar G) :
    scalarFlat b r f ↔ (∀ t, (f t).isScalar) ∧
      scalarDiffPow b r (fun t => (f t).const) = fun _ => 1 := by
  induction r generalizing f with
  | zero =>
    rw [scalarFlat, scalarDiffPow]
    constructor
    · intro h
      subst f
      exact ⟨fun _ => rfl, rfl⟩
    · rintro ⟨h, hc⟩
      funext t
      exact AffineChar.ext (h t) (congrFun hc t)
  | succ r ih =>
    rw [scalarFlat, ih, ← scalarDiff_front]
    have hconst :
        (fun t => (plainDiff b f t).const) =
          scalarDiffPow b 1 (fun t => (f t).const) := by
      funext t
      simp [plainDiff, scalarDiffPow, div_eq_mul_inv]
    rw [hconst]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · rintro ⟨h, hc⟩
      refine ⟨h, ?_, hc⟩
      intro t
      have ha := h (t + (b : ℤ))
      have hb := h t
      unfold AffineChar.isScalar at ha hb ⊢
      simp [plainDiff, ha, hb]

private lemma recurrence_iff_flat {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (d b : ℕ) {k : ℕ} (B : Fin k → AffineChar G ≃+ AffineChar G)
    (f : ℤ → AffineChar G) :
    InRecurrenceStep d b B f ↔ scalarFlat b (d + 1 - k) (diffPowProd b B f) := by
  unfold InRecurrenceStep
  dsimp only
  by_cases hk : k ≤ d
  · rw [if_pos hk, show d + 1 - k = d - k + 1 by omega, scalarFlat_iff]
  · rw [if_neg hk, show d + 1 - k = 0 by omega, scalarFlat]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      intro t
      rfl

private lemma scalarFlat_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (b r : ℕ) : scalarFlat b r (0 : ℤ → AffineChar G) := by
  rw [scalarFlat_iff]
  exact ⟨fun _ => rfl, scalarDiff_one b r⟩

private lemma scalarFlat_add {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {b r : ℕ} {f g : ℤ → AffineChar G}
    (hf : scalarFlat b r f) (hg : scalarFlat b r g) : scalarFlat b r (f + g) := by
  induction r generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    rw [hf, hg, zero_add]
    exact scalarFlat_zero _ _
  | succ r ih =>
    rw [scalarFlat] at hf hg ⊢
    constructor
    · intro t
      have h₁ := hf.1 t
      have h₂ := hg.1 t
      unfold AffineChar.isScalar at h₁ h₂ ⊢
      simp [h₁, h₂]
    · have he : plainDiff b (f + g) = plainDiff b f + plainDiff b g := by
        funext t
        simp only [plainDiff, Pi.add_apply]
        abel
      rw [he]
      exact ih hf.2 hg.2

private lemma scalarFlat_sub {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {b r : ℕ} {f g : ℤ → AffineChar G}
    (hf : scalarFlat b r f) (hg : scalarFlat b r g) : scalarFlat b r (f - g) := by
  induction r generalizing f g with
  | zero =>
    change f = 0 at hf
    change g = 0 at hg
    rw [hf, hg, sub_zero]
    exact scalarFlat_zero _ _
  | succ r ih =>
    rw [scalarFlat] at hf hg ⊢
    constructor
    · intro t
      have h₁ := hf.1 t
      have h₂ := hg.1 t
      unfold AffineChar.isScalar at h₁ h₂ ⊢
      simp [h₁, h₂]
    · have he : plainDiff b (f - g) = plainDiff b f - plainDiff b g := by
        funext t
        simp only [plainDiff, Pi.sub_apply]
        abel
      rw [he]
      exact ih hf.2 hg.2

private lemma scalarFlat_shift {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {b r : ℕ} {f : ℤ → AffineChar G} (hf : scalarFlat b r f) (s : ℤ) :
    scalarFlat b r (fun t => f (t + s)) := by
  induction r generalizing f with
  | zero =>
    change f = 0 at hf
    subst f
    rfl
  | succ r ih =>
    rw [scalarFlat] at hf ⊢
    refine ⟨fun t => hf.1 _, ?_⟩
    have he : plainDiff b (fun t => f (t + s)) = fun t => plainDiff b f (t + s) := by
      funext t
      simp only [plainDiff]
      rw [show t + (b : ℤ) + s = t + s + (b : ℤ) by ring]
    rw [he]
    exact ih hf.2

private lemma scalarFlat_raise_diff {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {a r : ℕ} (B : AffineChar G ≃+ AffineChar G)
    (hB : ∀ p, p.isScalar → B p = p) (f : ℤ → AffineChar G)
    (hf : scalarFlat a r (diffPow 1 B f)) (b : ℕ) :
    scalarFlat a r (diffPow b B f) := by
  induction b with
  | zero =>
    have he : diffPow 0 B f = 0 := by
      funext t
      simp [diffPow]
    rw [he]
    exact scalarFlat_zero _ _
  | succ b ih =>
    have he : diffPow (b + 1) B f =
        (fun t => diffPow 1 B f (t + (b : ℤ))) + diffPow b B f := by
      funext t
      have hb := hB _ (scalarFlat_scalar ih t)
      change B (f (t + (b : ℤ)) - B^[b] (f t)) =
        f (t + (b : ℤ)) - B^[b] (f t) at hb
      rw [map_sub] at hb
      simp only [diffPow, Pi.add_apply, Nat.cast_succ, Nat.cast_one,
        Function.iterate_one, Function.iterate_succ_apply']
      rw [← add_assoc]
      calc
        f (t + ↑b + 1) - B (B^[b] (f t)) =
            (f (t + ↑b + 1) - B (f (t + ↑b))) +
              (B (f (t + ↑b)) - B (B^[b] (f t))) := by abel
        _ = _ := by rw [hb]; simp
    rw [he]
    exact scalarFlat_add (scalarFlat_shift hf _) ih

private lemma scalarFlat_change_step {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {r : ℕ} {f : ℤ → AffineChar G} (hf : scalarFlat 1 r f) (b : ℕ) :
    scalarFlat b r f := by
  induction r generalizing f with
  | zero => exact hf
  | succ r ih =>
    rw [scalarFlat] at hf ⊢
    refine ⟨hf.1, ih ?_⟩
    let A := AddEquiv.refl (AffineChar G)
    have hA (p : AffineChar G) (_ : p.isScalar) : A p = p := rfl
    have he (n : ℕ) : diffPow n A f = plainDiff n f := by
      funext t
      have hi (x : AffineChar G) : A^[n] x = x := by
        induction n with
        | zero => rfl
        | succ n ih' =>
          rw [Function.iterate_succ_apply', ih']
          rfl
      simp only [diffPow, plainDiff, hi]
    rw [← he]
    apply scalarFlat_raise_diff A hA f
    rw [he]
    exact hf.2

private lemma scalarFlat_raise_prod {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {a r k : ℕ} (B : Fin k → AffineChar G ≃+ AffineChar G)
    (hcomm : ∀ i j p, B i (B j p) = B j (B i p))
    (hscal : ∀ i p, p.isScalar → B i p = p)
    (f : ℤ → AffineChar G) (hf : scalarFlat a r (diffPowProd 1 B f))
    (b : ℕ) : scalarFlat a r (diffPowProd b B f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih =>
    let C : Fin k → AffineChar G ≃+ AffineChar G := fun i => B i.succ
    have hc (i : Fin k) (p : AffineChar G) : B 0 (C i p) = C i (B 0 p) :=
      hcomm 0 i.succ p
    change scalarFlat a r (diffPow 1 (B 0) (diffPowProd 1 C f)) at hf
    have h₁ := scalarFlat_raise_diff (B 0) (hscal 0) _ hf b
    rw [diffPow_prod_commute b 1 (B 0) C hc] at h₁
    change scalarFlat a r (diffPow b (B 0) (diffPowProd b C f))
    rw [diffPow_prod_commute b b (B 0) C hc]
    exact ih C (fun i j => hcomm i.succ j.succ) (fun i => hscal i.succ) _ h₁

private lemma scalar_on_ap_prod {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {k : ℕ} (B : Fin k → AffineChar G ≃+ AffineChar G)
    (hscal : ∀ i p, p.isScalar → B i p = p)
    (f : ℤ → AffineChar G) (t₀ : ℤ) (H : ℕ)
    (hvan : ∀ m : ℤ, (f (t₀ + m * (H : ℤ))).isScalar) :
    ∀ m : ℤ, (diffPowProd H B f (t₀ + m * (H : ℤ))).isScalar := by
  induction k with
  | zero => exact hvan
  | succ k ih =>
    let C : Fin k → AffineChar G ≃+ AffineChar G := fun i => B i.succ
    let u := diffPowProd H C f
    have hu : ∀ m : ℤ, (u (t₀ + m * (H : ℤ))).isScalar :=
      ih C (fun i => hscal i.succ)
    intro m
    have hfix : (B 0)^[H] (u (t₀ + m * (H : ℤ))) = u (t₀ + m * (H : ℤ)) :=
      Function.iterate_fixed (hscal 0 _ (hu m)) H
    change (u (t₀ + m * (H : ℤ) + H) -
      (B 0)^[H] (u (t₀ + m * (H : ℤ)))).isScalar
    rw [hfix, show t₀ + m * (H : ℤ) + H = t₀ + (m + 1) * H by ring]
    have h₁ := hu (m + 1)
    have h₂ := hu m
    unfold AffineChar.isScalar at h₁ h₂ ⊢
    simp [h₁, h₂]

private lemma scalarFlat_of_first_difference {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] {r : ℕ} (B : AffineChar G ≃+ AffineChar G)
    (hB : ∀ p, p.isScalar → B p = p) (u : ℤ → AffineChar G)
    (hu : scalarFlat 1 r (diffPow 1 B u)) (t₀ : ℤ) (h₀ : (u t₀).isScalar) :
    scalarFlat 1 (r + 1) u := by
  have hs : ∀ t, (u t).isScalar := by
    apply all_int_of_step (fun t => (u t).isScalar) t₀ h₀
    intro t
    have hd := scalarFlat_scalar hu t
    have he : (u (t + 1)).char = (B (u t)).char := by
      unfold AffineChar.isScalar at hd
      simp only [diffPow, Nat.cast_one, Function.iterate_one, AffineChar.sub_char] at hd
      exact div_eq_one.mp hd
    constructor
    · intro h
      have h' : (B (u t)).isScalar := by
        unfold AffineChar.isScalar
        rw [← he]
        exact h
      have hb : B (u t) = u t := B.injective (hB _ h')
      rwa [← hb]
    · intro h
      unfold AffineChar.isScalar
      rw [he, hB _ h]
      exact h
  rw [scalarFlat]
  refine ⟨hs, ?_⟩
  have he : diffPow 1 B u = plainDiff 1 u := by
    funext t
    simp only [diffPow, Function.iterate_one, hB _ (hs t), plainDiff]
  rwa [he] at hu

/-- Lower-order criterion (§3.2): if `f` lies in `R_k(y; 1)` (`1 ≤ k ≤ d + 1`) for commuting
automorphisms `B_1, ..., B_k` fixing scalars, and `(f t).char = 1` on a full two-sided AP
`t₀ + H ℤ` (`H ≥ 1`), then `f` lies in `R_{k - 1}(y; H)` (for the first `k - 1` maps). -/
theorem mem_lower_of_char_vanishes_on_ap {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (B : Fin k → AffineChar G ≃+ AffineChar G)
    (hcomm : ∀ i j p, B i (B j p) = B j (B i p))
    (hscal : ∀ i p, p.isScalar → B i p = p)
    (f : ℤ → AffineChar G)
    (hf : InRecurrenceStep d 1 B f)
    (t₀ : ℤ) (H : ℕ) (hH : 1 ≤ H)
    (hvan : ∀ m : ℤ, (f (t₀ + m * (H : ℤ))).isScalar) :
    InRecurrenceStep d H (fun i : Fin (k - 1) => B ⟨i.1, by omega⟩) f := by
  cases k with
  | zero => omega
  | succ k =>
    let C : Fin k → AffineChar G ≃+ AffineChar G := fun i => B i.castSucc
    let A := B (Fin.last k)
    have hC (i j : Fin k) (p : AffineChar G) :
        C i (C j p) = C j (C i p) := hcomm i.castSucc j.castSucc p
    have hCs (i : Fin k) (p : AffineChar G) (hp : p.isScalar) :
        C i p = p := hscal i.castSucc p hp
    have hA (p : AffineChar G) (hp : p.isScalar) : A p = p :=
      hscal (Fin.last k) p hp
    have hAC (i : Fin k) (p : AffineChar G) :
        A (C i p) = C i (A p) := hcomm (Fin.last k) i.castSucc p
    rw [recurrence_iff_flat, diffPowProd_last] at hf
    have h₁ : scalarFlat 1 (d + 1 - (k + 1))
        (diffPowProd H C (diffPow 1 A f)) :=
      scalarFlat_raise_prod C hC hCs _ hf H
    rw [← diffPow_prod_commute 1 H A C hAC] at h₁
    have h₀ : (diffPowProd H C f t₀).isScalar := by
      simpa using scalar_on_ap_prod C hCs f t₀ H hvan 0
    have h₂ := scalarFlat_of_first_difference A hA _ h₁ t₀ h₀
    change InRecurrenceStep d H C f
    rw [recurrence_iff_flat, show d + 1 - k = d + 1 - (k + 1) + 1 by omega]
    exact scalarFlat_change_step h₂ H

/-- Two visits `n, m` have the same initial label at `y` iff `P_{y, n} p_{R^n y} - P_{y, m} p_{R^m y}`
lies in `R_{k-1}(y)` (using the first `k - 1` vertical maps `D`). -/
def SameInitialLabel {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] {d k : ℕ} (hk : 1 ≤ k)
    (S : AffineSkewProduct R G) (D : Fin k → VerticalAffineMap Z G)
    (p : Z → ℤ → AffineChar G) (y : Z) (n m : ℤ) : Prop :=
  InRecurrence d (fun i : Fin (k - 1) => verticalPullbacks D y ⟨i.1, by omega⟩)
    (fun t => transportPath S y n (p (intIter R n y)) t -
              transportPath S y m (p (intIter R m y)) t)

/-- The recurrent base domain `D_rec`: base points `y` whose label at time `0` recurs
infinitely often in the forward direction. -/
def recurrentDomain {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] {d k : ℕ} (hk : 1 ≤ k)
    (S : AffineSkewProduct R G) (D : Fin k → VerticalAffineMap Z G)
    (p : Z → ℤ → AffineChar G) : Set Z :=
  { y : Z | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ SameInitialLabel (d := d) hk S D p y 0 (n : ℤ) }

private lemma fiberIterNat_spec {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (S : AffineSkewProduct R G) (n : ℕ) (y : Z) (x : G) :
    S.toFun^[n] (y, x) =
      (R^[n] y, (fiberIterNat S n y).1 + (fiberIterNat S n y).2 x) := by
  induction n with
  | zero => simp [fiberIterNat]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [AffineSkewProduct.toFun, fiberIterNat, map_add]
    congr 1
    exact (add_assoc _ _ _).symm

private lemma transport_eval_nat {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (S : AffineSkewProduct R G)
    (p : Z → ℤ → AffineChar G) (n : ℕ) (t : ℤ) (q : Z × G) :
    (transportPath S q.1 (n : ℤ) (p (intIter R (n : ℤ) q.1)) t).eval q.2 =
      (p (S.toFun^[n] q).1 (t + (n : ℤ))).eval (S.toFun^[n] q).2 := by
  rcases q with ⟨y, x⟩
  rw [fiberIterNat_spec]
  simp only [transportPath, fiberIter, intIter, AffineChar.pullback_eval]

private lemma transport_zero {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (S : AffineSkewProduct R G)
    (p : Z → ℤ → AffineChar G) (y : Z) :
    transportPath S y 0 (p (intIter R 0 y)) = p y := by
  funext t
  apply affine_ext_eval
  intro x
  simpa using transport_eval_nat S p 0 t (y, x)

private lemma measurable_transported_nat {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (S : AffineSkewProduct R G) (p : Z → ℤ → AffineChar G)
    (hp : MeasurablePath p) (n : ℕ) :
    MeasurablePath (fun y => transportPath S y (n : ℤ) (p (intIter R (n : ℤ) y))) := by
  have hS : Measurable S.toFun :=
    (R.measurable.comp measurable_fst).prodMk
      ((S.measurable_trans.comp measurable_fst).add S.measurable_aut_apply)
  intro t
  simp only [transport_eval_nat]
  exact (hp (t + (n : ℤ))).comp (hS.iterate n)

private lemma measurable_label_nat {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d k : ℕ} (hk : 1 ≤ k) (S : AffineSkewProduct R G)
    (D : Fin k → VerticalAffineMap Z G) (p : Z → ℤ → AffineChar G)
    (hp : MeasurablePath p) (n m : ℕ) :
    MeasurableSet {y | SameInitialLabel (d := d) hk S D p y (n : ℤ) (m : ℤ)} := by
  let D' : Fin (k - 1) → VerticalAffineMap Z G := fun i => D ⟨i.val, by omega⟩
  exact measurable_recurrence d D'
    (measurablePath_sub (measurable_transported_nat S p hp n)
      (measurable_transported_nat S p hp m))

private lemma measurable_recurrent_domain {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {d k : ℕ} (hk : 1 ≤ k) (S : AffineSkewProduct R G)
    (D : Fin k → VerticalAffineMap Z G) (p : Z → ℤ → AffineChar G)
    (hp : MeasurablePath p) :
    MeasurableSet (recurrentDomain (d := d) hk S D p) := by
  unfold recurrentDomain
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro N
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro n
  by_cases h₁ : N ≤ n
  · by_cases h₂ : 1 ≤ n
    · simpa [h₁, h₂] using measurable_label_nat (d := d) hk S D p hp 0 n
    · simp [h₂]
  · simp [h₁]

private lemma vertical_commute_pullback {Z : Type*} [MeasurableSpace Z]
    {R : Z ≃ᵐ Z} {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] {k : ℕ}
    {S : AffineSkewProduct R G} {D : Fin k → VerticalAffineMap Z G}
    (hc : CommutingVerticalFamily S D) (y : Z) (i j : Fin k) (p : AffineChar G) :
    verticalPullbacks D y i (verticalPullbacks D y j p) =
      verticalPullbacks D y j (verticalPullbacks D y i p) := by
  apply affine_ext_eval
  intro x
  simp only [verticalPullbacks, AffineChar.pullback_eval]
  exact congrArg (fun q : Z × G => p.eval q.2) (hc.1 j i (y, x))

private lemma vertical_scalar_pullback {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] {k : ℕ}
    (D : Fin k → VerticalAffineMap Z G) (y : Z) (i : Fin k)
    (p : AffineChar G) (hp : p.isScalar) :
    verticalPullbacks D y i p = p :=
  AffineChar.pullback_isScalar _ _ _ hp

private lemma recurrence_sub {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {d b k : ℕ} {B : Fin k → AffineChar G ≃+ AffineChar G}
    {f g : ℤ → AffineChar G} (hf : InRecurrenceStep d b B f)
    (hg : InRecurrenceStep d b B g) :
    InRecurrenceStep d b B (f - g) := by
  rw [recurrence_iff_flat] at hf hg ⊢
  rw [diffPowProd_sub]
  exact scalarFlat_sub hf hg

private lemma transport_prod_one {M : Type*} [AddCommGroup M]
    {k : ℕ} (A B : Fin k → M ≃+ M) (P : M ≃+ M)
    (hP : ∀ i x, P (B i x) = A i (P x)) (s : ℤ) (f : ℤ → M) :
    diffPowProd 1 A (fun t => P (f (t + s))) =
      fun t => P (diffPowProd 1 B f (t + s)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diffPowProd, ih (fun i => A i.succ) (fun i => B i.succ)
      (fun i => hP i.succ)]
    funext t
    rw [diffPowProd]
    simp only [diffPow, Nat.cast_one, Function.iterate_one, map_sub, hP]
    rw [show t + 1 + s = t + s + 1 by ring]

private lemma transport_recurrence_one {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] {d k : ℕ}
    (A B : Fin k → AffineChar G ≃+ AffineChar G)
    (P : AffineChar G ≃+ AffineChar G)
    (hP : ∀ i x, P (B i x) = A i (P x))
    (hPs : ∀ x, x.isScalar → P x = x)
    (s : ℤ) (f : ℤ → AffineChar G) (hf : InRecurrenceStep d 1 B f) :
    InRecurrenceStep d 1 A (fun t => P (f (t + s))) := by
  rw [recurrence_iff_flat] at hf ⊢
  rw [transport_prod_one A B P hP]
  have he : (fun t => P (diffPowProd 1 B f (t + s))) =
      fun t => diffPowProd 1 B f (t + s) := by
    funext t
    exact hPs _ (scalarFlat_scalar hf _)
  rw [he]
  exact scalarFlat_shift hf s

private lemma transported_recurrence_nat {Z : Type*} [MeasurableSpace Z]
    {R : Z ≃ᵐ Z} {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] {d k : ℕ}
    {S : AffineSkewProduct R G} {D : Fin k → VerticalAffineMap Z G}
    (hc : CommutingVerticalFamily S D) (p : Z → ℤ → AffineChar G)
    (hp : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (y : Z) (n : ℕ) :
    InRecurrenceStep d 1 (verticalPullbacks D y)
      (transportPath S y (n : ℤ) (p (intIter R (n : ℤ) y))) := by
  let P := AffineChar.pullback (fiberIterNat S n y).1 (fiberIterNat S n y).2
  have hi (i : Fin k) (u : AffineChar G) :
      P (verticalPullbacks D (R^[n] y) i u) = verticalPullbacks D y i (P u) := by
    apply affine_ext_eval
    intro x
    have h : Function.Commute S.toFun (D i).toFun := hc.2 i
    have he := (h.iterate_left n) (y, x)
    have he' := congrArg (fun q : Z × G => u.eval q.2) he
    rw [show (D i).toFun (y, x) =
      (y, (D i).trans y + (D i).aut y x) from rfl,
      fiberIterNat_spec, fiberIterNat_spec] at he'
    simp only [P, verticalPullbacks, AffineChar.pullback_eval]
    exact he'.symm
  exact transport_recurrence_one (verticalPullbacks D y) (verticalPullbacks D (R^[n] y))
    P hi (fun u hu => AffineChar.pullback_isScalar _ _ u hu)
    (n : ℤ) (p (R^[n] y)) (hp _)

private def charProjection {G : Type*} [AddCommGroup G] [TopologicalSpace G] :
    AffineChar G →+ Additive (PontryaginDual (Multiplicative G)) where
  toFun p := Additive.ofMul p.char
  map_zero' := rfl
  map_add' _ _ := rfl

private def charSection {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (x : Additive (PontryaginDual (Multiplicative G))) : AffineChar G :=
  ⟨Additive.toMul x, 1⟩

private lemma charProjection_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (p : AffineChar G) : charProjection p = 0 ↔ p.isScalar := Iff.rfl

private lemma charProjection_map {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (B : AffineChar G ≃+ AffineChar G) (hB : ∀ p, p.isScalar → B p = p)
    (p : AffineChar G) :
    charProjection (B (charSection (charProjection p))) = charProjection (B p) := by
  have hs : (charSection (charProjection p) - p).isScalar := by
    change p.char / p.char = 1
    simp
  have h := hB _ hs
  rw [map_sub] at h
  apply sub_eq_zero.mp
  rw [← map_sub, h]
  exact (charProjection_zero _).2 hs

private def charAut {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (B : AffineChar G ≃+ AffineChar G) (hB : ∀ p, p.isScalar → B p = p) :
    Additive (PontryaginDual (Multiplicative G)) ≃+
      Additive (PontryaginDual (Multiplicative G)) where
  toFun x := charProjection (B (charSection x))
  invFun x := charProjection (B.symm (charSection x))
  left_inv x := by
    have hs (p : AffineChar G) (hp : p.isScalar) : B.symm p = p := by
      apply B.injective
      rw [B.apply_symm_apply, hB p hp]
    change charProjection (B.symm (charSection (charProjection (B (charSection x))))) = x
    rw [charProjection_map B.symm hs, B.symm_apply_apply]
    rfl
  right_inv x := by
    change charProjection (B (charSection (charProjection (B.symm (charSection x))))) = x
    rw [charProjection_map B hB, B.apply_symm_apply]
    rfl
  map_add' x y := by
    have he : charSection (x + y) = charSection x + charSection y := by
      apply AffineChar.ext
      · rfl
      · simp [charSection]
    rw [he, map_add, map_add]

private lemma charAut_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (B : AffineChar G ≃+ AffineChar G) (hB : ∀ p, p.isScalar → B p = p)
    (p : AffineChar G) :
    charAut B hB (charProjection p) = charProjection (B p) :=
  charProjection_map B hB p

private lemma char_recurrence {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {k : ℕ} (B : Fin k → AffineChar G ≃+ AffineChar G)
    (hB : ∀ i p, p.isScalar → B i p = p) (f : ℤ → AffineChar G) :
    recurrenceOp (fun i => charAut (B i) (hB i)) (fun t => charProjection (f t)) =
      fun t => charProjection (diffPowProd 1 B f t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [recurrenceOp, ih (fun i => B i.succ) (fun i => hB i.succ)]
    funext t
    rw [diffPowProd]
    simp only [diffAut, diffPow, Nat.cast_one, Function.iterate_one,
      charAut_apply, map_sub]

private lemma sparse_scalar_times {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (B : Fin k → AffineChar G ≃+ AffineChar G)
        (_ : ∀ i j p, B i (B j p) = B j (B i p))
        (_ : ∀ i p, p.isScalar → B i p = p)
        (f : ℤ → AffineChar G)
        (_ : InRecurrenceStep d 1 B f)
        (_ : ¬ InRecurrence d (fun i : Fin (k - 1) => B ⟨i.1, by omega⟩) f)
        (a : ℤ) (N : ℕ) (_ : 1 ≤ N),
        (((Finset.range N).filter (fun n : ℕ => (f (a + (n : ℤ))).isScalar)).card : ℝ)
          ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := lem_6_recurrence k hk
  refine ⟨C, c, hC, hc, ?_⟩
  intro B hcomm hscal f hf hlower a N hN
  let A := fun i => charAut (B i) (hscal i)
  let g := fun t => charProjection (f t)
  have hA (i j : Fin k) (x : Additive (PontryaginDual (Multiplicative G))) :
      A i (A j x) = A j (A i x) := by
    have hx : x = charProjection (charSection x) := rfl
    rw [hx]
    simp only [A, charAut_apply, hcomm i j]
  have hg : recurrenceOp A g = 0 := by
    rw [show recurrenceOp A g = _ from char_recurrence B hscal f]
    funext t
    exact (charProjection_zero _).2 (hf.1 t)
  have hno : ¬ VanishesOnAP g := by
    rintro ⟨t₀, H, hH, hvan⟩
    apply hlower
    refine ⟨H, hH, mem_lower_of_char_vanishes_on_ap hk hkd B hcomm hscal f hf t₀ H hH ?_⟩
    intro m
    exact (charProjection_zero _).1 (hvan m)
  have h := hbound A hA g hg hno a N hN
  simpa only [g, charProjection_zero] using h

private lemma sparse_label_differences
    {Z : Type} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (S : AffineSkewProduct R G) (D : Fin k → VerticalAffineMap Z G)
    (hcomm : CommutingVerticalFamily S D)
    (p : Z → ℤ → AffineChar G)
    (hp : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (y : Z) (s : ℕ)
        (_ : ¬ SameInitialLabel (d := d) hk S D p y 0 (s : ℤ))
        (a : ℤ) (N : ℕ) (_ : 1 ≤ N),
        (((Finset.range N).filter (fun n : ℕ =>
          (p y (a + (n : ℤ)) -
            transportPath S y (s : ℤ) (p (intIter R (s : ℤ) y))
              (a + (n : ℤ))).isScalar)).card : ℝ) ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := sparse_scalar_times (G := G) hk hkd
  refine ⟨C, c, hC, hc, ?_⟩
  intro y s hlabel a N hN
  let f := p y - transportPath S y (s : ℤ) (p (intIter R (s : ℤ) y))
  have hf : InRecurrenceStep d 1 (verticalPullbacks D y) f :=
    recurrence_sub (hp y) (transported_recurrence_nat hcomm p hp y s)
  have hlower : ¬ InRecurrence d
      (fun i : Fin (k - 1) => verticalPullbacks D y ⟨i.val, by omega⟩) f := by
    unfold SameInitialLabel at hlabel
    rw [transport_zero] at hlabel
    exact hlabel
  exact hbound (verticalPullbacks D y) (vertical_commute_pullback hcomm y)
    (vertical_scalar_pullback D y) f hf hlower a N hN

private lemma affine_integral_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (p : AffineChar G) (hp : ¬ p.isScalar) :
    (∫ x : G, p.eval x ∂mG) = 0 := by
  unfold AffineChar.isScalar at hp
  simp only [AffineChar.eval, Circle.coe_mul]
  rw [integral_mul_const, integral_character_eq_ite, if_neg hp, zero_mul]

private lemma affine_orthogonal {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (p q : AffineChar G) (h : ¬ (p - q).isScalar) :
    (∫ x : G, p.eval x * starRingEnd ℂ (q.eval x) ∂mG) = 0 := by
  simpa only [sub_eq_add_neg, AffineChar.eval_add, AffineChar.eval_neg]
    using affine_integral_zero mG (p - q) h

private lemma integrable_finset_sum_ap {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_const (0 : E) : Integrable (fun _ : α => (0 : E)) μ)
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_ap {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_ap s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma transient_sparse_average
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (S : AffineSkewProduct R G)
    (p : Z → ℤ → AffineChar G) (hp : MeasurablePath p)
    (a : Z → ℂ) (ha : Measurable a) (hab : ∀ y, ‖a y‖ ≤ 1)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (M : ℕ)
    (hsparse : ∀ (y : Z), a y ≠ 0 → ∀ s : ℕ, M ≤ s → 1 ≤ s →
      ∀ N : ℕ, 1 ≤ N →
        (((Finset.range N).filter (fun n : ℕ =>
          (p y (1 + (n : ℤ)) -
            transportPath S y (s : ℤ) (p (intIter R (s : ℤ) y))
              (1 + (n : ℤ))).isScalar)).card : ℝ) ≤ C * (N : ℝ) ^ (1 - c)) :
    ∀ᵐ q ∂(ν.prod mG), Tendsto (pathAverage S p a q) atTop (𝓝 0) := by
  let μ := ν.prod mG
  let T := S.toFun
  have hT : MeasurePreserving T μ μ := measurePreserving_affineSkew (mG := mG) hR S
  let u : ℕ → Z × G → ℂ := fun n q =>
    a (T^[n] q).1 * (p (T^[n] q).1 (n : ℤ)).eval (T^[n] q).2
  have hu_m (n : ℕ) : Measurable (u n) :=
    (ha.comp (hT.measurable.iterate n).fst).mul ((hp (n : ℤ)).comp (hT.measurable.iterate n))
  have hu_b (n : ℕ) (q : Z × G) : ‖u n q‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_mul, AffineChar.norm_eval, mul_one]
    exact hab _
  have hu_int (n m : ℕ) : Integrable (fun q => u n q * starRingEnd ℂ (u m q)) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((hu_m n).mul ((Complex.continuous_conj.measurable.comp (hu_m m)))).aestronglyMeasurable) ?_
    filter_upwards with q
    rw [norm_mul, RCLike.norm_conj]
    calc ‖u n q‖ * ‖u m q‖ ≤ 1 * 1 := mul_le_mul (hu_b n q) (hu_b m q) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  -- Shift-invariance + Fubini bound for a fixed separation s ≥ max M 1
  let M₀ : ℕ := max M 1
  have hcorr_sum (s : ℕ) (hsM : M₀ ≤ s) (N : ℕ) (hN : 1 ≤ N) :
      ∑ r ∈ Finset.range N, ‖∫ q, u (1 + r) q * starRingEnd ℂ (u (1 + r + s) q) ∂μ‖ ≤
        C * (N : ℝ) ^ (1 - c) := by
    let F : ℕ → Z × G → ℂ := fun r q =>
      (a q.1 * (p q.1 ((1 + r : ℕ) : ℤ)).eval q.2) *
        starRingEnd ℂ (a (R^[s] q.1) *
          (transportPath S q.1 (s : ℤ) (p (intIter R (s : ℤ) q.1)) ((1 + r : ℕ) : ℤ)).eval q.2)
    have hF_m (r : ℕ) : Measurable (F r) := by
      have h1 : Measurable (fun q : Z × G => a q.1 * (p q.1 ((1 + r : ℕ) : ℤ)).eval q.2) :=
        (ha.comp measurable_fst).mul (hp _)
      have h2 : Measurable (fun q : Z × G => a (R^[s] q.1) *
          (transportPath S q.1 (s : ℤ) (p (intIter R (s : ℤ) q.1)) ((1 + r : ℕ) : ℤ)).eval q.2) :=
        (ha.comp ((R.measurable.iterate s).comp measurable_fst)).mul
          (measurable_transported_nat S p hp s _)
      exact h1.mul (Complex.continuous_conj.measurable.comp h2)
    have hF_b (r : ℕ) (q : Z × G) : ‖F r q‖ ≤ 1 := by
      dsimp only [F]
      rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul,
        AffineChar.norm_eval, AffineChar.norm_eval, mul_one, mul_one]
      calc ‖a q.1‖ * ‖a (R^[s] q.1)‖ ≤ 1 * 1 :=
            mul_le_mul (hab _) (hab _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hF_int (r : ℕ) : Integrable (F r) μ :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hF_m r).aestronglyMeasurable
        (Eventually.of_forall (hF_b r))
    have hshift (r : ℕ) :
        ∫ q, u (1 + r) q * starRingEnd ℂ (u (1 + r + s) q) ∂μ = ∫ q, F r q ∂μ := by
      have hcomp : (fun q => u (1 + r) q * starRingEnd ℂ (u (1 + r + s) q)) =
          (fun q => F r (T^[1 + r] q)) := by
        funext q
        dsimp only [u, F]
        have hiter : T^[1 + r + s] q = T^[s] (T^[1 + r] q) := by
          rw [add_comm (1 + r) s, Function.iterate_add_apply]
        have hfst : (T^[s] (T^[1 + r] q)).1 = R^[s] (T^[1 + r] q).1 := by
          rcases T^[1 + r] q with ⟨y, x⟩
          simpa [T] using congrArg Prod.fst (fiberIterNat_spec S s y x)
        have htr := transport_eval_nat S p s ((1 + r : ℕ) : ℤ) (T^[1 + r] q)
        rw [hiter, htr, hfst]
        simp only [Nat.cast_add]
        rfl
      rw [hcomp]
      have hmap := MeasureTheory.integral_map (μ := μ)
        ((hT.measurable.iterate (1 + r)).aemeasurable) (hF_m r).aestronglyMeasurable
      rw [(hT.iterate (1 + r)).map_eq] at hmap
      exact hmap.symm
    let g : ℕ → Z → ℝ := fun r y => ‖∫ x : G, F r (y, x) ∂mG‖
    have hg_m (r : ℕ) : Measurable (g r) :=
      ((hF_m r).stronglyMeasurable.integral_prod_right').measurable.norm
    have hg_b (r : ℕ) (y : Z) : g r y ≤ 1 := by
      dsimp only [g]
      calc ‖∫ x : G, F r (y, x) ∂mG‖ ≤ ∫ x : G, ‖F r (y, x)‖ ∂mG := norm_integral_le_integral_norm _
        _ ≤ ∫ _x : G, (1 : ℝ) ∂mG :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const 1) (Eventually.of_forall fun x => hF_b r (y, x))
        _ = 1 := by simp
    have hg_int (r : ℕ) : Integrable (g r) ν :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hg_m r).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact hg_b r y)
    have hstep (r : ℕ) :
        ‖∫ q, u (1 + r) q * starRingEnd ℂ (u (1 + r + s) q) ∂μ‖ ≤ ∫ y, g r y ∂ν := by
      rw [hshift r, MeasureTheory.integral_prod (F r) (hF_int r)]
      exact norm_integral_le_integral_norm _
    have hpt (y : Z) : ∑ r ∈ Finset.range N, g r y ≤ C * (N : ℝ) ^ (1 - c) := by
      by_cases hay : a y = 0
      · have hzero : ∑ r ∈ Finset.range N, g r y = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [g, F, hay]
        rw [hzero]
        positivity
      · have hle_ind (r : ℕ) : g r y ≤
            if (p y (1 + (r : ℤ)) -
              transportPath S y (s : ℤ) (p (intIter R (s : ℤ) y)) (1 + (r : ℤ))).isScalar
            then (1 : ℝ) else 0 := by
          split_ifs with hsc
          · exact hg_b r y
          · have hzero : (∫ x : G, F r (y, x) ∂mG) = 0 := by
              have hfac : ∀ x : G, F r (y, x) =
                  (a y * starRingEnd ℂ (a (R^[s] y))) *
                    ((p y (1 + (r : ℤ))).eval x *
                      starRingEnd ℂ ((transportPath S y (s : ℤ) (p (intIter R (s : ℤ) y))
                        (1 + (r : ℤ))).eval x)) := by
                intro x
                dsimp only [F]
                rw [map_mul]
                push_cast
                ring
              simp_rw [hfac, integral_const_mul]
              rw [affine_orthogonal mG _ _ hsc, mul_zero]
            simp [g, hzero]
        calc ∑ r ∈ Finset.range N, g r y
            ≤ ∑ r ∈ Finset.range N,
                (if (p y (1 + (r : ℤ)) -
                  transportPath S y (s : ℤ) (p (intIter R (s : ℤ) y)) (1 + (r : ℤ))).isScalar
                then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun r _ => hle_ind r
          _ = (((Finset.range N).filter (fun n : ℕ =>
                (p y (1 + (n : ℤ)) -
                  transportPath S y (s : ℤ) (p (intIter R (s : ℤ) y))
                    (1 + (n : ℤ))).isScalar)).card : ℝ) := by
              rw [Finset.sum_boole]
          _ ≤ C * (N : ℝ) ^ (1 - c) :=
              hsparse y hay s (le_trans (le_max_left M 1) hsM)
                (le_trans (le_max_right M 1) hsM) N hN
    calc ∑ r ∈ Finset.range N, ‖∫ q, u (1 + r) q * starRingEnd ℂ (u (1 + r + s) q) ∂μ‖
        ≤ ∑ r ∈ Finset.range N, ∫ y, g r y ∂ν := Finset.sum_le_sum fun r _ => hstep r
      _ = ∫ y, (∑ r ∈ Finset.range N, g r y) ∂ν :=
          (integral_finset_sum_ap _ fun r _ => hg_int r).symm
      _ ≤ ∫ _y : Z, (C * (N : ℝ) ^ (1 - c)) ∂ν :=
          integral_mono (integrable_finset_sum_ap _ fun r _ => hg_int r) (integrable_const _) hpt
      _ = C * (N : ℝ) ^ (1 - c) := by simp
  -- L² decay bound for pathAverage
  let α : ℝ := min 1 c
  have hα_pos : 0 < α := lt_min zero_lt_one hc
  have hα_le1 : α ≤ 1 := min_le_left 1 c
  have hα_lec : α ≤ c := min_le_right 1 c
  let K : ℝ := (2 * (M₀ : ℝ) + 1) + 2 * C
  have hK_pos : 0 < K := by positivity
  have hL2 (N : ℕ) (hN : 1 ≤ N) :
      ∫ q, ‖pathAverage S p a q N‖ ^ 2 ∂μ ≤ K * (N : ℝ) ^ (-α) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_eq (q : Z × G) :
        ‖∑ n ∈ Finset.Icc 1 N, u n q‖ ^ 2 =
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (u n q * starRingEnd ℂ (u m q)).re := by
      have h1 : ‖∑ n ∈ Finset.Icc 1 N, u n q‖ ^ 2 =
          ((∑ n ∈ Finset.Icc 1 N, u n q) * starRingEnd ℂ (∑ m ∈ Finset.Icc 1 N, u m q)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [h1, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun n _ => Complex.re_sum _ _
    have hint_re (n m : ℕ) : Integrable (fun q => (u n q * starRingEnd ℂ (u m q)).re) μ :=
      Complex.reCLM.integrable_comp (hu_int n m)
    have hI_sum :
        ∫ q, ‖∑ n ∈ Finset.Icc 1 N, u n q‖ ^ 2 ∂μ =
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            (∫ q, u n q * starRingEnd ℂ (u m q) ∂μ).re := by
      simp_rw [hsq_eq]
      rw [integral_finset_sum_ap _ fun n _ =>
        integrable_finset_sum_ap _ fun m _ => hint_re n m]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_finset_sum_ap _ fun m _ => hint_re n m]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact Complex.reCLM.integral_comp_comm (hu_int n m)
    have hpair_le (n m : ℕ) :
        (∫ q, u n q * starRingEnd ℂ (u m q) ∂μ).re ≤
          ‖∫ q, u n q * starRingEnd ℂ (u m q) ∂μ‖ := Complex.re_le_norm _
    have hpair_b (n m : ℕ) : ‖∫ q, u n q * starRingEnd ℂ (u m q) ∂μ‖ ≤ 1 := by
      calc ‖∫ q, u n q * starRingEnd ℂ (u m q) ∂μ‖
          ≤ ∫ q, ‖u n q * starRingEnd ℂ (u m q)‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _q, (1 : ℝ) ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const 1) (Eventually.of_forall fun q => by
                dsimp only
                rw [norm_mul, RCLike.norm_conj]
                calc ‖u n q‖ * ‖u m q‖ ≤ 1 * 1 :=
                      mul_le_mul (hu_b n q) (hu_b m q) (norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1)
        _ = 1 := by simp
    have hsymm (n m : ℕ) :
        ‖∫ q, u n q * starRingEnd ℂ (u m q) ∂μ‖ = ‖∫ q, u m q * starRingEnd ℂ (u n q) ∂μ‖ := by
      have hconj : starRingEnd ℂ (∫ q, u n q * starRingEnd ℂ (u m q) ∂μ) =
          ∫ q, u m q * starRingEnd ℂ (u n q) ∂μ := by
        have h1 := (Complex.conjCLE.integral_comp_comm (μ := μ)
          (fun q => u n q * starRingEnd ℂ (u m q))).symm
        simpa [Complex.conjCLE_apply, mul_comm] using h1
      rw [← hconj, RCLike.norm_conj]
    -- Bound the double sum by splitting into |n - m| < M₀, m ≥ n + M₀, n ≥ m + M₀
    let f : ℕ → ℕ → ℝ := fun n m => ‖∫ q, u n q * starRingEnd ℂ (u m q) ∂μ‖
    have hdouble :
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, f n m ≤
          (2 * (M₀ : ℝ) + 1) * (N : ℝ) + 2 * (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) := by
      have hsplit : ∀ n ∈ Finset.Icc 1 N, ∀ m ∈ Finset.Icc 1 N,
          f n m ≤ (if n + M₀ ≤ m then f n m else 0) +
                  (if m + M₀ ≤ n then f n m else 0) +
                  (if ¬(n + M₀ ≤ m) ∧ ¬(m + M₀ ≤ n) then 1 else 0) := by
        intro n _ m _
        by_cases h1 : n + M₀ ≤ m
        · have h2 : ¬(m + M₀ ≤ n) := by omega
          simp [h1, h2]
        · by_cases h2 : m + M₀ ≤ n
          · simp [h1, h2]
          · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, zero_add]
            exact hpair_b n m
      have hpart1 :
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if n + M₀ ≤ m then f n m else 0) ≤
            (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) := by
        have hle1 :
            ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if n + M₀ ≤ m then f n m else 0) ≤
              ∑ s ∈ Finset.Icc M₀ N, ∑ r ∈ Finset.range N, f (1 + r) (1 + r + s) := by
          have hinner (n : ℕ) (_ : n ∈ Finset.Icc 1 N) :
              ∑ m ∈ Finset.Icc 1 N, (if n + M₀ ≤ m then f n m else 0) ≤
                ∑ s ∈ Finset.Icc M₀ N, f n (n + s) := by
            have hsub : (Finset.Icc 1 N).filter (fun m => n + M₀ ≤ m) ⊆
                (Finset.Icc M₀ N).image (fun s => n + s) := by
              intro m hm
              rw [Finset.mem_filter, Finset.mem_Icc] at hm
              rw [Finset.mem_image]
              refine ⟨m - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            rw [← Finset.sum_filter]
            calc ∑ m ∈ (Finset.Icc 1 N).filter (fun m => n + M₀ ≤ m), f n m
                ≤ ∑ m ∈ (Finset.Icc M₀ N).image (fun s => n + s), f n m :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
              _ = ∑ s ∈ Finset.Icc M₀ N, f n (n + s) :=
                  Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h
          calc ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if n + M₀ ≤ m then f n m else 0)
              ≤ ∑ n ∈ Finset.Icc 1 N, ∑ s ∈ Finset.Icc M₀ N, f n (n + s) :=
                Finset.sum_le_sum hinner
            _ = ∑ s ∈ Finset.Icc M₀ N, ∑ n ∈ Finset.Icc 1 N, f n (n + s) := Finset.sum_comm
            _ = ∑ s ∈ Finset.Icc M₀ N, ∑ r ∈ Finset.range N, f (1 + r) (1 + r + s) := by
                refine Finset.sum_congr rfl fun s _ => ?_
                have himg : Finset.Icc 1 N = (Finset.range N).image (fun r => 1 + r) := by
                  ext x
                  simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
                  constructor
                  · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
                  · rintro ⟨r, hr, rfl⟩; omega
                rw [himg, Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h]
        calc ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if n + M₀ ≤ m then f n m else 0)
            ≤ ∑ s ∈ Finset.Icc M₀ N, ∑ r ∈ Finset.range N, f (1 + r) (1 + r + s) := hle1
          _ ≤ ∑ _s ∈ Finset.Icc M₀ N, (C * (N : ℝ) ^ (1 - c)) :=
              Finset.sum_le_sum fun s hs => hcorr_sum s (Finset.mem_Icc.mp hs).1 N hN
          _ = ((Finset.Icc M₀ N).card : ℝ) * (C * (N : ℝ) ^ (1 - c)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcard : (Finset.Icc M₀ N).card ≤ N := by
                rw [Nat.card_Icc]; omega
              exact_mod_cast hcard
      have hpart2 :
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if m + M₀ ≤ n then f n m else 0) ≤
            (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) := by
        have hswap :
            ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if m + M₀ ≤ n then f n m else 0) =
              ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if m + M₀ ≤ n then f m n else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs
          · exact hsymm n m
          · rfl
        rw [hswap]
        exact hpart1
      have hpart3 :
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            (if ¬(n + M₀ ≤ m) ∧ ¬(m + M₀ ≤ n) then (1 : ℝ) else 0) ≤
            (2 * (M₀ : ℝ) + 1) * (N : ℝ) := by
        have hrow (n : ℕ) :
            ∑ m ∈ Finset.Icc 1 N,
              (if ¬(n + M₀ ≤ m) ∧ ¬(m + M₀ ≤ n) then (1 : ℝ) else 0) ≤ 2 * (M₀ : ℝ) + 1 := by
          rw [Finset.sum_boole]
          have hsub : (Finset.Icc 1 N).filter (fun m => ¬(n + M₀ ≤ m) ∧ ¬(m + M₀ ≤ n)) ⊆
              Finset.Icc (n - M₀) (n + M₀) := by
            intro m hm
            rw [Finset.mem_filter, Finset.mem_Icc] at hm
            rw [Finset.mem_Icc]
            omega
          have hcard : ((Finset.Icc 1 N).filter (fun m => ¬(n + M₀ ≤ m) ∧ ¬(m + M₀ ≤ n))).card ≤
              2 * M₀ + 1 := by
            calc _ ≤ (Finset.Icc (n - M₀) (n + M₀)).card := Finset.card_le_card hsub
              _ = n + M₀ + 1 - (n - M₀) := Nat.card_Icc _ _
              _ ≤ 2 * M₀ + 1 := by omega
          exact_mod_cast hcard
        calc ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
              (if ¬(n + M₀ ≤ m) ∧ ¬(m + M₀ ≤ n) then (1 : ℝ) else 0)
            ≤ ∑ _n ∈ Finset.Icc 1 N, (2 * (M₀ : ℝ) + 1) := Finset.sum_le_sum fun n _ => hrow n
          _ = ((Finset.Icc 1 N).card : ℝ) * (2 * (M₀ : ℝ) + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (2 * (M₀ : ℝ) + 1) * (N : ℝ) := by
              rw [Nat.card_Icc, show N + 1 - 1 = N by omega, mul_comm]
      calc ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, f n m
          ≤ ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
              ((if n + M₀ ≤ m then f n m else 0) +
               (if m + M₀ ≤ n then f n m else 0) +
               (if ¬(n + M₀ ≤ m) ∧ ¬(m + M₀ ≤ n) then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hsplit n hn m hm
        _ = (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if n + M₀ ≤ m then f n m else 0)) +
            (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N, (if m + M₀ ≤ n then f n m else 0)) +
            (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
              (if ¬(n + M₀ ≤ m) ∧ ¬(m + M₀ ≤ n) then (1 : ℝ) else 0)) := by
            simp_rw [Finset.sum_add_distrib]
        _ ≤ (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) + (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) +
              (2 * (M₀ : ℝ) + 1) * (N : ℝ) := add_le_add (add_le_add hpart1 hpart2) hpart3
        _ = (2 * (M₀ : ℝ) + 1) * (N : ℝ) + 2 * (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) := by ring
    have havg_sq :
        ∫ q, ‖pathAverage S p a q N‖ ^ 2 ∂μ =
          ((N : ℝ) ^ 2)⁻¹ * ∫ q, ‖∑ n ∈ Finset.Icc 1 N, u n q‖ ^ 2 ∂μ := by
      have heq : (fun q => ‖pathAverage S p a q N‖ ^ 2) =
          fun q => ((N : ℝ) ^ 2)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, u n q‖ ^ 2 := by
        funext q
        dsimp only [pathAverage, u, T]
        rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      rw [heq, integral_const_mul]
    rw [havg_sq, hI_sum]
    have hbound1 :
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (∫ q, u n q * starRingEnd ℂ (u m q) ∂μ).re ≤
        (2 * (M₀ : ℝ) + 1) * (N : ℝ) + 2 * (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) :=
      (Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => hpair_le n m).trans hdouble
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpow1 : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-α) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hpow2 : (N : ℝ) ^ (-c) ≤ (N : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hpow_alg : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * (C * (N : ℝ) ^ (1 - c))) = C * (N : ℝ) ^ (-c) := by
      have h1 : (N : ℝ) ^ (1 - c) = (N : ℝ) * (N : ℝ) ^ (-c) := by
        rw [sub_eq_add_neg, Real.rpow_add hNpos, Real.rpow_one]
      rw [h1]
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      field_simp
    calc ((N : ℝ) ^ 2)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            (∫ q, u n q * starRingEnd ℂ (u m q) ∂μ).re
        ≤ ((N : ℝ) ^ 2)⁻¹ *
            ((2 * (M₀ : ℝ) + 1) * (N : ℝ) + 2 * (N : ℝ) * (C * (N : ℝ) ^ (1 - c))) :=
          mul_le_mul_of_nonneg_left hbound1 (by positivity)
      _ = (2 * (M₀ : ℝ) + 1) * (N : ℝ)⁻¹ + 2 * (C * (N : ℝ) ^ (-c)) := by
          have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
          rw [mul_add]
          congr 1
          · field_simp
          · rw [show 2 * (N : ℝ) * (C * (N : ℝ) ^ (1 - c)) =
                2 * ((N : ℝ) * (C * (N : ℝ) ^ (1 - c))) by ring,
              mul_left_comm, hpow_alg]
      _ ≤ (2 * (M₀ : ℝ) + 1) * (N : ℝ) ^ (-α) + 2 * (C * (N : ℝ) ^ (-α)) := by
          gcongr
      _ = K * (N : ℝ) ^ (-α) := by dsimp only [K]; ring
  -- Polynomial subsequence N_k = (k + 1)^P with P * α ≥ 2
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 / α)
  let P : ℕ := max P₀ 1
  have hP_pos : 1 ≤ P := le_max_right _ _
  have hPα : 2 ≤ (P : ℝ) * α := by
    have h1 : 2 / α < (P : ℝ) := lt_of_lt_of_le hP₀ (by exact_mod_cast le_max_left P₀ 1)
    exact ((div_lt_iff₀ hα_pos).mp h1).le
  let Nk : ℕ → ℕ := fun k => (k + 1) ^ P
  have hNk_pos (k : ℕ) : 1 ≤ Nk k := Nat.one_le_pow P (k + 1) (Nat.succ_pos k)
  have havg_m (N : ℕ) : Measurable (fun q => pathAverage S p a q N) := by
    unfold pathAverage
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun n _ => hu_m n)
  have havg_sq_int (N : ℕ) : Integrable (fun q => ‖pathAverage S p a q N‖ ^ 2) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (((havg_m N).norm.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with q
    have h1 : ‖pathAverage S p a q N‖ ≤ 1 := by
      unfold pathAverage
      by_cases hN0 : N = 0
      · simp [hN0]
      · rw [norm_mul, norm_inv, Complex.norm_natCast]
        have hsum : ‖∑ n ∈ Finset.Icc 1 N, u n q‖ ≤ (N : ℝ) := by
          calc ‖∑ n ∈ Finset.Icc 1 N, u n q‖
              ≤ ∑ n ∈ Finset.Icc 1 N, ‖u n q‖ := norm_sum_le _ _
            _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => hu_b n q
            _ = (N : ℝ) := by simp
        calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, u n q‖
            ≤ (N : ℝ)⁻¹ * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
          _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (pathAverage S p a q N)]
  have htsum_fin :
      (∫⁻ q, ∑' k : ℕ, ENNReal.ofReal (‖pathAverage S p a q (Nk k)‖ ^ 2) ∂μ) < ⊤ := by
    rw [lintegral_tsum fun k => (((havg_m (Nk k)).norm.pow_const 2).ennreal_ofReal).aemeasurable]
    have hterm (k : ℕ) :
        ∫⁻ q, ENNReal.ofReal (‖pathAverage S p a q (Nk k)‖ ^ 2) ∂μ ≤
          ENNReal.ofReal (K * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (havg_sq_int (Nk k))
        (Eventually.of_forall fun _ => sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      refine (hL2 (Nk k) (hNk_pos k)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
      have hcast : ((Nk k : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ P := by simp [Nk]
      rw [hcast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hbase : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have h2 : (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ = ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
      rw [h2]
      exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
    have hsum_real : Summable (fun k : ℕ => K * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have h2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
        simpa [one_div] using (Real.summable_one_div_nat_pow.mpr one_lt_two)
      exact ((summable_nat_add_iff 1).mpr h2).mul_left K
    calc ∑' k : ℕ, ∫⁻ q, ENNReal.ofReal (‖pathAverage S p a q (Nk k)‖ ^ 2) ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal (K * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' k : ℕ, K * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_sub : ∀ᵐ q ∂μ, Tendsto (fun k => pathAverage S p a q (Nk k)) atTop (𝓝 0) := by
    have hm_tsum : Measurable (fun q => ∑' k : ℕ, ENNReal.ofReal (‖pathAverage S p a q (Nk k)‖ ^ 2)) := by
      have heq : (fun q => ∑' k : ℕ, ENNReal.ofReal (‖pathAverage S p a q (Nk k)‖ ^ 2)) =
          fun q => ⨆ N : ℕ, ∑ k ∈ Finset.range N, ENNReal.ofReal (‖pathAverage S p a q (Nk k)‖ ^ 2) := by
        funext q; exact ENNReal.tsum_eq_iSup_nat
      rw [heq]
      exact Measurable.iSup fun N => Finset.measurable_fun_sum _ fun k _ =>
        ((havg_m (Nk k)).norm.pow_const 2).ennreal_ofReal
    filter_upwards [ae_lt_top hm_tsum htsum_fin.ne] with q hq
    have hten_enn : Tendsto (fun k => ENNReal.ofReal (‖pathAverage S p a q (Nk k)‖ ^ 2))
        atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hq.ne
    have hten_sq : Tendsto (fun k => ‖pathAverage S p a q (Nk k)‖ ^ 2) atTop (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hten_enn
      simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hten_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  -- Interpolate between Nk k ≤ N < Nk (k + 1)
  have hdiff_avg (q : Z × G) (M₁ N₁ : ℕ) (hM₁ : 1 ≤ M₁) (hMN : M₁ ≤ N₁) :
      ‖pathAverage S p a q N₁ - pathAverage S p a q M₁‖ ≤
        2 * (((N₁ - M₁ : ℕ) : ℝ) / (M₁ : ℝ)) := by
    have hMpos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNpos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    let SM : ℂ := ∑ n ∈ Finset.Icc 1 M₁, u n q
    let SN : ℂ := ∑ n ∈ Finset.Icc 1 N₁, u n q
    have hSM_b : ‖SM‖ ≤ (M₁ : ℝ) := by
      calc ‖SM‖ ≤ ∑ n ∈ Finset.Icc 1 M₁, ‖u n q‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 M₁, (1 : ℝ) := Finset.sum_le_sum fun n _ => hu_b n q
        _ = (M₁ : ℝ) := by simp
    have hSNM_b : ‖SN - SM‖ ≤ ((N₁ - M₁ : ℕ) : ℝ) := by
      have hsub : Finset.Icc 1 M₁ ⊆ Finset.Icc 1 N₁ := Finset.Icc_subset_Icc_right hMN
      have hsdiff : SN - SM = ∑ n ∈ Finset.Icc 1 N₁ \ Finset.Icc 1 M₁, u n q := by
        dsimp only [SN, SM]
        rw [← Finset.sum_sdiff hsub]
        ring
      rw [hsdiff]
      calc ‖∑ n ∈ Finset.Icc 1 N₁ \ Finset.Icc 1 M₁, u n q‖
          ≤ ∑ n ∈ Finset.Icc 1 N₁ \ Finset.Icc 1 M₁, ‖u n q‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N₁ \ Finset.Icc 1 M₁, (1 : ℝ) := Finset.sum_le_sum fun n _ => hu_b n q
        _ = ((Finset.Icc 1 N₁ \ Finset.Icc 1 M₁).card : ℝ) := by simp
        _ = ((N₁ - M₁ : ℕ) : ℝ) := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc, Nat.card_Icc]
            norm_cast
    have hsplit : pathAverage S p a q N₁ - pathAverage S p a q M₁ =
        ((N₁ : ℂ)⁻¹ - (M₁ : ℂ)⁻¹) * SM + (N₁ : ℂ)⁻¹ * (SN - SM) := by
      dsimp only [pathAverage, SN, SM, u, T]
      ring
    rw [hsplit]
    have hcoeff : ‖(N₁ : ℂ)⁻¹ - (M₁ : ℂ)⁻¹‖ = ((N₁ - M₁ : ℕ) : ℝ) / ((N₁ : ℝ) * (M₁ : ℝ)) := by
      have hreal : ((N₁ : ℂ)⁻¹ - (M₁ : ℂ)⁻¹) = (((N₁ : ℝ)⁻¹ - (M₁ : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
      · rw [neg_sub, inv_sub_inv hMpos.ne' hNpos.ne', Nat.cast_sub hMN, mul_comm (M₁ : ℝ)]
      · have : (N₁ : ℝ)⁻¹ ≤ (M₁ : ℝ)⁻¹ := inv_anti₀ hMpos (by exact_mod_cast hMN)
        linarith
    calc ‖((N₁ : ℂ)⁻¹ - (M₁ : ℂ)⁻¹) * SM + (N₁ : ℂ)⁻¹ * (SN - SM)‖
        ≤ ‖((N₁ : ℂ)⁻¹ - (M₁ : ℂ)⁻¹) * SM‖ + ‖(N₁ : ℂ)⁻¹ * (SN - SM)‖ := norm_add_le _ _
      _ = ‖(N₁ : ℂ)⁻¹ - (M₁ : ℂ)⁻¹‖ * ‖SM‖ + (N₁ : ℝ)⁻¹ * ‖SN - SM‖ := by
          rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (((N₁ - M₁ : ℕ) : ℝ) / ((N₁ : ℝ) * (M₁ : ℝ))) * (M₁ : ℝ) +
            (N₁ : ℝ)⁻¹ * ((N₁ - M₁ : ℕ) : ℝ) := by
          rw [hcoeff]
          exact add_le_add
            (mul_le_mul_of_nonneg_left hSM_b (by positivity))
            (mul_le_mul_of_nonneg_left hSNM_b (by positivity))
      _ = 2 * (((N₁ - M₁ : ℕ) : ℝ) / (N₁ : ℝ)) := by
          have hMne : (M₁ : ℝ) ≠ 0 := hMpos.ne'
          have hNne : (N₁ : ℝ) ≠ 0 := hNpos.ne'
          field_simp
          ring
      _ ≤ 2 * (((N₁ - M₁ : ℕ) : ℝ) / (M₁ : ℝ)) := by
          gcongr
  have hratio_zero : Tendsto (fun k : ℕ => 2 * (((Nk (k + 1) - Nk k : ℕ) : ℝ) / (Nk k : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 + ((k + 1 : ℕ) : ℝ)⁻¹) ^ P) atTop (𝓝 ((1 + 0) ^ P)) :=
      ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).pow P)
    have h2 : Tendsto (fun k : ℕ => 2 * ((1 + ((k + 1 : ℕ) : ℝ)⁻¹) ^ P - 1)) atTop (𝓝 0) := by
      simpa using ((h1.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2)
    refine h2.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    have hle : Nk k ≤ Nk (k + 1) := Nat.pow_le_pow_left (by omega) P
    rw [Nat.cast_sub hle]
    dsimp only [Nk]
    push_cast
    have hkpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [sub_div, div_self (pow_ne_zero P hkpos), ← div_pow]
    congr 2
    field_simp
  filter_upwards [hae_sub] with q hq
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hq (ε / 2) (half_pos hε))
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hratio_zero (ε / 2) (half_pos hε))
  let K₀ : ℕ := max K₁ K₂
  refine eventually_atTop.mpr ⟨Nk K₀, fun N hN => ?_⟩
  have hex : ∃ k : ℕ, N < Nk (k + 1) := by
    refine ⟨N, ?_⟩
    calc N < N + 1 := Nat.lt_succ_self N
      _ ≤ (N + 1) ^ 1 := by simp
      _ ≤ (N + 1) ^ P := Nat.pow_le_pow_right (Nat.succ_pos N) hP_pos
      _ ≤ (N + 1 + 1) ^ P := Nat.pow_le_pow_left (by omega) P
  let k : ℕ := Nat.find hex
  have hk_lt : N < Nk (k + 1) := Nat.find_spec hex
  have hk_ge : Nk k ≤ N := by
    by_cases hk0 : k = 0
    · rw [hk0]
      have h1 : Nk 0 = 1 := by simp [Nk]
      have hK0 : 1 ≤ Nk K₀ := hNk_pos K₀
      omega
    · have hprev := Nat.find_min hex (show k - 1 < k by omega)
      rw [show k - 1 + 1 = k by omega] at hprev
      omega
  have hk_geK : K₀ ≤ k := by
    by_contra hlt
    push_neg at hlt
    have hle : Nk (k + 1) ≤ Nk K₀ := Nat.pow_le_pow_left (by omega) P
    omega
  have h1 : ‖pathAverage S p a q (Nk k)‖ < ε / 2 := by
    simpa [dist_zero_right] using hK₁ k (le_trans (le_max_left _ _) hk_geK)
  have h2 : 2 * (((Nk (k + 1) - Nk k : ℕ) : ℝ) / (Nk k : ℝ)) < ε / 2 := by
    have := hK₂ k (le_trans (le_max_right _ _) hk_geK)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  have h3 : ‖pathAverage S p a q N - pathAverage S p a q (Nk k)‖ ≤
      2 * (((Nk (k + 1) - Nk k : ℕ) : ℝ) / (Nk k : ℝ)) := by
    refine (hdiff_avg q (Nk k) N (hNk_pos k) hk_ge).trans ?_
    have hsub : ((N - Nk k : ℕ) : ℝ) ≤ ((Nk (k + 1) - Nk k : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hk_lt.le (Nk k)
    gcongr
  rw [dist_zero_right]
  have htri : ‖pathAverage S p a q N‖ ≤
      ‖pathAverage S p a q N - pathAverage S p a q (Nk k)‖ + ‖pathAverage S p a q (Nk k)‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (pathAverage S p a q N - pathAverage S p a q (Nk k)) (pathAverage S p a q (Nk k))
  linarith

private lemma path_zero_exhaustion
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (S : AffineSkewProduct R G) (p : Z → ℤ → AffineChar G)
    (hp : MeasurablePath p) (a : Z → ℂ) (ha : Measurable a)
    (hab : ∀ y, ‖a y‖ ≤ 1)
    (F : ℕ → Set Z) (hF : ∀ j, MeasurableSet (F j))
    (hmono : Monotone F) (hcover : ∀ y, a y ≠ 0 → ∃ j, y ∈ F j)
    (hpiece : ∀ j, ∀ᵐ q ∂(ν.prod mG),
      Tendsto (pathAverage S p ((F j).indicator a) q) atTop (𝓝 0)) :
    ∀ᵐ q ∂(ν.prod mG), Tendsto (pathAverage S p a q) atTop (𝓝 0) := by
  filter_upwards [path_mask_close ν R hR mG S p a ha hab F hF hmono hcover,
    ae_all_iff.2 hpiece] with q hq hq'
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨j, hj⟩ := hq (ε / 2) (by positivity)
  filter_upwards [hj, Metric.tendsto_nhds.1 (hq' j) (ε / 2) (by positivity)]
    with N hN hN'
  rw [← dist_eq_norm] at hN
  exact lt_of_le_of_lt
    (dist_triangle _ (pathAverage S p ((F j).indicator a) q N) _) (by linarith)

/-- Vanishing on the transient complement `D_recᶜ` (§3.2 via `(I2)` and Lemma 6):
restricting `a` to `D_recᶜ`, the averages of `a(y_n) e(p_{y_n}(n, x_n))` converge to `0` a.e. -/
theorem transient_pieces_tendsto_zero
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    {d k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (S : AffineSkewProduct R G)
    (D : Fin k → VerticalAffineMap Z G)
    (hcomm : CommutingVerticalFamily S D)
    (p : Z → ℤ → AffineChar G)
    (hp_m : MeasurablePath p)
    (hp_rec : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (a : Z → ℂ) (ha_m : Measurable a) (ha_b : ∀ z, ‖a z‖ ≤ 1) :
    ∀ᵐ q ∂(ν.prod mG), Filter.Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        let qn := S.toFun^[n] q
        (if qn.1 ∈ recurrentDomain (d := d) hk S D p then (0 : ℂ) else a qn.1) *
          (p qn.1 (n : ℤ)).eval qn.2)
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, c, hC, hc, hbound⟩ :=
    sparse_label_differences hk hkd S D hcomm p hp_rec
  let E := recurrentDomain (d := d) hk S D p
  let a' : Z → ℂ := fun y => if y ∈ E then 0 else a y
  have hE : MeasurableSet E := measurable_recurrent_domain hk S D p hp_m
  have ha' : Measurable a' := Measurable.ite hE measurable_const ha_m
  have hb' (y : Z) : ‖a' y‖ ≤ 1 := by
    by_cases h : y ∈ E
    · simp [a', h]
    · simpa [a', h] using ha_b y
  let F : ℕ → Set Z := fun M =>
    {y | ∀ s : ℕ, M ≤ s → 1 ≤ s → ¬ SameInitialLabel (d := d) hk S D p y 0 (s : ℤ)}
  have hF (M : ℕ) : MeasurableSet (F M) := by
    unfold F
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro s
    by_cases h₁ : M ≤ s
    · by_cases h₂ : 1 ≤ s
      · simpa [h₁, h₂, Set.compl_setOf] using
          (measurable_label_nat (d := d) hk S D p hp_m 0 s).compl
      · simp [h₂]
    · simp [h₁]
  have hm : Monotone F := by
    intro M N hMN y hy s hs hs'
    exact hy s (le_trans hMN hs) hs'
  have hcover (y : Z) (hy : a' y ≠ 0) : ∃ M, y ∈ F M := by
    have hn : y ∉ E := by
      intro h
      exact hy (if_pos h)
    change ¬ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      SameInitialLabel (d := d) hk S D p y 0 (n : ℤ) at hn
    push_neg at hn
    exact hn
  apply path_zero_exhaustion ν R hR mG S p hp_m a' ha' hb' F hF hm hcover
  intro M
  have hbM (y : Z) : ‖(F M).indicator a' y‖ ≤ 1 := by
    by_cases h : y ∈ F M
    · simpa [Set.indicator_of_mem h] using hb' y
    · simp [Set.indicator_of_notMem h]
  apply transient_sparse_average ν R hR mG S p hp_m ((F M).indicator a')
    (ha'.indicator (hF M)) hbM C c hC hc M
  intro y hy s hs hs' N hN
  have hyF : y ∈ F M := by
    by_contra hn
    exact hy (Set.indicator_of_notMem hn _)
  exact hbound y s (hyF s hs hs') 1 N hN

private lemma multiple_tensor_reduction
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    {k m : ℕ} (S : Fin k → AffineSkewProduct R G)
    (θ : Fin m → Z → ℝ) (hθ : ∀ j, Measurable (θ j))
    (htensor : ∀ (a : Fin k → Z → ℂ) (_ : ∀ i, Measurable (a i))
      (_ : ∀ i y, ‖a i y‖ ≤ 1)
      (χ : Fin k → PontryaginDual (Multiplicative G)),
      ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Tendsto
        (fun N : ℕ => multipleErgodicAvg R (fun i => (S i).toFun)
          (fun i q => a i q.1 * (χ i (Multiplicative.ofAdd q.2) : ℂ)) θ N q)
        atTop (𝓝 L))
    (f : Fin k → Z × G → ℂ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, ∃ M : ℝ, ∀ q, ‖f i q‖ ≤ M) :
    ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Tendsto
      (fun N : ℕ => multipleErgodicAvg R (fun i => (S i).toFun) f θ N q)
      atTop (𝓝 L) := by
  have hind : ∀ r : ℕ, r ≤ k →
      ∀ (f : Fin k → Z × G → ℂ),
        (∀ i, Measurable (f i)) →
        (∀ i, ∃ M : ℝ, ∀ q, ‖f i q‖ ≤ M) →
        (∀ i : Fin k, r ≤ i.val →
          ∃ (a : Z → ℂ) (χ : PontryaginDual (Multiplicative G)),
            Measurable a ∧ (∀ y, ‖a y‖ ≤ 1) ∧
            ∀ q : Z × G, f i q = a q.1 * (χ (Multiplicative.ofAdd q.2) : ℂ)) →
        ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Tendsto
          (fun N : ℕ => multipleErgodicAvg R (fun i => (S i).toFun) f θ N q)
          atTop (𝓝 L) := by
    intro r
    induction r with
    | zero =>
      intro _ f _ _ hpure
      choose a χ ha hab heq using fun i : Fin k => hpure i (Nat.zero_le _)
      have hf_eq : f = fun i q => a i q.1 * (χ i (Multiplicative.ofAdd q.2) : ℂ) := by
        funext i q
        exact heq i q
      rw [hf_eq]
      exact htensor a ha hab χ
    | succ r ih =>
      intro hr1 f hf hb hpure
      let i₀ : Fin k := ⟨r, hr1⟩
      choose M hM using hb
      let M' : Fin k → ℝ := fun i => max 0 (M i)
      have hM'_nn (i : Fin k) : 0 ≤ M' i := le_max_left _ _
      have hM'_b (i : Fin k) (q : Z × G) : ‖f i q‖ ≤ M' i := (hM i q).trans (le_max_right _ _)
      let B : ℝ := max 1 (∏ i ∈ Finset.univ.erase i₀, M' i)
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hprod_b (q : Z × G) (n : ℕ) :
          ∏ i ∈ Finset.univ.erase i₀, ‖f i ((S i).toFun^[n] q)‖ ≤ B := by
        have hle : ∏ i ∈ Finset.univ.erase i₀, ‖f i ((S i).toFun^[n] q)‖ ≤
            ∏ i ∈ Finset.univ.erase i₀, M' i := by
          induction (Finset.univ.erase i₀) using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            rw [Finset.prod_insert hj, Finset.prod_insert hj]
            exact mul_le_mul (hM'_b j _) ih
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hM'_nn j)
        exact hle.trans (le_max_right _ _)
      have happrox (j : ℕ) :=
        exists_char_tensor_L1_approx (ν := ν) (mG := mG) hSep (f i₀) (hf i₀) ⟨M i₀, hM i₀⟩
          (1 / (((j + 1 : ℕ) : ℝ) * B)) (by positivity)
      choose mlen a χ ha_m ha_b hL1 using happrox
      let ga : ℕ → Z × G → ℂ := fun j q =>
        ∑ l : Fin (mlen j), a j l q.1 * (χ j l (Multiplicative.ofAdd q.2) : ℂ)
      have hga_m (j : ℕ) : Measurable (ga j) := by
        refine Finset.measurable_fun_sum _ fun l _ => ?_
        have hχm : Measurable (fun x : G => (χ j l (Multiplicative.ofAdd x) : ℂ)) :=
          (continuous_subtypeVal.comp (χ j l).continuous).measurable
        exact ((ha_m j l).comp measurable_fst).mul (hχm.comp measurable_snd)
      have hga_b (j : ℕ) : ∃ K : ℝ, ∀ q, ‖ga j q‖ ≤ K := by
        choose K hK using ha_b j
        refine ⟨∑ l : Fin (mlen j), max 0 (K l), fun q => ?_⟩
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_mul, show ‖(χ j l (Multiplicative.ofAdd q.2) : ℂ)‖ = 1 by simp, mul_one]
        exact (hK l q.1).trans (le_max_right _ _)
      let g : ℕ → Z × G → ℝ := fun j q => B * ‖f i₀ q - ga j q‖
      have hg_m (j : ℕ) : Measurable (g j) :=
        measurable_const.mul ((hf i₀).sub (hga_m j)).norm
      have hg_nn (j : ℕ) (q : Z × G) : 0 ≤ g j q := by positivity
      have hg_b (j : ℕ) : ∃ K : ℝ, ∀ q, g j q ≤ K := by
        obtain ⟨K, hK⟩ := hga_b j
        refine ⟨B * (M' i₀ + max 0 K), fun q => ?_⟩
        refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
        calc ‖f i₀ q - ga j q‖ ≤ ‖f i₀ q‖ + ‖ga j q‖ := norm_sub_le _ _
          _ ≤ M' i₀ + max 0 K := add_le_add (hM'_b i₀ q) ((hK q).trans (le_max_right _ _))
      have hgs : Tendsto (fun j => ∫⁻ q, ENNReal.ofReal (g j q) ∂(ν.prod mG)) atTop (𝓝 0) := by
        have hint (j : ℕ) : Integrable (g j) (ν.prod mG) := by
          obtain ⟨K, hK⟩ := hg_b j
          exact Integrable.of_bound (hg_m j).aestronglyMeasurable K (Eventually.of_forall fun q => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn j q)]
            exact hK q)
        have hle (j : ℕ) :
            ∫⁻ q, ENNReal.ofReal (g j q) ∂(ν.prod mG) ≤
              ENNReal.ofReal (1 / ((j + 1 : ℕ) : ℝ)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hint j) (Eventually.of_forall (hg_nn j))]
          apply ENNReal.ofReal_le_ofReal
          have h1 : ∫ q, g j q ∂(ν.prod mG) =
              B * ∫ q, ‖f i₀ q - ga j q‖ ∂(ν.prod mG) := integral_const_mul B _
          rw [h1]
          have h2 := mul_lt_mul_of_pos_left (hL1 j) hB_pos
          have h3 : B * (1 / (((j + 1 : ℕ) : ℝ) * B)) = 1 / ((j + 1 : ℕ) : ℝ) := by
            have hBne : B ≠ 0 := hB_pos.ne'
            field_simp
          linarith
        have hten : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          rw [← ENNReal.ofReal_zero]
          refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten
          (fun _ => bot_le) hle
      have hdiff (j : ℕ) (q : Z × G) (N : ℕ) :
          ‖multipleErgodicAvg R (fun i => (S i).toFun) f θ N q -
              multipleErgodicAvg R (fun i => (S i).toFun) (Function.update f i₀ (ga j)) θ N q‖ ≤
            (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g j ((S i₀).toFun^[n] q) := by
        unfold multipleErgodicAvg
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [← mul_sub, norm_mul, show ‖ePhase _‖ = 1 by
          simp [ePhase, Complex.norm_exp], one_mul]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        have hrest :
            ∏ i ∈ Finset.univ.erase i₀, Function.update f i₀ (ga j) i ((S i).toFun^[n] q) =
              ∏ i ∈ Finset.univ.erase i₀, f i ((S i).toFun^[n] q) :=
          Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hrest, Function.update_self, ← sub_mul, norm_mul, norm_prod, mul_comm]
        exact mul_le_mul_of_nonneg_right (hprod_b q n) (norm_nonneg _)
      have hconv_j (j : ℕ) :
          ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Tendsto
            (fun N => multipleErgodicAvg R (fun i => (S i).toFun)
              (Function.update f i₀ (ga j)) θ N q) atTop (𝓝 L) := by
        choose K hK using ha_b j
        let c : Fin (mlen j) → ℝ := fun l => max 1 (K l)
        have hc_pos (l : Fin (mlen j)) : 0 < c l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        let a' : Fin (mlen j) → Z → ℂ := fun l y => ((c l : ℂ)⁻¹) * a j l y
        have ha'_m (l : Fin (mlen j)) : Measurable (a' l) := measurable_const.mul (ha_m j l)
        have ha'_b (l : Fin (mlen j)) (y : Z) : ‖a' l y‖ ≤ 1 := by
          dsimp only [a']
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hc_pos l).le,
            inv_mul_le_iff₀ (hc_pos l), mul_one]
          exact (hK l y).trans (le_max_right _ _)
        have hterm (l : Fin (mlen j)) :
            ∀ᵐ q ∂(ν.prod mG), ∃ L : ℂ, Tendsto
              (fun N => multipleErgodicAvg R (fun i => (S i).toFun)
                (Function.update f i₀ (fun q => a' l q.1 * (χ j l (Multiplicative.ofAdd q.2) : ℂ)))
                θ N q) atTop (𝓝 L) := by
          refine ih (Nat.le_of_succ_le hr1) _ ?_ ?_ ?_
          · intro i
            by_cases hi : i = i₀
            · subst hi
              rw [Function.update_self]
              have hχm : Measurable (fun x : G => (χ j l (Multiplicative.ofAdd x) : ℂ)) :=
                (continuous_subtypeVal.comp (χ j l).continuous).measurable
              exact ((ha'_m l).comp measurable_fst).mul (hχm.comp measurable_snd)
            · rw [Function.update_of_ne hi]
              exact hf i
          · intro i
            by_cases hi : i = i₀
            · subst hi
              rw [Function.update_self]
              exact ⟨1, fun q => by
                rw [norm_mul, show ‖(χ j l (Multiplicative.ofAdd q.2) : ℂ)‖ = 1 by simp, mul_one]
                exact ha'_b l q.1⟩
            · rw [Function.update_of_ne hi]
              exact ⟨M i, hM i⟩
          · intro i hi
            by_cases heq : i = i₀
            · subst heq
              refine ⟨a' l, χ j l, ha'_m l, ha'_b l, fun q => by rw [Function.update_self]⟩
            · rw [Function.update_of_ne heq]
              have hgt : r + 1 ≤ i.val := by
                have hne : i.val ≠ r := fun h => heq (Fin.ext h)
                omega
              exact hpure i hgt
        filter_upwards [ae_all_iff.2 hterm] with q hq
        choose L hL using hq
        refine ⟨∑ l : Fin (mlen j), (c l : ℂ) * L l, ?_⟩
        have hsum_ten : Tendsto (fun N => ∑ l : Fin (mlen j),
            (c l : ℂ) * multipleErgodicAvg R (fun i => (S i).toFun)
              (Function.update f i₀ (fun q => a' l q.1 * (χ j l (Multiplicative.ofAdd q.2) : ℂ)))
              θ N q) atTop (𝓝 (∑ l : Fin (mlen j), (c l : ℂ) * L l)) :=
          finite_tendsto_sum Finset.univ _ _ fun l _ => (hL l).const_mul (c l : ℂ)
        refine hsum_ten.congr' (Eventually.of_forall fun N => ?_)
        unfold multipleErgodicAvg
        simp_rw [mul_left_comm (c _ : ℂ) ((N : ℂ)⁻¹)]
        rw [← Finset.mul_sum]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hrest : ∀ l : Fin (mlen j),
            ∏ i : Fin k,
              Function.update f i₀ (fun q => a' l q.1 * (χ j l (Multiplicative.ofAdd q.2) : ℂ))
                i ((S i).toFun^[n] q) =
            (a' l ((S i₀).toFun^[n] q).1 *
              (χ j l (Multiplicative.ofAdd ((S i₀).toFun^[n] q).2) : ℂ)) *
            ∏ i ∈ Finset.univ.erase i₀, f i ((S i).toFun^[n] q) := fun l => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        have hrest0 :
            ∏ i : Fin k, Function.update f i₀ (ga j) i ((S i).toFun^[n] q) =
            ga j ((S i₀).toFun^[n] q) *
            ∏ i ∈ Finset.univ.erase i₀, f i ((S i).toFun^[n] q) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
        simp_rw [hrest, hrest0]
        dsimp only [ga]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [a']
        have hcne : (c l : ℂ) ≠ 0 := by exact_mod_cast (hc_pos l).ne'
        field_simp
      filter_upwards [ae_birkhoff_approximation (ν.prod mG) (S i₀).toFun
          (measurePreserving_affineSkew (mG := mG) hR (S i₀))
          (fun q N => multipleErgodicAvg R (fun i => (S i).toFun) f θ N q)
          (fun j q N => multipleErgodicAvg R (fun i => (S i).toFun)
            (Function.update f i₀ (ga j)) θ N q)
          g hg_m hg_nn hg_b hgs hdiff,
        ae_all_iff.2 hconv_j] with q hq hq'
      exact converges_of_eventual_approx _ _ hq hq'
  exact hind k le_rfl f hf hb (fun i hi => absurd hi (not_le.mpr i.isLt))

private lemma invariant_conull_subset {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    (P : Z → Prop) (hP : ∀ᵐ y ∂ν, P y) :
    ∃ W : Set Z, MeasurableSet W ∧ (∀ᵐ y ∂ν, y ∈ W) ∧
      (∀ y, y ∈ W ↔ R y ∈ W) ∧ ∀ y ∈ W, P y := by
  let A := (toMeasurable ν {y | ¬ P y})ᶜ
  have hm : MeasurableSet A := (measurableSet_toMeasurable _ _).compl
  have ha : ∀ᵐ y ∂ν, y ∈ A := by
    rw [ae_iff]
    change ν {y | ¬ y ∈ (toMeasurable ν {y | ¬ P y})ᶜ} = 0
    simp only [Set.mem_compl_iff, not_not, Set.setOf_mem_eq, measure_toMeasurable]
    exact ae_iff.mp hP
  have hi : MeasurePreserving R.symm ν ν := by
    refine ⟨R.symm.measurable, ?_⟩
    calc
      Measure.map R.symm ν = Measure.map R.symm (Measure.map R ν) := by rw [hR.map_eq]
      _ = ν := by
        rw [Measure.map_map R.symm.measurable R.measurable]
        simp [Function.comp_def]
  let W := {y : Z | ∀ n : ℕ, R^[n] y ∈ A ∧ R.symm^[n] y ∈ A}
  have hmW : MeasurableSet W := by
    unfold W
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun n =>
      (hm.preimage (R.measurable.iterate n)).inter
        (hm.preimage (R.symm.measurable.iterate n))
  have haW : ∀ᵐ y ∂ν, y ∈ W := by
    apply ae_all_iff.2
    intro n
    exact ((hR.iterate n).quasiMeasurePreserving.ae ha).and
      ((hi.iterate n).quasiMeasurePreserving.ae ha)
  refine ⟨W, hmW, haW, ?_, ?_⟩
  · intro y
    constructor
    · intro hy n
      constructor
      · simpa only [Function.iterate_succ_apply] using (hy (n + 1)).1
      · cases n with
        | zero => exact (hy 1).1
        | succ n =>
          rw [Function.iterate_succ_apply, R.symm_apply_apply]
          exact (hy n).2
    · intro hy n
      constructor
      · cases n with
        | zero =>
          have h := (hy 1).2
          simpa using h
        | succ n =>
          rw [Function.iterate_succ_apply]
          exact (hy n).1
      · have h := (hy (n + 1)).2
        rw [Function.iterate_succ_apply, R.symm_apply_apply] at h
        exact h
  · intro y hy
    have hyA : y ∈ A := (hy 0).1
    by_contra hn
    exact hyA (subset_toMeasurable ν {y | ¬ P y} hn)

private lemma skew_injective {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (U : AffineSkewProduct R G) :
    Function.Injective U.toFun := by
  rintro ⟨y, x⟩ ⟨z, w⟩ h
  have hy : y = z := R.injective (congrArg Prod.fst h)
  subst z
  have he := congrArg Prod.snd h
  change U.trans y + U.aut y x = U.trans y + U.aut y w at he
  have hx := (U.aut y).injective (add_left_cancel he)
  rw [hx]

private lemma vertical_quotient {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (U V : AffineSkewProduct R G) :
    ∃ E : VerticalAffineMap Z G, ∀ q, U.toFun (E.toFun q) = V.toFun q := by
  let E : VerticalAffineMap Z G :=
    { trans := fun y => (U.aut y).symm (V.trans y - U.trans y)
      aut := fun y => (V.aut y).trans (U.aut y).symm
      measurable_trans := U.measurable_aut_symm_apply.comp
        (measurable_id.prodMk (V.measurable_trans.sub U.measurable_trans))
      measurable_aut_apply := U.measurable_aut_symm_apply.comp
        (measurable_fst.prodMk V.measurable_aut_apply)
      measurable_aut_symm_apply := V.measurable_aut_symm_apply.comp
        (measurable_fst.prodMk U.measurable_aut_apply) }
  refine ⟨E, ?_⟩
  intro q
  apply Prod.ext
  · rfl
  · change U.trans q.1 + U.aut q.1
      ((U.aut q.1).symm (V.trans q.1 - U.trans q.1) +
       (U.aut q.1).symm (V.aut q.1 q.2)) = V.trans q.1 + V.aut q.1 q.2
    rw [map_add, ContinuousAddEquiv.apply_symm_apply,
      ContinuousAddEquiv.apply_symm_apply]
    abel

private lemma mask_vertical {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (E : VerticalAffineMap Z G)
    (W : Set Z) (hW : MeasurableSet W) :
    ∃ D : VerticalAffineMap Z G, ∀ q, D.toFun q = if q.1 ∈ W then E.toFun q else q := by
  let D : VerticalAffineMap Z G :=
    { trans := fun y => if y ∈ W then E.trans y else 0
      aut := fun y => if y ∈ W then E.aut y else ContinuousAddEquiv.refl G
      measurable_trans := Measurable.ite hW E.measurable_trans measurable_const
      measurable_aut_apply := by
        have he : (fun q : Z × G =>
            (if q.1 ∈ W then E.aut q.1 else ContinuousAddEquiv.refl G) q.2) =
            fun q => if q.1 ∈ W then E.aut q.1 q.2 else q.2 := by
          funext q
          by_cases h : q.1 ∈ W <;> simp [h]
        rw [he]
        exact Measurable.ite (hW.preimage measurable_fst) E.measurable_aut_apply measurable_snd
      measurable_aut_symm_apply := by
        have he : (fun q : Z × G =>
            (if q.1 ∈ W then E.aut q.1 else ContinuousAddEquiv.refl G).symm q.2) =
            fun q => if q.1 ∈ W then (E.aut q.1).symm q.2 else q.2 := by
          funext q
          by_cases h : q.1 ∈ W <;> simp [h]
          rfl
        rw [he]
        exact Measurable.ite (hW.preimage measurable_fst)
          E.measurable_aut_symm_apply measurable_snd }
  refine ⟨D, ?_⟩
  intro q
  by_cases h : q.1 ∈ W <;> simp [D, VerticalAffineMap.toFun, h]

set_option maxHeartbeats 1000000 in
private lemma commuting_affine_representatives
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    {k : ℕ} (hk : 1 ≤ k) (S : Fin k → AffineSkewProduct R G)
    (hcomm : ∀ i j, CommuteAE ν mG (S i) (S j)) :
    ∃ (U : AffineSkewProduct R G) (D : Fin k → VerticalAffineMap Z G),
      CommutingVerticalFamily U D ∧
      ∀ᵐ q ∂(ν.prod mG), ∀ i : Fin k, ∀ n : ℕ,
        (S i).toFun^[n] q = (D i).toFun^[n] (U.toFun^[n] q) := by
  let i₀ : Fin k := ⟨0, hk⟩
  let U := S i₀
  let P (y : Z) := ∀ (i j : Fin k) (x : G),
    (S i).toFun ((S j).toFun (y, x)) = (S j).toFun ((S i).toFun (y, x))
  have hP : ∀ᵐ y ∂ν, P y := by
    apply ae_all_iff.2
    intro i
    apply ae_all_iff.2
    intro j
    filter_upwards [Measure.ae_ae_of_ae_prod (hcomm i j)] with y hy
    let F (i j : Fin k) (x : G) :=
      (S i).trans (R y) + (S i).aut (R y) ((S j).trans y + (S j).aut y x)
    have hc (i j : Fin k) : Continuous (F i j) :=
      continuous_const.add (((S i).aut (R y)).continuous.comp
        (continuous_const.add ((S j).aut y).continuous))
    have hae : ∀ᵐ x ∂mG, F i j x = F j i x := by
      filter_upwards [hy] with x hx
      exact congrArg Prod.snd hx
    intro x
    apply Prod.ext
    · rfl
    · change F i j x = F j i x
      by_contra hn
      have ho : IsOpen {x | F i j x ≠ F j i x} :=
        (isClosed_eq (hc i j) (hc j i)).isOpen_compl
      have hpos := ho.measure_pos mG ⟨x, hn⟩
      exact (ne_of_gt hpos) (ae_iff.mp hae)
  obtain ⟨W, hmW, haW, hiW, hgood⟩ := invariant_conull_subset ν R hR P hP
  choose E hE using fun i => vertical_quotient U (S i)
  choose D hD using fun i => mask_vertical (E i) W hmW
  have hUE (i : Fin k) (q : Z × G) (hq : q.1 ∈ W) :
      U.toFun ((E i).toFun q) = (E i).toFun (U.toFun q) := by
    apply skew_injective U
    rw [hE, hE]
    exact hgood q.1 hq i₀ i q.2
  have hEE (i j : Fin k) (q : Z × G) (hq : q.1 ∈ W) :
      (E i).toFun ((E j).toFun q) = (E j).toFun ((E i).toFun q) := by
    apply skew_injective U
    rw [hUE i _ (show ((E j).toFun q).1 ∈ W from hq),
      hUE j _ (show ((E i).toFun q).1 ∈ W from hq)]
    apply skew_injective U
    rw [hE, hE, hE, hE]
    exact hgood q.1 hq i j q.2
  have hUD : CommutingVerticalFamily U D := by
    constructor
    · intro i j q
      by_cases hq : q.1 ∈ W
      · rw [hD i, hD j ((D i).toFun q),
          if_pos (show ((D j).toFun q).1 ∈ W from hq),
          if_pos (show ((D i).toFun q).1 ∈ W from hq),
          hD j q, hD i q, if_pos hq, if_pos hq]
        exact hEE i j q hq
      · rw [hD i, hD j ((D i).toFun q),
          if_neg (show ((D j).toFun q).1 ∉ W from hq),
          if_neg (show ((D i).toFun q).1 ∉ W from hq),
          hD j q, hD i q, if_neg hq, if_neg hq]
    · intro i q
      rw [hD i q, hD i (U.toFun q)]
      by_cases hq : q.1 ∈ W
      · rw [if_pos hq, if_pos (show (U.toFun q).1 ∈ W from (hiW _).1 hq)]
        exact hUE i q hq
      · rw [if_neg hq, if_neg (show (U.toFun q).1 ∉ W from
          fun h => hq ((hiW _).2 h))]
  refine ⟨U, D, hUD, ?_⟩
  have hproj : MeasurePreserving (Prod.fst : Z × G → Z) (ν.prod mG) ν := by
    refine ⟨measurable_fst, ?_⟩
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    have he : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set G) := by
      ext q
      simp
    rw [he, Measure.prod_prod]
    simp
  filter_upwards [hproj.quasiMeasurePreserving.ae haW] with q hq
  intro i n
  have hstay (n : ℕ) : ((S i).toFun^[n] q).1 ∈ W := by
    induction n with
    | zero => exact hq
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hiW _).1 ih
  have hstep (q' : Z × G) (h : q'.1 ∈ W) :
      (S i).toFun q' = (D i).toFun (U.toFun q') := by
    rw [← hUD.2, hD, if_pos h, hE]
  have hc : Function.Commute U.toFun (D i).toFun := hUD.2 i
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (S i).toFun, hstep _ (hstay n), ih,
      (hc.iterate_right n) (U.toFun^[n] q),
      Function.iterate_succ_apply' (D i).toFun, Function.iterate_succ_apply' U.toFun]

private def scalarPhaseHom {G : Type*} [AddCommGroup G] [TopologicalSpace G] :
    ℝ →+ AffineChar G where
  toFun s := ⟨1, ⟨ePhase s, by
    change dist (ePhase s) (0 : ℂ) = 1
    rw [dist_zero_right, norm_ePhase]⟩⟩
  map_zero' := by
    apply AffineChar.ext
    · rfl
    · apply Subtype.ext
      exact ePhase_zero
  map_add' s t := by
    apply AffineChar.ext
    · change (1 : PontryaginDual (Multiplicative G)) = 1 * 1
      simp
    · apply Subtype.ext
      exact ePhase_add s t

private lemma scalarPhaseHom_eval {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (s : ℝ) (x : G) : (scalarPhaseHom s).eval x = ePhase s := by
  rw [affine_eval_scalar _ (show (scalarPhaseHom s : AffineChar G).isScalar from rfl)]
  rfl

private lemma scalarFlat_sum {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {ι : Type*} (s : Finset ι) (f : ι → ℤ → AffineChar G) (r : ℕ)
    (h : ∀ i ∈ s, scalarFlat 1 r (f i)) :
    scalarFlat 1 r (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact scalarFlat_zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact scalarFlat_add (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private lemma scalarFlat_monomial {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (r j : ℕ) (hj : j < r) (a : ℝ) :
    scalarFlat 1 r (fun t : ℤ => (scalarPhaseHom ((t : ℝ) ^ j * a) : AffineChar G)) := by
  induction r generalizing j a with
  | zero => omega
  | succ r ih =>
    rw [scalarFlat]
    refine ⟨fun _ => rfl, ?_⟩
    let f (i : ℕ) (t : ℤ) : AffineChar G :=
      scalarPhaseHom ((t : ℝ) ^ i * ((j.choose i : ℝ) * a))
    have he :
        plainDiff 1 (fun t : ℤ => (scalarPhaseHom ((t : ℝ) ^ j * a) : AffineChar G)) =
          ∑ i ∈ Finset.range j, f i := by
      funext t
      simp only [plainDiff, Nat.cast_one, Int.cast_add, Int.cast_one,
        Finset.sum_apply, f, ← map_sub, ← map_sum]
      congr 1
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self]
      simp only [one_pow, mul_one, Nat.cast_one, add_mul, add_sub_cancel_right,
        Finset.sum_mul, mul_assoc]
    rw [he]
    apply scalarFlat_sum
    intro i hi
    have hij := Finset.mem_range.mp hi
    exact ih i (by omega) ((j.choose i : ℝ) * a)

private lemma scalarFlat_polynomial {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {m : ℕ} (d : ℕ) (hd : m ≤ d) (θ : Fin m → ℝ) :
    scalarFlat 1 (d + 1) (fun t : ℤ =>
      (scalarPhaseHom (∑ j : Fin m, (t : ℝ) ^ (j.val + 1) * θ j) : AffineChar G)) := by
  let f (j : Fin m) (t : ℤ) : AffineChar G :=
    scalarPhaseHom ((t : ℝ) ^ (j.val + 1) * θ j)
  have he : (fun t : ℤ =>
      (scalarPhaseHom (∑ j : Fin m, (t : ℝ) ^ (j.val + 1) * θ j) : AffineChar G)) =
      ∑ j : Fin m, f j := by
    funext t
    simp only [Finset.sum_apply, f, map_sum]
  rw [he]
  apply scalarFlat_sum
  intro j _
  exact scalarFlat_monomial _ _ (by omega) _

private lemma scalarFlat_product_degree {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {k : ℕ} (B : Fin k → AffineChar G ≃+ AffineChar G)
    (hB : ∀ i p, p.isScalar → B i p = p)
    (r : ℕ) (f : ℤ → AffineChar G) (hf : scalarFlat 1 (r + k) f) :
    scalarFlat 1 r (diffPowProd 1 B f) := by
  induction k generalizing r with
  | zero => exact hf
  | succ k ih =>
    let C : Fin k → AffineChar G ≃+ AffineChar G := fun i => B i.succ
    have h := ih C (fun i => hB i.succ) (r + 1)
      (by rw [show r + 1 + k = r + (k + 1) by omega]; exact hf)
    rw [scalarFlat] at h
    change scalarFlat 1 r (diffPow 1 (B 0) (diffPowProd 1 C f))
    have he : diffPow 1 (B 0) (diffPowProd 1 C f) =
        plainDiff 1 (diffPowProd 1 C f) := by
      funext t
      simp only [diffPow, Function.iterate_one, hB 0 _ (h.1 t), plainDiff]
    rw [he]
    exact h.2

private def affineOrbit {M : Type*} [AddCommGroup M] (A : M ≃+ M) (x : M) :
    ℤ → M
  | (n : ℕ) => A^[n] x
  | Int.negSucc n => A.symm^[n + 1] x

private lemma affineOrbit_step {M : Type*} [AddCommGroup M] (A : M ≃+ M) (x : M)
    (t : ℤ) : affineOrbit A x (t + 1) = A (affineOrbit A x t) := by
  cases t with
  | ofNat n =>
    change A^[n + 1] x = A (A^[n] x)
    exact Function.iterate_succ_apply' _ _ _
  | negSucc n =>
    cases n with
    | zero =>
      change x = A (A.symm x)
      exact (A.apply_symm_apply x).symm
    | succ n =>
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      change A.symm^[n + 1] x = A (A.symm^[n + 1 + 1] x)
      rw [Function.iterate_succ_apply' A.symm (n + 1), A.apply_symm_apply]

private lemma product_kills_orbit {M : Type*} [AddCommGroup M] {k : ℕ}
    (B : Fin k → M ≃+ M) (hc : ∀ i j x, B i (B j x) = B j (B i x))
    (i : Fin k) (x : M) : diffPowProd 1 B (affineOrbit (B i) x) = 0 := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    let C : Fin k → M ≃+ M := fun j => B j.succ
    cases i using Fin.cases with
    | zero =>
      change diffPow 1 (B 0) (diffPowProd 1 C (affineOrbit (B 0) x)) = 0
      rw [diffPow_prod_commute 1 1 (B 0) C (fun j => hc 0 j.succ)]
      have he : diffPow 1 (B 0) (affineOrbit (B 0) x) = 0 := by
        funext t
        simp [diffPow, affineOrbit_step]
      rw [he, diffPowProd_zero]
    | succ i =>
      change diffPow 1 (B 0) (diffPowProd 1 C (affineOrbit (C i) x)) = 0
      rw [ih C (fun a b => hc a.succ b.succ) i]
      funext t
      simp [diffPow]

private lemma recurrence_add {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {d b k : ℕ} {B : Fin k → AffineChar G ≃+ AffineChar G}
    {f g : ℤ → AffineChar G} (hf : InRecurrenceStep d b B f)
    (hg : InRecurrenceStep d b B g) :
    InRecurrenceStep d b B (f + g) := by
  simpa only [zero_sub, sub_neg_eq_add] using
    recurrence_sub hf (recurrence_sub (recurrence_zero d b B) hg)

private lemma recurrence_sum {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {d b k : ℕ} {B : Fin k → AffineChar G ≃+ AffineChar G}
    {ι : Type*} (s : Finset ι) (f : ι → ℤ → AffineChar G)
    (hf : ∀ i ∈ s, InRecurrenceStep d b B (f i)) :
    InRecurrenceStep d b B (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact recurrence_zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact recurrence_add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private lemma affine_eval_sum {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {ι : Type*} (s : Finset ι) (f : ι → AffineChar G) (x : G) :
    (∑ i ∈ s, f i).eval x = ∏ i ∈ s, (f i).eval x := by
  induction s using Finset.induction_on with
  | empty => simp [AffineChar.eval_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AffineChar.eval_add, ih]

private lemma measurable_character_eval {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (χ : PontryaginDual (Multiplicative G)) :
    Measurable (fun q : Z × G => (χ (Multiplicative.ofAdd q.2) : ℂ)) := by
  have hc : Continuous (fun x : G => (χ (Multiplicative.ofAdd x) : ℂ)) :=
    continuous_subtype_val.comp
      (show Continuous (fun x : G => χ (Multiplicative.ofAdd x)) from χ.continuous)
  exact hc.measurable.comp measurable_snd

private lemma affineOrbit_eval_nat {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (D : VerticalAffineMap Z G)
    (x : AffineChar G) (n : ℕ) (q : Z × G) :
    (affineOrbit (AffineChar.pullback (D.trans q.1) (D.aut q.1)) x (n : ℤ)).eval q.2 =
      x.eval (D.toFun^[n] q).2 := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    change ((AffineChar.pullback (D.trans q.1) (D.aut q.1))^[n + 1] x).eval q.2 = _
    rw [Function.iterate_succ_apply', AffineChar.pullback_eval,
      Function.iterate_succ_apply D.toFun]
    exact ih (D.toFun q)

private lemma inverse_pullback_eval {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (a : G) (A : G ≃ₜ+ G) (p : AffineChar G) (x : G) :
    ((AffineChar.pullback a A).symm p).eval x = p.eval (A.symm (x - a)) := by
  have he := AffineChar.pullback_eval a A ((AffineChar.pullback a A).symm p)
    (A.symm (x - a))
  rw [AddEquiv.apply_symm_apply, ContinuousAddEquiv.apply_symm_apply,
    add_sub_cancel] at he
  exact he.symm

private lemma measurable_affineOrbit {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (D : VerticalAffineMap Z G) (χ : PontryaginDual (Multiplicative G)) :
    MeasurablePath (fun y => affineOrbit (AffineChar.pullback (D.trans y) (D.aut y))
      (⟨χ, 1⟩ : AffineChar G)) := by
  let x : AffineChar G := ⟨χ, 1⟩
  have hx : Measurable (fun q : Z × G => x.eval q.2) := by
    simpa [x, AffineChar.eval] using (measurable_character_eval (Z := Z) χ)
  have hneg (n : ℕ) : Measurable (fun q : Z × G =>
      ((AffineChar.pullback (D.trans q.1) (D.aut q.1)).symm^[n] x).eval q.2) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      simp only [Function.iterate_succ_apply', inverse_pullback_eval]
      exact ih.comp (measurable_fst.prodMk (D.measurable_aut_symm_apply.comp
        (measurable_fst.prodMk
          (measurable_snd.sub (D.measurable_trans.comp measurable_fst)))))
  intro t
  cases t with
  | ofNat n =>
    have hm : Measurable D.toFun := measurable_fst.prodMk
      ((D.measurable_trans.comp measurable_fst).add D.measurable_aut_apply)
    change Measurable (fun q : Z × G =>
      (affineOrbit (AffineChar.pullback (D.trans q.1) (D.aut q.1)) x (n : ℤ)).eval q.2)
    simp only [affineOrbit_eval_nat D]
    exact hx.comp (hm.iterate n)
  | negSucc n => exact hneg (n + 1)

set_option maxHeartbeats 1000000 in
private lemma tensor_path_representation
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    {R : Z ≃ᵐ Z}
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {k m : ℕ} (hk : 1 ≤ k) (U : AffineSkewProduct R G)
    (D : Fin k → VerticalAffineMap Z G) (hcomm : CommutingVerticalFamily U D)
    (χ : Fin k → PontryaginDual (Multiplicative G))
    (θ : Fin m → Z → ℝ) (hθ : ∀ j, Measurable (θ j)) :
    ∃ p : Z → ℤ → AffineChar G, MeasurablePath p ∧
      (∀ y, InRecurrenceStep (max 1 (max (k - 1) m)) 1 (verticalPullbacks D y) (p y)) ∧
      ∀ (q : Z × G) (n : ℕ), (p q.1 (n : ℤ)).eval q.2 =
        ePhase (evalMovingPhase (fun j => θ j q.1) n) *
          ∏ i : Fin k, (χ i (Multiplicative.ofAdd ((D i).toFun^[n] q).2) : ℂ) := by
  let d := max 1 (max (k - 1) m)
  have hdm : m ≤ d := by unfold d; omega
  have hdk : k ≤ d + 1 := by unfold d; omega
  let x : Fin k → AffineChar G := fun i => ⟨χ i, 1⟩
  let f (i : Fin k) (y : Z) := affineOrbit (verticalPullbacks D y i) (x i)
  let g (y : Z) (t : ℤ) : AffineChar G :=
    scalarPhaseHom (∑ j : Fin m, (t : ℝ) ^ (j.val + 1) * θ j y)
  let p (y : Z) := g y + ∑ i : Fin k, f i y
  have he (q : Z × G) (t : ℤ) :
      (p q.1 t).eval q.2 =
        ePhase (∑ j : Fin m, (t : ℝ) ^ (j.val + 1) * θ j q.1) *
          ∏ i : Fin k, (f i q.1 t).eval q.2 := by
    simp only [p, g, Pi.add_apply, Finset.sum_apply, AffineChar.eval_add,
      scalarPhaseHom_eval, affine_eval_sum]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro t
    simp only [he]
    apply Measurable.mul
    · apply measurable_ePhase.comp
      apply Finset.measurable_fun_sum
      intro j _
      exact ((hθ j).comp measurable_fst).const_mul _
    · apply Finset.measurable_fun_prod
      intro i _
      exact measurable_affineOrbit (D i) (χ i) t
  · intro y
    apply recurrence_add
    · rw [recurrence_iff_flat]
      apply scalarFlat_product_degree _ (vertical_scalar_pullback D y)
      rw [Nat.sub_add_cancel hdk]
      exact scalarFlat_polynomial d hdm (fun j => θ j y)
    · apply recurrence_sum
      intro i _
      rw [recurrence_iff_flat]
      have hkill : diffPowProd 1 (verticalPullbacks D y) (f i y) = 0 :=
        product_kills_orbit (verticalPullbacks D y) (vertical_commute_pullback hcomm y)
          i (x i)
      rw [hkill]
      exact scalarFlat_zero _ _
  · intro q n
    rw [he]
    simp only [Int.cast_natCast, evalMovingPhase]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (affineOrbit (AffineChar.pullback ((D i).trans q.1) ((D i).aut q.1))
      (x i) (n : ℤ)).eval q.2 = _
    rw [affineOrbit_eval_nat]
    simp [x, AffineChar.eval]

private lemma vertical_iter_fst {Z : Type*} [MeasurableSpace Z]
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (D : VerticalAffineMap Z G) (n : ℕ) (q : Z × G) :
    (D.toFun^[n] q).1 = q.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih

/-- Deduction of Theorem 3 (`thm_3_fullabelian_of_Q`) from `OrderKConvergence d k`
at `d = max 1 (max (k - 1) m)`. -/
theorem thm_3_fullabelian_of_orderK
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (hOrd : OrderKConvergence (max 1 (max (k - 1) m)) k)
    (S : Fin k → AffineSkewProduct R G)
    (hcomm : ∀ i j, CommuteAE ν mG (S i) (S j))
    (f : Fin k → Z × G → ℂ)
    (hf_m : ∀ i, Measurable (f i))
    (hf_b : ∀ i, ∃ M : ℝ, ∀ p, ‖f i p‖ ≤ M)
    (θ : Fin m → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) :
    ∀ᵐ p ∂(ν.prod mG), ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => multipleErgodicAvg R (fun i => (S i).toFun) f θ N p)
      Filter.atTop (𝓝 L) := by
  obtain ⟨U, D, hUD, heq⟩ :=
    commuting_affine_representatives ν R hR mG hk S hcomm
  refine multiple_tensor_reduction ν R hR mG hSep S θ hθ ?_ f hf_m hf_b
  intro a ha hab χ
  obtain ⟨p, hp, hrec, heval⟩ :=
    tensor_path_representation hk U D hUD χ θ hθ
  let A : Z → ℂ := fun y => ∏ i : Fin k, a i y
  have hA : Measurable A := by
    unfold A
    exact Finset.measurable_fun_prod _ fun i _ => ha i
  have hAb (y : Z) : ‖A y‖ ≤ 1 := by
    unfold A
    rw [norm_prod]
    have hle : ∀ s : Finset (Fin k), ∏ i ∈ s, ‖a i y‖ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj]
        calc ‖a j y‖ * ∏ i ∈ s, ‖a i y‖ ≤ 1 * 1 :=
              mul_le_mul (hab j y) ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    exact hle Finset.univ
  have hconv := hOrd Z ν R hR G mG hSep U D hUD p hp
    (fun y => ⟨1, le_rfl, hrec y⟩) A hA hAb
  filter_upwards [heq, hconv] with q hq hq'
  obtain ⟨L, hL⟩ := hq'
  refine ⟨L, hL.congr' ?_⟩
  filter_upwards with N
  unfold multipleErgodicAvg
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  dsimp only
  rw [heval]
  simp only [hq, vertical_iter_fst, skew_iter_fst, Finset.prod_mul_distrib, A]
  ring

end AbelianAffine
