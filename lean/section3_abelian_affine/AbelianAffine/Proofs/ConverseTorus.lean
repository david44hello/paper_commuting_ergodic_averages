-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Corollary 4 (Converse): Triangular Torus Action and Finite Differences

Directly reduces `ScalarConvergenceProp d` (`Q(d)`) to `UnweightedAbelianProp (d + 1)`
for every `d ≥ 1` without invoking Theorem 1, using the two-sided shift on a product of
Haar tori of dimensions `j = 1, ..., d`, the commuting triangular affine map `D`, and
binomial finite differences.
-/

@[expose] public section

namespace AbelianAffine

open Filter MeasureTheory Set Topology TopologicalSpace

noncomputable section

namespace ConverseTorus

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

private abbrev Tor := AddCircle (1 : ℝ)

private abbrev Fiber (d : ℕ) :=
  ℤ → (j : Fin d) → Fin (j.val + 1) → Tor

local instance torMeasurableSpace : MeasurableSpace (AddCircle (1 : ℝ)) :=
  borel (AddCircle (1 : ℝ))

local instance torBorelSpace : BorelSpace (AddCircle (1 : ℝ)) :=
  ⟨rfl⟩

variable {d : ℕ} {Z : Type} [MeasurableSpace Z]

private lemma fiber_separation (d : ℕ) : CharacterSeparation (Fiber d) := by
  intro g hg
  by_contra hn
  apply hg
  funext l j r
  change g l j r = 0
  by_contra hr
  obtain ⟨χ, hχ⟩ := witness_characterSeparation_addCircle.1 (g l j r) hr
  let pr : ContinuousMonoidHom (Multiplicative (Fiber d)) (Multiplicative Tor) :=
    { toFun := fun x => Multiplicative.ofAdd (x.toAdd l j r)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := by
        change Continuous (fun x : Fiber d => x l j r)
        fun_prop }
  let c : ContinuousMonoidHom (Multiplicative Tor) Circle := χ
  exact hn ⟨c.comp pr, hχ⟩

private def torPhase (x : Tor) : ℂ :=
  (AddCircle.toCircle x : ℂ)

private lemma torPhase_real (t : ℝ) :
    torPhase (t : Tor) = ePhase t := by
  simp [torPhase, AddCircle.toCircle_apply_mk, Circle.coe_exp, ePhase] <;>
    congr 1 <;> ring

private lemma torPhase_zero : torPhase 0 = 1 := by
  change torPhase ((0 : ℝ) : Tor) = 1
  rw [torPhase_real, ePhase_zero]

private lemma torPhase_add (x y : Tor) :
    torPhase (x + y) = torPhase x * torPhase y := by
  refine Quotient.inductionOn x ?_
  intro s
  refine Quotient.inductionOn y ?_
  intro t
  change torPhase ((s + t : ℝ) : Tor) =
    torPhase (s : Tor) * torPhase (t : Tor)
  rw [torPhase_real, torPhase_real, torPhase_real, ePhase_add]

private lemma torPhase_norm (x : Tor) : ‖torPhase x‖ = 1 := by
  refine Quotient.inductionOn x ?_
  intro t
  change ‖torPhase (t : Tor)‖ = 1
  rw [torPhase_real, norm_ePhase]

private lemma torPhase_continuous : Continuous torPhase := by
  have hc : Continuous (fun x : Tor => AddCircle.toCircle x) := by
    exact AddCircle.continuous_toCircle
  exact continuous_subtype_val.comp hc

private lemma torPhase_nsmul (m : ℕ) (t : ℝ) :
    torPhase (m • (t : Tor)) = ePhase ((m : ℝ) * t) := by
  induction m with
  | zero =>
    simp [torPhase_zero, ePhase_zero]
  | succ m ih =>
    rw [succ_nsmul, torPhase_add, ih, torPhase_real, Nat.cast_succ,
      add_mul, one_mul, ePhase_add]

private lemma exponential_sum {A ι : Type} [AddCommMonoid A]
    (e : A → ℂ) (he0 : e 0 = 1)
    (he : ∀ x y, e (x + y) = e x * e y)
    (s : Finset ι) (f : ι → A) :
    (∏ i ∈ s, e (f i)) = e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [he0]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, he, ih]

/-! ### The triangular automorphism and the two-sided shift -/

private def triRow {m : ℕ} (v : Fin m → Tor) : Fin m → Tor
  | ⟨0, h⟩ => v ⟨0, h⟩
  | ⟨r + 1, h⟩ =>
    v ⟨r + 1, h⟩ + v ⟨r, Nat.lt_trans (Nat.lt_succ_self r) h⟩

private def backRow {m : ℕ} (v : Fin m → Tor) :
    (r : ℕ) → r < m → Tor
  | 0, h => v ⟨0, h⟩
  | r + 1, h =>
    v ⟨r + 1, h⟩ - backRow v r (Nat.lt_trans (Nat.lt_succ_self r) h)

private lemma backRow_triRow {m : ℕ} (v : Fin m → Tor)
    (r : ℕ) (h : r < m) :
    backRow (triRow v) r h = v ⟨r, h⟩ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [backRow, triRow, ih, add_sub_cancel_right]

private lemma continuous_backRow {m : ℕ} (r : ℕ) (h : r < m) :
    Continuous (fun v : Fin m → Tor => backRow v r h) := by
  induction r with
  | zero =>
    have hv : Continuous (fun v : Fin m → Tor => v ⟨0, h⟩) :=
      continuous_apply _
    exact hv
  | succ r ih =>
    have hv : Continuous (fun v : Fin m → Tor => v ⟨r + 1, h⟩) :=
      continuous_apply _
    exact hv.sub (ih (Nat.lt_trans (Nat.lt_succ_self r) h))

private def triAut (d : ℕ) : Fiber d ≃ₜ+ Fiber d where
  toFun := fun u l j => triRow (u l j)
  invFun := fun u l j r => backRow (u l j) r.val r.isLt
  left_inv := by
    intro u
    funext l j r
    exact backRow_triRow (u l j) r.val r.isLt
  right_inv := by
    intro u
    funext l j r
    rcases r with ⟨_ | r, h⟩
    · rfl
    · change (u l j ⟨r + 1, h⟩ -
          backRow (u l j) r (Nat.lt_trans (Nat.lt_succ_self r) h)) +
          backRow (u l j) r (Nat.lt_trans (Nat.lt_succ_self r) h) =
          u l j ⟨r + 1, h⟩
      exact sub_add_cancel _ _
  map_add' := by
    intro u v
    funext l j r
    change triRow (u l j + v l j) r =
      triRow (u l j) r + triRow (v l j) r
    rcases r with ⟨_ | r, h⟩
    · rfl
    · simp only [triRow, Pi.add_apply]
      abel
  continuous_toFun := by
    refine continuous_pi fun l => continuous_pi fun j => continuous_pi fun r => ?_
    rcases r with ⟨_ | r, h⟩
    · change Continuous (fun u : Fiber d => u l j ⟨0, h⟩)
      fun_prop
    · change Continuous (fun u : Fiber d =>
        u l j ⟨r + 1, h⟩ + u l j ⟨r, Nat.lt_trans (Nat.lt_succ_self r) h⟩)
      fun_prop
  continuous_invFun := by
    refine continuous_pi fun l => continuous_pi fun j => continuous_pi fun r => ?_
    have hc : Continuous (fun u : Fiber d => u l j) := by fun_prop
    exact (continuous_backRow r.val r.isLt).comp hc

private def shiftAut (d : ℕ) : Fiber d ≃ₜ+ Fiber d where
  toFun := fun u l => u (l + 1)
  invFun := fun u l => u (l - 1)
  left_inv := by
    intro u
    funext l
    change u (l - 1 + 1) = u l
    rw [sub_add_cancel]
  right_inv := by
    intro u
    funext l
    change u (l + 1 - 1) = u l
    rw [add_sub_cancel_right]
  map_add' := by
    intro u v
    rfl
  continuous_toFun := by
    refine continuous_pi fun l => ?_
    exact continuous_apply (l + 1)
  continuous_invFun := by
    refine continuous_pi fun l => ?_
    exact continuous_apply (l - 1)

private lemma shift_tri (u : Fiber d) :
    shiftAut d (triAut d u) = triAut d (shiftAut d u) := by
  rfl

private def triPower (d : ℕ) : ℕ → (Fiber d ≃ₜ+ Fiber d)
  | 0 => ContinuousAddEquiv.refl (Fiber d)
  | k + 1 => (triPower d k).trans (triAut d)

/-! ### The translation field and its covariance -/

private def site (R : Z ≃ᵐ Z) (l : ℤ) (z : Z) : Z :=
  match l with
  | .ofNat n => R^[n] z
  | .negSucc n => R.symm^[n + 1] z

private lemma measurable_site (R : Z ≃ᵐ Z) (l : ℤ) :
    Measurable (site R l) := by
  cases l with
  | ofNat n => exact R.measurable.iterate n
  | negSucc n => exact R.symm.measurable.iterate (n + 1)

private lemma site_succ (R : Z ≃ᵐ Z) (l : ℤ) (z : Z) :
    site R (l + 1) z = site R l (R z) := by
  cases l with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change z = R.symm (R z)
      exact (R.symm_apply_apply z).symm
    | succ n =>
      rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
      change R.symm^[n + 1] z = R.symm^[n + 1] (R.symm (R z))
      rw [R.symm_apply_apply]

private def seed (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ) (z : Z) : Fiber d :=
  fun l j r =>
    if r.val = 0 then (θ j (site R l z) : Tor) else 0

private lemma measurable_seed (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) :
    Measurable (seed R θ) := by
  have hc : Continuous (fun t : ℝ => (t : Tor)) := by
    first
    | fun_prop
    | exact continuous_quotient_mk'
    | exact continuous_quot_mk
  apply measurable_pi_lambda
  intro l
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro r
  by_cases hr : r.val = 0
  · simp only [seed, if_pos hr]
    exact hc.measurable.comp ((hθ j).comp (measurable_site R l))
  · simp only [seed, if_neg hr]
    exact measurable_const

private lemma shift_seed (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ) (z : Z) :
    shiftAut d (seed R θ z) = seed R θ (R z) := by
  funext l j r
  change seed R θ z (l + 1) j r = seed R θ (R z) l j r
  simp only [seed, site_succ]

private def step (b : Fiber d) (u : Fiber d) : Fiber d :=
  b + triAut d u

private lemma shift_steps (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (z : Z) (k : ℕ) (u : Fiber d) :
    shiftAut d ((step (seed R θ z))^[k] u) =
      (step (seed R θ (R z)))^[k] (shiftAut d u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change shiftAut d (seed R θ z +
        triAut d ((step (seed R θ z))^[k] u)) =
      seed R θ (R z) +
        triAut d ((step (seed R θ (R z)))^[k] (shiftAut d u))
    rw [map_add, shift_seed, shift_tri, ih]

private lemma steps_affine (b : Fiber d) (k : ℕ) (u : Fiber d) :
    (step b)^[k] 0 + triPower d k u = (step b)^[k] u := by
  induction k with
  | zero =>
    change (0 : Fiber d) + u = u
    exact zero_add _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change (b + triAut d ((step b)^[k] 0)) + triAut d (triPower d k u) =
      b + triAut d ((step b)^[k] u)
    rw [add_assoc, ← map_add, ih]

private lemma measurable_steps_zero (b : Z → Fiber d)
    (hb : Measurable b) (k : ℕ) :
    Measurable (fun z => (step (b z))^[k] 0) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact hb.add ((triAut d).continuous.measurable.comp ih)

/-! ### The commuting affine skew products -/

private def skew (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) (k : ℕ) :
    AffineSkewProduct R (Fiber d) where
  trans := fun z => (step (seed R θ (R z)))^[k] 0
  aut := fun _ => (shiftAut d).trans (triPower d k)
  measurable_trans :=
    measurable_steps_zero (fun z => seed R θ (R z))
      ((measurable_seed R θ hθ).comp R.measurable) k
  measurable_aut_apply :=
    ((shiftAut d).trans (triPower d k)).continuous.measurable.comp measurable_snd
  measurable_aut_symm_apply :=
    ((shiftAut d).trans (triPower d k)).symm.continuous.measurable.comp measurable_snd

private lemma skew_apply (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) (k : ℕ) (p : Z × Fiber d) :
    (skew R θ hθ k).toFun p =
      (R p.1, (step (seed R θ (R p.1)))^[k] (shiftAut d p.2)) := by
  exact Prod.ext rfl (steps_affine (seed R θ (R p.1)) k (shiftAut d p.2))

private lemma skew_commute (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) (i j : ℕ) (p : Z × Fiber d) :
    (skew R θ hθ i).toFun ((skew R θ hθ j).toFun p) =
      (skew R θ hθ j).toFun ((skew R θ hθ i).toFun p) := by
  simp only [skew_apply, shift_steps]
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm i j]

private lemma skew_iterate (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) (k n : ℕ) (p : Z × Fiber d) :
    ((skew R θ hθ k).toFun)^[n] p =
      (R^[n] p.1, (step (seed R θ (R^[n] p.1)))^[k * n]
        ((shiftAut d)^[n] p.2)) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, skew_apply]
    simp only [shift_steps, Function.iterate_succ_apply']
    rw [← Function.iterate_add_apply, Nat.mul_succ, Nat.add_comm k (k * n)]

/-! ### Finite differences on an additive group -/

private def deltaAt {A : Type} [AddCommGroup A] :
    ℕ → (ℕ → A) → A
  | 0, f => f 0
  | k + 1, f => deltaAt k (fun i => f (i + 1)) - deltaAt k f

private lemma delta_add {A : Type} [AddCommGroup A]
    (k : ℕ) (f g : ℕ → A) :
    deltaAt k (fun i => f i + g i) = deltaAt k f + deltaAt k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [deltaAt, ih]
    abel

private lemma delta_congr {A : Type} [AddCommGroup A]
    (k : ℕ) (f g : ℕ → A) (h : ∀ i, i ≤ k → f i = g i) :
    deltaAt k f = deltaAt k g := by
  induction k generalizing f g with
  | zero => exact h 0 le_rfl
  | succ k ih =>
    simp only [deltaAt]
    exact congrArg₂ (· - ·)
      (ih (fun i => f (i + 1)) (fun i => g (i + 1))
        (fun i hi => h (i + 1) (by omega)))
      (ih f g (fun i hi => h i (by omega)))

private lemma delta_smul (k : ℕ) (f : ℕ → ℤ) (x : Tor) :
    (deltaAt k f) • x = deltaAt k (fun i => f i • x) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [deltaAt, sub_smul, ih]

private lemma delta_sum {ι : Type} (k : ℕ) (s : Finset ι)
    (f : ι → ℕ → Tor) :
    (∑ i ∈ s, deltaAt k (f i)) =
      deltaAt k (fun t => ∑ i ∈ s, f i t) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [deltaAt, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (ih (fun i t => f i (t + 1))) (ih f)

/-- The signed binomial weights, expressed by taking differences of point masses. -/
private def weight (k i : ℕ) : ℤ :=
  deltaAt k (fun t => if i = t then (1 : ℤ) else 0)

private lemma weighted_difference (d k : ℕ) (hk : k ≤ d) (f : ℕ → Tor) :
    (∑ i : Fin (d + 1), weight k i.val • f i.val) = deltaAt k f := by
  classical
  calc
    _ = ∑ i : Fin (d + 1),
        deltaAt k (fun t => (if i.val = t then (1 : ℤ) else 0) • f i.val) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact delta_smul k (fun t => if i.val = t then (1 : ℤ) else 0) (f i.val)
    _ = deltaAt k (fun t => ∑ i : Fin (d + 1),
        (if i.val = t then (1 : ℤ) else 0) • f i.val) :=
      delta_sum k Finset.univ (fun (i : Fin (d + 1)) t =>
        (if i.val = t then (1 : ℤ) else 0) • f i.val)
    _ = deltaAt k f := by
      apply delta_congr
      intro t ht
      let i₀ : Fin (d + 1) := ⟨t, by omega⟩
      rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro i _ hi
        have hne : i.val ≠ t := fun he => hi (Fin.ext he)
        simp [hne]
      · simp

/-- Summing the unit increments over a block of length `n` raises the
order of the difference by one and multiplies its value by `n`. -/
private lemma delta_step (k n : ℕ) (f g : ℕ → Tor)
    (hfg : ∀ t, f (t + 1) = f t + g t)
    (c : Tor) (hg : ∀ a, deltaAt k (fun i => g (a + i * n)) = c)
    (a : ℕ) :
    deltaAt (k + 1) (fun i => f (a + i * n)) = n • c := by
  have aux (m : ℕ) :
      deltaAt k (fun i => f (a + m + i * n)) =
        deltaAt k (fun i => f (a + i * n)) + m • c := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hh : (fun i : ℕ => f (a + (m + 1) + i * n)) =
          (fun i => f (a + m + i * n) + g (a + m + i * n)) := by
        funext i
        rw [show a + (m + 1) + i * n = (a + m + i * n) + 1 by omega, hfg]
      rw [hh, delta_add, ih, hg, succ_nsmul, add_assoc]
  have hs : (fun i : ℕ => f (a + (i + 1) * n)) =
      (fun i => f (a + n + i * n)) := by
    funext i
    rw [Nat.succ_mul]
    congr 1
    omega
  rw [deltaAt, hs, aux]
  abel

/-! ### The triangular coordinate calculation -/

private lemma step_zero (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (z : Z) (u : Fiber d) (j : Fin d) :
    step (seed R θ z) u 0 j 0 = u 0 j 0 + (θ j z : Tor) := by
  change (θ j z : Tor) + u 0 j 0 = u 0 j 0 + (θ j z : Tor)
  exact add_comm _ _

private lemma step_succ (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (z : Z) (u : Fiber d) (j : Fin d)
    (r : ℕ) (hr : r + 1 < j.val + 1) :
    step (seed R θ z) u 0 j ⟨r + 1, hr⟩ =
      u 0 j ⟨r + 1, hr⟩ +
        u 0 j ⟨r, Nat.lt_trans (Nat.lt_succ_self r) hr⟩ := by
  change (0 : Tor) + (u 0 j ⟨r + 1, hr⟩ +
      u 0 j ⟨r, Nat.lt_trans (Nat.lt_succ_self r) hr⟩) = _
  exact zero_add _

private lemma coordinate_difference (R : Z ≃ᵐ Z)
    (θ : Fin d → Z → ℝ) (z : Z) (u : Fiber d)
    (j : Fin d) (n r : ℕ) (hr : r < j.val + 1) (a : ℕ) :
    deltaAt (r + 1) (fun i =>
      ((step (seed R θ z))^[a + i * n] u) 0 j ⟨r, hr⟩) =
      n ^ (r + 1) • (θ j z : Tor) := by
  induction r generalizing a with
  | zero =>
    rw [pow_one]
    refine delta_step 0 n
      (fun t => ((step (seed R θ z))^[t] u) 0 j ⟨0, hr⟩)
      (fun _ => (θ j z : Tor)) ?_ (θ j z : Tor) (fun _ => rfl) a
    intro t
    rw [Function.iterate_succ_apply']
    exact step_zero R θ z ((step (seed R θ z))^[t] u) j
  | succ r ih =>
    have hr' : r < j.val + 1 := Nat.lt_trans (Nat.lt_succ_self r) hr
    rw [pow_succ, Nat.mul_comm (n ^ (r + 1)) n, mul_smul]
    refine delta_step (r + 1) n
      (fun t => ((step (seed R θ z))^[t] u) 0 j ⟨r + 1, hr⟩)
      (fun t => ((step (seed R θ z))^[t] u) 0 j ⟨r, hr'⟩)
      ?_ (n ^ (r + 1) • (θ j z : Tor)) ?_ a
    · intro t
      rw [Function.iterate_succ_apply']
      exact step_succ R θ z ((step (seed R θ z))^[t] u) j r hr
    · intro a'
      exact ih hr' a'

private lemma coordinate_product (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (z : Z) (u : Fiber d) (j : Fin d) (n : ℕ) :
    (∏ i : Fin (d + 1),
      torPhase (weight (j.val + 1) i.val •
        ((step (seed R θ z))^[i.val * n] u) 0 j (Fin.last j.val))) =
      ePhase ((n : ℝ) ^ (j.val + 1) * θ j z) := by
  let F : ℕ → Tor := fun i =>
    ((step (seed R θ z))^[i * n] u) 0 j (Fin.last j.val)
  have hdiff : deltaAt (j.val + 1) F =
      n ^ (j.val + 1) • (θ j z : Tor) := by
    have h := coordinate_difference R θ z u j n j.val (Nat.lt_succ_self _) 0
    simp only [Nat.zero_add] at h
    exact h
  change (∏ i : Fin (d + 1),
    torPhase (weight (j.val + 1) i.val • F i.val)) = _
  rw [exponential_sum torPhase torPhase_zero torPhase_add Finset.univ
        (fun i : Fin (d + 1) => weight (j.val + 1) i.val • F i.val),
      weighted_difference d (j.val + 1) j.isLt F, hdiff,
      torPhase_nsmul, Nat.cast_pow]

/-! ### The bounded measurable observables -/

private def fiberObservable (i : Fin (d + 1)) (u : Fiber d) : ℂ :=
  ∏ j : Fin d,
    torPhase (weight (j.val + 1) i.val • u 0 j (Fin.last j.val))

private lemma fiberObservable_continuous (i : Fin (d + 1)) :
    Continuous (fiberObservable i) := by
  classical
  have hc (j : Fin d) :
      Continuous (fun u : Fiber d =>
        torPhase (weight (j.val + 1) i.val • u 0 j (Fin.last j.val))) := by
    have he : Continuous (fun u : Fiber d => u 0 j (Fin.last j.val)) := by
      fun_prop
    exact torPhase_continuous.comp (he.const_smul (weight (j.val + 1) i.val))
  unfold fiberObservable
  generalize (Finset.univ : Finset (Fin d)) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuous_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hc j).mul ih

private lemma fiberObservable_norm (i : Fin (d + 1)) (u : Fiber d) :
    ‖fiberObservable i u‖ = 1 := by
  simp [fiberObservable, norm_prod, torPhase_norm]

private def observable (a : Z → ℂ) (i : Fin (d + 1))
    (p : Z × Fiber d) : ℂ :=
  (if i = 0 then a p.1 else 1) * fiberObservable i p.2

private lemma observable_measurable (a : Z → ℂ) (ha : Measurable a)
    (i : Fin (d + 1)) :
    Measurable (observable a i) := by
  unfold observable
  apply Measurable.mul
  · by_cases hi : i = 0
    · simp only [if_pos hi]
      exact ha.comp measurable_fst
    · simp only [if_neg hi]
      exact measurable_const
  · exact (fiberObservable_continuous i).measurable.comp measurable_snd

private lemma observable_bounded (a : Z → ℂ)
    (ha : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M) (i : Fin (d + 1)) :
    ∃ M : ℝ, ∀ p : Z × Fiber d, ‖observable a i p‖ ≤ M := by
  obtain ⟨M, hM⟩ := ha
  refine ⟨max M 1, fun p => ?_⟩
  rw [observable, norm_mul, fiberObservable_norm, mul_one]
  split
  · exact (hM p.1).trans (le_max_left _ _)
  · rw [norm_one]
    exact le_max_right _ _

private lemma product_formula (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) (a : Z → ℂ)
    (n : ℕ) (p : Z × Fiber d) :
    (∏ i : Fin (d + 1),
      observable a i (((skew R θ hθ i.val).toFun)^[n] p)) =
      a (R^[n] p.1) *
        ePhase (evalMovingPhase (fun j => θ j (R^[n] p.1)) n) := by
  classical
  simp only [observable, skew_iterate, Finset.prod_mul_distrib]
  have ha : (∏ i : Fin (d + 1),
      if i = 0 then a (R^[n] p.1) else 1) = a (R^[n] p.1) := by
    simp
  rw [ha]
  apply congrArg (fun w : ℂ => a (R^[n] p.1) * w)
  unfold fiberObservable evalMovingPhase
  rw [Finset.prod_comm]
  simp_rw [coordinate_product]
  exact exponential_sum ePhase ePhase_zero ePhase_add Finset.univ
    (fun j : Fin d => (n : ℝ) ^ (j.val + 1) * θ j (R^[n] p.1))

private lemma average_formula (R : Z ≃ᵐ Z) (θ : Fin d → Z → ℝ)
    (hθ : ∀ j, Measurable (θ j)) (a : Z → ℂ)
    (N : ℕ) (p : Z × Fiber d) :
    multipleErgodicAvg R
      (fun i : Fin (d + 1) => (skew R θ hθ i.val).toFun)
      (observable a) Fin.elim0 N p =
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        a (R^[n] p.1) *
          ePhase (evalMovingPhase (fun j => θ j (R^[n] p.1)) n) := by
  have hzero (t : Fin 0 → ℝ) (n : ℕ) :
      ePhase (evalMovingPhase t n) = 1 := by
    simp [evalMovingPhase, ePhase_zero]
  unfold multipleErgodicAvg
  simp only [hzero, one_mul, product_formula]

/-! ### Haar probability and descent to the base -/

private lemma convergence_with_haar
    (hU : UnweightedAbelianProp (d + 1))
    (mG : Measure (Fiber d)) [Measure.IsAddHaarMeasure mG]
    [IsProbabilityMeasure mG] :
    ScalarConvergenceProp d := by
  intro X mX sX ν hν R hR a ha hb θ hθ
  have hcomm : ∀ i j : Fin (d + 1),
      CommuteAE ν mG (skew R θ hθ i.val) (skew R θ hθ j.val) := by
    intro i j
    exact Filter.Eventually.of_forall
      (fun p => skew_commute R θ hθ i.val j.val p)
  have hconv := hU X ν R hR (Fiber d) mG (fiber_separation d)
    (fun i : Fin (d + 1) => skew R θ hθ i.val)
    hcomm (observable a)
    (observable_measurable a ha)
    (observable_bounded a hb)
  filter_upwards [Measure.ae_ae_of_ae_prod hconv] with z hz
  obtain ⟨u, L, hL⟩ := hz.exists
  refine ⟨L, ?_⟩
  simpa only [average_formula] using hL

private lemma convergence (d : ℕ)
    (hU : UnweightedAbelianProp (d + 1)) :
    ScalarConvergenceProp d := by
  let mG : Measure (Fiber d) :=
    Measure.addHaarMeasure (⊤ : PositiveCompacts (Fiber d))
  letI : Measure.IsAddHaarMeasure mG := by
    unfold mG
    infer_instance
  letI : IsProbabilityMeasure mG := by
    exact ⟨Measure.addHaarMeasure_self
      (K₀ := (⊤ : PositiveCompacts (Fiber d)))⟩
  exact convergence_with_haar hU mG

end ConverseTorus

end

/-- Corollary 4 (`cor:equivalence`), converse reduction: for every `d ≥ 1`, unweighted
pointwise multiple ergodic convergence for `d + 1` commuting affine skew products over all
standard probability bases and compact metrizable abelian groups directly implies `Q(d)`. -/
theorem cor_4_converse (d : ℕ) (hd : 1 ≤ d) :
    UnweightedAbelianProp (d + 1) → ScalarConvergenceProp d := by
  exact ConverseTorus.convergence d

end AbelianAffine
