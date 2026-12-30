-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import AbelianAffine.Proofs.Weyl
public import AbelianAffine.Proofs.DyadicEntropy
public import AbelianAffine.Proofs.Recurrence
public import AbelianAffine.Proofs.CompactAbelianTools
public import AbelianAffine.Proofs.AffinePaths
public import AbelianAffine.Proofs.RecurrentGraph
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Integer Recovery from (I6), Exact-Label Grouping, and Induction Step (§3.5–3.6)

Proves:
* `uniform_recovery_from_I6` (§3.5): a bounded-step progression refinement (using Lemma 6's
  divisible-cube density bound and Lemma 5's scalar period bound) upgrades the integer-mean
  `L²` bound `(I6)` to a uniform pointwise bound `≤ η` for EVERY `s : ℤ` and `x : G`.
* `orderKStepOne_succ` (§3.6): trims Fourier support to fixed scores `Y_p^r(z, x)` per label,
  proves residual bound `(R)` via Lemma 6, applies Lemma 2 (`lem_2_grouping`) on `Z × G × Fin l`
  (fiberwise on `G` per `z` and `r : Fin l`),
  takes the zero-residue slice, and combines with `transient_pieces_tendsto_zero` and
  `recurrent_approx_and_I6` to close the induction step `OrderKConvergence d (k-1) → OrderKStepOne d k`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal

namespace AbelianAffine

noncomputable section

private def lrIter {X : Type} [AddCommGroup X] (B : X ≃+ X) :
    ℕ → X ≃+ X
  | 0 => AddEquiv.refl X
  | n + 1 => B.trans (lrIter B n)

private lemma lrIter_apply {X : Type} [AddCommGroup X]
    (B : X ≃+ X) (n : ℕ) (x : X) :
    lrIter B n x = B^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change lrIter B n (B x) = _
    rw [ih, Function.iterate_succ_apply]

private lemma lrIter_sub {X : Type} [AddCommGroup X]
    (B : X ≃+ X) (n : ℕ) (x y : X) :
    B^[n] (x - y) = B^[n] x - B^[n] y := by
  simpa only [lrIter_apply] using map_sub (lrIter B n) x y

private lemma lrIter_refl {X : Type} [AddCommGroup X] (n : ℕ) (x : X) :
    (AddEquiv.refl X)^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih

private lemma lrIter_comm {X : Type} [AddCommGroup X]
    (A B : X ≃+ X) (h : ∀ x, A (B x) = B (A x))
    (n m : ℕ) (x : X) :
    A^[n] (B^[m] x) = B^[m] (A^[n] x) := by
  have hc : Function.Commute A B := h
  exact ((hc.iterate_left n).iterate_right m) x

private lemma lrProd_sub {X : Type} [AddCommGroup X]
    (b : ℕ) {j : ℕ} (B : Fin j → X ≃+ X) (f g : ℤ → X) :
    diffPowProd b B (fun t => f t - g t) =
      fun t => diffPowProd b B f t - diffPowProd b B g t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    simp only [diffPowProd, diffPow, ih, lrIter_sub]
    exact sub_sub_sub_comm _ _ _ _

private lemma lrProd_shift {X : Type} [AddCommGroup X]
    (b : ℕ) {j : ℕ} (B : Fin j → X ≃+ X) (f : ℤ → X) (a : ℤ) :
    diffPowProd b B (fun t => f (t + a)) =
      fun t => diffPowProd b B f (t + a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    simp only [diffPowProd, diffPow, ih]
    rw [add_right_comm t (b : ℤ) a]

private lemma lrProd_restrict {X : Type} [AddCommGroup X]
    (b : ℕ) {j : ℕ} (B : Fin j → X ≃+ X) (f : ℤ → X) (a : ℤ) :
    diffPowProd 1 (fun i => lrIter (B i) b)
        (fun t => f (a + (b : ℤ) * t)) =
      fun t => diffPowProd b B f (a + (b : ℤ) * t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    simp only [diffPowProd, diffPow, ih, Nat.cast_one, Function.iterate_one,
      lrIter_apply, mul_add, mul_one, add_assoc]

private lemma lrExpand_one {X : Type} [AddCommGroup X]
    (A : X ≃+ X) (P : (ℤ → X) → Prop)
    (hs : ∀ f, P f → ∀ a : ℤ, P (fun t => f (t + a)))
    (hd : ∀ f g, P f → P g → P (fun t => f t - g t))
    (ha : ∀ f, P f → P (fun t => A (f t)))
    (f : ℤ → X) (hf : P (diffPow 1 A f)) (b : ℕ) :
    P (diffPow b A f) := by
  have hadd : ∀ u v, P u → P v → P (fun t => u t + v t) := by
    intro u v hu hv
    have hzero : P (fun _ => (0 : X)) := by
      simpa using hd u u hu hu
    have hneg := hd _ _ hzero hv
    simpa using hd _ _ hu hneg
  induction b with
  | zero =>
    have he : diffPow 0 A f = fun _ => 0 := by
      funext t
      simp [diffPow]
    rw [he]
    simpa using hd _ _ hf hf
  | succ b ih =>
    have h := hadd _ _ (hs _ hf (b : ℤ)) (ha _ ih)
    have he :
        (fun t => diffPow 1 A f (t + (b : ℤ)) + A (diffPow b A f t)) =
          diffPow (b + 1) A f := by
      funext t
      simp only [diffPow, Nat.cast_one, Nat.cast_add, Function.iterate_one,
        Function.iterate_succ_apply', map_sub, add_assoc]
      exact sub_add_sub_cancel _ _ _
    rw [he] at h
    exact h

private lemma lrExpand_prod {X : Type} [AddCommGroup X]
    (b : ℕ) {j : ℕ} (B : Fin j → X ≃+ X)
    (hc : ∀ i j x, B i (B j x) = B j (B i x))
    (P : (ℤ → X) → Prop)
    (hs : ∀ f, P f → ∀ a : ℤ, P (fun t => f (t + a)))
    (hd : ∀ f g, P f → P g → P (fun t => f t - g t))
    (ha : ∀ i f, P f → P (fun t => B i (f t)))
    (f : ℤ → X) (hf : P (diffPowProd 1 B f)) :
    P (diffPowProd b B f) := by
  induction j generalizing P with
  | zero => exact hf
  | succ j ih =>
    let C : Fin j → X ≃+ X := fun i => B i.succ
    let Q : (ℤ → X) → Prop := fun g => P (diffPow b (B 0) g)
    have hQs : ∀ g, Q g → ∀ a : ℤ, Q (fun t => g (t + a)) := by
      intro g hg a
      change P (diffPow b (B 0) (fun t => g (t + a)))
      have e :
          diffPow b (B 0) (fun t => g (t + a)) =
            fun t => diffPow b (B 0) g (t + a) := by
        funext t
        simp only [diffPow, add_right_comm t (b : ℤ) a]
      rw [e]
      exact hs _ hg a
    have hQd : ∀ g g', Q g → Q g' → Q (fun t => g t - g' t) := by
      intro g g' hg hg'
      change P (diffPow b (B 0) (fun t => g t - g' t))
      have e :
          diffPow b (B 0) (fun t => g t - g' t) =
            fun t => diffPow b (B 0) g t - diffPow b (B 0) g' t := by
        funext t
        simp only [diffPow, lrIter_sub]
        exact sub_sub_sub_comm _ _ _ _
      rw [e]
      exact hd _ _ hg hg'
    have hQa : ∀ i g, Q g → Q (fun t => C i (g t)) := by
      intro i g hg
      change P (diffPow b (B 0) (fun t => B i.succ (g t)))
      have e :
          diffPow b (B 0) (fun t => B i.succ (g t)) =
            fun t => B i.succ (diffPow b (B 0) g t) := by
        funext t
        simp only [diffPow, map_sub]
        have hcomm : Function.Commute (B 0) (B i.succ) := hc 0 i.succ
        rw [(hcomm.iterate_left b) (g t)]
      rw [e]
      exact ha i.succ _ hg
    have hQf : Q (diffPowProd 1 C f) :=
      lrExpand_one (B 0) P hs hd (ha 0) _ hf b
    exact ih C (fun i j => hc i.succ j.succ) Q hQs hQd hQa hQf

section RecurrenceAlgebra

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]

private def lrFinish (b r : ℕ) (f : ℤ → AffineChar G) : Prop :=
  (∀ t, (f t).isScalar) ∧
    diffPowProd b (fun _ : Fin r => AddEquiv.refl (AffineChar G)) f = 0

private lemma lrScalar_prod (b r : ℕ) (f : ℤ → AffineChar G)
    (hf : ∀ t, (f t).isScalar) (t : ℤ) :
    diffPowProd b (fun _ : Fin r => AddEquiv.refl (AffineChar G)) f t =
      ⟨1, scalarDiffPow b r (fun s => (f s).const) t⟩ := by
  induction r generalizing t with
  | zero =>
    apply AffineChar.ext
    · exact hf t
    · rfl
  | succ r ih =>
    rw [diffPowProd, diffPow, ih, ih, lrIter_refl, scalarDiffPow]
    apply AffineChar.ext <;> simp [div_eq_mul_inv]

private lemma lrFinish_iff (d b : ℕ) {j : ℕ}
    (B : Fin j → AffineChar G ≃+ AffineChar G) (f : ℤ → AffineChar G) :
    InRecurrenceStep d b B f ↔
      lrFinish b (d + 1 - j) (diffPowProd b B f) := by
  unfold InRecurrenceStep lrFinish
  dsimp only
  by_cases hj : j ≤ d
  · rw [if_pos hj, show d + 1 - j = d - j + 1 by omega]
    constructor
    · rintro ⟨hs, hp⟩
      refine ⟨hs, ?_⟩
      funext t
      rw [lrScalar_prod _ _ _ hs, hp]
      rfl
    · rintro ⟨hs, hp⟩
      refine ⟨hs, ?_⟩
      funext t
      have h := congrFun hp t
      rw [lrScalar_prod _ _ _ hs] at h
      exact congrArg AffineChar.const h
  · rw [if_neg hj, show d + 1 - j = 0 by omega]
    rfl

private lemma lrFinish_sub (b r : ℕ) (f g : ℤ → AffineChar G)
    (hf : lrFinish b r f) (hg : lrFinish b r g) :
    lrFinish b r (fun t => f t - g t) := by
  refine ⟨?_, ?_⟩
  · intro t
    have h₁ : (f t).char = 1 := hf.1 t
    have h₂ : (g t).char = 1 := hg.1 t
    simp [AffineChar.isScalar, h₁, h₂]
  · rw [lrProd_sub, hf.2, hg.2]
    funext t
    simp

private lemma lrFinish_shift (b r : ℕ) (f : ℤ → AffineChar G)
    (hf : lrFinish b r f) (a : ℤ) :
    lrFinish b r (fun t => f (t + a)) := by
  refine ⟨fun t => hf.1 _, ?_⟩
  rw [lrProd_shift, hf.2]
  rfl

private lemma lrStep_sub {d b j : ℕ}
    {B : Fin j → AffineChar G ≃+ AffineChar G}
    {f g : ℤ → AffineChar G}
    (hf : InRecurrenceStep d b B f) (hg : InRecurrenceStep d b B g) :
    InRecurrenceStep d b B (fun t => f t - g t) := by
  rw [lrFinish_iff] at hf hg ⊢
  rw [lrProd_sub]
  exact lrFinish_sub _ _ _ _ hf hg

private lemma lrStep_expand {d j : ℕ}
    (B : Fin j → AffineChar G ≃+ AffineChar G)
    (hc : ∀ i j p, B i (B j p) = B j (B i p))
    (hs : ∀ i p, p.isScalar → B i p = p)
    (f : ℤ → AffineChar G) (hf : InRecurrenceStep d 1 B f) (b : ℕ) :
    InRecurrenceStep d b B f := by
  rw [lrFinish_iff] at hf ⊢
  let r := d + 1 - j
  have hbase : lrFinish b r (diffPowProd 1 B f) := by
    refine ⟨hf.1, ?_⟩
    apply lrExpand_prod b (fun _ : Fin r => AddEquiv.refl (AffineChar G))
      (fun _ _ _ => rfl) (fun g => g = 0)
    · intro g hg a
      rw [hg]
      rfl
    · intro g g' hg hg'
      rw [hg, hg']
      funext t
      simp
    · intro i g hg
      exact hg
    · exact hf.2
  refine lrExpand_prod b B hc (lrFinish b r) (lrFinish_shift b r)
    (lrFinish_sub b r) ?_ f hbase
  intro i g hg
  have e : (fun t => B i (g t)) = g := funext fun t => hs i _ (hg.1 t)
  rw [e]
  exact hg

private lemma lrStep_residue {d b j : ℕ}
    (B : Fin j → AffineChar G ≃+ AffineChar G)
    (f : ℤ → AffineChar G) (hf : InRecurrenceStep d b B f) (a : ℤ) :
    InRecurrenceStep d 1 (fun i => lrIter (B i) b)
      (fun t => f (a + (b : ℤ) * t)) := by
  rw [lrFinish_iff] at hf ⊢
  rw [lrProd_restrict]
  refine ⟨fun t => hf.1 _, ?_⟩
  have he : lrIter (AddEquiv.refl (AffineChar G)) b =
      AddEquiv.refl (AffineChar G) := by
    apply AddEquiv.ext
    intro p
    exact (lrIter_apply _ b p).trans (lrIter_refl b p)
  have h := lrProd_restrict b
    (fun _ : Fin (d + 1 - j) => AddEquiv.refl (AffineChar G))
    (diffPowProd b B f) a
  simp only [he, hf.2] at h
  exact h

private lemma lrStep_progression {d j : ℕ}
    (B : Fin j → AffineChar G ≃+ AffineChar G)
    (hc : ∀ i j p, B i (B j p) = B j (B i p))
    (hs : ∀ i p, p.isScalar → B i p = p)
    (f : ℤ → AffineChar G) (hf : InRecurrenceStep d 1 B f)
    (a : ℤ) (b : ℕ) :
    InRecurrenceStep d 1 (fun i => lrIter (B i) b)
      (fun t => f (a + (b : ℤ) * t)) :=
  lrStep_residue B f (lrStep_expand B hc hs f hf b) a

private lemma lrIter_fixes (B : AffineChar G ≃+ AffineChar G)
    (hs : ∀ p, p.isScalar → B p = p)
    (b : ℕ) (p : AffineChar G) (hp : p.isScalar) :
    lrIter B b p = p := by
  rw [lrIter_apply]
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, hs p hp]

private def lrRank (d : ℕ) (f : ℤ → AffineChar G) : ℕ → Prop
  | 0 => ∃ p : AffineChar G, p.isScalar ∧ ∀ t, f t = p
  | j + 1 =>
    j ≤ d + 1 ∧
    ∃ B : Fin j → AffineChar G ≃+ AffineChar G,
      (∀ i i' p, B i (B i' p) = B i' (B i p)) ∧
      (∀ i p, p.isScalar → B i p = p) ∧
      InRecurrenceStep d 1 B f

private lemma lrRank_restrict {d r : ℕ} {f : ℤ → AffineChar G}
    (hf : lrRank d f r) (a : ℤ) (b : ℕ) :
    lrRank d (fun t => f (a + (b : ℤ) * t)) r := by
  cases r with
  | zero =>
    obtain ⟨p, hp, he⟩ := hf
    exact ⟨p, hp, fun t => he _⟩
  | succ j =>
    obtain ⟨hj, B, hc, hs, hB⟩ := hf
    refine ⟨hj, fun i => lrIter (B i) b, ?_, ?_,
      lrStep_progression B hc hs f hB a b⟩
    · intro i i' p
      simp only [lrIter_apply]
      exact lrIter_comm _ _ (hc i i') _ _ _
    · intro i p hp
      exact lrIter_fixes _ (hs i) b p hp

private def lrCoeff (p : AffineChar G) : ℂ :=
  if p.isScalar then (p.const : ℂ) else 0

private lemma lrCoeff_scalar {p : AffineChar G} (hp : p.isScalar) (x : G) :
    lrCoeff p = p.eval x := by
  have h : p.char = 1 := hp
  simp [lrCoeff, hp, AffineChar.eval, h]

private lemma lrCoeff_bound (p : AffineChar G) :
    ‖lrCoeff p‖ ≤ 1 := by
  by_cases hp : p.isScalar
  · rw [lrCoeff_scalar hp (0 : G), AffineChar.norm_eval]
  · simp [lrCoeff, hp]

private def lrSmall (δ : ℝ) (f : ℤ → AffineChar G) : Prop :=
  ∀ᶠ N : ℕ in atTop,
    ‖∑ u ∈ Finset.Icc 1 N, lrCoeff (f (u : ℤ))‖ ≤ δ * (N : ℝ)

private lemma lrScalar_period (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : ℕ, 1 ≤ Q ∧
      ∀ (f : ℤ → AffineChar G),
        (∀ t, (f t).isScalar) →
        scalarDiffPow 1 (d + 1) (fun t => (f t).const) = (fun _ => 1) →
        ¬lrSmall δ f →
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧
          ∀ a : ℤ, lrRank d (fun t => f (a + (q : ℤ) * t)) 0 := by
  obtain ⟨Q, hQ, hperiod⟩ := lem_5_scalarperiod_bound d (δ / 2) (by positivity)
  refine ⟨Q, hQ, ?_⟩
  intro f hf hkill hlarge
  obtain ⟨α, hα⟩ := scalar_killed_eq_evalPoly d (fun t => (f t).const) hkill
  have he : ∀ t, lrCoeff (f t) = ePhase (evalPoly α t) := by
    intro t
    rw [lrCoeff, if_pos (hf t)]
    exact hα t
  let w : ℕ → ℝ := fun N =>
    ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ePhase (evalPoly α (n : ℤ))‖
  have hwb : IsBoundedUnder (· ≤ ·) atTop w := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall ?_)⟩
    intro N
    change w N ≤ 1
    by_cases hN : N = 0
    · simp [w, hN]
    · have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
      unfold w
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      apply (inv_mul_le_iff₀ hNr).2
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖ePhase (evalPoly α (n : ℤ))‖ :=
          norm_sum_le _ _
        _ = (N : ℝ) * 1 := by simp [norm_ePhase, Nat.card_Icc]
  have hlim : δ / 2 < limsup w atTop := by
    by_contra! h
    have hev : ∀ᶠ N in atTop, w N < δ :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt h (by linarith)) hwb
    apply hlarge
    filter_upwards [hev, eventually_ge_atTop 1] with N hN hN'
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN'
    unfold w at hN
    rw [norm_mul, norm_inv, Complex.norm_natCast] at hN
    simp only [he]
    have hh := (inv_mul_lt_iff₀ hNr).1 hN
    simpa [mul_comm] using hh.le
  obtain ⟨q, hq, hqQ, hper⟩ := hperiod α hlim
  refine ⟨q, hq, hqQ, ?_⟩
  intro a
  refine ⟨f a, hf a, ?_⟩
  intro t
  have hp : Function.Periodic (fun s => ePhase (evalPoly α s)) (q : ℤ) := hper
  have ht := (hp.zsmul t) a
  have ht' : ePhase (evalPoly α (a + (q : ℤ) * t)) = ePhase (evalPoly α a) := by
    simpa [zsmul_eq_mul, mul_comm] using ht
  apply AffineChar.ext
  · exact (hf _).trans (hf _).symm
  · apply Subtype.ext
    exact (hα _).trans (ht'.trans (hα _).symm)

private def lrCubeBound (k : ℕ) (δ : ℝ) (H : ℕ) : Prop :=
  ∀ r < k, ∀ N : ℕ, H ≤ N →
    ∀ S : Finset ℕ, S ⊆ Finset.range N →
      δ * (N : ℝ) ≤ (S.card : ℝ) →
      ∃ (t : ℕ) (h : Fin r → ℕ),
        (∀ j, 0 < h j) ∧
        (∀ j, h j ≤ H) ∧
        (∀ (j : ℕ) (hj : j + 1 < r), h ⟨j, by omega⟩ ∣ h ⟨j + 1, hj⟩) ∧
        ∀ ε : Fin r → Bool, t + ∑ j : Fin r, (if ε j then h j else 0) ∈ S

private lemma lrCubeBound_mono {k : ℕ} {δ : ℝ} {H H' : ℕ}
    (h : lrCubeBound k δ H) (hh : H ≤ H') :
    lrCubeBound k δ H' := by
  intro r hr N hN S hS hd
  obtain ⟨t, v, hp, hb, hv, he⟩ := h r hr N (hh.trans hN) S hS hd
  exact ⟨t, v, hp, fun i => (hb i).trans hh, hv, he⟩

private lemma lrCubeBound_exists (k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ H : ℕ, 1 ≤ H ∧ lrCubeBound k δ H := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro r hr
    omega
  | succ k ih =>
    obtain ⟨H, hH, h⟩ := ih
    obtain ⟨C, _, hC⟩ := exists_divisible_cube_of_density k
    obtain ⟨L, hL⟩ := exists_nat_gt (C * δ ^ (-C))
    refine ⟨max H L, le_trans hH (le_max_left _ _), ?_⟩
    intro r hr N hN S hS hd
    by_cases he : r = k
    · subst r
      have hLN : L ≤ N := le_trans (le_max_right _ _) hN
      have hNr : C * δ ^ (-C) ≤ (N : ℝ) :=
        hL.le.trans (by exact_mod_cast hLN)
      obtain ⟨t, v, hp, hb, hv, ht⟩ := hC N δ S hδ hδ' hS hd hNr
      refine ⟨t, v, hp, ?_, hv, ht⟩
      intro i
      have hi : (v i : ℝ) ≤ (L : ℝ) := (hb i).trans hL.le
      exact le_trans (by exact_mod_cast hi : v i ≤ L) (le_max_right _ _)
    · exact lrCubeBound_mono h (le_max_left H L) r (by omega) N hN S hS hd

private lemma lrDense_set (f : ℤ → AffineChar G) (N : ℕ) :
    ‖∑ u ∈ Finset.Icc 1 N, lrCoeff (f (u : ℤ))‖ ≤
      (((Finset.range N).filter
        (fun u : ℕ => (f ((u : ℤ) + 1)).isScalar)).card : ℝ) := by
  have he :
      (∑ u ∈ Finset.range N, lrCoeff (f ((u : ℤ) + 1))) =
        ∑ u ∈ Finset.Icc 1 N, lrCoeff (f (u : ℤ)) := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro i _ j _ he
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _
      simp
  rw [← he]
  calc
    _ ≤ ∑ i ∈ Finset.range N, ‖lrCoeff (f ((i : ℤ) + 1))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range N,
        if (f ((i : ℤ) + 1)).isScalar then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : (f ((i : ℤ) + 1)).isScalar
      · rw [if_pos hi]
        exact lrCoeff_bound _
      · simp [lrCoeff, hi]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp

private abbrev lrDual (G : Type) [AddCommGroup G] [TopologicalSpace G] :=
  Additive (PontryaginDual (Multiplicative G))

private def lrChar : AffineChar G →+ lrDual G where
  toFun p := Additive.ofMul p.char
  map_zero' := rfl
  map_add' _ _ := rfl

private def lrLift : lrDual G →+ AffineChar G where
  toFun χ := ⟨Additive.toMul χ, 1⟩
  map_zero' := rfl
  map_add' χ ψ := by
    apply AffineChar.ext
    · rfl
    · simp

private def lrOnDual (B : AffineChar G ≃+ AffineChar G) :
    lrDual G →+ lrDual G :=
  lrChar.comp (B.toAddMonoidHom.comp lrLift)

private lemma lrOnDual_apply (B : AffineChar G ≃+ AffineChar G)
    (hs : ∀ p, p.isScalar → B p = p) (p : AffineChar G) :
    lrOnDual B (lrChar p) = lrChar (B p) := by
  change lrChar (B (lrLift (lrChar p))) = lrChar (B p)
  have hsc : (lrLift (lrChar p) - p).isScalar := by
    change p.char / p.char = 1
    simp
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hs _ hsc, map_sub]
  change lrChar p - lrChar p = 0
  exact sub_self _

private lemma lrSymm_fixes (B : AffineChar G ≃+ AffineChar G)
    (hs : ∀ p, p.isScalar → B p = p) :
    ∀ p, p.isScalar → B.symm p = p := by
  intro p hp
  apply B.injective
  rw [B.apply_symm_apply, hs p hp]

private def lrDualEquiv (B : AffineChar G ≃+ AffineChar G)
    (hs : ∀ p, p.isScalar → B p = p) :
    lrDual G ≃+ lrDual G where
  toFun := lrOnDual B
  invFun := lrOnDual B.symm
  left_inv χ := by
    change lrOnDual B.symm (lrChar (B (lrLift χ))) = χ
    rw [lrOnDual_apply _ (lrSymm_fixes B hs), B.symm_apply_apply]
    rfl
  right_inv χ := by
    change lrOnDual B (lrChar (B.symm (lrLift χ))) = χ
    rw [lrOnDual_apply _ hs, B.apply_symm_apply]
    rfl
  map_add' := (lrOnDual B).map_add

private lemma lrDualEquiv_apply (B : AffineChar G ≃+ AffineChar G)
    (hs : ∀ p, p.isScalar → B p = p) (p : AffineChar G) :
    lrDualEquiv B hs (lrChar p) = lrChar (B p) :=
  lrOnDual_apply B hs p

private lemma lrDual_recurrence {j : ℕ}
    (B : Fin j → AffineChar G ≃+ AffineChar G)
    (hs : ∀ i p, p.isScalar → B i p = p) (f : ℤ → AffineChar G) :
    recurrenceOp (fun i => lrDualEquiv (B i) (hs i))
        (fun t => lrChar (f t)) =
      fun t => lrChar (diffPowProd 1 B f t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    rw [recurrenceOp, diffAut, diffPowProd, diffPow]
    rw [ih (fun i => B i.succ) (fun i => hs i.succ)]
    simp only [Nat.cast_one, Function.iterate_one, map_sub, lrDualEquiv_apply]

private lemma lrDense_ap {d k j H : ℕ} {δ : ℝ}
    (hj : 1 ≤ j) (hjk : j ≤ k)
    (hH : 1 ≤ H) (hcube : lrCubeBound k δ H)
    (B : Fin j → AffineChar G ≃+ AffineChar G)
    (hc : ∀ i i' p, B i (B i' p) = B i' (B i p))
    (hs : ∀ i p, p.isScalar → B i p = p)
    (f : ℤ → AffineChar G) (hf : InRecurrenceStep d 1 B f)
    (hlarge : ¬lrSmall δ f) :
    ∃ (a : ℤ) (b : ℕ), 1 ≤ b ∧ b ≤ H ∧
      ∀ t : ℤ, (f (a + t * (b : ℤ))).isScalar := by
  have hex : ∃ N : ℕ, H ≤ N ∧
      δ * (N : ℝ) < ‖∑ u ∈ Finset.Icc 1 N, lrCoeff (f (u : ℤ))‖ := by
    by_contra! h
    exact hlarge (eventually_atTop.2 ⟨H, h⟩)
  obtain ⟨N, hN, hlargeN⟩ := hex
  let S := (Finset.range N).filter fun u : ℕ => (f ((u : ℤ) + 1)).isScalar
  have hd : δ * (N : ℝ) ≤ (S.card : ℝ) :=
    hlargeN.le.trans (lrDense_set f N)
  obtain ⟨t, v, hpos, hb, hdiv, hv⟩ :=
    hcube (j - 1) (by omega) N hN S (Finset.filter_subset _ _) hd
  let C := fun i => lrDualEquiv (B i) (hs i)
  have hcomm : ∀ i i' x, C i (C i' x) = C i' (C i x) := by
    intro i i' x
    change C i (C i' (lrChar (lrLift x))) = C i' (C i (lrChar (lrLift x)))
    simp only [C, lrDualEquiv_apply, hc i i']
  have hrec : recurrenceOp C (fun s => lrChar (f s)) = 0 := by
    rw [lrDual_recurrence B hs f]
    funext s
    exact hf.1 s
  have hvertices : ∀ ε : Fin (j - 1) → Bool,
      lrChar (f ((t : ℤ) + 1 +
        ∑ i : Fin (j - 1), if ε i then (v i : ℤ) else 0)) = 0 := by
    intro ε
    have h := (Finset.mem_filter.mp (hv ε)).2
    have he :
        (((t + ∑ i : Fin (j - 1), if ε i then v i else 0 : ℕ) : ℤ) + 1) =
          (t : ℤ) + 1 +
            ∑ i : Fin (j - 1), if ε i then (v i : ℤ) else 0 := by
      push_cast
      rw [add_right_comm]
    rw [he] at h
    exact h
  obtain ⟨b, hbp, hlast, hone, hvan⟩ :=
    divisible_cube_propagation hj C hcomm (fun s => lrChar (f s)) hrec
      ((t : ℤ) + 1) v hpos hdiv hvertices
  refine ⟨(t : ℤ) + 1, b, hbp, ?_, ?_⟩
  · by_cases h : 0 < j - 1
    · rw [hlast h]
      exact hb _
    · rw [hone (by omega)]
      exact hH
  · intro m
    exact hvan m

variable [IsTopologicalAddGroup G]

private lemma lrRank_drop {d k H Q : ℕ} {δ : ℝ}
    (hH : 1 ≤ H) (hQ : Q ≤ H)
    (hcube : lrCubeBound k δ H)
    (hperiod : ∀ (f : ℤ → AffineChar G),
        (∀ t, (f t).isScalar) →
        scalarDiffPow 1 (d + 1) (fun t => (f t).const) = (fun _ => 1) →
        ¬lrSmall δ f →
        ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧
          ∀ a : ℤ, lrRank d (fun t => f (a + (q : ℤ) * t)) 0)
    {r : ℕ} {f : ℤ → AffineChar G} (hr : r ≤ k + 1)
    (hf : lrRank d f r) (hn : ¬(lrRank d f 0 ∨ lrSmall δ f)) :
    0 < r ∧ ∃ b : ℕ, 1 ≤ b ∧ b ≤ H ∧
      ∀ a : ℤ, lrRank d (fun t => f (a + (b : ℤ) * t)) (r - 1) := by
  cases r with
  | zero => exact (hn (Or.inl hf)).elim
  | succ j =>
    refine ⟨Nat.succ_pos _, ?_⟩
    obtain ⟨hj, B, hc, hs, hB⟩ := hf
    have hlarge : ¬lrSmall δ f := fun h => hn (Or.inr h)
    cases j with
    | zero =>
      have hkill : scalarDiffPow 1 (d + 1) (fun t => (f t).const) =
          (fun _ => 1) := by
        simpa [diffPowProd] using hB.2
      obtain ⟨b, hb, hbQ, he⟩ := hperiod f hB.1 hkill hlarge
      exact ⟨b, hb, hbQ.trans hQ, he⟩
    | succ j =>
      obtain ⟨a, b, hb, hbH, hvan⟩ :=
        lrDense_ap (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k)
          hH hcube B hc hs f hB hlarge
      let C : Fin j → AffineChar G ≃+ AffineChar G :=
        fun i => B ⟨i.1, by omega⟩
      have hlow : InRecurrenceStep d b C f :=
        mem_lower_of_char_vanishes_on_ap (by omega : 1 ≤ j + 1)
          hj B hc hs f hB a b hb hvan
      refine ⟨b, hb, hbH, ?_⟩
      intro a'
      refine ⟨by omega, fun i => lrIter (C i) b, ?_, ?_,
        lrStep_residue C f hlow a'⟩
      · intro i i' p
        simp only [lrIter_apply]
        exact lrIter_comm _ _ (hc _ _) _ _ _
      · intro i p hp
        exact lrIter_fixes _ (hs _) b p hp

private lemma lrRefine {ι : Type} [Fintype ι]
    {d k H : ℕ} {δ : ℝ} (hH : 1 ≤ H)
    (hdrop : ∀ {r : ℕ} {f : ℤ → AffineChar G}, r ≤ k + 1 →
      lrRank d f r → ¬(lrRank d f 0 ∨ lrSmall δ f) →
      0 < r ∧ ∃ b : ℕ, 1 ≤ b ∧ b ≤ H ∧
        ∀ a : ℤ, lrRank d (fun t => f (a + (b : ℤ) * t)) (r - 1))
    (m : ℕ) (f : ι → ℤ → AffineChar G) (r : ι → ℕ)
    (hr : ∀ i, r i ≤ k + 1) (hf : ∀ i, lrRank d (f i) (r i))
    (hm : ∑ i, r i ≤ m) (s₀ : ℤ) :
    ∃ (a b : ℕ) (t₀ : ℤ), 1 ≤ b ∧ a < b ∧ b ≤ H ^ m ∧
      (a : ℤ) + (b : ℤ) * t₀ = s₀ ∧
      ∀ i, lrRank d (fun t => f i ((a : ℤ) + (b : ℤ) * t)) 0 ∨
        lrSmall δ (fun t => f i ((a : ℤ) + (b : ℤ) * t)) := by
  induction m using Nat.strong_induction_on generalizing f r s₀ with
  | ind m ih =>
    by_cases ht : ∀ i, lrRank d (f i) 0 ∨ lrSmall δ (f i)
    · refine ⟨0, 1, s₀, le_rfl, by omega, one_le_pow₀ hH, by simp, ?_⟩
      simpa using ht
    obtain ⟨i, hi⟩ := not_forall.mp ht
    obtain ⟨hri, b, hb, hbH, hlow⟩ := hdrop (hr i) (hf i) hi
    let a := (s₀ % (b : ℤ)).toNat
    have hbz : 0 < (b : ℤ) := by exact_mod_cast hb
    have han : 0 ≤ s₀ % (b : ℤ) := Int.emod_nonneg _ hbz.ne'
    have haz : (a : ℤ) = s₀ % (b : ℤ) := Int.toNat_of_nonneg han
    have hab : a < b := by
      have hlt := Int.emod_lt_of_pos s₀ hbz
      omega
    have he : (a : ℤ) + (b : ℤ) * (s₀ / (b : ℤ)) = s₀ := by
      rw [haz]
      exact Int.emod_add_mul_ediv _ _
    let g : ι → ℤ → AffineChar G :=
      fun j t => f j ((a : ℤ) + (b : ℤ) * t)
    let r' : ι → ℕ := fun j => if j = i then r j - 1 else r j
    have hr' : ∀ j, r' j ≤ k + 1 := by
      intro j
      have hj := hr j
      by_cases hji : j = i
      · simp only [r', if_pos hji]
        have hi' := hr i
        omega
      · simp only [r', if_neg hji]
        exact hj
    have hg : ∀ j, lrRank d (g j) (r' j) := by
      intro j
      by_cases hji : j = i
      · subst j
        simpa only [r', if_pos (rfl : i = i), g] using hlow (a : ℤ)
      · simp only [r', if_neg hji, g]
        exact lrRank_restrict (hf j) _ _
    have hsum : (∑ j, r j) = (∑ j, r' j) + 1 := by
      calc
        _ = ∑ j, (r' j + if j = i then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j = i
          · subst j
            simp [r'] <;> omega
          · simp [r', hji]
        _ = _ := by simp [Finset.sum_add_distrib]
    have hmpos : 0 < m := by omega
    obtain ⟨a', b', t', hb', hab', hb'H, he', ht'⟩ :=
      ih (m - 1) (by omega) g r' hr' hg (by omega) (s₀ / (b : ℤ))
    refine ⟨a + b * a', b * b', t', Nat.mul_pos hb hb', ?_, ?_, ?_, ?_⟩
    · calc
        a + b * a' < b + b * a' := Nat.add_lt_add_right hab _
        _ = b * (a' + 1) := by ring
        _ ≤ b * b' := Nat.mul_le_mul_left _ hab'
    · calc
        b * b' ≤ H * H ^ (m - 1) := Nat.mul_le_mul hbH hb'H
        _ = H ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel hmpos]
    · push_cast
      calc
        _ = (a : ℤ) + (b : ℤ) * ((a' : ℤ) + (b' : ℤ) * t') := by ring
        _ = s₀ := by rw [he', he]
    · intro j
      have heq :
          (fun t : ℤ => f j (↑(a + b * a') + ↑(b * b') * t)) =
            (fun t : ℤ => g j ((a' : ℤ) + (b' : ℤ) * t)) := by
        funext t
        unfold g
        congr 1
        push_cast
        ring
      rw [heq]
      exact ht' j

end RecurrenceAlgebra

private lemma lrGrouping {ι : Type} [Fintype ι]
    (R : ι → ι → Prop) (hrefl : ∀ i, R i i)
    (hsymm : ∀ i j, R i j → R j i)
    (htrans : ∀ i j k, R i j → R j k → R i k)
    (z : ι → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hclass : ∀ i, ‖∑ j, if R i j then z j else 0‖ ≤ L) :
    ‖∑ j, z j‖ ≤ (Fintype.card ι : ℝ) * L := by
  have aux : ∀ m : ℕ, ∀ s : Finset ι, s.card ≤ m →
      (∀ i ∈ s, ∀ j, R i j → j ∈ s) →
      ‖∑ j ∈ s, z j‖ ≤ (s.card : ℝ) * L := by
    intro m
    induction m with
    | zero =>
      intro s hs _
      have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
      simp [he]
    | succ m ih =>
      intro s hs hclosed
      by_cases hempty : s = ∅
      · simp [hempty]
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let t := s.filter (fun j => ¬R i j)
      have hsub : t ⊂ s := by
        refine ⟨Finset.filter_subset _ _, ?_⟩
        intro h
        have hit := h hi
        exact (Finset.mem_filter.mp hit).2 (hrefl i)
      have htcard := Finset.card_lt_card hsub
      have htclosed : ∀ j ∈ t, ∀ k, R j k → k ∈ t := by
        intro j hj k hjk
        obtain ⟨hjs, hij⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨hclosed j hjs k hjk, ?_⟩
        intro hik
        exact hij (htrans i k j hik (hsymm j k hjk))
      have hpart : (∑ j ∈ s, z j) =
          (∑ j, if R i j then z j else 0) + ∑ j ∈ t, z j := by
        have he : s.filter (R i) = Finset.univ.filter (R i) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => h.2, fun h => ⟨hclosed i hi j h, h⟩⟩
        rw [← Finset.sum_filter, ← he]
        exact (Finset.sum_filter_add_sum_filter_not s (R i) z).symm
      rw [hpart]
      calc
        _ ≤ ‖∑ j, if R i j then z j else 0‖ + ‖∑ j ∈ t, z j‖ :=
          norm_add_le _ _
        _ ≤ L + (t.card : ℝ) * L :=
          add_le_add (hclass i) (ih t (by omega) htclosed)
        _ = ((t.card : ℝ) + 1) * L := by ring
        _ ≤ (s.card : ℝ) * L :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast htcard) hL
  simpa using aux (Fintype.card ι) Finset.univ (by simp)
    (fun _ _ _ _ => Finset.mem_univ _)

section RecoveryEstimates

variable {G : Type} [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]

private lemma lrEval_continuous (p : AffineChar G) :
    Continuous (fun x => p.eval x) := by
  simp only [AffineChar.eval, Circle.coe_mul]
  have h : Continuous (fun x : G => p.char (Multiplicative.ofAdd x)) :=
    p.char.continuous.comp (show Continuous (fun x : G => Multiplicative.ofAdd x)
      from continuous_id)
  exact (continuous_subtype_val.comp h).mul continuous_const

private lemma lrIntegral_coeff (p : AffineChar G) :
    (∫ x : G, p.eval x ∂mG) = lrCoeff p := by
  simp only [AffineChar.eval, Circle.coe_mul]
  rw [integral_mul_const, integral_character_eq_ite]
  by_cases h : p.char = 1
  · simp [lrCoeff, AffineChar.isScalar, h]
  · simp [lrCoeff, AffineChar.isScalar, h]

private lemma lrEval_sub (p q : AffineChar G) (x : G) :
    (p - q).eval x = p.eval x * starRingEnd ℂ (q.eval x) := by
  rw [sub_eq_add_neg, AffineChar.eval_add, AffineChar.eval_neg]

private lemma lrSum_bound {n : ℕ} (c : Fin n → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ 1) (p : Fin n → AffineChar G) (x : G) :
    ‖∑ j, c j * (p j).eval x‖ ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ j, ‖c j * (p j).eval x‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      simpa [norm_mul, AffineChar.norm_eval] using hc j
    _ = _ := by simp

private def lrEnergy {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → ℤ → AffineChar G) (s : ℤ) : ℝ :=
  ∫ x : G, ‖∑ j, c j * (q j s).eval x‖ ^ 2 ∂mG

private lemma lrEnergy_nonneg {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → ℤ → AffineChar G) (s : ℤ) :
    0 ≤ lrEnergy mG c q s := by
  exact integral_nonneg (fun _ => sq_nonneg _)

private lemma lrIntegrable {E : Type} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : G → E} (hf : Continuous f) : Integrable f mG := by
  obtain ⟨C, hC⟩ :=
    isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.measurable.aestronglyMeasurable
    (ae_of_all _ fun x => hC x (Set.mem_univ x))

private lemma lrEnergy_bound {n : ℕ} (c : Fin n → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ 1) (q : Fin n → ℤ → AffineChar G) (s : ℤ) :
    lrEnergy mG c q s ≤ (n : ℝ) ^ 2 := by
  have hcont : Continuous (fun x : G => ‖∑ j, c j * (q j s).eval x‖ ^ 2) :=
    (continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (lrEval_continuous (q j s)))).norm.pow 2
  have hint : Integrable (fun x : G => ‖∑ j, c j * (q j s).eval x‖ ^ 2) mG :=
    lrIntegrable mG hcont
  unfold lrEnergy
  calc
    _ ≤ ∫ _x : G, (n : ℝ) ^ 2 ∂mG := by
      apply integral_mono hint (integrable_const _)
      intro x
      exact pow_le_pow_left₀ (norm_nonneg _) (lrSum_bound c hc (fun j => q j s) x) 2
    _ = _ := by simp

private lemma lrProbe {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → ℤ → AffineChar G) (i : Fin n) (s : ℤ)
    (tau : ℝ) (htau : 0 < tau) :
    tau * ‖∑ j, c j * lrCoeff (q j s - q i s)‖ ≤
      tau ^ 2 + lrEnergy mG c q s := by
  let F : G → ℂ := fun x => ∑ j, c j * (q j s - q i s).eval x
  let U : G → ℂ := fun x => ∑ j, c j * (q j s).eval x
  have hF : Continuous F :=
    continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (lrEval_continuous (q j s - q i s)))
  have hU : Continuous U :=
    continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (lrEval_continuous (q j s)))
  have hFi : Integrable F mG := lrIntegrable mG hF
  have hUi : Integrable (fun x => ‖U x‖ ^ 2) mG :=
    lrIntegrable mG (hU.norm.pow 2)
  have he : (∫ x, F x ∂mG) = ∑ j, c j * lrCoeff (q j s - q i s) := by
    unfold F
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, lrIntegral_coeff]
    · intro j _
      exact lrIntegrable mG (continuous_const.mul (lrEval_continuous (q j s - q i s)))
  have hnorm : ∀ x, ‖F x‖ = ‖U x‖ := by
    intro x
    have hfx : F x = U x * starRingEnd ℂ ((q i s).eval x) := by
      simp only [F, U, lrEval_sub, Finset.sum_mul, mul_assoc]
    rw [hfx, norm_mul]
    simp [AffineChar.norm_eval]
  rw [← he]
  calc
    _ ≤ tau * ∫ x, ‖F x‖ ∂mG :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) htau.le
    _ = ∫ x, tau * ‖F x‖ ∂mG := by rw [integral_const_mul]
    _ ≤ ∫ x, (tau ^ 2 + ‖U x‖ ^ 2) ∂mG := by
      apply integral_mono (hFi.norm.const_mul tau) ((integrable_const _).add hUi)
      intro x
      change tau * ‖F x‖ ≤ tau ^ 2 + ‖U x‖ ^ 2
      rw [hnorm]
      nlinarith [sq_nonneg (tau - ‖U x‖), sq_nonneg tau, sq_nonneg ‖U x‖]
    _ = _ := by
      rw [integral_add (integrable_const _) hUi]
      simp [lrEnergy, U]

private lemma lrMean_bounded {n : ℕ} (c : Fin n → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ 1) (q : Fin n → ℤ → AffineChar G) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun N : ℕ => (N : ℝ)⁻¹ *
        ∑ s ∈ Finset.Icc 1 N, lrEnergy mG c q (s : ℤ)) := by
  refine ⟨(n : ℝ) ^ 2, eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  apply (inv_mul_le_iff₀ hNr).2
  calc
    _ ≤ ∑ _s ∈ Finset.Icc 1 N, (n : ℝ) ^ 2 :=
      Finset.sum_le_sum (fun s _ => lrEnergy_bound mG c hc q s)
    _ = _ := by simp [Nat.card_Icc]

private lemma lrAP_sum {a b D N : ℕ}
    (hb : 1 ≤ b) (hab : a < b) (hbD : b ≤ D) (hN : 1 ≤ N)
    (g : ℤ → ℝ) (hg : ∀ s, 0 ≤ g s) :
    (∑ u ∈ Finset.Icc 1 N, g ((a : ℤ) + (b : ℤ) * (u : ℤ))) ≤
      ∑ s ∈ Finset.Icc 1 (2 * D * N), g (s : ℤ) := by
  let F : ℕ → ℕ := fun u => a + b * u
  have hinj : Set.InjOn F (↑(Finset.Icc 1 N) : Set ℕ) := by
    intro u _ v _ he
    exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)
  have hsub : (Finset.Icc 1 N).image F ⊆ Finset.Icc 1 (2 * D * N) := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_Icc.mp hu
    have hbu : 1 ≤ b * u := Nat.mul_pos hb hu₁
    have hbu' : b * u ≤ D * N := Nat.mul_le_mul hbD hu₂
    have ha' : a ≤ D * N :=
      hab.le.trans (hbD.trans (Nat.le_mul_of_pos_right _ hN))
    rw [Finset.mem_Icc]
    unfold F
    constructor
    · omega
    · rw [mul_assoc, two_mul]
      exact Nat.add_le_add ha' hbu'
  calc
    _ = ∑ u ∈ Finset.Icc 1 N, g (F u : ℤ) := by
      apply Finset.sum_congr rfl
      intro u _
      simp [F]
    _ = ∑ s ∈ (Finset.Icc 1 N).image F, g (s : ℤ) := by
      rw [Finset.sum_image hinj]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hg _)

private lemma lrAP_probe {n a b D : ℕ} (hb : 1 ≤ b) (hab : a < b)
    (hbD : b ≤ D) (hD : 1 ≤ D)
    (c : Fin n → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1)
    (q : Fin n → ℤ → AffineChar G)
    (δ tau : ℝ) (htau : 0 < tau) (hδ : 4 * (D : ℝ) * tau = δ)
    (hmean : limsup (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ s ∈ Finset.Icc 1 N, lrEnergy mG c q (s : ℤ)) atTop ≤
        4 * (tau / 4) ^ 2) (i : Fin n) :
    ∀ᶠ N : ℕ in atTop,
      ‖∑ u ∈ Finset.Icc 1 N,
        ∑ j, c j * lrCoeff
          (q j ((a : ℤ) + (b : ℤ) * (u : ℤ)) -
           q i ((a : ℤ) + (b : ℤ) * (u : ℤ)))‖ ≤ δ * (N : ℝ) := by
  have hlt : limsup (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ s ∈ Finset.Icc 1 N, lrEnergy mG c q (s : ℤ)) atTop < tau ^ 2 :=
    lt_of_le_of_lt hmean (by nlinarith [sq_pos_of_pos htau])
  have hev := eventually_lt_of_limsup_lt hlt (lrMean_bounded mG c hc q)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop 1] with N hN' hN
  let T := 2 * D * N
  have hNT : N ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have hT : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hfull : (∑ s ∈ Finset.Icc 1 T, lrEnergy mG c q (s : ℤ)) ≤
      (T : ℝ) * tau ^ 2 :=
    ((inv_mul_lt_iff₀ hT).1 (hN₀ T (hN'.trans hNT))).le
  let t : ℕ → ℤ := fun u => (a : ℤ) + (b : ℤ) * (u : ℤ)
  have hap : (∑ u ∈ Finset.Icc 1 N, lrEnergy mG c q (t u)) ≤
      (T : ℝ) * tau ^ 2 :=
    (lrAP_sum hb hab hbD hN _ (lrEnergy_nonneg mG c q)).trans hfull
  apply (mul_le_mul_iff_right₀ htau).mp
  calc
    _ ≤ tau * ∑ u ∈ Finset.Icc 1 N,
        ‖∑ j, c j * lrCoeff (q j (t u) - q i (t u))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) htau.le
    _ = ∑ u ∈ Finset.Icc 1 N,
        tau * ‖∑ j, c j * lrCoeff (q j (t u) - q i (t u))‖ :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ u ∈ Finset.Icc 1 N, (tau ^ 2 + lrEnergy mG c q (t u)) :=
      Finset.sum_le_sum (fun u _ => lrProbe mG c q i (t u) tau htau)
    _ = (N : ℝ) * tau ^ 2 + ∑ u ∈ Finset.Icc 1 N, lrEnergy mG c q (t u) := by
      rw [Finset.sum_add_distrib]
      simp [Nat.card_Icc]
    _ ≤ (T : ℝ) * tau ^ 2 + (T : ℝ) * tau ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hNT)
        (sq_nonneg _)) hap
    _ = tau * (δ * (N : ℝ)) := by
      rw [← hδ]
      unfold T
      push_cast
      ring

private lemma lrTerminal_bound {n d : ℕ}
    (q : Fin n → ℤ → AffineChar G) (c : Fin n → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ 1) (δ : ℝ) (hδ : 0 < δ)
    (hterminal : ∀ i j,
      lrRank d (fun t => q j t - q i t) 0 ∨
        lrSmall δ (fun t => q j t - q i t))
    (hprobe : ∀ i, ∀ᶠ N : ℕ in atTop,
      ‖∑ u ∈ Finset.Icc 1 N, ∑ j, c j * lrCoeff (q j (u : ℤ) - q i (u : ℤ))‖
        ≤ δ * (N : ℝ))
    (t₀ : ℤ) (x : G) :
    ‖∑ j, c j * (q j t₀).eval x‖ ≤ (n : ℝ) * (((n : ℝ) + 1) * δ) := by
  let R : Fin n → Fin n → Prop :=
    fun i j => lrRank d (fun t => q j t - q i t) 0
  have hr : ∀ i, R i i := by
    intro i
    exact ⟨0, by simp [AffineChar.isScalar], fun t => sub_self _⟩
  have hs : ∀ i j, R i j → R j i := by
    intro i j hij
    obtain ⟨p, hp, he⟩ := hij
    refine ⟨-p, ?_, ?_⟩
    · have hp' : p.char = 1 := hp
      simp [AffineChar.isScalar, hp']
    · intro t
      rw [← he t, neg_sub]
  have ht : ∀ i j k, R i j → R j k → R i k := by
    intro i j k hij hjk
    obtain ⟨p, hp, he⟩ := hij
    obtain ⟨p', hp', he'⟩ := hjk
    refine ⟨p' + p, ?_, ?_⟩
    · have h₁ : p.char = 1 := hp
      have h₂ : p'.char = 1 := hp'
      simp [AffineChar.isScalar, h₁, h₂]
    · intro t
      rw [← he t, ← he' t, sub_add_sub_cancel]
  let z := fun j => c j * (q j t₀).eval x
  have hclass : ∀ i, ‖∑ j, if R i j then z j else 0‖ ≤
      ((n : ℝ) + 1) * δ := by
    intro i
    let w := fun j => if R i j then z j else 0
    let v := fun (j : Fin n) (N : ℕ) =>
      (∑ u ∈ Finset.Icc 1 N, c j * lrCoeff (q j (u : ℤ) - q i (u : ℤ))) *
        (q i t₀).eval x
    have hpair : ∀ j, ∀ᶠ N : ℕ in atTop,
        ‖(N : ℂ) * w j - v j N‖ ≤ δ * (N : ℝ) := by
      intro j
      by_cases hij : R i j
      · obtain ⟨p, hp, he⟩ := hij
        have hconst : lrCoeff p * (q i t₀).eval x = (q j t₀).eval x := by
          rw [lrCoeff_scalar hp x, ← AffineChar.eval_add, ← he t₀, sub_add_cancel]
        apply Eventually.of_forall
        intro N
        have hv : v j N = (N : ℂ) * w j := by
          have hij' : R i j := ⟨p, hp, he⟩
          simp only [v, w, if_pos hij', z, he, Finset.sum_const,
            Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          rw [mul_assoc, mul_assoc, hconst]
        rw [hv, sub_self, norm_zero]
        positivity
      · have hsmall := (hterminal i j).resolve_left hij
        filter_upwards [hsmall] with N hN
        simp only [w, if_neg hij, mul_zero, zero_sub, norm_neg, v,
          ← Finset.mul_sum, norm_mul, AffineChar.norm_eval, mul_one]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc j)).trans hN
    obtain ⟨N, hN⟩ := ((eventually_all.mpr hpair).and
      ((hprobe i).and (eventually_ge_atTop 1))).exists
    obtain ⟨hpairs, hpro, hpos⟩ := hN
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hpos
    have hv : ‖∑ j, v j N‖ ≤ δ * (N : ℝ) := by
      unfold v
      rw [← Finset.sum_mul, Finset.sum_comm, norm_mul,
        AffineChar.norm_eval, mul_one]
      exact hpro
    have hdif : ‖(N : ℂ) * (∑ j, w j) - ∑ j, v j N‖ ≤
        (n : ℝ) * (δ * (N : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ j, ‖(N : ℂ) * w j - v j N‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, δ * (N : ℝ) := Finset.sum_le_sum (fun j _ => hpairs j)
        _ = _ := by simp
    have htotal : ‖(N : ℂ) * (∑ j, w j)‖ ≤
        (n : ℝ) * (δ * (N : ℝ)) + δ * (N : ℝ) := by
      calc
        _ = ‖((N : ℂ) * (∑ j, w j) - ∑ j, v j N) + ∑ j, v j N‖ := by
          rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hdif hv)
    rw [norm_mul, Complex.norm_natCast] at htotal
    apply (mul_le_mul_iff_right₀ hNr).mp
    exact htotal.trans (by ring_nf; exact le_rfl)
  simpa [z] using lrGrouping R hr hs ht z (((n : ℝ) + 1) * δ)
    (by positivity) hclass

end RecoveryEstimates

private lemma lrUniform_refinement (M k d : ℕ) (hkd : k ≤ d + 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ D : ℕ, 1 ≤ D ∧
      ∀ {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
        (B : Fin k → AffineChar G ≃+ AffineChar G)
        (_hc : ∀ i j p, B i (B j p) = B j (B i p))
        (_hs : ∀ i p, p.isScalar → B i p = p)
        (n : ℕ) (_hn : n ≤ 2 * M)
        (q : Fin n → ℤ → AffineChar G)
        (_hq : ∀ j, InRecurrenceStep d 1 B (q j))
        (s₀ : ℤ),
        ∃ (a b : ℕ) (t₀ : ℤ), 1 ≤ b ∧ a < b ∧ b ≤ D ∧
          (a : ℤ) + (b : ℤ) * t₀ = s₀ ∧
          ∀ i j,
            lrRank d (fun t => q j ((a : ℤ) + (b : ℤ) * t) -
              q i ((a : ℤ) + (b : ℤ) * t)) 0 ∨
            lrSmall δ (fun t => q j ((a : ℤ) + (b : ℤ) * t) -
              q i ((a : ℤ) + (b : ℤ) * t)) := by
  obtain ⟨H₀, hH₀, hcubes⟩ := lrCubeBound_exists k δ hδ hδ'
  obtain ⟨Q, hQ, hperiod⟩ := lem_5_scalarperiod_bound d (δ / 2) (by positivity)
  let H := max H₀ Q
  let m := (2 * M) * (2 * M) * (k + 1)
  have hH : 1 ≤ H := hH₀.trans (le_max_left _ _)
  refine ⟨H ^ m, one_le_pow₀ hH, ?_⟩
  intro G _ _ _ B hc hs n hn q hq s₀
  have hperiod' : ∀ (f : ℤ → AffineChar G),
      (∀ t, (f t).isScalar) →
      scalarDiffPow 1 (d + 1) (fun t => (f t).const) = (fun _ => 1) →
      ¬lrSmall δ f →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧
        ∀ a : ℤ, lrRank d (fun t => f (a + (q : ℤ) * t)) 0 := by
    intro f hf hkill hlarge
    obtain ⟨α, hα⟩ := scalar_killed_eq_evalPoly d (fun t => (f t).const) hkill
    have he : ∀ t, lrCoeff (f t) = ePhase (evalPoly α t) := by
      intro t
      rw [lrCoeff, if_pos (hf t)]
      exact hα t
    let w : ℕ → ℝ := fun N =>
      ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ePhase (evalPoly α (n : ℤ))‖
    have hw : IsBoundedUnder (· ≤ ·) atTop w := by
      refine ⟨1, eventually_map.mpr ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
      change w N ≤ 1
      unfold w
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      apply (inv_mul_le_iff₀ hNr).2
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖ePhase (evalPoly α (n : ℤ))‖ :=
          norm_sum_le _ _
        _ = _ := by simp [norm_ePhase, Nat.card_Icc]
    have hlim : δ / 2 < limsup w atTop := by
      by_contra! h
      have hlt : limsup w atTop < δ := lt_of_le_of_lt h (by linarith)
      apply hlarge
      filter_upwards [eventually_lt_of_limsup_lt hlt hw,
        eventually_ge_atTop 1] with N hN hN'
      have hNr : 0 < (N : ℝ) := by exact_mod_cast hN'
      unfold w at hN
      rw [norm_mul, norm_inv, Complex.norm_natCast] at hN
      simp only [he]
      simpa [mul_comm] using ((inv_mul_lt_iff₀ hNr).1 hN).le
    obtain ⟨b, hb, hbQ, hper⟩ := hperiod α hlim
    refine ⟨b, hb, hbQ, ?_⟩
    intro a
    refine ⟨f a, hf a, ?_⟩
    intro t
    have hp : Function.Periodic (fun s => ePhase (evalPoly α s)) (b : ℤ) := hper
    have ht : ePhase (evalPoly α (a + (b : ℤ) * t)) = ePhase (evalPoly α a) := by
      simpa [zsmul_eq_mul, mul_comm] using (hp.zsmul t) a
    apply AffineChar.ext
    · exact (hf _).trans (hf _).symm
    · apply Subtype.ext
      exact (hα _).trans (ht.trans (hα _).symm)
  let f : Fin n × Fin n → ℤ → AffineChar G :=
    fun ij t => q ij.2 t - q ij.1 t
  have hf : ∀ i, lrRank d (f i) (k + 1) := by
    intro i
    exact ⟨hkd, B, hc, hs, lrStep_sub (hq i.2) (hq i.1)⟩
  have hm : (∑ _i : Fin n × Fin n, (k + 1)) ≤ m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)
  obtain ⟨a, b, t₀, hb, hab, hbD, he, ht⟩ :=
    lrRefine (d := d) (k := k) (δ := δ) hH
      (lrRank_drop hH (le_max_right H₀ Q)
        (lrCubeBound_mono hcubes (le_max_left H₀ Q)) hperiod')
      m f (fun _ => k + 1) (fun _ => le_rfl) hf hm s₀
  exact ⟨a, b, t₀, hb, hab, hbD, he, fun i j => ht (i, j)⟩

/-- Uniform integer recovery (§3.5): for any `M, k, d` (`1 ≤ k ≤ d + 1`) and `η > 0`, there
exists `ε > 0` depending only on `M, k, d, η` such that any sum of at most `2 * M` terms
`c_j * (q_j s).eval x` with `‖c_j‖ ≤ 1`, `q_j ∈ R_k(y; 1)` (with commuting scalar-fixing
automorphisms `B_i`), and `limsup_N N⁻¹ ∑_{s=1}^N ∫_G ‖∑ c_j (q_j s).eval x‖² dm_G ≤ 4 ε²`
satisfies `‖∑ c_j (q_j s₀).eval x‖ ≤ η` for EVERY `s₀ : ℤ` and EVERY `x : G`! -/
theorem uniform_recovery_from_I6 (M k d : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
        [CompactSpace G] [T2Space G] [SecondCountableTopology G]
        [MeasurableSpace G] [BorelSpace G]
        (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
        (B : Fin k → AffineChar G ≃+ AffineChar G)
        (_hcomm : ∀ i j p, B i (B j p) = B j (B i p))
        (_hscal : ∀ i p, p.isScalar → B i p = p)
        (n : ℕ) (_hn : n ≤ 2 * M)
        (c : Fin n → ℂ) (_hc : ∀ j, ‖c j‖ ≤ 1)
        (q : Fin n → ℤ → AffineChar G)
        (_hq : ∀ j, InRecurrenceStep d 1 B (q j))
        (_hmean : Filter.limsup (fun N : ℕ =>
          ((N : ℝ)⁻¹) * ∑ s ∈ Finset.Icc 1 N,
            ∫ x : G, ‖∑ j : Fin n, c j * (q j (s : ℤ)).eval x‖ ^ 2 ∂mG) Filter.atTop ≤ 4 * ε ^ 2),
        ∀ (s₀ : ℤ) (x : G), ‖∑ j : Fin n, c j * (q j s₀).eval x‖ ≤ η := by
  let L : ℝ := 2 * (M : ℝ) + 1
  have hL : 0 < L := by unfold L; positivity
  let δ := min 1 (η / L ^ 2)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have hδη : L ^ 2 * δ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < L ^ 2)).mp (min_le_right _ _)
  obtain ⟨D, hD, hprogression⟩ := lrUniform_refinement M k d hkd δ hδ hδ'
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  let tau := δ / (4 * (D : ℝ))
  have htau : 0 < tau := by unfold tau; positivity
  have htaud : 4 * (D : ℝ) * tau = δ := by
    unfold tau
    exact mul_div_cancel₀ _ (by positivity)
  refine ⟨tau / 4, by positivity, ?_⟩
  intro G _ _ _ _ _ _ _ _ mG _ _ B hcomm hscal n hn c hc q hq hmean s₀ x
  obtain ⟨a, b, t₀, hb, hab, hbD, he, ht⟩ :=
    hprogression B hcomm hscal n hn q hq s₀
  let q' : Fin n → ℤ → AffineChar G :=
    fun j t => q j ((a : ℤ) + (b : ℤ) * t)
  have hprobe : ∀ i, ∀ᶠ N : ℕ in atTop,
      ‖∑ u ∈ Finset.Icc 1 N, ∑ j, c j * lrCoeff (q' j (u : ℤ) - q' i (u : ℤ))‖
        ≤ δ * (N : ℝ) :=
    fun i => lrAP_probe mG hb hab hbD hD c hc q δ tau htau htaud hmean i
  have hbound := lrTerminal_bound (d := d) q' c hc δ hδ ht hprobe t₀ x
  have hn' : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn
  have hnL : (n : ℝ) + 1 ≤ L := by unfold L; linarith
  have hnL' : (n : ℝ) ≤ L := by linarith
  have hend : (n : ℝ) * (((n : ℝ) + 1) * δ) ≤ η := by
    calc
      _ = ((n : ℝ) * ((n : ℝ) + 1)) * δ := by ring
      _ ≤ (L * L) * δ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hnL' hnL (by positivity) hL.le) hδ.le
      _ = L ^ 2 * δ := by ring
      _ ≤ η := hδη
  simpa only [q', he] using hbound.trans hend

private lemma lrTail_add (u v : ℕ → ℂ) :
    tailDiam (fun N => u N + v N) ≤ tailDiam u + tailDiam v := by
  unfold tailDiam
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro m
  rw [ENNReal.add_iInf]
  apply le_iInf
  intro m'
  refine iInf_le_of_le (max m m') ?_
  refine iSup_le fun n => iSup_le fun hn => iSup_le fun n' => iSup_le fun hn' => ?_
  have hmn : m ≤ n := (le_max_left _ _).trans hn
  have hmn' : m ≤ n' := (le_max_left _ _).trans hn'
  have hm'n : m' ≤ n := (le_max_right _ _).trans hn
  have hm'n' : m' ≤ n' := (le_max_right _ _).trans hn'
  calc
    _ = ENNReal.ofReal ‖(u n - u n') + (v n - v n')‖ := by
      rw [show u n + v n - (u n' + v n') =
        (u n - u n') + (v n - v n') by ring]
    _ ≤ ENNReal.ofReal (‖u n - u n'‖ + ‖v n - v n'‖) :=
      ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ = ENNReal.ofReal ‖u n - u n'‖ + ENNReal.ofReal ‖v n - v n'‖ :=
      ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by
      apply add_le_add
      · exact le_iSup_of_le n (le_iSup_of_le hmn
          (le_iSup_of_le n' (le_iSup_of_le hmn' le_rfl)))
      · exact le_iSup_of_le n (le_iSup_of_le hm'n
          (le_iSup_of_le n' (le_iSup_of_le hm'n' le_rfl)))

private lemma lrTail_measurable {Ω : Type} [MeasurableSpace Ω]
    (u : Ω → ℕ → ℂ) (hu : ∀ n, Measurable (fun q => u q n)) :
    Measurable (fun q => tailDiam (u q)) := by
  unfold tailDiam
  exact Measurable.iInf fun _ => Measurable.iSup fun n =>
    Measurable.iSup fun _ => Measurable.iSup fun n' =>
      Measurable.iSup fun _ => ((hu n).sub (hu n')).norm.ennreal_ofReal

private lemma lrAvg_bound (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) (N : ℕ) :
    ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, u n‖ ≤ 1 := by
  by_cases hN : N = 0
  · simp [hN]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hNr).2
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖u n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum (fun n _ => hu n)
    _ = _ := by simp [Nat.card_Icc]

private lemma lrTail_ae_zero {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (u : Ω → ℕ → ℂ)
    (hu : ∀ n, Measurable (fun q => u q n))
    (h : ∀ η : ℝ, 0 < η →
      (∫⁻ q, tailDiam (u q) ∂μ) ≤ ENNReal.ofReal η) :
    ∀ᵐ q ∂μ, tailDiam (u q) = 0 := by
  have hzero : (∫⁻ q, tailDiam (u q) ∂μ) = 0 := by
    apply le_antisymm _ bot_le
    have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        (ENNReal.continuous_ofReal.continuousAt :
          ContinuousAt ENNReal.ofReal (0 : ℝ)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact h η hη
  exact (lintegral_eq_zero_iff (lrTail_measurable u hu)).mp hzero

section Scores

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
  {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {R : Z ≃ᵐ Z} {d k : ℕ} {hk : 1 ≤ k}
  {S : AffineSkewProduct R G} {D : Fin k → VerticalAffineMap Z G}
  {p : Z → ℤ → AffineChar G}

private def lrCellAvg (A : CellElementary (d := d) hk S D p)
    (q : Z × G) (N : ℕ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
    let qn := S.toFun^[n] q
    A.eval qn.1 (n : ℤ) qn.2 * (p qn.1 (n : ℤ)).eval qn.2

private def lrReturnBound (A : CellElementary (d := d) hk S D p)
    (Z₀ : Set Z) (η : ℝ) : Prop :=
  ∀ y ∈ Z₀, ∀ (h : ℕ), 1 ≤ h →
    SameInitialLabel (d := d) hk S D p y 0 (h : ℤ) →
    ∀ (r : Fin A.modulus),
      let r' : Fin A.modulus := ⟨(r.1 + h) % A.modulus, Nat.mod_lt _ A.modulus_pos⟩
      A.retained y r = true → A.retained (R^[h] y) r' = true →
      ∀ (s : ℤ) (x : G),
        ‖A.eval y ((r.1 : ℤ) + (A.modulus : ℤ) * s) x -
          (transportPath S y (h : ℤ) (p (R^[h] y))
              ((r.1 : ℤ) + (A.modulus : ℤ) * s) -
            p y ((r.1 : ℤ) + (A.modulus : ℤ) * s)).eval x *
          A.eval (R^[h] y) ((r.1 : ℤ) + (A.modulus : ℤ) * s + (h : ℤ))
            ((fiberIter S (h : ℤ) y).1 + (fiberIter S (h : ℤ) y).2 x)‖ ≤ η

private lemma lrEval_injective {p q : AffineChar G}
    (h : ∀ x, p.eval x = q.eval x) : p = q := by
  have hc : p.const = q.const := by
    apply Subtype.ext
    have h0 := h 0
    simpa [AffineChar.eval] using h0
  apply AffineChar.ext
  · ext x
    have hx := h (Multiplicative.toAdd x)
    simp only [AffineChar.eval, Circle.coe_mul, hc] at hx
    have hne : (q.const : ℂ) ≠ 0 := by
      have hn : ‖(q.const : ℂ)‖ = 1 := by simp
      intro hz
      simp [hz] at hn
    exact mul_right_cancel₀ hne hx
  · exact hc

private lemma lrVertical_comm (hcomm : CommutingVerticalFamily S D) (y : Z) :
    ∀ i j f, verticalPullbacks D y i (verticalPullbacks D y j f) =
      verticalPullbacks D y j (verticalPullbacks D y i f) := by
  intro i j f
  apply lrEval_injective
  intro x
  simp only [verticalPullbacks, AffineChar.pullback_eval]
  have e := congrArg Prod.snd (hcomm.1 j i (y, x))
  exact congrArg f.eval e

private lemma lrVertical_scalar (D : Fin k → VerticalAffineMap Z G) (y : Z) :
    ∀ i f, f.isScalar → verticalPullbacks D y i f = f := by
  intro i f hf
  exact AffineChar.pullback_isScalar _ _ _ hf

private lemma lrFiber_iter (S : AffineSkewProduct R G) (n : ℕ) (y : Z) (x : G) :
    S.toFun^[n] (y, x) =
      (R^[n] y, (fiberIterNat S n y).1 + (fiberIterNat S n y).2 x) := by
  induction n with
  | zero =>
    simp [fiberIterNat]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp [AffineSkewProduct.toFun, fiberIterNat, map_add, add_assoc]

private lemma lrTransport_comm (hcomm : CommutingVerticalFamily S D)
    (y : Z) (h : ℕ) (i : Fin k) (f : AffineChar G) :
    let L := fiberIter S (h : ℤ) y
    AffineChar.pullback L.1 L.2 (verticalPullbacks D (R^[h] y) i f) =
      verticalPullbacks D y i (AffineChar.pullback L.1 L.2 f) := by
  dsimp only
  apply lrEval_injective
  intro x
  simp only [verticalPullbacks, AffineChar.pullback_eval]
  have hc : Function.Commute S.toFun (D i).toFun := hcomm.2 i
  have e := (hc.iterate_left h) (y, x)
  have e' := congrArg Prod.snd e
  change (S.toFun^[h] (y, (D i).trans y + (D i).aut y x)).2 =
    (D i).trans (S.toFun^[h] (y, x)).1 +
      (D i).aut (S.toFun^[h] (y, x)).1 (S.toFun^[h] (y, x)).2 at e'
  rw [lrFiber_iter, lrFiber_iter] at e'
  exact congrArg f.eval e'.symm

private lemma lrProd_intertwine {j : ℕ}
    (B C : Fin j → AffineChar G ≃+ AffineChar G)
    (L : AffineChar G ≃+ AffineChar G)
    (hc : ∀ i f, L (C i f) = B i (L f))
    (f : ℤ → AffineChar G) :
    diffPowProd 1 B (fun t => L (f t)) =
      fun t => L (diffPowProd 1 C f t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    simp only [diffPowProd, diffPow, Function.iterate_one, map_sub]
    rw [ih (fun i => B i.succ) (fun i => C i.succ) (fun i => hc i.succ)]
    rw [hc]

private lemma lrTransport_step (hcomm : CommutingVerticalFamily S D)
    (y : Z) (h : ℕ) (f : ℤ → AffineChar G)
    (hf : InRecurrenceStep d 1 (verticalPullbacks D (R^[h] y)) f) :
    InRecurrenceStep d 1 (verticalPullbacks D y)
      (transportPath S y (h : ℤ) f) := by
  let L := AffineChar.pullback (fiberIter S (h : ℤ) y).1
    (fiberIter S (h : ℤ) y).2
  let B := verticalPullbacks D y
  let C := verticalPullbacks D (R^[h] y)
  have hinter : ∀ i g, L (C i g) = B i (L g) :=
    fun i g => lrTransport_comm hcomm y h i g
  have hsc : ∀ g, g.isScalar → L g = g :=
    fun g hg => AffineChar.pullback_isScalar _ _ g hg
  rw [lrFinish_iff] at hf ⊢
  change lrFinish 1 (d + 1 - k)
    (diffPowProd 1 B (fun t => L (f (t + (h : ℤ)))))
  rw [lrProd_intertwine B C L hinter, lrProd_shift]
  have e : (fun t => L (diffPowProd 1 C f (t + (h : ℤ)))) =
      fun t => diffPowProd 1 C f (t + (h : ℤ)) :=
    funext fun t => hsc _ (hf.1 _)
  rw [e]
  exact lrFinish_shift _ _ _ hf _

private lemma lrResidue_eq (l : ℕ) (hl : 1 ≤ l) (a : ℕ) (s : ℤ) :
    (((a : ℤ) + (l : ℤ) * s) % (l : ℤ)).toNat % l = a % l := by
  have he : ((a : ℤ) + (l : ℤ) * s) % (l : ℤ) = (a : ℤ) % (l : ℤ) := by
    rw [Int.add_emod]
    simp
  rw [he, ← Int.natCast_emod]
  exact Nat.mod_mod a l

private lemma lrCell_eval (A : CellElementary (d := d) hk S D p)
    (y : Z) (a : ℕ) (r : Fin A.modulus)
    (hr : a % A.modulus = r.1) (hret : A.retained y r = true)
    (s : ℤ) (x : G) :
    A.eval y ((a : ℤ) + (A.modulus : ℤ) * s) x =
      ∑ j, A.coeff y r j *
        (A.path y r j ((a : ℤ) + (A.modulus : ℤ) * s)).eval x := by
  unfold CellElementary.eval
  dsimp only
  have he :
      (⟨(((a : ℤ) + (A.modulus : ℤ) * s) % (A.modulus : ℤ)).toNat %
        A.modulus, Nat.mod_lt _ A.modulus_pos⟩ : Fin A.modulus) = r := by
    apply Fin.ext
    exact (lrResidue_eq _ A.modulus_pos a s).trans hr
  rw [he, if_pos hret]

private lemma lrCell_pair_expansion
    (hcomm : CommutingVerticalFamily S D)
    (hp : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (A : CellElementary (d := d) hk S D p)
    (y : Z) (h : ℕ) (r : Fin A.modulus)
    (hr : A.retained y r = true)
    (hr' : A.retained (R^[h] y)
      ⟨(r.1 + h) % A.modulus, Nat.mod_lt _ A.modulus_pos⟩ = true) :
    ∃ (B : Fin k → AffineChar G ≃+ AffineChar G)
      (c : Fin (A.maxTerms + A.maxTerms) → ℂ)
      (q : Fin (A.maxTerms + A.maxTerms) → ℤ → AffineChar G),
      (∀ i j g, B i (B j g) = B j (B i g)) ∧
      (∀ i g, g.isScalar → B i g = g) ∧
      (∀ j, ‖c j‖ ≤ 1) ∧
      (∀ j, InRecurrenceStep d 1 B (q j)) ∧
      ∀ (s : ℤ) (x : G),
        (∑ j, c j * (q j s).eval x) =
          A.eval y ((r.1 : ℤ) + (A.modulus : ℤ) * s) x -
          (transportPath S y (h : ℤ) (p (R^[h] y))
              ((r.1 : ℤ) + (A.modulus : ℤ) * s) -
            p y ((r.1 : ℤ) + (A.modulus : ℤ) * s)).eval x *
          A.eval (R^[h] y) ((r.1 : ℤ) + (A.modulus : ℤ) * s + (h : ℤ))
            ((fiberIter S (h : ℤ) y).1 + (fiberIter S (h : ℤ) y).2 x) := by
  let r' : Fin A.modulus :=
    ⟨(r.1 + h) % A.modulus, Nat.mod_lt _ A.modulus_pos⟩
  let y' := R^[h] y
  let B₀ := verticalPullbacks D y
  let B := fun i => lrIter (B₀ i) A.modulus
  let t := fun s : ℤ => (r.1 : ℤ) + (A.modulus : ℤ) * s
  let P := transportPath S y (h : ℤ) (p y')
  let F := fun j => transportPath S y (h : ℤ) (A.path y' r' j)
  let q₁ := fun j (s : ℤ) => A.path y r j (t s)
  let q₂ := fun j (s : ℤ) => F j (t s) - (p y (t s) - P (t s))
  let c₁ := A.coeff y r
  let c₂ := fun j => -A.coeff y' r' j
  have hc₀ := lrVertical_comm hcomm y
  have hs₀ := lrVertical_scalar D y
  have hq₁ : ∀ j, InRecurrenceStep d 1 B (q₁ j) := by
    intro j
    exact lrStep_progression B₀ hc₀ hs₀ _ (A.path_in_A y r j) _ _
  have hq₂ : ∀ j, InRecurrenceStep d 1 B (q₂ j) := by
    intro j
    have hP : InRecurrenceStep d 1 B₀ P :=
      lrTransport_step hcomm y h _ (hp y')
    have hF : InRecurrenceStep d 1 B₀ (F j) :=
      lrTransport_step hcomm y h _ (A.path_in_A y' r' j)
    exact lrStep_progression B₀ hc₀ hs₀ _
      (lrStep_sub hF (lrStep_sub (hp y) hP)) _ _
  refine ⟨B, Fin.append c₁ c₂, Fin.append q₁ q₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j g
    simp only [B, lrIter_apply]
    exact lrIter_comm _ _ (hc₀ i j) _ _ _
  · intro i g hg
    exact lrIter_fixes _ (hs₀ i) _ g hg
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simpa [c₁] using A.coeff_bound y r i
    · intro i
      rw [Fin.append_right]
      simpa [c₂] using A.coeff_bound y' r' i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      rw [Fin.append_left]
      exact hq₁ i
    · intro i
      rw [Fin.append_right]
      exact hq₂ i
  · intro s x
    have ha :
        A.eval y (t s) x = ∑ j, c₁ j * (q₁ j s).eval x :=
      lrCell_eval A y r.1 r (Nat.mod_eq_of_lt r.2) hr s x
    let x' := (fiberIter S (h : ℤ) y).1 + (fiberIter S (h : ℤ) y).2 x
    have ha' :
        A.eval y' (t s + (h : ℤ)) x' =
          ∑ j, A.coeff y' r' j * (F j (t s)).eval x := by
      have ht : t s + (h : ℤ) = ((r.1 + h : ℕ) : ℤ) + (A.modulus : ℤ) * s := by
        unfold t
        push_cast
        ring
      rw [ht, lrCell_eval A y' (r.1 + h) r' rfl hr' s x']
      apply Finset.sum_congr rfl
      intro j _
      unfold F transportPath
      dsimp only
      rw [AffineChar.pullback_eval, ht]
    change _ = A.eval y (t s) x - (P (t s) - p y (t s)).eval x *
      A.eval y' (t s + (h : ℤ)) x'
    rw [ha, ha', Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have he : q₂ j s = (P (t s) - p y (t s)) + F j (t s) := by
      unfold q₂
      rw [sub_eq_add_neg, neg_sub, add_comm]
    rw [he, AffineChar.eval_add]
    unfold c₂
    ring

private def lrFourierSum {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (x : G) : ℂ :=
  ∑ j, c j * (q j).eval x

private lemma lrFourierSum_cont {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) :
    Continuous (lrFourierSum c q) :=
  continuous_finsetSum _ (fun j _ =>
    continuous_const.mul (lrEval_continuous (q j)))

private def lrFourierCoeff {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (g : AffineChar G) : ℂ :=
  ∑ j, c j * lrCoeff (q j - g)

private lemma lrFourierCoeff_integral
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    {n : ℕ} (c : Fin n → ℂ) (q : Fin n → AffineChar G)
    (g : AffineChar G) :
    (∫ x, lrFourierSum c q x * starRingEnd ℂ (g.eval x) ∂mG) =
      lrFourierCoeff c q g := by
  have he : (fun x => lrFourierSum c q x * starRingEnd ℂ (g.eval x)) =
      fun x => ∑ j, c j * (q j - g).eval x := by
    funext x
    simp only [lrFourierSum, Finset.sum_mul, lrEval_sub, mul_assoc]
  rw [he, integral_finsetSum]
  · unfold lrFourierCoeff
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, lrIntegral_coeff]
  · intro j _
    exact lrIntegrable mG (continuous_const.mul (lrEval_continuous (q j - g)))

private lemma lrFourierCoeff_zero {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (g : AffineChar G)
    (h : ∀ j, c j ≠ 0 → (q j).char ≠ g.char) :
    lrFourierCoeff c q g = 0 := by
  unfold lrFourierCoeff
  apply Finset.sum_eq_zero
  intro j _
  by_cases hc : c j = 0
  · simp [hc]
  have hn : ¬(q j - g).isScalar := by
    intro he
    have hchar : (q j).char / g.char = 1 := he
    exact h j hc (div_eq_one.mp hchar)
  simp [lrCoeff, hn]

private lemma lrFourierCoeff_class {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (g : AffineChar G) (x : G) :
    lrFourierCoeff c q g * g.eval x =
      ∑ j, if (q j).char = g.char then c j * (q j).eval x else 0 := by
  unfold lrFourierCoeff
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : (q j).char = g.char
  · have hs : (q j - g).isScalar := by
      simp [AffineChar.isScalar, h]
    rw [if_pos h, mul_assoc, lrCoeff_scalar hs x,
      ← AffineChar.eval_add, sub_add_cancel]
  · have hs : ¬(q j - g).isScalar := by
      intro he
      exact h (div_eq_one.mp (show (q j).char / g.char = 1 from he))
    simp [lrCoeff, hs, h]

private lemma lrFourierCoeff_norm_eq {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (g g' : AffineChar G)
    (h : g.char = g'.char) :
    ‖lrFourierCoeff c q g‖ = ‖lrFourierCoeff c q g'‖ := by
  have he : lrFourierCoeff c q g * g.eval 0 =
      lrFourierCoeff c q g' * g'.eval 0 := by
    rw [lrFourierCoeff_class, lrFourierCoeff_class, h]
  have hn := congrArg norm he
  simpa only [norm_mul, AffineChar.norm_eval, mul_one] using hn

private lemma lrFourierCoeff_close
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    {n n' : ℕ} (c : Fin n → ℂ) (q : Fin n → AffineChar G)
    (c' : Fin n' → ℂ) (q' : Fin n' → AffineChar G)
    (g : AffineChar G) (η : ℝ)
    (hclose : ∀ x, ‖lrFourierSum c q x - lrFourierSum c' q' x‖ ≤ η) :
    ‖lrFourierCoeff c q g - lrFourierCoeff c' q' g‖ ≤ η := by
  let F := fun x => lrFourierSum c q x * starRingEnd ℂ (g.eval x)
  let F' := fun x => lrFourierSum c' q' x * starRingEnd ℂ (g.eval x)
  have hg : Continuous (fun x => starRingEnd ℂ (g.eval x)) :=
    (lrEval_continuous g).star
  have hF : Integrable F mG :=
    lrIntegrable mG ((lrFourierSum_cont c q).mul hg)
  have hF' : Integrable F' mG :=
    lrIntegrable mG ((lrFourierSum_cont c' q').mul hg)
  have he : lrFourierCoeff c q g - lrFourierCoeff c' q' g =
      ∫ x, F x - F' x ∂mG := by
    rw [integral_sub hF hF']
    exact congrArg₂ (· - ·) (lrFourierCoeff_integral mG c q g).symm
      (lrFourierCoeff_integral mG c' q' g).symm
  rw [he]
  calc
    _ ≤ ∫ x, ‖F x - F' x‖ ∂mG := norm_integral_le_integral_norm _
    _ ≤ ∫ _x : G, η ∂mG := by
      apply integral_mono (hF.sub hF').norm (integrable_const _)
      intro x
      change ‖F x - F' x‖ ≤ η
      unfold F F'
      rw [← sub_mul, norm_mul]
      simpa [AffineChar.norm_eval] using hclose x
    _ = η := by simp

private def lrTrimCoeff {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (η : ℝ) (j : Fin n) : ℂ :=
  if η < ‖lrFourierCoeff c q (q j)‖ then c j else 0

private def lrTrim {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (η : ℝ) : G → ℂ :=
  lrFourierSum (lrTrimCoeff c q η) q

private lemma lrTrim_cont {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (η : ℝ) :
    Continuous (lrTrim c q η) :=
  lrFourierSum_cont _ _

private lemma lrTrim_bound {n : ℕ} (c : Fin n → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ 1) (q : Fin n → AffineChar G)
    (η : ℝ) (x : G) :
    ‖lrTrim c q η x‖ ≤ (n : ℝ) := by
  apply lrSum_bound (lrTrimCoeff c q η) _ q x
  intro j
  unfold lrTrimCoeff
  split
  · exact hc j
  · simp

private lemma lrTrim_error {n : ℕ} (c : Fin n → ℂ)
    (q : Fin n → AffineChar G) (η : ℝ) (hη : 0 ≤ η) (x : G) :
    ‖lrFourierSum c q x - lrTrim c q η x‖ ≤ (n : ℝ) * η := by
  let R : Fin n → Fin n → Prop := fun i j => (q j).char = (q i).char
  let z := fun j => c j * (q j).eval x - lrTrimCoeff c q η j * (q j).eval x
  have hclass : ∀ i, ‖∑ j, if R i j then z j else 0‖ ≤ η := by
    intro i
    by_cases hi : η < ‖lrFourierCoeff c q (q i)‖
    · have he : (∑ j, if R i j then z j else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases hij : R i j
        · have hj : η < ‖lrFourierCoeff c q (q j)‖ := by
            rw [lrFourierCoeff_norm_eq c q (q j) (q i) hij]
            exact hi
          simp [hij, z, lrTrimCoeff, hj]
        · simp [hij]
      rw [he, norm_zero]
      exact hη
    · have he : (∑ j, if R i j then z j else 0) =
          lrFourierCoeff c q (q i) * (q i).eval x := by
        rw [lrFourierCoeff_class]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : R i j
        · have hj : ¬η < ‖lrFourierCoeff c q (q j)‖ := by
            rw [lrFourierCoeff_norm_eq c q (q j) (q i) hij]
            exact hi
          have heq : (q j).char = (q i).char := hij
          rw [if_pos hij, if_pos heq]
          simp [z, lrTrimCoeff, hj]
        · have hne : (q j).char ≠ (q i).char := hij
          rw [if_neg hij, if_neg hne]
      rw [he, norm_mul, AffineChar.norm_eval, mul_one]
      exact le_of_not_gt hi
  have h := lrGrouping R (fun _ => rfl) (fun _ _ h => Eq.symm h)
    (fun _ _ _ h h' => Eq.trans h' h) z η hη hclass
  unfold lrTrim lrFourierSum
  rw [← Finset.sum_sub_distrib]
  simpa only [Fintype.card_fin, z] using h

private lemma lrTrim_survives
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    {n n' : ℕ} (c : Fin n → ℂ) (q : Fin n → AffineChar G)
    (c' : Fin n' → ℂ) (q' : Fin n' → AffineChar G)
    (η : ℝ)
    (hclose : ∀ x, ‖lrFourierSum c q x - lrFourierSum c' q' x‖ ≤ η)
    (i : Fin n) (hi : lrTrimCoeff c q η i ≠ 0) :
    ∃ j, c' j ≠ 0 ∧ (q' j).char = (q i).char := by
  have hlarge : η < ‖lrFourierCoeff c q (q i)‖ := by
    by_contra h
    exact hi (if_neg h)
  by_contra! hn
  have hz := lrFourierCoeff_zero c' q' (q i) hn
  have h := lrFourierCoeff_close mG c q c' q' (q i) η hclose
  rw [hz, sub_zero] at h
  exact (not_lt_of_ge h) hlarge

private lemma lrFourier_orthogonal
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    {n n' : ℕ} (c : Fin n → ℂ) (q : Fin n → AffineChar G)
    (c' : Fin n' → ℂ) (q' : Fin n' → AffineChar G)
    (hdisj : ∀ i j, c i ≠ 0 → c' j ≠ 0 → (q i).char ≠ (q' j).char) :
    (∫ x, lrFourierSum c q x * starRingEnd ℂ (lrFourierSum c' q' x) ∂mG) = 0 := by
  have he :
      (fun x => lrFourierSum c q x * starRingEnd ℂ (lrFourierSum c' q' x)) =
      fun x => ∑ j, starRingEnd ℂ (c' j) *
        (lrFourierSum c q x * starRingEnd ℂ ((q' j).eval x)) := by
    funext x
    unfold lrFourierSum
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    ring
  rw [he, integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro j _
    rw [integral_const_mul, lrFourierCoeff_integral]
    by_cases hj : c' j = 0
    · simp [hj]
    · rw [lrFourierCoeff_zero c q (q' j) (fun i hi => hdisj i j hi hj), mul_zero]
  · intro j _
    have hg : Continuous (fun x => starRingEnd ℂ ((q' j).eval x)) :=
      (lrEval_continuous (q' j)).star
    exact lrIntegrable mG
      (continuous_const.mul ((lrFourierSum_cont c q).mul hg))

private lemma lrTrim_orthogonal
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    {n : ℕ} (η : ℝ)
    (c₁ c₂ a₁ a₂ : Fin n → ℂ)
    (q₁ q₂ f₁ f₂ : Fin n → AffineChar G)
    (h₁ : ∀ x, ‖lrFourierSum c₁ q₁ x - lrFourierSum a₁ f₁ x‖ ≤ η)
    (h₂ : ∀ x, ‖lrFourierSum c₂ q₂ x - lrFourierSum a₂ f₂ x‖ ≤ η)
    (hdisj : ∀ i j, (f₁ i).char ≠ (f₂ j).char) :
    (∫ x, lrTrim c₁ q₁ η x * starRingEnd ℂ (lrTrim c₂ q₂ η x) ∂mG) = 0 := by
  apply lrFourier_orthogonal
  intro i j hi hj he
  obtain ⟨i', _, hi'⟩ := lrTrim_survives mG c₁ q₁ a₁ f₁ η h₁ i hi
  obtain ⟨j', _, hj'⟩ := lrTrim_survives mG c₂ q₂ a₂ f₂ η h₂ j hj
  exact hdisj i' j' (hi'.trans (he.trans hj'.symm))

private lemma lrTrim_approx {n M : ℕ} (hn : n ≤ M)
    (η : ℝ) (hη : 0 ≤ η)
    (c c' : Fin n → ℂ) (q q' : Fin n → AffineChar G)
    (h : ∀ x, ‖lrFourierSum c q x - lrFourierSum c' q' x‖ ≤ η)
    (x : G) :
    ‖lrFourierSum c' q' x - lrTrim c q η x‖ ≤ ((M : ℝ) + 1) * η := by
  calc
    _ ≤ ‖lrFourierSum c' q' x - lrFourierSum c q x‖ +
        ‖lrFourierSum c q x - lrTrim c q η x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ η + (n : ℝ) * η := by
      rw [norm_sub_rev (lrFourierSum c' q' x)]
      exact add_le_add (h x) (lrTrim_error c q η hη x)
    _ ≤ η + (M : ℝ) * η :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hη)
    _ = ((M : ℝ) + 1) * η := by ring

private lemma lrIter_mul {X : Type} [AddCommGroup X]
    (B : X ≃+ X) (b e : ℕ) (x : X) :
    (lrIter B b)^[e] x = B^[b * e] x := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, lrIter_apply, ih, Nat.mul_succ,
      Function.iterate_add_apply]

private lemma lrProd_rescale {X : Type} [AddCommGroup X]
    (b e : ℕ) {j : ℕ} (B : Fin j → X ≃+ X)
    (f : ℤ → X) (a : ℤ) :
    diffPowProd e (fun i => lrIter (B i) b)
      (fun t => f (a + (b : ℤ) * t)) =
      fun t => diffPowProd (b * e) B f (a + (b : ℤ) * t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    simp only [diffPowProd, diffPow, ih, lrIter_mul, Nat.cast_mul,
      mul_add, add_assoc]

private lemma lrStep_multiple {j b : ℕ}
    (B : Fin j → AffineChar G ≃+ AffineChar G)
    (hc : ∀ i i' g, B i (B i' g) = B i' (B i g))
    (hs : ∀ i g, g.isScalar → B i g = g)
    (f : ℤ → AffineChar G)
    (hf : InRecurrenceStep d b B f) (e : ℕ) :
    InRecurrenceStep d (b * e) B f := by
  let C := fun i => lrIter (B i) b
  have hC : ∀ i i' g, C i (C i' g) = C i' (C i g) := by
    intro i i' g
    simp only [C, lrIter_apply]
    exact lrIter_comm _ _ (hc i i') _ _ _
  have hCs : ∀ i g, g.isScalar → C i g = g :=
    fun i g hg => lrIter_fixes _ (hs i) b g hg
  have hres : ∀ a : ℤ,
      lrFinish e (d + 1 - j)
        (fun t => diffPowProd (b * e) B f (a + (b : ℤ) * t)) := by
    intro a
    have h := lrStep_expand C hC hCs _ (lrStep_residue B f hf a) e
    rw [lrFinish_iff] at h
    unfold C at h
    rw [lrProd_rescale] at h
    exact h
  rw [lrFinish_iff]
  refine ⟨?_, ?_⟩
  · intro t
    simpa using (hres t).1 0
  · have he : lrIter (AddEquiv.refl (AffineChar G)) b =
        AddEquiv.refl (AffineChar G) := by
      apply AddEquiv.ext
      intro g
      exact (lrIter_apply _ b g).trans (lrIter_refl b g)
    funext t
    have hh := lrProd_rescale b e
      (fun _ : Fin (d + 1 - j) => AddEquiv.refl (AffineChar G))
      (diffPowProd (b * e) B f) t
    simp only [he] at hh
    have hz := (hres t).2
    rw [hh] at hz
    simpa using congrFun hz 0

private lemma lrRec_sub {j : ℕ}
    (B : Fin j → AffineChar G ≃+ AffineChar G)
    (hc : ∀ i i' g, B i (B i' g) = B i' (B i g))
    (hs : ∀ i g, g.isScalar → B i g = g)
    {f g : ℤ → AffineChar G}
    (hf : InRecurrence d B f) (hg : InRecurrence d B g) :
    InRecurrence d B (fun t => f t - g t) := by
  obtain ⟨b, hb, hf⟩ := hf
  obtain ⟨e, he, hg⟩ := hg
  have hf' := lrStep_multiple B hc hs f hf e
  have hg' := lrStep_multiple B hc hs g hg b
  rw [Nat.mul_comm e b] at hg'
  exact ⟨b * e, Nat.mul_pos hb he, lrStep_sub hf' hg'⟩

private lemma lrStep_add {j b : ℕ}
    {B : Fin j → AffineChar G ≃+ AffineChar G}
    {f g : ℤ → AffineChar G}
    (hf : InRecurrenceStep d b B f) (hg : InRecurrenceStep d b B g) :
    InRecurrenceStep d b B (fun t => f t + g t) := by
  have hz := lrStep_sub hf hf
  have h := lrStep_sub hf (lrStep_sub hz hg)
  simpa using h

private lemma lrProd_intertwine_pow {j : ℕ} (b : ℕ)
    (B C : Fin j → AffineChar G ≃+ AffineChar G)
    (L : AffineChar G ≃+ AffineChar G)
    (hc : ∀ i g, L (C i g) = B i (L g))
    (f : ℤ → AffineChar G) :
    diffPowProd b B (fun t => L (f t)) =
      fun t => L (diffPowProd b C f t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext t
    rw [diffPowProd, diffPowProd, diffPow, diffPow]
    rw [ih (fun i => B i.succ) (fun i => C i.succ) (fun i => hc i.succ)]
    have he : ∀ n g, L ((C 0)^[n] g) = (B 0)^[n] (L g) := by
      intro n
      induction n with
      | zero => intro g; rfl
      | succ n hn =>
        intro g
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hc, hn]
    rw [map_sub, he]

private lemma lrTransport_iff {j : ℕ}
    (B C : Fin j → AffineChar G ≃+ AffineChar G)
    (L : AffineChar G ≃+ AffineChar G)
    (hc : ∀ i g, L (C i g) = B i (L g))
    (hs : ∀ g, g.isScalar → L g = g)
    (a : ℤ) (f : ℤ → AffineChar G) :
    InRecurrence d B (fun t => L (f (t + a))) ↔ InRecurrence d C f := by
  constructor
  · rintro ⟨b, hb, hf⟩
    refine ⟨b, hb, ?_⟩
    rw [lrFinish_iff, lrProd_intertwine_pow b B C L hc, lrProd_shift] at hf
    have he : (fun t => L (diffPowProd b C f (t + a))) =
        fun t => diffPowProd b C f (t + a) := by
      funext t
      apply L.injective
      exact hs _ (hf.1 t)
    rw [he] at hf
    rw [lrFinish_iff]
    have h := lrFinish_shift _ _ _ hf (-a)
    simpa using h
  · rintro ⟨b, hb, hf⟩
    refine ⟨b, hb, ?_⟩
    rw [lrFinish_iff] at hf ⊢
    rw [lrProd_intertwine_pow b B C L hc, lrProd_shift]
    have he : (fun t => L (diffPowProd b C f (t + a))) =
        fun t => diffPowProd b C f (t + a) :=
      funext fun t => hs _ (hf.1 _)
    rw [he]
    exact lrFinish_shift _ _ _ hf _

private def lrLower (hk' : 1 ≤ k) (D : Fin k → VerticalAffineMap Z G)
    (z : Z) : Fin (k - 1) → AffineChar G ≃+ AffineChar G :=
  fun i => verticalPullbacks D z ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le k 1)⟩

private lemma lrLower_sub (hcomm : CommutingVerticalFamily S D)
    (z : Z) {f g : ℤ → AffineChar G}
    (hf : InRecurrence d (lrLower hk D z) f)
    (hg : InRecurrence d (lrLower hk D z) g) :
    InRecurrence d (lrLower hk D z) (fun t => f t - g t) := by
  apply lrRec_sub _ _ _ hf hg
  · intro i j
    exact lrVertical_comm hcomm z _ _
  · intro i
    exact lrVertical_scalar D z _

private lemma lrLower_transport (hcomm : CommutingVerticalFamily S D)
    (z : Z) (v : ℕ) (f : ℤ → AffineChar G) :
    InRecurrence d (lrLower hk D z) (transportPath S z (v : ℤ) f) ↔
      InRecurrence d (lrLower hk D (R^[v] z)) f := by
  let L := AffineChar.pullback (fiberIter S (v : ℤ) z).1
    (fiberIter S (v : ℤ) z).2
  have hc : ∀ i g, L (lrLower hk D (R^[v] z) i g) =
      lrLower hk D z i (L g) := by
    intro i g
    exact lrTransport_comm hcomm z v ⟨i.1, by omega⟩ g
  exact lrTransport_iff _ _ L hc
    (fun g hg => AffineChar.pullback_isScalar _ _ g hg) (v : ℤ) f

private lemma lrTransport_eval (S : AffineSkewProduct R G)
    (z : Z) (v : ℕ) (f : ℤ → AffineChar G) (t : ℤ) (x : G) :
    (transportPath S z (v : ℤ) f t).eval x =
      (f (t + (v : ℤ))).eval (S.toFun^[v] (z, x)).2 := by
  rw [lrFiber_iter]
  unfold transportPath
  dsimp only
  rw [AffineChar.pullback_eval]
  rfl

private lemma lrTransport_compose (S : AffineSkewProduct R G)
    (z : Z) (v h : ℕ) (f : ℤ → AffineChar G) :
    transportPath S z (v : ℤ)
        (transportPath S (R^[v] z) (h : ℤ) f) =
      transportPath S z ((v + h : ℕ) : ℤ) f := by
  funext t
  apply lrEval_injective
  intro x
  rw [lrTransport_eval, lrTransport_eval, lrTransport_eval]
  have he : (R^[v] z, (S.toFun^[v] (z, x)).2) = S.toFun^[v] (z, x) := by
    rw [lrFiber_iter]
  rw [he, Nat.cast_add, add_assoc]
  have hi : S.toFun^[v + h] (z, x) =
      S.toFun^[h] (S.toFun^[v] (z, x)) := by
    rw [Nat.add_comm v h, Function.iterate_add_apply]
  rw [hi]

private def lrRootPath (S : AffineSkewProduct R G)
    (p : Z → ℤ → AffineChar G) (z : Z) (v : ℕ) : ℤ → AffineChar G :=
  transportPath S z (v : ℤ) (p (R^[v] z))

private def lrRelation (d : ℕ) (hk : 1 ≤ k)
    (S : AffineSkewProduct R G) (D : Fin k → VerticalAffineMap Z G)
    (p : Z → ℤ → AffineChar G) (z : Z) (v w : ℕ) : Prop :=
  InRecurrence d (lrLower hk D z)
    (fun t => lrRootPath S p z v t - lrRootPath S p z w t)

private lemma lrRelation_refl (hkd : k ≤ d + 1)
    (hcomm : CommutingVerticalFamily S D)
    (hp : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (z : Z) (v : ℕ) :
    lrRelation d hk S D p z v v := by
  have hv : InRecurrenceStep d 1 (verticalPullbacks D z)
      (lrRootPath S p z v) :=
    lrTransport_step hcomm z v _ (hp _)
  refine ⟨1, le_rfl, ?_⟩
  exact mem_lower_of_char_vanishes_on_ap hk hkd _ (lrVertical_comm hcomm z)
    (lrVertical_scalar D z) _ (lrStep_sub hv hv) 0 1 le_rfl
    (fun _ => by simp [AffineChar.isScalar])

private lemma lrRelation_symm (hcomm : CommutingVerticalFamily S D)
    {z : Z} {v w : ℕ} (h : lrRelation d hk S D p z v w) :
    lrRelation d hk S D p z w v := by
  unfold lrRelation at h ⊢
  have hz := lrLower_sub hcomm z h h
  have hn := lrLower_sub hcomm z hz h
  simpa using hn

private lemma lrRelation_trans (hcomm : CommutingVerticalFamily S D)
    {z : Z} {u v w : ℕ}
    (h : lrRelation d hk S D p z u v)
    (h' : lrRelation d hk S D p z v w) :
    lrRelation d hk S D p z u w := by
  have hr := lrRelation_symm hcomm h'
  unfold lrRelation at h hr ⊢
  have hh := lrLower_sub hcomm z h hr
  have he : (fun t =>
        (lrRootPath S p z u t - lrRootPath S p z v t) -
        (lrRootPath S p z w t - lrRootPath S p z v t)) =
        fun t => lrRootPath S p z u t - lrRootPath S p z w t := by
    funext t
    abel
  rw [he] at hh
  exact hh

private lemma lrRelation_return (hcomm : CommutingVerticalFamily S D)
    (z : Z) (v h : ℕ)
    (hr : lrRelation d hk S D p z v (v + h)) :
    SameInitialLabel (d := d) hk S D p (R^[v] z) 0 (h : ℤ) := by
  let y := R^[v] z
  let g := fun t =>
    transportPath S y (0 : ℤ) (p (intIter R 0 y)) t -
    transportPath S y (h : ℤ) (p (intIter R (h : ℤ) y)) t
  change InRecurrence d (lrLower hk D y) g
  apply (lrLower_transport (d := d) (hk := hk) hcomm z v g).mp
  have hy : R^[v + h] z = R^[h] y := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  have he : transportPath S z (v : ℤ) g =
      fun t => lrRootPath S p z v t - lrRootPath S p z (v + h) t := by
    have hz : transportPath S z (v : ℤ)
        (transportPath S y (0 : ℤ) (p (intIter R 0 y))) =
        lrRootPath S p z v := by
      have hh := lrTransport_compose S z v 0 (p y)
      unfold lrRootPath
      simpa only [Nat.add_zero, Nat.cast_zero, intIter, Function.iterate_zero_apply, y] using hh
    have hh : transportPath S z (v : ℤ)
        (transportPath S y (h : ℤ) (p (intIter R (h : ℤ) y))) =
        lrRootPath S p z (v + h) := by
      unfold lrRootPath
      rw [hy]
      exact lrTransport_compose S z v h (p (R^[h] y))
    funext t
    rw [← congrFun hz t, ← congrFun hh t]
    exact map_sub (AffineChar.pullback (fiberIter S (v : ℤ) z).1 (fiberIter S (v : ℤ) z).2) _ _
  rw [he]
  exact hr

private def lrCellIndex (A : CellElementary (d := d) hk S D p)
    (r v : ℕ) : Fin A.modulus :=
  ⟨(r + v) % A.modulus, Nat.mod_lt _ A.modulus_pos⟩

private def lrActive (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v : ℕ) : Prop :=
  A.retained (R^[v] z) (lrCellIndex A r v) = true

private def lrSiteCoeff (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v : ℕ) : Fin A.maxTerms → ℂ :=
  A.coeff (R^[v] z) (lrCellIndex A r v)

private def lrSiteCorrection (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v : ℕ) (j : Fin A.maxTerms) : ℤ → AffineChar G :=
  transportPath S z (v : ℤ) (A.path (R^[v] z) (lrCellIndex A r v) j)

private def lrSitePath (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v : ℕ) (j : Fin A.maxTerms) (t : ℤ) : AffineChar G :=
  lrRootPath S p z v t + lrSiteCorrection A z r v j t

private def lrSiteFreq (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v u : ℕ) (j : Fin A.maxTerms) : AffineChar G :=
  lrSitePath A z r v j (-(u : ℤ))

private def lrSiteSum (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v u : ℕ) : G → ℂ :=
  lrFourierSum (lrSiteCoeff A z r v) (lrSiteFreq A z r v u)

private def lrObservation (A : CellElementary (d := d) hk S D p)
    (n : ℕ) (q : Z × G) : ℂ :=
  A.eval q.1 (n : ℤ) q.2 * (p q.1 (n : ℤ)).eval q.2

private lemma lrObservation_measurable (hp : MeasurablePath p)
    (A : CellElementary (d := d) hk S D p) (n : ℕ) :
    Measurable (lrObservation A n) := by
  let r : Fin A.modulus :=
    ⟨((n : ℤ) % (A.modulus : ℤ)).toNat % A.modulus,
      Nat.mod_lt _ A.modulus_pos⟩
  have hm : Measurable (fun q : Z × G =>
      ∑ j, A.coeff q.1 r j * (A.path q.1 r j (n : ℤ)).eval q.2) := by
    apply Finset.measurable_sum
    intro j _
    exact ((A.measurable_coeff r j).comp measurable_fst).mul
      (A.measurable_path r j (n : ℤ))
  have hr : MeasurableSet {q : Z × G | A.retained q.1 r = true} :=
    measurableSet_eq_fun ((A.measurable_retained r).comp measurable_fst)
      measurable_const
  exact (Measurable.ite hr hm measurable_const).mul (hp (n : ℤ))

private lemma lrIndex_match (A : CellElementary (d := d) hk S D p)
    (r v u : ℕ) (hu : A.modulus ∣ r + u) :
    ∃ s : ℤ, (v : ℤ) - (u : ℤ) =
      ((lrCellIndex A r v).1 : ℤ) + (A.modulus : ℤ) * s := by
  obtain ⟨b, hb⟩ := hu
  refine ⟨(((r + v) / A.modulus : ℕ) : ℤ) - (b : ℤ), ?_⟩
  have he : (((r + v) % A.modulus : ℕ) : ℤ) +
      (A.modulus : ℤ) * (((r + v) / A.modulus : ℕ) : ℤ) =
      (r : ℤ) + (v : ℤ) := by
    exact_mod_cast Nat.mod_add_div (r + v) A.modulus
  have hb' : (r : ℤ) + (u : ℤ) = (A.modulus : ℤ) * (b : ℤ) := by
    exact_mod_cast hb
  simp only [lrCellIndex, mul_sub, ← add_sub_assoc, he, ← hb']
  ring

private lemma lrSiteSum_eval (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v u : ℕ) (hu : A.modulus ∣ r + u)
    (hv : lrActive A z r v) (x : G) :
    lrSiteSum A z r v u x =
      A.eval (R^[v] z) ((v : ℤ) - (u : ℤ)) (S.toFun^[v] (z, x)).2 *
        (p (R^[v] z) ((v : ℤ) - (u : ℤ))).eval (S.toFun^[v] (z, x)).2 := by
  let i := lrCellIndex A r v
  let y := R^[v] z
  let x' := (S.toFun^[v] (z, x)).2
  obtain ⟨s, hs⟩ := lrIndex_match A r v u hu
  have hcell : A.eval y ((v : ℤ) - (u : ℤ)) x' =
      ∑ j, A.coeff y i j * (A.path y i j ((v : ℤ) - (u : ℤ))).eval x' := by
    rw [hs]
    exact lrCell_eval A y i.1 i (Nat.mod_eq_of_lt i.2) hv s x'
  change _ = A.eval y ((v : ℤ) - (u : ℤ)) x' *
    (p y ((v : ℤ) - (u : ℤ))).eval x'
  rw [hcell, Finset.sum_mul]
  unfold lrSiteSum lrFourierSum
  apply Finset.sum_congr rfl
  intro j _
  unfold lrSiteFreq lrSitePath lrRootPath lrSiteCorrection lrSiteCoeff
  rw [AffineChar.eval_add, lrTransport_eval, lrTransport_eval]
  rw [show -(u : ℤ) + (v : ℤ) = (v : ℤ) - (u : ℤ) by ring]
  unfold y i x'
  ring

private lemma lrInactive_eval (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v u : ℕ) (hu : A.modulus ∣ r + u)
    (hv : ¬lrActive A z r v) (x : G) :
    A.eval (R^[v] z) ((v : ℤ) - (u : ℤ)) x = 0 := by
  obtain ⟨s, hs⟩ := lrIndex_match A r v u hu
  let i := lrCellIndex A r v
  have he : (⟨((((i.1 : ℤ) + (A.modulus : ℤ) * s) %
      (A.modulus : ℤ)).toNat % A.modulus), Nat.mod_lt _ A.modulus_pos⟩ :
      Fin A.modulus) = i := by
    apply Fin.ext
    exact (lrResidue_eq _ A.modulus_pos i.1 s).trans (Nat.mod_eq_of_lt i.2)
  rw [hs]
  unfold CellElementary.eval
  dsimp only
  change ¬ (A.retained (R^[v] z) i = true) at hv
  rw [he, if_neg hv]

private lemma lrSite_forward (A : CellElementary (d := d) hk S D p)
    (z : Z) (r u n : ℕ) (hu : A.modulus ∣ r + u) (x : G) :
    lrObservation A n (S.toFun^[n] (S.toFun^[u] (z, x))) =
      if lrActive A z r (u + n) then lrSiteSum A z r (u + n) u x else 0 := by
  have hi : S.toFun^[n] (S.toFun^[u] (z, x)) = S.toFun^[u + n] (z, x) := by
    rw [Nat.add_comm u n, Function.iterate_add_apply]
  have hz : (S.toFun^[u + n] (z, x)).1 = R^[u + n] z := by
    rw [lrFiber_iter]
  have ht : ((u + n : ℕ) : ℤ) - (u : ℤ) = (n : ℤ) := by omega
  rw [hi]
  unfold lrObservation
  rw [hz]
  by_cases hv : lrActive A z r (u + n)
  · rw [if_pos hv, lrSiteSum_eval A z r (u + n) u hu hv, ht]
  · have he := lrInactive_eval A z r (u + n) u hu hv
      (S.toFun^[u + n] (z, x)).2
    rw [ht] at he
    rw [if_neg hv, he, zero_mul]

private lemma lrReturn_at_time (A : CellElementary (d := d) hk S D p)
    (Z₀ : Set Z) (η : ℝ) (hreturn : lrReturnBound A Z₀ η)
    (y : Z) (hy : y ∈ Z₀) (h : ℕ) (hh : 1 ≤ h)
    (hlabel : SameInitialLabel (d := d) hk S D p y 0 (h : ℤ))
    (i : Fin A.modulus)
    (hi : A.retained y i = true)
    (hi' : A.retained (R^[h] y)
      ⟨(i.1 + h) % A.modulus, Nat.mod_lt _ A.modulus_pos⟩ = true)
    (t : ℤ) (ht : ∃ s : ℤ, t = (i.1 : ℤ) + (A.modulus : ℤ) * s)
    (x : G) :
    ‖A.eval y t x * (p y t).eval x -
      A.eval (R^[h] y) (t + (h : ℤ)) (S.toFun^[h] (y, x)).2 *
        (p (R^[h] y) (t + (h : ℤ))).eval (S.toFun^[h] (y, x)).2‖ ≤ η := by
  obtain ⟨s, rfl⟩ := ht
  let t := (i.1 : ℤ) + (A.modulus : ℤ) * s
  let P := p y t
  let Q := transportPath S y (h : ℤ) (p (R^[h] y)) t
  let x' := (S.toFun^[h] (y, x)).2
  let a := A.eval y t x
  let b := A.eval (R^[h] y) (t + (h : ℤ)) x'
  have hQ : Q.eval x = (p (R^[h] y) (t + (h : ℤ))).eval x' :=
    lrTransport_eval S y h _ t x
  have hbound : ‖a - (Q - P).eval x * b‖ ≤ η := by
    have H := hreturn y hy h hh hlabel i hi hi' s x
    have hx : x' = (fiberIter S (h : ℤ) y).1 +
        (fiberIter S (h : ℤ) y).2 x := by
      unfold x'
      rw [lrFiber_iter]
      rfl
    unfold b
    rw [hx]
    exact H
  have he : (Q - P).eval x * P.eval x = Q.eval x := by
    rw [← AffineChar.eval_add, sub_add_cancel]
  change ‖a * P.eval x - b * (p (R^[h] y) (t + (h : ℤ))).eval x'‖ ≤ η
  rw [← hQ]
  have he' : a * P.eval x - b * Q.eval x =
      (a - (Q - P).eval x * b) * P.eval x := by
    rw [← he]
    ring
  rw [he', norm_mul, AffineChar.norm_eval, mul_one]
  exact hbound

private lemma lrSite_close_ordered
    (hcomm : CommutingVerticalFamily S D)
    (A : CellElementary (d := d) hk S D p)
    (Z₀ : Set Z) (hinv : ∀ z ∈ Z₀, R z ∈ Z₀ ∧ R.symm z ∈ Z₀)
    (η : ℝ) (hη : 0 ≤ η) (hreturn : lrReturnBound A Z₀ η)
    (z : Z) (hz : z ∈ Z₀) (r v w u : ℕ) (hvw : v ≤ w)
    (hu : A.modulus ∣ r + u)
    (hv : lrActive A z r v) (hw : lrActive A z r w)
    (hrel : lrRelation d hk S D p z v w) (x : G) :
    ‖lrSiteSum A z r v u x - lrSiteSum A z r w u x‖ ≤ η := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hvw
  by_cases hzero : h = 0
  · subst h
    simpa using hη
  have hh : 1 ≤ h := Nat.pos_of_ne_zero hzero
  let y := R^[v] z
  let i := lrCellIndex A r v
  let x' := (S.toFun^[v] (z, x)).2
  have hy : y ∈ Z₀ := by
    have hiter : ∀ n : ℕ, R^[n] z ∈ Z₀ := by
      intro n
      induction n with
      | zero => exact hz
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (hinv _ ih).1
    exact hiter v
  have hRy : R^[v + h] z = R^[h] y := by
    rw [Nat.add_comm v h, Function.iterate_add_apply]
  have hi' : (⟨(i.1 + h) % A.modulus, Nat.mod_lt _ A.modulus_pos⟩ :
      Fin A.modulus) = lrCellIndex A r (v + h) := by
    apply Fin.ext
    simp only [i, lrCellIndex, Nat.mod_add_mod, Nat.add_assoc]
  have hw' : A.retained (R^[h] y)
      ⟨(i.1 + h) % A.modulus, Nat.mod_lt _ A.modulus_pos⟩ = true := by
    rw [hi', ← hRy]
    exact hw
  have hl := lrRelation_return hcomm z v h hrel
  have hb := lrReturn_at_time A Z₀ η hreturn y hy h hh hl i hv hw'
    ((v : ℤ) - (u : ℤ)) (lrIndex_match A r v u hu) x'
  have hS : S.toFun^[v + h] (z, x) = S.toFun^[h] (y, x') := by
    have he : (y, x') = S.toFun^[v] (z, x) := by
      unfold y x'
      rw [lrFiber_iter]
    rw [he, Nat.add_comm v h, Function.iterate_add_apply]
  rw [lrSiteSum_eval A z r v u hu hv, lrSiteSum_eval A z r (v + h) u hu hw,
    hRy, hS]
  rw [show ((v + h : ℕ) : ℤ) - (u : ℤ) =
    (v : ℤ) - (u : ℤ) + (h : ℤ) by omega]
  exact hb

private lemma lrSite_close
    (hcomm : CommutingVerticalFamily S D)
    (A : CellElementary (d := d) hk S D p)
    (Z₀ : Set Z) (hinv : ∀ z ∈ Z₀, R z ∈ Z₀ ∧ R.symm z ∈ Z₀)
    (η : ℝ) (hη : 0 ≤ η) (hreturn : lrReturnBound A Z₀ η)
    (z : Z) (hz : z ∈ Z₀) (r v w u : ℕ)
    (hu : A.modulus ∣ r + u)
    (hv : lrActive A z r v) (hw : lrActive A z r w)
    (hrel : lrRelation d hk S D p z v w) (x : G) :
    ‖lrSiteSum A z r v u x - lrSiteSum A z r w u x‖ ≤ η := by
  rcases le_total v w with h | h
  · exact lrSite_close_ordered hcomm A Z₀ hinv η hη hreturn
      z hz r v w u h hu hv hw hrel x
  · rw [norm_sub_rev]
    exact lrSite_close_ordered hcomm A Z₀ hinv η hη hreturn
      z hz r w v u h hu hw hv (lrRelation_symm hcomm hrel) x

private lemma lrSitePath_step (hcomm : CommutingVerticalFamily S D)
    (hp : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v : ℕ) (j : Fin A.maxTerms) :
    InRecurrenceStep d 1 (verticalPullbacks D z) (lrSitePath A z r v j) := by
  apply lrStep_add
  · exact lrTransport_step hcomm z v _ (hp _)
  · exact lrTransport_step hcomm z v _ (A.path_in_A _ _ _)

private lemma lrSiteCorrection_lower (hcomm : CommutingVerticalFamily S D)
    (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v : ℕ) (j : Fin A.maxTerms) :
    InRecurrence d (lrLower hk D z) (lrSiteCorrection A z r v j) :=
  (lrLower_transport (d := d) (hk := hk) hcomm z v _).mpr
    (A.path_in_B _ _ _)

private lemma lrSite_noAP (hkd : k ≤ d + 1)
    (hcomm : CommutingVerticalFamily S D)
    (hp : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (A : CellElementary (d := d) hk S D p)
    (z : Z) (r v w : ℕ)
    (hne : ¬lrRelation d hk S D p z v w)
    (i j : Fin A.maxTerms) :
    ¬VanishesOnAP (fun t =>
      lrChar (lrSitePath A z r v i t - lrSitePath A z r w j t)) := by
  rintro ⟨a, b, hb, hv⟩
  have hf := lrStep_sub (lrSitePath_step hcomm hp A z r v i)
    (lrSitePath_step hcomm hp A z r w j)
  have hl : InRecurrence d (lrLower hk D z)
      (fun t => lrSitePath A z r v i t - lrSitePath A z r w j t) :=
    ⟨b, hb, mem_lower_of_char_vanishes_on_ap hk hkd _
      (lrVertical_comm hcomm z) (lrVertical_scalar D z) _ hf a b hb
      (fun m => hv m)⟩
  have hq := lrLower_sub hcomm z
    (lrSiteCorrection_lower hcomm A z r v i)
    (lrSiteCorrection_lower hcomm A z r w j)
  have hh := lrLower_sub hcomm z hl hq
  have he : (fun t =>
      (lrSitePath A z r v i t - lrSitePath A z r w j t) -
      (lrSiteCorrection A z r v i t - lrSiteCorrection A z r w j t)) =
      fun t => lrRootPath S p z v t - lrRootPath S p z w t := by
    funext t
    unfold lrSitePath
    abel
  rw [he] at hh
  exact hne hh

private lemma lrReverse_count {X : Type} [Zero X] (f : ℤ → X)
    (a N : ℕ) :
    ((Finset.range N).filter (fun n : ℕ => f (-((a + n : ℕ) : ℤ)) = 0)).card ≤
      ((Finset.range N).filter (fun n : ℕ =>
        f (-(a : ℤ) - (N : ℤ) + 1 + (n : ℤ)) = 0)).card := by
  apply Finset.card_le_card_of_injOn (fun n => N - 1 - n)
  · intro n hn
    obtain ⟨hn, hf⟩ := Finset.mem_filter.mp hn
    have hlt := Finset.mem_range.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
    dsimp only
    have hsub : ((N - 1 - n : ℕ) : ℤ) = (N : ℤ) - 1 - (n : ℤ) := by
      rw [Nat.cast_sub (by omega : n ≤ N - 1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [show -(a : ℤ) - (N : ℤ) + 1 + ((N - 1 - n : ℕ) : ℤ) =
      -((a + n : ℕ) : ℤ) by rw [hsub, Nat.cast_add]; ring]
    exact hf
  · intro n hn m hm he
    have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    dsimp only at he
    omega

private lemma lrSite_collision_bound (k : ℕ) (hk : 1 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (d : ℕ) (hkd : k ≤ d + 1)
        (D : Fin k → VerticalAffineMap Z G)
        (hcomm : CommutingVerticalFamily S D)
        (hp : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
        (A : CellElementary (d := d) hk S D p)
        (z : Z) (r v w : ℕ)
        (hne : ¬lrRelation d hk S D p z v w)
        (i j : Fin A.maxTerms) (a N : ℕ) (hN : 1 ≤ N),
        (((Finset.range N).filter (fun n =>
          (lrSiteFreq A z r v (a + n) i).char =
          (lrSiteFreq A z r w (a + n) j).char)).card : ℝ)
          ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨C, c, hC, hc, hrec⟩ := lem_6_recurrence k hk
  refine ⟨C, c, hC, hc, ?_⟩
  intro d hkd D hcomm hp A z r v w hne i j a N hN
  let B := verticalPullbacks D z
  let hs := lrVertical_scalar D z
  let F := fun t => lrSitePath A z r v i t - lrSitePath A z r w j t
  let f := fun t => lrChar (F t)
  let U := fun i => lrDualEquiv (B i) (hs i)
  have hF : InRecurrenceStep d 1 B F :=
    lrStep_sub (lrSitePath_step hcomm hp A z r v i)
      (lrSitePath_step hcomm hp A z r w j)
  have hU : ∀ i j x, U i (U j x) = U j (U i x) := by
    intro i j x
    change U i (U j (lrChar (lrLift x))) = U j (U i (lrChar (lrLift x)))
    simp only [U, lrDualEquiv_apply]
    rw [lrVertical_comm hcomm z i j]
  have hf : recurrenceOp U f = 0 := by
    unfold f U
    rw [lrDual_recurrence B hs F]
    funext t
    exact hF.1 t
  have hno : ¬VanishesOnAP f := lrSite_noAP hkd hcomm hp A z r v w hne i j
  have hbound := hrec U hU f hf hno (-(a : ℤ) - (N : ℤ) + 1) N hN
  have he : (Finset.range N).filter (fun n =>
        (lrSiteFreq A z r v (a + n) i).char =
        (lrSiteFreq A z r w (a + n) j).char) =
      (Finset.range N).filter (fun n => f (-((a + n : ℕ) : ℤ)) = 0) := by
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    change _ ↔
      (lrSiteFreq A z r v (a + n) i).char /
        (lrSiteFreq A z r w (a + n) j).char = 1
    exact div_eq_one.symm
  rw [he]
  exact le_trans (by exact_mod_cast lrReverse_count f a N) hbound

private lemma lrChoose_representatives (active : ℕ → Prop) (T : ℕ → ℕ → Prop)
    (hr : ∀ n, T n n)
    (hs : ∀ i j, T i j → T j i)
    (ht : ∀ i j k, T i j → T j k → T i k) :
    ∃ tag : ℕ → ℕ,
      (∀ v, active v → active (tag v) ∧ T (tag v) v) ∧
      ∀ v w, active v → active w → T v w → tag v = tag w := by
  let P := fun v j => active v → active j ∧ T j v
  have hex : ∀ v, ∃ j, P v j := fun v => ⟨v, fun hv => ⟨hv, hr v⟩⟩
  let tag := fun v => Nat.find (hex v)
  have htag : ∀ v, active v → active (tag v) ∧ T (tag v) v :=
    fun v => Nat.find_spec (hex v)
  refine ⟨tag, htag, ?_⟩
  intro v w hv hw h
  apply le_antisymm
  · apply Nat.find_min' (hex v)
    intro _
    exact ⟨(htag w hw).1, ht _ _ _ (htag w hw).2 (hs _ _ h)⟩
  · apply Nat.find_min' (hex w)
    intro _
    exact ⟨(htag v hv).1, ht _ _ _ (htag v hv).2 h⟩

private lemma lrUnion_count {n : ℕ} (N : ℕ)
    (E : Fin n → Fin n → ℕ → Prop) (F : ℕ → Prop)
    (B : ℝ)
    (hE : ∀ i j, (((Finset.range N).filter (E i j)).card : ℝ) ≤ B)
    (hF : ∀ t, F t → ∃ i j, E i j t) :
    (((Finset.range N).filter F).card : ℝ) ≤ (n : ℝ) ^ 2 * B := by
  let s := fun ij : Fin n × Fin n => (Finset.range N).filter (E ij.1 ij.2)
  have hsub : (Finset.range N).filter F ⊆ Finset.univ.biUnion s := by
    intro t ht
    obtain ⟨htN, htF⟩ := Finset.mem_filter.mp ht
    obtain ⟨i, j, he⟩ := hF t htF
    exact Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_univ _, Finset.mem_filter.mpr ⟨htN, he⟩⟩
  have hcard : ((Finset.range N).filter F).card ≤
      ∑ ij : Fin n × Fin n, (s ij).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ ij : Fin n × Fin n, ((s ij).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _ij : Fin n × Fin n, B :=
      Finset.sum_le_sum (fun ij _ => hE ij.1 ij.2)
    _ = _ := by simp [sq]

private lemma lrFinite_scores
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hkd : k ≤ d + 1) (hcomm : CommutingVerticalFamily S D)
    (hp : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (A : CellElementary (d := d) hk S D p)
    (M : ℕ) (hM : 1 ≤ M) (hAM : A.maxTerms ≤ M)
    (Z₀ : Set Z) (hinv : ∀ z ∈ Z₀, R z ∈ Z₀ ∧ R.symm z ∈ Z₀)
    (η : ℝ) (hη : 0 < η) (hreturn : lrReturnBound A Z₀ η) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ z ∈ Z₀, ∀ r : ℕ,
      ∃ (active : ℕ → Prop) (tag : ℕ → ℕ) (φ : ℕ → ℕ → G → ℂ),
        (∀ v u, Measurable (φ v u)) ∧
        (∀ v u x, ‖φ v u x‖ ≤ (M : ℝ)) ∧
        (∀ v w, tag v = tag w → ∀ u x, φ v u x = φ w u x) ∧
        (∀ v w, active v → active w → tag v ≠ tag w →
          ∀ a N : ℕ, 1 ≤ N →
          (((Finset.range N).filter (fun n =>
            (∫ x, φ v (a + n) x * starRingEnd ℂ (φ w (a + n) x) ∂mG) ≠ 0)).card : ℝ)
            ≤ C * (N : ℝ) ^ (1 - c)) ∧
        ∀ u n : ℕ, A.modulus ∣ r + u → ∀ x : G,
          ‖lrObservation A n (S.toFun^[n] (S.toFun^[u] (z, x))) -
            (if active (u + n) then φ (u + n) u x else 0)‖ ≤
              ((M : ℝ) + 1) * η := by
  obtain ⟨C, c, hC, hc, hcollision⟩ :=
    lrSite_collision_bound (S := S) (p := p) k hk
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨(M : ℝ) ^ 2 * C, c, by positivity, hc, ?_⟩
  intro z hz r
  let active := lrActive A z r
  let T := lrRelation d hk S D p z
  obtain ⟨tag, htag, hsame⟩ := lrChoose_representatives active T
    (lrRelation_refl hkd hcomm hp z)
    (fun _ _ => lrRelation_symm hcomm)
    (fun _ _ _ => lrRelation_trans hcomm)
  let Y := fun v u =>
    lrTrim (lrSiteCoeff A z r (tag v)) (lrSiteFreq A z r (tag v) u) η
  let φ := fun v u x =>
    if A.modulus ∣ r + u then Y v u x else 0
  have hclose : ∀ v, active v → ∀ u, A.modulus ∣ r + u →
      ∀ x, ‖lrSiteSum A z r (tag v) u x - lrSiteSum A z r v u x‖ ≤ η := by
    intro v hv u hu x
    exact lrSite_close hcomm A Z₀ hinv η hη.le hreturn z hz r
      (tag v) v u hu (htag v hv).1 hv (htag v hv).2 x
  refine ⟨active, tag, φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro v u
    by_cases hu : A.modulus ∣ r + u
    · simp only [φ, if_pos hu]
      exact (lrTrim_cont _ _ _).measurable
    · simp only [φ, if_neg hu]
      exact measurable_const
  · intro v u x
    by_cases hu : A.modulus ∣ r + u
    · simp only [φ, if_pos hu, Y]
      exact (lrTrim_bound _ (A.coeff_bound _ _) _ _ x).trans
        (by exact_mod_cast hAM)
    · simp [φ, hu]
  · intro v w he u x
    simp only [φ, Y, he]
  · intro v w hv hw hne a N hN
    have hn : ¬lrRelation d hk S D p z v w :=
      fun h => hne (hsame v w hv hw h)
    let E := fun (i j : Fin A.maxTerms) (n : ℕ) =>
      (lrSiteFreq A z r v (a + n) i).char =
      (lrSiteFreq A z r w (a + n) j).char
    let F := fun n : ℕ =>
      (∫ x, φ v (a + n) x * starRingEnd ℂ (φ w (a + n) x) ∂mG) ≠ 0
    have hE : ∀ i j, (((Finset.range N).filter (E i j)).card : ℝ) ≤
        C * (N : ℝ) ^ (1 - c) :=
      fun i j => hcollision d hkd D hcomm hp A z r v w hn i j a N hN
    have hF : ∀ n, F n → ∃ i j, E i j n := by
      intro n hfn
      by_contra! hdisj
      apply hfn
      by_cases hu : A.modulus ∣ r + (a + n)
      · simp only [φ, if_pos hu, Y]
        exact lrTrim_orthogonal mG η _ _ _ _ _ _ _ _
          (hclose v hv (a + n) hu) (hclose w hw (a + n) hu) hdisj
      · simp [φ, hu]
    change (((Finset.range N).filter F).card : ℝ) ≤ ((M : ℝ) ^ 2 * C) * (N : ℝ) ^ (1 - c)
    calc
      (((Finset.range N).filter F).card : ℝ)
        ≤ (A.maxTerms : ℝ) ^ 2 * (C * (N : ℝ) ^ (1 - c)) := by
          convert lrUnion_count N E F (C * (N : ℝ) ^ (1 - c)) hE hF
      _ ≤ (M : ℝ) ^ 2 * (C * (N : ℝ) ^ (1 - c)) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hAM) 2)
          (by positivity)
      _ = ((M : ℝ) ^ 2 * C) * (N : ℝ) ^ (1 - c) := by ring
  · intro u n hu x
    rw [lrSite_forward A z r u n hu x]
    by_cases hv : active (u + n)
    · have hv' : lrActive A z r (u + n) := hv
      rw [if_pos hv', if_pos hv]
      simp only [φ, if_pos hu, Y]
      exact lrTrim_approx hAM η hη.le _ _ _ _ (hclose _ hv u hu) x
    · have hv' : ¬lrActive A z r (u + n) := hv
      rw [if_neg hv', if_neg hv, sub_self, norm_zero]
      positivity

private structure LrCandStruct (K m : ℕ) where
  len : ℕ
  len_le : len ≤ m
  N : Fin len → ℕ
  N' : Fin len → ℕ
  bounds : ∀ i, 1 ≤ N i ∧ N i < N' i
  le_K : ∀ i, N' i ≤ K
  ordered : ∀ i j : Fin len, i < j → N' i ≤ N j

private def lrEmptyCand (K m : ℕ) : LrCandStruct K m where
  len := 0
  len_le := Nat.zero_le m
  N := Fin.elim0
  N' := Fin.elim0
  bounds := fun i => Fin.elim0 i
  le_K := fun i => Fin.elim0 i
  ordered := fun i => Fin.elim0 i

private def lrValidFor {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ) (c : LrCandStruct K m) : Prop :=
  ∀ i : Fin c.len, lam < ‖seq (c.N' i) - seq (c.N i)‖

private def LrCandStruct.toJumpList {K m : ℕ} {seq : ℕ → ℂ} {lam : ℝ}
    (c : LrCandStruct K m) (hv : lrValidFor seq lam c) : JumpList seq lam m where
  len := c.len
  len_le := c.len_le
  N := c.N
  N' := c.N'
  bounds := c.bounds
  ordered := c.ordered
  large := hv

private def lrCandCoveredCount {K m : ℕ} (M u : ℕ) (c : LrCandStruct K m) : ℕ :=
  (Finset.univ.filter (fun i : Fin c.len => IsCovered M u (c.N i) ∧ IsCovered M u (c.N' i))).card

private def lrAllVecs (K : ℕ) : (r : ℕ) → List (Fin r → ℕ)
  | 0 => [Fin.elim0]
  | r + 1 =>
    (List.range (K + 1)).flatMap (fun x =>
      (lrAllVecs K r).map (fun f => Fin.cases x f))

private lemma lrMem_allVecs {K r : ℕ} (g : Fin r → ℕ) (hg : ∀ i, g i ≤ K) :
    g ∈ lrAllVecs K r := by
  induction r with
  | zero =>
    have h0 : g = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [lrAllVecs, h0]
  | succ r ih =>
    simp only [lrAllVecs]
    rw [List.mem_flatMap]
    refine ⟨g 0, List.mem_range.mpr (Nat.lt_succ_of_le (hg 0)), ?_⟩
    rw [List.mem_map]
    refine ⟨fun i => g i.succ, ih _ (fun i => hg i.succ), ?_⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private def lrCandsOfLen (K m r : ℕ) (hr : r ≤ m) : List (LrCandStruct K m) :=
  (lrAllVecs K r).flatMap (fun N =>
    (lrAllVecs K r).filterMap (fun N' =>
      if h : (∀ i, 1 ≤ N i ∧ N i < N' i) ∧ (∀ i, N' i ≤ K) ∧
          (∀ i j : Fin r, i < j → N' i ≤ N j) then
        some ⟨r, hr, N, N', h.1, h.2.1, h.2.2⟩
      else
        none))

private lemma lrLen_of_mem_candsOfLen {K m r : ℕ} {hr : r ≤ m} {c : LrCandStruct K m}
    (hc : c ∈ lrCandsOfLen K m r hr) : c.len = r := by
  rw [lrCandsOfLen, List.mem_flatMap] at hc
  rcases hc with ⟨N, _, hc'⟩
  rw [List.mem_filterMap] at hc'
  rcases hc' with ⟨N', _, hif⟩
  split_ifs at hif with h <;> cases hif
  rfl

private lemma lrExists_mem_candsOfLen {K m r : ℕ} (hr : r ≤ m) {seq : ℕ → ℂ} {lam : ℝ}
    (N N' : Fin r → ℕ)
    (hb : ∀ i, 1 ≤ N i ∧ N i < N' i)
    (hK : ∀ i, N' i ≤ K)
    (hord : ∀ i j : Fin r, i < j → N' i ≤ N j)
    (hval : ∀ i, lam < ‖seq (N' i) - seq (N i)‖) :
    ∃ c ∈ lrCandsOfLen K m r hr, lrValidFor seq lam c := by
  have hNK : ∀ i, N i ≤ K := fun i => le_trans (le_of_lt (hb i).2) (hK i)
  have hcond : (∀ i, 1 ≤ N i ∧ N i < N' i) ∧ (∀ i, N' i ≤ K) ∧
      (∀ i j : Fin r, i < j → N' i ≤ N j) := ⟨hb, hK, hord⟩
  let c : LrCandStruct K m := ⟨r, hr, N, N', hb, hK, hord⟩
  refine ⟨c, ?_, hval⟩
  rw [lrCandsOfLen, List.mem_flatMap]
  refine ⟨N, lrMem_allVecs N hNK, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨N', lrMem_allVecs N' hK, ?_⟩
  rw [dif_pos hcond]

private def lrAllCandsUpTo (K m : ℕ) : (r : ℕ) → r ≤ m → List (LrCandStruct K m)
  | 0, _ => lrCandsOfLen K m 0 (Nat.zero_le m)
  | r + 1, hr => lrCandsOfLen K m (r + 1) hr ++ lrAllCandsUpTo K m r (Nat.le_of_succ_le hr)

private def lrPickCand {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ) :
    List (LrCandStruct K m) → LrCandStruct K m
  | [] => lrEmptyCand K m
  | c :: cs => if lrValidFor seq lam c then c else lrPickCand seq lam cs

private lemma lrValidFor_pickCand {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ)
    (cs : List (LrCandStruct K m)) : lrValidFor seq lam (lrPickCand seq lam cs) := by
  induction cs with
  | nil => intro i; exact Fin.elim0 i
  | cons c cs ih =>
    simp only [lrPickCand]
    split_ifs with h
    · exact h
    · exact ih

private lemma lrPickCand_mem_of_exists {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ)
    {cs : List (LrCandStruct K m)} (cs' : List (LrCandStruct K m))
    (hex : ∃ c ∈ cs, lrValidFor seq lam c) :
    lrPickCand seq lam (cs ++ cs') ∈ cs := by
  induction cs with
  | nil => rcases hex with ⟨_, hmem, _⟩; cases hmem
  | cons c cs ih =>
    simp only [List.cons_append, lrPickCand]
    split_ifs with hc
    · exact List.mem_cons_self
    · rcases hex with ⟨c₀, hmem₀, hval₀⟩
      rcases List.mem_cons.mp hmem₀ with rfl | htail
      · exact absurd hval₀ hc
      · exact List.mem_cons_of_mem c (ih ⟨c₀, htail, hval₀⟩)

private lemma lrPickCand_append_of_forall_not {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ)
    {cs : List (LrCandStruct K m)} (cs' : List (LrCandStruct K m))
    (hall : ∀ c ∈ cs, ¬ lrValidFor seq lam c) :
    lrPickCand seq lam (cs ++ cs') = lrPickCand seq lam cs' := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, lrPickCand]
    rw [if_neg (hall c List.mem_cons_self)]
    exact ih (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))

private lemma lrLe_len_pickCand_allCandsUpTo {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ)
    (r_max : ℕ) (hr : r_max ≤ m) {r₀ : ℕ} (hr₀_le : r₀ ≤ r_max) (hr₀ : r₀ ≤ m)
    (hex : ∃ c ∈ lrCandsOfLen K m r₀ hr₀, lrValidFor seq lam c) :
    r₀ ≤ (lrPickCand seq lam (lrAllCandsUpTo K m r_max hr)).len := by
  induction r_max with
  | zero =>
    have hr0 : r₀ = 0 := Nat.eq_zero_of_le_zero hr₀_le
    subst hr0
    exact Nat.zero_le _
  | succ r ih =>
    simp only [lrAllCandsUpTo]
    by_cases hex1 : ∃ c ∈ lrCandsOfLen K m (r + 1) hr, lrValidFor seq lam c
    · have hmem := lrPickCand_mem_of_exists seq lam
        (lrAllCandsUpTo K m r (Nat.le_of_succ_le hr)) hex1
      rw [lrLen_of_mem_candsOfLen hmem]
      exact hr₀_le
    · have hall : ∀ c ∈ lrCandsOfLen K m (r + 1) hr, ¬ lrValidFor seq lam c :=
        fun c hc hvc => hex1 ⟨c, hc, hvc⟩
      rw [lrPickCand_append_of_forall_not seq lam _ hall]
      rcases eq_or_lt_of_le hr₀_le with rfl | hlt
      · exact absurd hex hex1
      · exact ih (Nat.le_of_succ_le hr) (Nat.le_of_lt_succ hlt)

private lemma lrMeasurable_map_pickCand {Ω : Type*} [MeasurableSpace Ω]
    {β : Type*} [MeasurableSpace β] {K m : ℕ}
    (A : ℕ → Ω → ℂ) (hA : ∀ N, Measurable (A N)) (lam : ℝ)
    (F : LrCandStruct K m → β) (cs : List (LrCandStruct K m)) :
    Measurable (fun z : Ω => F (lrPickCand (fun N => A N z) lam cs)) := by
  induction cs with
  | nil =>
    simp only [lrPickCand]
    exact measurable_const
  | cons c cs ih =>
    have hset : {z : Ω | lrValidFor (fun N => A N z) lam c} =
        ⋂ i : Fin c.len, {z : Ω | lam < ‖A (c.N' i) z - A (c.N i) z‖} := by
      ext z; simp [lrValidFor]
    have hmeas_set : MeasurableSet {z : Ω | lrValidFor (fun N => A N z) lam c} := by
      rw [hset]
      refine MeasurableSet.iInter fun i => ?_
      have hnorm : Measurable (fun z : Ω => ‖A (c.N' i) z - A (c.N i) z‖) :=
        continuous_norm.measurable.comp ((hA (c.N' i)).sub (hA (c.N i)))
      exact measurableSet_lt measurable_const hnorm
    have hfun : (fun z : Ω => F (lrPickCand (fun N => A N z) lam (c :: cs))) =
        (fun z : Ω => if lrValidFor (fun N => A N z) lam c then F c
          else F (lrPickCand (fun N => A N z) lam cs)) := by
      funext z
      simp only [lrPickCand]
      exact apply_ite F _ _ _
    rw [hfun]
    exact Measurable.ite hmeas_set measurable_const ih

private def lrChosenCand (K : ℕ) (lam : ℝ) (m : ℕ) (seq : ℕ → ℂ) : LrCandStruct K m :=
  lrPickCand seq lam (lrAllCandsUpTo K m m le_rfl)

private lemma lrThree_le_clog_eight {N : ℕ} (hN : 1 ≤ N) : 3 ≤ Nat.clog 2 (8 * N) := by
  calc 3 = Nat.clog 2 (2 ^ 3) := (Nat.clog_pow 2 3 Nat.one_lt_two).symm
    _ ≤ Nat.clog 2 (8 * N) := Nat.clog_mono_right 2 (by omega)

private lemma lrLe_two_pow_clog_sub_three {N : ℕ} (hN : 1 ≤ N) :
    N ≤ 2 ^ (Nat.clog 2 (8 * N) - 3) := by
  have hl3 : 3 ≤ Nat.clog 2 (8 * N) := lrThree_le_clog_eight hN
  have h8 : 8 * N ≤ 2 ^ Nat.clog 2 (8 * N) := Nat.le_pow_clog Nat.one_lt_two (8 * N)
  have hpow : 2 ^ Nat.clog 2 (8 * N) = 8 * 2 ^ (Nat.clog 2 (8 * N) - 3) := by
    calc 2 ^ Nat.clog 2 (8 * N)
        = 2 ^ (3 + (Nat.clog 2 (8 * N) - 3)) := by rw [Nat.add_sub_of_le hl3]
      _ = 2 ^ 3 * 2 ^ (Nat.clog 2 (8 * N) - 3) := pow_add 2 3 _
      _ = 8 * 2 ^ (Nat.clog 2 (8 * N) - 3) := by norm_num
  rw [hpow] at h8
  omega

private lemma lrIsCovered_of_mod_add_lt {K N u : ℕ} (hN1 : 1 ≤ N) (hNK : N ≤ K)
    (hmod : u % leastPow2Ge8 N + N < leastPow2Ge8 N) :
    IsCovered (Nat.clog 2 (8 * K)) u N := by
  set M := Nat.clog 2 (8 * K)
  set l := Nat.clog 2 (8 * N)
  have hlM : l ≤ M := Nat.clog_mono_right 2 (by omega)
  have hL_le : leastPow2Ge8 N ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hlM
  refine ⟨hN1, hL_le, ?_⟩
  intro v hv
  simp only [Finset.mem_Icc] at hv
  simp only [dyadicCell, Finset.mem_Ico]
  have hsub : M - (M - l) = l := Nat.sub_sub_self hlM
  rw [hsub]
  change (u / leastPow2Ge8 N) * leastPow2Ge8 N ≤ v ∧
    v < (u / leastPow2Ge8 N + 1) * leastPow2Ge8 N
  have hdiv : leastPow2Ge8 N * (u / leastPow2Ge8 N) + u % leastPow2Ge8 N = u :=
    Nat.div_add_mod u (leastPow2Ge8 N)
  have hmul_comm : (u / leastPow2Ge8 N) * leastPow2Ge8 N =
      leastPow2Ge8 N * (u / leastPow2Ge8 N) := Nat.mul_comm _ _
  have hmul_succ : (u / leastPow2Ge8 N + 1) * leastPow2Ge8 N =
      leastPow2Ge8 N * (u / leastPow2Ge8 N) + leastPow2Ge8 N := by ring
  omega

private lemma lrCard_not_isCovered_le {K N : ℕ} (hN1 : 1 ≤ N) (hNK : N ≤ K) :
    ((Finset.range (2 ^ Nat.clog 2 (8 * K))).filter
      (fun u => ¬ IsCovered (Nat.clog 2 (8 * K)) u N)).card
      ≤ 2 ^ (Nat.clog 2 (8 * K) - 3) := by
  set M := Nat.clog 2 (8 * K)
  set l := Nat.clog 2 (8 * N)
  set L := leastPow2Ge8 N
  have hl3 : 3 ≤ l := lrThree_le_clog_eight hN1
  have hlM : l ≤ M := Nat.clog_mono_right 2 (by omega)
  have hNl : N ≤ 2 ^ (l - 3) := lrLe_two_pow_clog_sub_three hN1
  have hL_pos : 0 < L := Nat.pow_pos (by norm_num)
  have hNL : N ≤ L := hNl.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le l 3))
  set Q := 2 ^ (M - l)
  have hQL : Q * L = 2 ^ M := by
    dsimp only [Q, L, leastPow2Ge8]
    rw [← pow_add, Nat.sub_add_cancel hlM]
  let S : Finset (ℕ × ℕ) := (Finset.range Q) ×ˢ (Finset.Ico (L - N) L)
  let img : Finset ℕ := S.image (fun p => p.1 * L + p.2)
  have hsub : (Finset.range (2 ^ M)).filter (fun u => ¬ IsCovered M u N) ⊆ img := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hnot_mod : ¬ (u % L + N < L) := fun hmod => hu.2 (lrIsCovered_of_mod_add_lt hN1 hNK hmod)
    simp only [img, S, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
    refine ⟨(u / L, u % L), ⟨?_, ?_, Nat.mod_lt u hL_pos⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hL_pos, hQL]
      exact hu.1
    · omega
    · calc (u / L) * L + u % L = L * (u / L) + u % L := by rw [Nat.mul_comm]
        _ = u := Nat.div_add_mod u L
  calc ((Finset.range (2 ^ M)).filter (fun u => ¬ IsCovered M u N)).card
      ≤ img.card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ = Q * N := by
        simp only [S, Finset.card_product, Finset.card_range, Nat.card_Ico]
        rw [Nat.sub_sub_self hNL]
    _ ≤ 2 ^ (M - l) * 2 ^ (l - 3) := Nat.mul_le_mul_left Q hNl
    _ = 2 ^ (M - 3) := by
        rw [← pow_add]
        congr 1
        omega

private lemma lrThree_mul_le_card_covered_both {K N N' : ℕ}
    (hN1 : 1 ≤ N) (hNK : N ≤ K) (hN'1 : 1 ≤ N') (hN'K : N' ≤ K) :
    3 * 2 ^ (Nat.clog 2 (8 * K) - 2) ≤
      ((Finset.range (2 ^ Nat.clog 2 (8 * K))).filter
        (fun u => IsCovered (Nat.clog 2 (8 * K)) u N ∧
          IsCovered (Nat.clog 2 (8 * K)) u N')).card := by
  set M := Nat.clog 2 (8 * K)
  have hK1 : 1 ≤ K := hN1.trans hNK
  have hM3 : 3 ≤ M := lrThree_le_clog_eight hK1
  let U := Finset.range (2 ^ M)
  let Good := U.filter (fun u => IsCovered M u N ∧ IsCovered M u N')
  let Bad1 := U.filter (fun u => ¬ IsCovered M u N)
  let Bad2 := U.filter (fun u => ¬ IsCovered M u N')
  have hcov : U ⊆ Good ∪ (Bad1 ∪ Bad2) := by
    intro u hu
    simp only [Good, Bad1, Bad2, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : IsCovered M u N
    · by_cases h2 : IsCovered M u N'
      · exact Or.inl ⟨hu, h1, h2⟩
      · exact Or.inr (Or.inr ⟨hu, h2⟩)
    · exact Or.inr (Or.inl ⟨hu, h1⟩)
  have hcardU : U.card ≤ Good.card + Bad1.card + Bad2.card := by
    calc U.card ≤ (Good ∪ (Bad1 ∪ Bad2)).card := Finset.card_le_card hcov
      _ ≤ Good.card + (Bad1 ∪ Bad2).card := Finset.card_union_le _ _
      _ ≤ Good.card + (Bad1.card + Bad2.card) := add_le_add le_rfl (Finset.card_union_le _ _)
      _ = Good.card + Bad1.card + Bad2.card := by omega
  have hB1 : Bad1.card ≤ 2 ^ (M - 3) := lrCard_not_isCovered_le hN1 hNK
  have hB2 : Bad2.card ≤ 2 ^ (M - 3) := lrCard_not_isCovered_le hN'1 hN'K
  have hU_eq : U.card = 8 * 2 ^ (M - 3) := by
    rw [Finset.card_range]
    calc 2 ^ M = 2 ^ (3 + (M - 3)) := by rw [Nat.add_sub_of_le hM3]
      _ = 2 ^ 3 * 2 ^ (M - 3) := pow_add 2 3 _
      _ = 8 * 2 ^ (M - 3) := by norm_num
  have hM2_eq : 2 ^ (M - 2) = 2 * 2 ^ (M - 3) := by
    have hsub2 : M - 2 = 1 + (M - 3) := by omega
    rw [hsub2, pow_add, pow_one]
  change 3 * 2 ^ (M - 2) ≤ Good.card
  omega

private lemma lrThree_mul_len_le_sum_candCoveredCount {K m : ℕ} (c : LrCandStruct K m) :
    3 * 2 ^ (Nat.clog 2 (8 * K) - 2) * c.len ≤
      ∑ u ∈ Finset.range (2 ^ Nat.clog 2 (8 * K)),
        lrCandCoveredCount (Nat.clog 2 (8 * K)) u c := by
  set M := Nat.clog 2 (8 * K)
  have hsum_eq : ∑ u ∈ Finset.range (2 ^ M), lrCandCoveredCount M u c =
      ∑ i : Fin c.len, ((Finset.range (2 ^ M)).filter
        (fun u => IsCovered M u (c.N i) ∧ IsCovered M u (c.N' i))).card := by
    simp only [lrCandCoveredCount, Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum_eq]
  have hbound : ∀ i ∈ (Finset.univ : Finset (Fin c.len)),
      3 * 2 ^ (M - 2) ≤ ((Finset.range (2 ^ M)).filter
        (fun u => IsCovered M u (c.N i) ∧ IsCovered M u (c.N' i))).card := by
    intro i _
    have hb := c.bounds i
    have hK := c.le_K i
    exact lrThree_mul_le_card_covered_both hb.1 (le_trans (le_of_lt hb.2) hK)
      (le_of_lt (lt_of_le_of_lt hb.1 hb.2)) hK
  calc 3 * 2 ^ (M - 2) * c.len
      = ∑ _i : Fin c.len, 3 * 2 ^ (M - 2) := by
          simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin c.len, ((Finset.range (2 ^ M)).filter
          (fun u => IsCovered M u (c.N i) ∧ IsCovered M u (c.N' i))).card :=
        Finset.sum_le_sum hbound

private lemma lrIntegrable_finset_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma lrIntegral_finset_sum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (lrIntegrable_finset_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private def lrExactTagSystem
    (mG : Measure G) [IsProbabilityMeasure mG]
    (M_dy M_b : ℕ) (hMb : 1 ≤ M_b) (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (active : ℕ → Prop) (tag : ℕ → ℕ) (φ : ℕ → ℕ → G → ℂ)
    (hφ_m : ∀ v u, Measurable (φ v u))
    (hφ_b : ∀ v u x, ‖φ v u x‖ ≤ (M_b : ℝ))
    (hφ_tag : ∀ v w, tag v = tag w → ∀ u x, φ v u x = φ w u x)
    (hφ_orth : ∀ v w, active v → active w → tag v ≠ tag w →
      ∀ a N : ℕ, 1 ≤ N →
      (((Finset.range N).filter (fun n =>
        (∫ x, φ v (a + n) x * starRingEnd ℂ (φ w (a + n) x) ∂mG) ≠ 0)).card : ℝ)
        ≤ C * (N : ℝ) ^ (1 - c)) :
    DyadicGroupingSystem M_dy mG
      (fun v => if active v then 1 else 0)
      (fun v u x => ((M_b : ℂ)⁻¹) * φ v u x)
      (1 + C) (min 1 c) := by
  let b : ℕ → ℝ := fun v => if active v then 1 else 0
  let ψ : ℕ → ℕ → G → ℂ := fun v u x => ((M_b : ℂ)⁻¹) * φ v u x
  let a_exp : ℝ := min 1 c
  have ha_pos : 0 < a_exp := lt_min zero_lt_one hc
  have ha_le1 : a_exp ≤ 1 := min_le_left 1 c
  have ha_lec : a_exp ≤ c := min_le_right 1 c
  have hMb_pos : (0 : ℝ) < (M_b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hψ_m (v u : ℕ) : Measurable (ψ v u) := measurable_const.mul (hφ_m v u)
  have hψ_b (v u : ℕ) (x : G) : ‖ψ v u x‖ ≤ 1 := by
    dsimp only [ψ]
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hMb_pos, mul_one]
    exact hφ_b v u x
  let cell (k v : ℕ) : Finset ℕ := dyadicCell M_dy k (v / 2 ^ (M_dy - k))
  let tagWt (k v : ℕ) : ℝ :=
    ∑ w ∈ (cell k v).filter (fun w => active w ∧ tag w = tag v), b w
  let bornAt (r k v : ℕ) : Prop :=
    k ≤ M_dy ∧ active v ∧ ((2 : ℝ)⁻¹ ^ (r + 1)) * (2 ^ (M_dy - k) : ℝ) ≤ tagWt k v
  let birthLevel (r v : ℕ) : ℕ :=
    if h : ∃ k, bornAt r k v then Nat.find h else M_dy + 1
  let label (r v : ℕ) : ℕ :=
    Nat.pair (Nat.pair (birthLevel r v) (v / 2 ^ (M_dy - birthLevel r v))) (tag v)
  let rep (_r p u : ℕ) (x : G) : ℂ :=
    if h : ∃ v, tag v = p.unpair.2 then ψ (Classical.choose h) u x else 0
  have hdiv_cell (k k₀ v w : ℕ) (hkk₀ : k ≤ k₀) (hk₀M : k₀ ≤ M_dy)
      (hw : w ∈ cell k₀ v) : w / 2 ^ (M_dy - k) = v / 2 ^ (M_dy - k) := by
    simp only [cell, dyadicCell, Finset.mem_Ico] at hw
    have hw_div : w / 2 ^ (M_dy - k₀) = v / 2 ^ (M_dy - k₀) := by
      have hpos : 0 < 2 ^ (M_dy - k₀) := Nat.pow_pos (by norm_num)
      have h1 : v / 2 ^ (M_dy - k₀) ≤ w / 2 ^ (M_dy - k₀) :=
        (Nat.le_div_iff_mul_le hpos).mpr hw.1
      have h2 : w / 2 ^ (M_dy - k₀) < v / 2 ^ (M_dy - k₀) + 1 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr hw.2
      omega
    have hpow : 2 ^ (M_dy - k) = 2 ^ (M_dy - k₀) * 2 ^ (k₀ - k) := by
      rw [← pow_add]
      congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hw_div]
  refine
    { hC := by positivity
      ha := ha_pos
      hb_nonneg := fun v => by split_ifs <;> norm_num
      hb_le_one := fun v => by split_ifs <;> norm_num
      hφ_meas := hψ_m
      hφ_bound := hψ_b
      birthLevel := birthLevel
      label := label
      rep := rep
      hrep_meas := fun r p u => by
        dsimp only [rep]
        split_ifs with h
        · exact hψ_m _ u
        · exact measurable_const
      hrep_bound := fun r p u x => by
        dsimp only [rep]
        split_ifs with h
        · exact hψ_b _ u x
        · simp
      birth_node_unique := fun r v w _ _ _ _ hlab => by
        dsimp only [label] at hlab
        have h1 := (Nat.pair_eq_pair.mp hlab).1
        exact Nat.pair_eq_pair.mp h1
      birth_weight := fun r v _ hbl => by
        have hex : ∃ k, bornAt r k v := by
          by_contra hno
          have : birthLevel r v = M_dy + 1 := dif_neg hno
          omega
        have hk₀_eq : birthLevel r v = Nat.find hex := dif_pos hex
        set k₀ := birthLevel r v
        have hspec : bornAt r k₀ v := hk₀_eq ▸ Nat.find_spec hex
        have hsub : (cell k₀ v).filter (fun w => active w ∧ tag w = tag v) ⊆
            (cell k₀ v).filter (fun w => birthLevel r w = k₀ ∧ label r w = label r v) := by
          intro w hw
          rw [Finset.mem_filter] at hw ⊢
          refine ⟨hw.1, ?_, ?_⟩
          · have hsame_born : ∀ k ≤ k₀, bornAt r k w ↔ bornAt r k v := by
              intro k hk
              have hceq : cell k w = cell k v := by
                dsimp only [cell]
                rw [hdiv_cell k k₀ v w hk hbl hw.1]
              have hweq : tagWt k w = tagWt k v := by
                dsimp only [tagWt]
                rw [hceq, hw.2.2]
              simp only [bornAt, hweq, hw.2.1, hspec.2.1]
            have hexw : ∃ k, bornAt r k w := ⟨k₀, (hsame_born k₀ le_rfl).mpr hspec⟩
            have hfind_le : Nat.find hexw ≤ k₀ :=
              Nat.find_min' hexw ((hsame_born k₀ le_rfl).mpr hspec)
            have hfind_ge : k₀ ≤ Nat.find hexw := by
              rw [hk₀_eq]
              exact Nat.find_min' hex ((hsame_born _ hfind_le).mp (Nat.find_spec hexw))
            rw [show birthLevel r w = Nat.find hexw from dif_pos hexw]
            omega
          · have hblw : birthLevel r w = k₀ := by
              have hsame_born : ∀ k ≤ k₀, bornAt r k w ↔ bornAt r k v := by
                intro k hk
                have hceq : cell k w = cell k v := by
                  dsimp only [cell]
                  rw [hdiv_cell k k₀ v w hk hbl hw.1]
                have hweq : tagWt k w = tagWt k v := by
                  dsimp only [tagWt]
                  rw [hceq, hw.2.2]
                simp only [bornAt, hweq, hw.2.1, hspec.2.1]
              have hexw : ∃ k, bornAt r k w := ⟨k₀, (hsame_born k₀ le_rfl).mpr hspec⟩
              have hfind_le : Nat.find hexw ≤ k₀ :=
                Nat.find_min' hexw ((hsame_born k₀ le_rfl).mpr hspec)
              have hfind_ge : k₀ ≤ Nat.find hexw := by
                rw [hk₀_eq]
                exact Nat.find_min' hex ((hsame_born _ hfind_le).mp (Nat.find_spec hexw))
              rw [show birthLevel r w = Nat.find hexw from dif_pos hexw]
              omega
            dsimp only [label]
            rw [hblw, hdiv_cell k₀ k₀ v w le_rfl hbl hw.1, hw.2.2]
        exact hspec.2.2.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => by
          dsimp only [b]; split_ifs <;> norm_num)
      approx_on_birth := fun r v _ _ u _ x => by
        have hex : ∃ w, tag w = (label r v).unpair.2 := ⟨v, by simp [label]⟩
        have hrep_eq : rep r (label r v) u x = ψ (Classical.choose hex) u x := dif_pos hex
        have htag_eq : tag (Classical.choose hex) = tag v := by
          simpa [label] using Classical.choose_spec hex
        rw [hrep_eq]
        have hψ_eq : ψ v u x = ψ (Classical.choose hex) u x := by
          dsimp only [ψ]
          rw [hφ_tag v (Classical.choose hex) htag_eq.symm u x]
        change ‖ψ v u x - ψ (Classical.choose hex) u x‖ ≤ _
        rw [hψ_eq, sub_self, norm_zero]
        positivity
      residual_bound := fun r k q hkM hq B hBI => by
        set I := dyadicCell M_dy k q
        set L : ℕ := 2 ^ (M_dy - k)
        have hI_card : I.card = L := by
          simp only [I, dyadicCell, Nat.card_Ico, L]
          have : (q + 1) * 2 ^ (M_dy - k) = q * 2 ^ (M_dy - k) + 2 ^ (M_dy - k) := by ring
          rw [this, Nat.add_sub_cancel_left]
        have hL_pos : 0 < L := Nat.pow_pos (by norm_num)
        have hLr_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
        let U : Finset ℕ := B.filter (fun v => k < birthLevel r v ∧ active v)
        have hsum_eq (u : ℕ) (x : G) :
            ∑ v ∈ B.filter (fun v => k < birthLevel r v), (b v : ℂ) * ψ v u x =
              ∑ v ∈ U, ψ v u x := by
          have hsub : U ⊆ B.filter (fun v => k < birthLevel r v) := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, hv.2.1⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun v hv => ?_
            have ha : active v := (Finset.mem_filter.mp hv).2.2
            dsimp only [b]
            rw [if_pos ha, Complex.ofReal_one, one_mul]
          · intro v hv hnotU
            rw [Finset.mem_filter] at hv
            have hna : ¬ active v := fun ha => hnotU (Finset.mem_filter.mpr ⟨hv.1, hv.2, ha⟩)
            dsimp only [b]
            rw [if_neg hna, Complex.ofReal_zero, zero_mul]
        change ((I.card : ℝ)⁻¹) * ∑ u ∈ I,
          ∫ x, ‖((I.card : ℂ)⁻¹) *
            ∑ v ∈ B.filter (fun v => k < birthLevel r v), (b v : ℂ) * ψ v u x‖ ^ 2 ∂mG ≤ _
        simp_rw [hsum_eq, hI_card]
        by_cases hU_empty : U = ∅
        · rw [hU_empty]
          simp only [Finset.sum_empty, mul_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
            integral_zero, Finset.sum_const_zero, mul_zero]
          positivity
        · obtain ⟨v₀, hv₀⟩ := Finset.nonempty_iff_ne_empty.mpr hU_empty
          have hcell_eq (v : ℕ) (hv : v ∈ U) : cell k v = I := by
            have hvI : v ∈ I := hBI (Finset.mem_filter.mp hv).1
            simp only [I, dyadicCell, Finset.mem_Ico] at hvI
            have hdiv : v / L = q := by
              have h1 : q ≤ v / L := (Nat.le_div_iff_mul_le hL_pos).mpr hvI.1
              have h2 : v / L < q + 1 := (Nat.div_lt_iff_lt_mul hL_pos).mpr hvI.2
              omega
            dsimp only [cell, I]
            rw [hdiv]
          have hlt_wt (v : ℕ) (hv : v ∈ U) :
              tagWt k v < ((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) := by
            have hmem := Finset.mem_filter.mp hv
            have hnot_born : ¬ bornAt r k v := by
              intro hb
              have hex : ∃ k', bornAt r k' v := ⟨k, hb⟩
              have hle : birthLevel r v ≤ k := by
                rw [show birthLevel r v = Nat.find hex from dif_pos hex]
                exact Nat.find_min' hex hb
              omega
            by_contra hge
            push_neg at hge
            exact hnot_born ⟨hkM, hmem.2.2, by simpa [L] using hge⟩
          have hv₀_wt : (1 : ℝ) ≤ tagWt k v₀ := by
            have hv₀_mem : v₀ ∈ (cell k v₀).filter (fun w => active w ∧ tag w = tag v₀) := by
              rw [Finset.mem_filter, hcell_eq v₀ hv₀]
              exact ⟨hBI (Finset.mem_filter.mp hv₀).1, (Finset.mem_filter.mp hv₀).2.2, rfl⟩
            have h1 : b v₀ ≤ tagWt k v₀ :=
              Finset.single_le_sum (fun w _ => by dsimp only [b]; split_ifs <;> norm_num) hv₀_mem
            have ha0 : active v₀ := (Finset.mem_filter.mp hv₀).2.2
            simpa [b, ha0] using h1
          have hδ_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (r + 1) := by positivity
          have hδ_le1 : (2 : ℝ)⁻¹ ^ (r + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
          have hL_inv_lt : (L : ℝ)⁻¹ < (2 : ℝ)⁻¹ ^ (r + 1) := by
            have h1 : (1 : ℝ) < ((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) :=
              lt_of_le_of_lt hv₀_wt (hlt_wt v₀ hv₀)
            rw [inv_lt_iff_one_lt_mul₀ hLr_pos]
            linarith
          have hU_tag_card (v : ℕ) (hv : v ∈ U) :
              ((U.filter (fun w => tag w = tag v)).card : ℝ) ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) := by
            have hsub : U.filter (fun w => tag w = tag v) ⊆
                (cell k v).filter (fun w => active w ∧ tag w = tag v) := by
              intro w hw
              rw [Finset.mem_filter] at hw ⊢
              rw [hcell_eq v hv]
              exact ⟨hBI (Finset.mem_filter.mp hw.1).1, (Finset.mem_filter.mp hw.1).2.2, hw.2⟩
            have hsum_eq' : ∑ w ∈ U.filter (fun w => tag w = tag v), b w =
                ((U.filter (fun w => tag w = tag v)).card : ℝ) := by
              calc ∑ w ∈ U.filter (fun w => tag w = tag v), b w
                  = ∑ _w ∈ U.filter (fun w => tag w = tag v), (1 : ℝ) :=
                    Finset.sum_congr rfl fun w hw => by
                      have ha : active w := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.2
                      dsimp only [b]; exact if_pos ha
                _ = ((U.filter (fun w => tag w = tag v)).card : ℝ) := by simp
            rw [← hsum_eq']
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => by
              dsimp only [b]; split_ifs <;> norm_num).trans (hlt_wt v hv).le
          have hU_card : (U.card : ℝ) ≤ (L : ℝ) := by
            have hsub : U ⊆ I := (Finset.filter_subset _ _).trans hBI
            rw [← hI_card]
            exact_mod_cast Finset.card_le_card hsub
          -- Expand mean square into double sum over U × U
          have hint_pair (u v w : ℕ) :
              Integrable (fun x : G => ψ v u x * starRingEnd ℂ (ψ w u x)) mG :=
            Integrable.mono' (integrable_const (1 : ℝ))
              (((hψ_m v u).mul (Complex.continuous_conj.measurable.comp (hψ_m w u))).aestronglyMeasurable)
              (Eventually.of_forall fun x => by
                rw [norm_mul, RCLike.norm_conj]
                calc ‖ψ v u x‖ * ‖ψ w u x‖ ≤ 1 * 1 :=
                      mul_le_mul (hψ_b v u x) (hψ_b w u x) (norm_nonneg _) zero_le_one
                  _ = 1 := one_mul 1)
          have hint_re (u v w : ℕ) :
              Integrable (fun x : G => (ψ v u x * starRingEnd ℂ (ψ w u x)).re) mG :=
            Complex.reCLM.integrable_comp (hint_pair u v w)
          have hinner_eq (u : ℕ) :
              ∫ x, ‖((L : ℂ)⁻¹) * ∑ v ∈ U, ψ v u x‖ ^ 2 ∂mG =
                ((L : ℝ) ^ 2)⁻¹ * ∑ v ∈ U, ∑ w ∈ U,
                  (∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG).re := by
            have hpt (x : G) :
                ‖((L : ℂ)⁻¹) * ∑ v ∈ U, ψ v u x‖ ^ 2 =
                  ((L : ℝ) ^ 2)⁻¹ *
                    ∑ v ∈ U, ∑ w ∈ U, (ψ v u x * starRingEnd ℂ (ψ w u x)).re := by
              rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
              congr 1
              have h1 : ‖∑ v ∈ U, ψ v u x‖ ^ 2 =
                  ((∑ v ∈ U, ψ v u x) * starRingEnd ℂ (∑ w ∈ U, ψ w u x)).re := by
                rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
              rw [h1, map_sum, Finset.sum_mul]
              simp_rw [Finset.mul_sum]
              rw [Complex.re_sum]
              exact Finset.sum_congr rfl fun v _ => Complex.re_sum _ _
            simp_rw [hpt]
            rw [integral_const_mul,
              lrIntegral_finset_sum U fun v _ => lrIntegrable_finset_sum U fun w _ => hint_re u v w]
            congr 1
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [lrIntegral_finset_sum U fun w _ => hint_re u v w]
            exact Finset.sum_congr rfl fun w _ => Complex.reCLM.integral_comp_comm (hint_pair u v w)
          simp_rw [hinner_eq]
          rw [← Finset.mul_sum, ← mul_assoc]
          have hpair_norm_le (u v w : ℕ) :
              (∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG).re ≤
                ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ := Complex.re_le_norm _
          have hpair_le1 (u v w : ℕ) :
              ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ ≤ 1 := by
            calc ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖
                ≤ ∫ x, ‖ψ v u x * starRingEnd ℂ (ψ w u x)‖ ∂mG := norm_integral_le_integral_norm _
              _ ≤ ∫ _x : G, (1 : ℝ) ∂mG :=
                  integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
                    (integrable_const 1) (Eventually.of_forall fun x => by
                      dsimp only
                      rw [norm_mul, RCLike.norm_conj]
                      calc ‖ψ v u x‖ * ‖ψ w u x‖ ≤ 1 * 1 :=
                            mul_le_mul (hψ_b v u x) (hψ_b w u x) (norm_nonneg _) zero_le_one
                        _ = 1 := one_mul 1)
              _ = 1 := by simp
          have htriple :
              ∑ u ∈ I, ∑ v ∈ U, ∑ w ∈ U, (∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG).re ≤
                ∑ v ∈ U, ∑ w ∈ U, ∑ u ∈ I, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ := by
            calc ∑ u ∈ I, ∑ v ∈ U, ∑ w ∈ U, (∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG).re
                ≤ ∑ u ∈ I, ∑ v ∈ U, ∑ w ∈ U, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ :=
                  Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
                    Finset.sum_le_sum fun w _ => hpair_norm_le u v w
              _ = ∑ v ∈ U, ∑ u ∈ I, ∑ w ∈ U, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ :=
                  Finset.sum_comm
              _ = ∑ v ∈ U, ∑ w ∈ U, ∑ u ∈ I, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ :=
                  Finset.sum_congr rfl fun v _ => Finset.sum_comm
          have hdiff_bound (v w : ℕ) (hv : v ∈ U) (hw : w ∈ U) (hne : tag v ≠ tag w) :
              ∑ u ∈ I, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ ≤ C * (L : ℝ) ^ (1 - c) := by
            have hI_img : I = (Finset.range L).image (fun n => q * L + n) := by
              ext u
              simp only [I, dyadicCell, L, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨h1, h2⟩
                refine ⟨u - q * 2 ^ (M_dy - k), ?_, by omega⟩
                have : (q + 1) * 2 ^ (M_dy - k) = q * 2 ^ (M_dy - k) + 2 ^ (M_dy - k) := by ring
                omega
              · rintro ⟨n, hn, rfl⟩
                have : (q + 1) * 2 ^ (M_dy - k) = q * 2 ^ (M_dy - k) + 2 ^ (M_dy - k) := by ring
                omega
            rw [hI_img, Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h]
            have hle_ind (n : ℕ) :
                ‖∫ x, ψ v (q * L + n) x * starRingEnd ℂ (ψ w (q * L + n) x) ∂mG‖ ≤
                  if (∫ x, φ v (q * L + n) x * starRingEnd ℂ (φ w (q * L + n) x) ∂mG) ≠ 0
                  then (1 : ℝ) else 0 := by
              split_ifs with hne0
              · exact hpair_le1 (q * L + n) v w
              · push_neg at hne0
                have hzero : (∫ x, ψ v (q * L + n) x * starRingEnd ℂ (ψ w (q * L + n) x) ∂mG) = 0 := by
                  have hfac : ∀ x : G, ψ v (q * L + n) x * starRingEnd ℂ (ψ w (q * L + n) x) =
                      (((M_b : ℂ)⁻¹) * starRingEnd ℂ ((M_b : ℂ)⁻¹)) *
                        (φ v (q * L + n) x * starRingEnd ℂ (φ w (q * L + n) x)) := by
                    intro x; dsimp only [ψ]; rw [map_mul]; ring
                  simp_rw [hfac, integral_const_mul, hne0, mul_zero]
                simp [hzero]
            calc ∑ n ∈ Finset.range L,
                    ‖∫ x, ψ v (q * L + n) x * starRingEnd ℂ (ψ w (q * L + n) x) ∂mG‖
                ≤ ∑ n ∈ Finset.range L,
                    (if (∫ x, φ v (q * L + n) x * starRingEnd ℂ (φ w (q * L + n) x) ∂mG) ≠ 0
                    then (1 : ℝ) else 0) := Finset.sum_le_sum fun n _ => hle_ind n
              _ = (((Finset.range L).filter (fun n =>
                    (∫ x, φ v (q * L + n) x * starRingEnd ℂ (φ w (q * L + n) x) ∂mG) ≠ 0)).card : ℝ) := by
                  rw [Finset.sum_boole]
              _ ≤ C * (L : ℝ) ^ (1 - c) :=
                  hφ_orth v w (Finset.mem_filter.mp hv).2.2 (Finset.mem_filter.mp hw).2.2 hne
                    (q * L) L hL_pos
          have hrow_bound (v : ℕ) (hv : v ∈ U) :
              ∑ w ∈ U, ∑ u ∈ I, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ ≤
                ((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) ^ 2 + (L : ℝ) * (C * (L : ℝ) ^ (1 - c)) := by
            have hsplit : ∀ w ∈ U,
                ∑ u ∈ I, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ ≤
                  (if tag w = tag v then (L : ℝ) else 0) +
                  (if tag w ≠ tag v then C * (L : ℝ) ^ (1 - c) else 0) := by
              intro w hw
              by_cases ht : tag w = tag v
              · simp only [ht, ↓reduceIte, ne_eq, not_true_eq_false, add_zero]
                calc ∑ u ∈ I, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖
                    ≤ ∑ _u ∈ I, (1 : ℝ) := Finset.sum_le_sum fun u _ => hpair_le1 u v w
                  _ = (L : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hI_card]
              · simp only [ht, ↓reduceIte, ne_eq, not_false_eq_true, zero_add]
                exact hdiff_bound v w hv hw (Ne.symm ht)
            calc ∑ w ∈ U, ∑ u ∈ I, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖
                ≤ ∑ w ∈ U, ((if tag w = tag v then (L : ℝ) else 0) +
                    (if tag w ≠ tag v then C * (L : ℝ) ^ (1 - c) else 0)) :=
                  Finset.sum_le_sum hsplit
              _ = (∑ w ∈ U, if tag w = tag v then (L : ℝ) else 0) +
                  (∑ w ∈ U, if tag w ≠ tag v then C * (L : ℝ) ^ (1 - c) else 0) :=
                  Finset.sum_add_distrib
              _ ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) ^ 2 + (L : ℝ) * (C * (L : ℝ) ^ (1 - c)) := by
                  refine add_le_add ?_ ?_
                  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                    calc ((U.filter (fun w => tag w = tag v)).card : ℝ) * (L : ℝ)
                        ≤ (((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ)) * (L : ℝ) :=
                          mul_le_mul_of_nonneg_right (hU_tag_card v hv) hLr_pos.le
                      _ = ((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) ^ 2 := by ring
                  · calc (∑ w ∈ U, if tag w ≠ tag v then C * (L : ℝ) ^ (1 - c) else 0)
                        ≤ ∑ _w ∈ U, (C * (L : ℝ) ^ (1 - c)) :=
                          Finset.sum_le_sum fun w _ => by
                            split_ifs
                            · exact le_rfl
                            · positivity
                      _ = (U.card : ℝ) * (C * (L : ℝ) ^ (1 - c)) := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                      _ ≤ (L : ℝ) * (C * (L : ℝ) ^ (1 - c)) :=
                          mul_le_mul_of_nonneg_right hU_card (by positivity)
          have hpow_alg :
              ((L : ℝ)⁻¹ * ((L : ℝ) ^ 2)⁻¹) *
                ((L : ℝ) * (((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) ^ 2 +
                  (L : ℝ) * (C * (L : ℝ) ^ (1 - c)))) =
              (2 : ℝ)⁻¹ ^ (r + 1) + C * ((L : ℝ)⁻¹) ^ c := by
            have hLne : (L : ℝ) ≠ 0 := hLr_pos.ne'
            have hrpow : (L : ℝ) ^ (1 - c) = (L : ℝ) * ((L : ℝ)⁻¹) ^ c := by
              rw [sub_eq_add_neg, Real.rpow_add hLr_pos, Real.rpow_one,
                Real.inv_rpow hLr_pos.le, Real.rpow_neg hLr_pos.le]
            rw [hrpow]
            field_simp
          have hδ_le_a : (2 : ℝ)⁻¹ ^ (r + 1) ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) ^ a_exp := by
            conv_lhs => rw [← Real.rpow_one ((2 : ℝ)⁻¹ ^ (r + 1))]
            exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 ha_le1
          have hLc_le_a : ((L : ℝ)⁻¹) ^ c ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) ^ a_exp := by
            calc ((L : ℝ)⁻¹) ^ c
                ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) ^ c :=
                  Real.rpow_le_rpow (by positivity) hL_inv_lt.le hc.le
              _ ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) ^ a_exp :=
                  Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 ha_lec
          calc ((L : ℝ)⁻¹ * ((L : ℝ) ^ 2)⁻¹) *
                ∑ u ∈ I, ∑ v ∈ U, ∑ w ∈ U, (∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG).re
              ≤ ((L : ℝ)⁻¹ * ((L : ℝ) ^ 2)⁻¹) *
                  ∑ v ∈ U, ∑ w ∈ U, ∑ u ∈ I, ‖∫ x, ψ v u x * starRingEnd ℂ (ψ w u x) ∂mG‖ :=
                mul_le_mul_of_nonneg_left htriple (by positivity)
            _ ≤ ((L : ℝ)⁻¹ * ((L : ℝ) ^ 2)⁻¹) *
                  ∑ _v ∈ U, (((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) ^ 2 +
                    (L : ℝ) * (C * (L : ℝ) ^ (1 - c))) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow_bound) (by positivity)
            _ = ((L : ℝ)⁻¹ * ((L : ℝ) ^ 2)⁻¹) *
                  ((U.card : ℝ) * (((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) ^ 2 +
                    (L : ℝ) * (C * (L : ℝ) ^ (1 - c)))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((L : ℝ)⁻¹ * ((L : ℝ) ^ 2)⁻¹) *
                  ((L : ℝ) * (((2 : ℝ)⁻¹ ^ (r + 1)) * (L : ℝ) ^ 2 +
                    (L : ℝ) * (C * (L : ℝ) ^ (1 - c)))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hU_card (by positivity)) (by positivity)
            _ = (2 : ℝ)⁻¹ ^ (r + 1) + C * ((L : ℝ)⁻¹) ^ c := hpow_alg
            _ ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) ^ a_exp + C * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ a_exp :=
                add_le_add hδ_le_a (mul_le_mul_of_nonneg_left hLc_le_a hC.le)
            _ = (1 + C) * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ a_exp := by ring
      root_exhaust := ⟨M_dy, fun r hr v hv hbv => by
        have ha : active v := by
          by_contra hna
          simp [b, hna] at hbv
        have hmem : v ∈ (cell 0 v).filter (fun w => active w ∧ tag w = tag v) := by
          rw [Finset.mem_filter]
          refine ⟨?_, ha, rfl⟩
          simp only [cell, dyadicCell, Nat.sub_zero, Finset.mem_Ico]
          rw [Nat.div_eq_of_lt hv]
          simpa using hv
        have h1 : (1 : ℝ) ≤ tagWt 0 v := by
          have hle := Finset.single_le_sum (f := b)
            (fun w _ => by dsimp only [b]; split_ifs <;> norm_num) hmem
          have hbv1 : b v = 1 := by dsimp only [b]; exact if_pos ha
          rw [hbv1] at hle
          exact hle
        have hle1 : ((2 : ℝ)⁻¹ ^ (r + 1)) * (2 ^ (M_dy - 0) : ℝ) ≤ 1 := by
          rw [Nat.sub_zero, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
          have hpow : (2 : ℕ) ^ M_dy ≤ 2 ^ (r + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast hpow
        have hb0 : bornAt r 0 v := ⟨Nat.zero_le _, ha, hle1.trans h1⟩
        have hex : ∃ k, bornAt r k v := ⟨0, hb0⟩
        rw [show birthLevel r v = Nat.find hex from dif_pos hex]
        exact Nat.eq_zero_of_le_zero (Nat.find_min' hex hb0)⟩ }

private lemma lrTailDiam_le_of_jumpCount_lt_top (seq : ℕ → ℂ) (lam : ℝ) (hlam : 0 < lam)
    (hfin : jumpCount seq lam < ⊤) :
    tailDiam seq ≤ ENNReal.ofReal lam := by
  by_contra hgt
  push_neg at hgt
  have hstep : ∀ K : ℕ, ∃ N N' : ℕ, K ≤ N ∧ N < N' ∧ lam < ‖seq N' - seq N‖ := by
    intro K
    have hK : ENNReal.ofReal lam <
        ⨆ (N : ℕ) (_ : K ≤ N) (N' : ℕ) (_ : K ≤ N'), ENNReal.ofReal ‖seq N - seq N'‖ :=
      lt_of_lt_of_le hgt (iInf_le _ K)
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hK
    obtain ⟨hKN, hN⟩ := lt_iSup_iff.mp hN
    obtain ⟨N', hN'⟩ := lt_iSup_iff.mp hN
    obtain ⟨hKN', hlt⟩ := lt_iSup_iff.mp hN'
    have hnorm : lam < ‖seq N - seq N'‖ := by
      by_contra hle
      push_neg at hle
      exact not_lt.mpr (ENNReal.ofReal_le_ofReal hle) hlt
    have hne : N ≠ N' := by
      intro heq; subst heq; simp at hnorm; linarith
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact ⟨N, N', hKN, hlt', by rwa [norm_sub_rev]⟩
    · exact ⟨N', N, hKN', hgt', hnorm⟩
  have hall : ∀ m : ℕ, HasJumps seq lam m := by
    intro m
    induction m with
    | zero => exact hasJumps_zero seq lam
    | succ m ih =>
      rcases ih with ⟨N, N', hb, hord, hlg⟩
      let K : ℕ := max 1 (Finset.univ.sup N')
      obtain ⟨N₁, N₁', hKN₁, hlt₁, hlg₁⟩ := hstep K
      refine ⟨Fin.snoc N N₁, Fin.snoc N' N₁', ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          exact ⟨le_trans (le_max_left _ _) hKN₁, hlt₁⟩
        · intro j
          simp only [Fin.snoc_castSucc]
          exact hb j
      · intro i j
        refine Fin.lastCases ?_ ?_ j
        · refine Fin.lastCases ?_ ?_ i
          · intro hij; exact absurd hij (lt_irrefl _)
          · intro i₀ _
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact le_trans (le_trans (Finset.le_sup (f := N') (Finset.mem_univ i₀))
              (le_max_right _ _)) hKN₁
        · intro j₀
          refine Fin.lastCases ?_ ?_ i
          · intro hcontra
            exact absurd hcontra (not_lt.mpr (Fin.le_last _))
          · intro i₀ hlt_ij
            simp only [Fin.snoc_castSucc]
            exact hord i₀ j₀ (Fin.castSucc_lt_castSucc_iff.mp hlt_ij)
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hlg₁
        · intro j
          simpa using hlg j
  have htop : jumpCount seq lam = ⊤ := by
    by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ jumpCount seq lam := coe_le_jumpCount_iff.mpr (hall (m + 1))
    rw [← hm] at hle
    exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self m)
  exact hfin.ne htop

private lemma lrExact_tag_transfer
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (mG : Measure G) [IsProbabilityMeasure mG]
    (T : Z × G → Z × G) (hT : MeasurePreserving T (ν.prod mG) (ν.prod mG))
    (f : ℕ → Z × G → ℂ) (hf : ∀ n, Measurable (f n))
    (l M : ℕ) (hl : 1 ≤ l) (hM : 1 ≤ M)
    (Z₀ : Set Z) (hZ₀ : MeasurableSet Z₀) (hZ₀ν : ν Z₀ = 1)
    (E C c : ℝ) (hE : 0 ≤ E) (hC : 0 < C) (hc : 0 < c)
    (hmodels : ∀ z ∈ Z₀, ∀ r : ℕ,
      ∃ (active : ℕ → Prop) (tag : ℕ → ℕ) (φ : ℕ → ℕ → G → ℂ),
        (∀ v u, Measurable (φ v u)) ∧
        (∀ v u x, ‖φ v u x‖ ≤ (M : ℝ)) ∧
        (∀ v w, tag v = tag w → ∀ u x, φ v u x = φ w u x) ∧
        (∀ v w, active v → active w → tag v ≠ tag w →
          ∀ a N : ℕ, 1 ≤ N →
          (((Finset.range N).filter (fun n =>
            (∫ x, φ v (a + n) x * starRingEnd ℂ (φ w (a + n) x) ∂mG) ≠ 0)).card : ℝ)
            ≤ C * (N : ℝ) ^ (1 - c)) ∧
        ∀ u n : ℕ, l ∣ r + u → ∀ x : G,
          ‖f n (T^[n] (T^[u] (z, x))) -
            (if active (u + n) then φ (u + n) u x else 0)‖ ≤ E) :
    ∀ᵐ q ∂(ν.prod mG),
      tailDiam (fun N => ((N : ℂ)⁻¹) *
        ∑ n ∈ Finset.Icc 1 N, f n (T^[n] q)) ≤ ENNReal.ofReal (2 * E) := by
  let μ := ν.prod mG
  let A : ℕ → Z × G → ℂ := fun N q =>
    ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f n (T^[n] q)
  have hA_m (N : ℕ) : Measurable (A N) :=
    measurable_const.mul (Finset.measurable_fun_sum _ fun n _ =>
      (hf n).comp (hT.measurable.iterate n))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨C', hC'_pos, hlem2⟩ := lem_2_grouping (1 + C) (min 1 c) (by positivity) (lt_min zero_lt_one hc)
  have hfin_eta (η : ℝ) (hη : 0 < η) :
      ∀ᵐ q ∂μ, jumpCount (fun N => A N q) (2 * E + η) < ⊤ := by
    let lam : ℝ := min ((1 : ℝ) / 2) (η / (2 * (M : ℝ)))
    have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
    have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hlam_lt : lam < η / (M : ℝ) := by
      calc lam ≤ η / (2 * (M : ℝ)) := min_le_right _ _
        _ < η / (M : ℝ) := by
            rw [div_lt_div_iff₀ (by positivity) hM_pos]
            nlinarith
    let D_const : ℝ := (4 / 3) * (l : ℝ) * C' * lam ^ (-C')
    have hD_pos : 0 < D_const := by positivity
    have hmeas_bound (m : ℕ) (hm : 1 ≤ m) :
        (μ {q | (m : ℕ∞) ≤ jumpCount (fun N => A N q) (2 * E + η)}).toReal ≤
          D_const * ((1 + Real.log (m : ℝ)) / (m : ℝ)) := by
      have hK_bound (K : ℕ) (hK : 1 ≤ K) :
          ∫ q, ((lrChosenCand K (2 * E + η) m (fun N => A N q)).len : ℝ) ∂μ ≤
            D_const * (1 + Real.log (m : ℝ)) := by
        set M_dy := Nat.clog 2 (8 * K)
        have hM3 : 3 ≤ M_dy := lrThree_le_clog_eight hK
        let lenF : Z × G → ℝ := fun q => ((lrChosenCand K (2 * E + η) m (fun N => A N q)).len : ℝ)
        have hlenF_m : Measurable lenF :=
          lrMeasurable_map_pickCand A hA_m (2 * E + η) (fun c => (c.len : ℝ)) _
        have hlenF_int : Integrable lenF μ :=
          Integrable.mono' (integrable_const (m : ℝ)) hlenF_m.aestronglyMeasurable
            (Eventually.of_forall fun q => by
              dsimp only [lenF]
              rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast (lrChosenCand K (2 * E + η) m (fun N => A N q)).len_le)
        let covF (u : ℕ) : Z × G → ℝ := fun q =>
          (lrCandCoveredCount M_dy u (lrChosenCand K (2 * E + η) m (fun N => A N q)) : ℝ)
        have hcovF_m (u : ℕ) : Measurable (covF u) :=
          lrMeasurable_map_pickCand A hA_m (2 * E + η)
            (fun c => (lrCandCoveredCount M_dy u c : ℝ)) _
        have hcovF_b (u : ℕ) (q : Z × G) : ‖covF u q‖ ≤ (m : ℝ) := by
          dsimp only [covF]
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 : lrCandCoveredCount M_dy u (lrChosenCand K (2 * E + η) m (fun N => A N q)) ≤ m := by
            calc lrCandCoveredCount M_dy u _
                ≤ (Finset.univ : Finset (Fin (lrChosenCand K (2 * E + η) m (fun N => A N q)).len)).card :=
                  Finset.card_filter_le _ _
              _ = (lrChosenCand K (2 * E + η) m (fun N => A N q)).len := Finset.card_fin _
              _ ≤ m := (lrChosenCand K (2 * E + η) m (fun N => A N q)).len_le
          exact_mod_cast h1
        have hcovF_int (u : ℕ) : Integrable (covF u) μ :=
          Integrable.mono' (integrable_const (m : ℝ)) (hcovF_m u).aestronglyMeasurable
            (Eventually.of_forall (hcovF_b u))
        have hcovT_int (u : ℕ) : Integrable (fun q => covF u (T^[u] q)) μ :=
          Integrable.mono' (integrable_const (m : ℝ))
            ((hcovF_m u).comp (hT.measurable.iterate u)).aestronglyMeasurable
            (Eventually.of_forall fun q => hcovF_b u (T^[u] q))
        have hshift (u : ℕ) : ∫ q, covF u q ∂μ = ∫ q, covF u (T^[u] q) ∂μ := by
          have hmap := MeasureTheory.integral_map (μ := μ)
            ((hT.measurable.iterate u).aemeasurable) (hcovF_m u).aestronglyMeasurable
          rw [(hT.iterate u).map_eq] at hmap
          exact hmap
        have hstep1 : (3 * (2 ^ (M_dy - 2) : ℝ)) * ∫ q, lenF q ∂μ ≤
            ∑ u ∈ Finset.range (2 ^ M_dy), ∫ q, covF u (T^[u] q) ∂μ := by
          rw [← integral_const_mul]
          calc ∫ q, (3 * (2 ^ (M_dy - 2) : ℝ)) * lenF q ∂μ
              ≤ ∫ q, (∑ u ∈ Finset.range (2 ^ M_dy), covF u q) ∂μ := by
                refine integral_mono (hlenF_int.const_mul _)
                  (lrIntegrable_finset_sum _ fun u _ => hcovF_int u) fun q => ?_
                dsimp only [lenF, covF, M_dy]
                have := lrThree_mul_len_le_sum_candCoveredCount
                  (lrChosenCand K (2 * E + η) m (fun N => A N q))
                exact_mod_cast this
            _ = ∑ u ∈ Finset.range (2 ^ M_dy), ∫ q, covF u q ∂μ :=
                lrIntegral_finset_sum _ fun u _ => hcovF_int u
            _ = ∑ u ∈ Finset.range (2 ^ M_dy), ∫ q, covF u (T^[u] q) ∂μ :=
                Finset.sum_congr rfl fun u _ => hshift u
        -- Fubini on Z × G and apply lem_2_grouping per z ∈ Z₀ and r ∈ Fin l
        let sliceSum : Z → ℝ := fun z =>
          ∑ u ∈ Finset.range (2 ^ M_dy), ∫ x, covF u (T^[u] (z, x)) ∂mG
        have hslice_eq :
            ∑ u ∈ Finset.range (2 ^ M_dy), ∫ q, covF u (T^[u] q) ∂μ = ∫ z, sliceSum z ∂ν := by
          have hfub (u : ℕ) :
              ∫ q, covF u (T^[u] q) ∂μ = ∫ z, (∫ x, covF u (T^[u] (z, x)) ∂mG) ∂ν :=
            MeasureTheory.integral_prod (fun q => covF u (T^[u] q)) (hcovT_int u)
          simp_rw [hfub]
          have hint_z (u : ℕ) : Integrable (fun z => ∫ x, covF u (T^[u] (z, x)) ∂mG) ν :=
            (hcovT_int u).integral_prod_left
          exact (lrIntegral_finset_sum _ fun u _ => hint_z u).symm
        have hslice_bound (z : Z) (hz : z ∈ Z₀) :
            sliceSum z ≤ (l : ℝ) * (2 ^ M_dy : ℝ) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ)) := by
          have hper_r (r : Fin l) :
              ∑ u ∈ (Finset.range (2 ^ M_dy)).filter (fun u => l ∣ r.1 + u),
                ∫ x, covF u (T^[u] (z, x)) ∂mG ≤
              (2 ^ M_dy : ℝ) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ)) := by
            obtain ⟨active, tag, φ, hφ_m, hφ_b, hφ_tag, hφ_orth, happrox⟩ := hmodels z hz r.1
            let sys := lrExactTagSystem (k := 1) mG M_dy M hM C c hC hc active tag φ hφ_m hφ_b hφ_tag hφ_orth
            let b : ℕ → ℝ := fun v => if active v then 1 else 0
            let ψ : ℕ → ℕ → G → ℂ := fun v u x => ((M : ℂ)⁻¹) * φ v u x
            have hclose_avg (u N : ℕ) (hu : l ∣ r.1 + u) (hN1 : 1 ≤ N) (x : G) :
                ‖A N (T^[u] (z, x)) - (M : ℂ) * forwardAvg b ψ u N x‖ ≤ E := by
              have hcard : (Finset.Icc (u + 1) (u + N)).card = N := by
                rw [Nat.card_Icc]; omega
              have hrew : (M : ℂ) * forwardAvg b ψ u N x =
                  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
                    (if active (u + n) then φ (u + n) u x else 0) := by
                unfold forwardAvg intervalAvg
                rw [hcard, mul_left_comm, Finset.mul_sum]
                congr 1
                have himg : Finset.Icc (u + 1) (u + N) =
                    (Finset.Icc 1 N).image (fun n => u + n) := by
                  ext v
                  simp only [Finset.mem_Icc, Finset.mem_image]
                  constructor
                  · intro ⟨h1, h2⟩; exact ⟨v - u, ⟨by omega, by omega⟩, by omega⟩
                  · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
                rw [himg, Finset.sum_image fun _ _ _ _ h => Nat.add_left_cancel h]
                refine Finset.sum_congr rfl fun n _ => ?_
                have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                dsimp only [b, ψ]
                split_ifs with ha
                · simp only [Complex.ofReal_one, one_mul]
                  field_simp
                · simp
              rw [hrew]
              dsimp only [A]
              rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
              have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
              calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
                      (f n (T^[n] (T^[u] (z, x))) -
                        (if active (u + n) then φ (u + n) u x else 0))‖
                  ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
                      ‖f n (T^[n] (T^[u] (z, x))) -
                        (if active (u + n) then φ (u + n) u x else 0)‖ :=
                    mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
                _ ≤ (N : ℝ)⁻¹ * ∑ _n ∈ Finset.Icc 1 N, E :=
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun n _ => happrox u n hu x) (by positivity)
                _ = E := by
                    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega,
                      nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
            let Lfun (u : ℕ) (x : G) : JumpList (forwardAvg b ψ u · x) lam m :=
              if hu : l ∣ r.1 + u then
                let c := lrChosenCand K (2 * E + η) m (fun N => A N (T^[u] (z, x)))
                { len := c.len
                  len_le := c.len_le
                  N := c.N
                  N' := c.N'
                  bounds := c.bounds
                  ordered := c.ordered
                  large := fun i => by
                    have hlg : 2 * E + η < ‖A (c.N' i) (T^[u] (z, x)) - A (c.N i) (T^[u] (z, x))‖ :=
                      lrValidFor_pickCand (fun N => A N (T^[u] (z, x))) (2 * E + η) _ i
                    have hb := c.bounds i
                    have h1 := hclose_avg u (c.N i) hu hb.1 x
                    have h2 := hclose_avg u (c.N' i) hu (le_trans hb.1 hb.2.le) x
                    have htri : ‖A (c.N' i) (T^[u] (z, x)) - A (c.N i) (T^[u] (z, x))‖ ≤
                        ‖A (c.N' i) (T^[u] (z, x)) - (M : ℂ) * forwardAvg b ψ u (c.N' i) x‖ +
                        ‖(M : ℂ) * forwardAvg b ψ u (c.N' i) x - (M : ℂ) * forwardAvg b ψ u (c.N i) x‖ +
                        ‖(M : ℂ) * forwardAvg b ψ u (c.N i) x - A (c.N i) (T^[u] (z, x))‖ := by
                      have := norm_sub_le_norm_sub_add_norm_sub
                        (A (c.N' i) (T^[u] (z, x)))
                        ((M : ℂ) * forwardAvg b ψ u (c.N' i) x)
                        (A (c.N i) (T^[u] (z, x)))
                      have := norm_sub_le_norm_sub_add_norm_sub
                        ((M : ℂ) * forwardAvg b ψ u (c.N' i) x)
                        ((M : ℂ) * forwardAvg b ψ u (c.N i) x)
                        (A (c.N i) (T^[u] (z, x)))
                      linarith
                    rw [norm_sub_rev ((M : ℂ) * forwardAvg b ψ u (c.N i) x)] at htri
                    rw [← mul_sub, norm_mul, Complex.norm_natCast] at htri
                    have hgt : η < (M : ℝ) * ‖forwardAvg b ψ u (c.N' i) x - forwardAvg b ψ u (c.N i) x‖ := by
                      linarith
                    have hdiv : η / (M : ℝ) < ‖forwardAvg b ψ u (c.N' i) x - forwardAvg b ψ u (c.N i) x‖ :=
                      (div_lt_iff₀ hM_pos).mpr (by linarith)
                    exact hlam_lt.trans hdiv }
              else
                { len := 0
                  len_le := Nat.zero_le m
                  N := Fin.elim0
                  N' := Fin.elim0
                  bounds := fun i => Fin.elim0 i
                  ordered := fun i => Fin.elim0 i
                  large := fun i => Fin.elim0 i }
            have hL_meas (u : ℕ) (_ : u < 2 ^ M_dy) :
                Measurable (fun x : G => (coveredJumpCount M_dy u (Lfun u x) : ℝ)) := by
              by_cases hu : l ∣ r.1 + u
              · have heq : (fun x : G => (coveredJumpCount M_dy u (Lfun u x) : ℝ)) =
                    fun x => covF u (T^[u] (z, x)) := by
                  funext x
                  dsimp only [Lfun, covF, coveredJumpCount, lrCandCoveredCount]
                  rw [dif_pos hu]
                rw [heq]
                exact (hcovF_m u).comp ((hT.measurable.iterate u).comp (measurable_const.prodMk measurable_id))
              · have heq : (fun x : G => (coveredJumpCount M_dy u (Lfun u x) : ℝ)) = fun _ => 0 := by
                  funext x
                  dsimp only [Lfun, coveredJumpCount]
                  rw [dif_neg hu]
                  simp
                rw [heq]
                exact measurable_const
            have hlem := hlem2 sys hm hlam0 hlam1 Lfun hL_meas
            have h2M_pos : (0 : ℝ) < (2 ^ M_dy : ℝ) := by positivity
            have hmul := (inv_mul_le_iff₀ h2M_pos).mp hlem
            have hsum_le :
                ∑ u ∈ (Finset.range (2 ^ M_dy)).filter (fun u => l ∣ r.1 + u),
                  ∫ x, covF u (T^[u] (z, x)) ∂mG ≤
                ∑ u ∈ Finset.range (2 ^ M_dy),
                  ∫ x, (coveredJumpCount M_dy u (Lfun u x) : ℝ) ∂mG := by
              have hmatch : ∀ u ∈ (Finset.range (2 ^ M_dy)).filter (fun u => l ∣ r.1 + u),
                  ∫ x, covF u (T^[u] (z, x)) ∂mG =
                    ∫ x, (coveredJumpCount M_dy u (Lfun u x) : ℝ) ∂mG := by
                intro u hu
                have hd : l ∣ r.1 + u := (Finset.mem_filter.mp hu).2
                congr 1; funext x
                dsimp only [Lfun, covF, coveredJumpCount, lrCandCoveredCount]
                rw [dif_pos hd]
              rw [Finset.sum_congr rfl hmatch]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun u _ _ => integral_nonneg fun x => Nat.cast_nonneg _
            calc ∑ u ∈ (Finset.range (2 ^ M_dy)).filter (fun u => l ∣ r.1 + u),
                    ∫ x, covF u (T^[u] (z, x)) ∂mG
                ≤ ∑ u ∈ Finset.range (2 ^ M_dy),
                    ∫ x, (coveredJumpCount M_dy u (Lfun u x) : ℝ) ∂mG := hsum_le
              _ ≤ (2 ^ M_dy : ℝ) * (C' * lam ^ (-C') * (1 + Real.log (m : ℝ))) := hmul
              _ = (2 ^ M_dy : ℝ) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ)) := by ring
          -- Cover range (2^M_dy) by the l residue classes r ∈ Fin l
          have hcover :
              sliceSum z ≤ ∑ r : Fin l,
                ∑ u ∈ (Finset.range (2 ^ M_dy)).filter (fun u => l ∣ r.1 + u),
                  ∫ x, covF u (T^[u] (z, x)) ∂mG := by
            dsimp only [sliceSum]
            have hrew : ∀ r : Fin l,
                ∑ u ∈ (Finset.range (2 ^ M_dy)).filter (fun u => l ∣ r.1 + u),
                  ∫ x, covF u (T^[u] (z, x)) ∂mG =
                ∑ u ∈ Finset.range (2 ^ M_dy),
                  if l ∣ r.1 + u then ∫ x, covF u (T^[u] (z, x)) ∂mG else 0 :=
              fun r => Finset.sum_filter _ _
            simp_rw [hrew]
            rw [Finset.sum_comm]
            refine Finset.sum_le_sum fun u _ => ?_
            let r₀ : Fin l := ⟨(l - u % l) % l, Nat.mod_lt _ (by omega)⟩
            have hd₀ : l ∣ r₀.1 + u := by
              have hmod : u % l < l := Nat.mod_lt u (by omega)
              have hdiv : l * (u / l) + u % l = u := Nat.div_add_mod u l
              by_cases hu0 : u % l = 0
              · refine ⟨u / l, ?_⟩
                have hr0 : r₀.1 = 0 := by simp [r₀, hu0]
                rw [hr0]; omega
              · refine ⟨u / l + 1, ?_⟩
                have hr0 : r₀.1 = l - u % l := Nat.mod_eq_of_lt (by omega)
                have hmul : l * (u / l + 1) = l * (u / l) + l := by ring
                rw [hr0, hmul]; omega
            have hsingle := Finset.single_le_sum
              (f := fun r : Fin l => if l ∣ r.1 + u then ∫ x, covF u (T^[u] (z, x)) ∂mG else 0)
              (fun r _ => by
                split_ifs
                · exact integral_nonneg fun x => Nat.cast_nonneg _
                · exact le_rfl)
              (Finset.mem_univ r₀)
            simpa [hd₀] using hsingle
          calc sliceSum z
              ≤ ∑ r : Fin l,
                  ∑ u ∈ (Finset.range (2 ^ M_dy)).filter (fun u => l ∣ r.1 + u),
                    ∫ x, covF u (T^[u] (z, x)) ∂mG := hcover
            _ ≤ ∑ _r : Fin l, ((2 ^ M_dy : ℝ) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ))) :=
                Finset.sum_le_sum fun r _ => hper_r r
            _ = (l : ℝ) * (2 ^ M_dy : ℝ) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ)) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        have hslice_int : Integrable sliceSum ν :=
          lrIntegrable_finset_sum _ fun u _ => (hcovT_int u).integral_prod_left
        have hZ₀_ae : ∀ᵐ z ∂ν, z ∈ Z₀ := by
          rw [ae_iff]
          change ν Z₀ᶜ = 0
          have := measure_compl hZ₀ (measure_ne_top ν _)
          rw [measure_univ, hZ₀ν, tsub_self] at this
          exact this
        have hint_slice :
            ∫ z, sliceSum z ∂ν ≤
              (l : ℝ) * (2 ^ M_dy : ℝ) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ)) := by
          calc ∫ z, sliceSum z ∂ν
              ≤ ∫ _z : Z, ((l : ℝ) * (2 ^ M_dy : ℝ) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ))) ∂ν :=
                integral_mono_ae hslice_int (integrable_const _)
                  (hZ₀_ae.mono fun z hz => hslice_bound z hz)
            _ = (l : ℝ) * (2 ^ M_dy : ℝ) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ)) := by simp
        have hpow_rel : (2 ^ M_dy : ℝ) = 4 * (2 ^ (M_dy - 2) : ℝ) := by
          have : M_dy = 2 + (M_dy - 2) := by omega
          conv_lhs => rw [this, pow_add]
          norm_num
        have h3pos : (0 : ℝ) < 3 * (2 ^ (M_dy - 2) : ℝ) := by positivity
        have hcomb := hstep1.trans (hslice_eq ▸ hint_slice)
        rw [hpow_rel] at hcomb
        have hdiv : ∫ q, lenF q ∂μ ≤
            ((l : ℝ) * (4 * (2 ^ (M_dy - 2) : ℝ)) * C' * lam ^ (-C') * (1 + Real.log (m : ℝ))) /
              (3 * (2 ^ (M_dy - 2) : ℝ)) :=
          (le_div_iff₀' h3pos).mpr hcomb
        refine hdiv.trans (le_of_eq ?_)
        have h2ne : (2 ^ (M_dy - 2) : ℝ) ≠ 0 := by positivity
        dsimp only [D_const]
        field_simp
      -- Exhaust K ≥ 1 and apply Markov to bound μ {m ≤ jumpCount}
      let SK : ℕ → Set (Z × G) := fun K =>
        {q | (lrChosenCand K (2 * E + η) m (fun N => A N q)).len = m}
      have hSK_meas (K : ℕ) : MeasurableSet (SK K) := by
        have hmeas : Measurable (fun q => (lrChosenCand K (2 * E + η) m (fun N => A N q)).len) :=
          lrMeasurable_map_pickCand A hA_m (2 * E + η) (fun c => c.len) _
        exact hmeas (measurableSet_singleton m)
      have hSK_mono : Monotone SK := by
        intro K₁ K₂ hK q hq
        change (lrChosenCand K₂ (2 * E + η) m (fun N => A N q)).len = m
        have hle := (lrChosenCand K₂ (2 * E + η) m (fun N => A N q)).len_le
        let c₁ := lrChosenCand K₁ (2 * E + η) m (fun N => A N q)
        have hval₁ : lrValidFor (fun N => A N q) (2 * E + η) c₁ :=
          lrValidFor_pickCand (fun N => A N q) (2 * E + η) _
        have hge : c₁.len ≤ (lrChosenCand K₂ (2 * E + η) m (fun N => A N q)).len :=
          lrLe_len_pickCand_allCandsUpTo _ _ m le_rfl c₁.len_le c₁.len_le
            (lrExists_mem_candsOfLen (K := K₂) c₁.len_le c₁.N c₁.N'
              c₁.bounds (fun i => (c₁.le_K i).trans hK) c₁.ordered hval₁)
        have hq' : c₁.len = m := hq
        omega
      have hUnion : {q | (m : ℕ∞) ≤ jumpCount (fun N => A N q) (2 * E + η)} =
          ⋃ K : ℕ, SK (K + 1) := by
        ext q
        simp only [Set.mem_setOf_eq, Set.mem_iUnion, coe_le_jumpCount_iff, SK]
        constructor
        · rintro ⟨N, N', hb, hord, hlg⟩
          let K := Finset.univ.sup N'
          refine ⟨K, ?_⟩
          have hle := (lrChosenCand (K + 1) (2 * E + η) m (fun n => A n q)).len_le
          have hge : m ≤ (lrChosenCand (K + 1) (2 * E + η) m (fun n => A n q)).len :=
            lrLe_len_pickCand_allCandsUpTo _ _ m le_rfl le_rfl le_rfl
              (lrExists_mem_candsOfLen (K := K + 1) le_rfl N N' hb
                (fun i => Nat.le_succ_of_le (Finset.le_sup (f := N') (Finset.mem_univ i)))
                hord hlg)
          omega
        · rintro ⟨K, hlen⟩
          let c := lrChosenCand (K + 1) (2 * E + η) m (fun n => A n q)
          have hval : lrValidFor (fun n => A n q) (2 * E + η) c :=
            lrValidFor_pickCand (fun n => A n q) (2 * E + η) _
          have hlen' : c.len = m := hlen
          refine ⟨fun i => c.N (i.cast hlen'.symm), fun i => c.N' (i.cast hlen'.symm),
            fun i => c.bounds _, fun i j hij => c.ordered _ _ hij, fun i => hval _⟩
      have hSK_bound (K : ℕ) :
          (μ (SK (K + 1))).toReal ≤ D_const * ((1 + Real.log (m : ℝ)) / (m : ℝ)) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmarkov : (m : ℝ) * (μ (SK (K + 1))).toReal ≤
            ∫ q, ((lrChosenCand (K + 1) (2 * E + η) m (fun N => A N q)).len : ℝ) ∂μ := by
          have hint_ind : Integrable ((SK (K + 1)).indicator (fun _ => (m : ℝ))) μ :=
            (integrable_const (m : ℝ)).indicator (hSK_meas (K + 1))
          have hint_len : Integrable (fun q => ((lrChosenCand (K + 1) (2 * E + η) m
              (fun N => A N q)).len : ℝ)) μ :=
            Integrable.mono' (integrable_const (m : ℝ))
              (lrMeasurable_map_pickCand A hA_m (2 * E + η) (fun c => (c.len : ℝ)) _).aestronglyMeasurable
              (Eventually.of_forall fun q => by
                rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
                exact_mod_cast (lrChosenCand (K + 1) (2 * E + η) m (fun N => A N q)).len_le)
          have h1 : (m : ℝ) * (μ (SK (K + 1))).toReal =
              ∫ q, (SK (K + 1)).indicator (fun _ => (m : ℝ)) q ∂μ := by
            rw [integral_indicator_const (m : ℝ) (hSK_meas (K + 1)), smul_eq_mul,
              Measure.real, mul_comm]
          rw [h1]
          refine integral_mono hint_ind hint_len fun q => ?_
          by_cases hq : q ∈ SK (K + 1)
          · have hq' : (lrChosenCand (K + 1) (2 * E + η) m (fun N => A N q)).len = m := hq
            simp [Set.indicator_of_mem hq, hq']
          · simp [Set.indicator_of_notMem hq]
        have h2 := hmarkov.trans (hK_bound (K + 1) (Nat.succ_pos K))
        rw [← mul_div_assoc]
        exact (le_div_iff₀' hm_pos).mpr (by linarith)
      rw [hUnion]
      have hmono' : Monotone (fun K : ℕ => SK (K + 1)) := fun a b hab => hSK_mono (by omega)
      have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono'
      have hlim_real : Tendsto (fun K : ℕ => (μ (SK (K + 1))).toReal) atTop
          (𝓝 (μ (⋃ K : ℕ, SK (K + 1))).toReal) :=
        (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim
      exact le_of_tendsto hlim_real (Eventually.of_forall hSK_bound)
    -- Show μ {jumpCount = ⊤} = 0 by sending m → ∞
    rw [ae_iff]
    have hsub (m : ℕ) :
        {q | ¬ jumpCount (fun N => A N q) (2 * E + η) < ⊤} ⊆
          {q | (m : ℕ∞) ≤ jumpCount (fun N => A N q) (2 * E + η)} := by
      intro q hq
      simp only [Set.mem_setOf_eq, not_lt, top_le_iff] at hq ⊢
      rw [hq]; exact le_top
    have hzero_real : (μ {q | ¬ jumpCount (fun N => A N q) (2 * E + η) < ⊤}).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      have hlog_zero : Tendsto (fun m : ℕ => D_const * ((1 + Real.log ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have h2 : Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
          have h := this.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          simpa [Function.comp_def] using h
        have h3 := (h1.add h2).const_mul D_const
        rw [add_zero, mul_zero] at h3
        refine h3.congr' (Eventually.of_forall fun m => ?_)
        dsimp only
        rw [add_div]
      refine ge_of_tendsto hlog_zero (Eventually.of_forall fun m => ?_)
      have hmono_m := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hsub (m + 1)))
      exact hmono_m.trans (hmeas_bound (m + 1) (Nat.succ_pos m))
    exact (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right (measure_ne_top μ _)
  have hae_all : ∀ᵐ q ∂μ, ∀ j : ℕ, jumpCount (fun N => A N q) (2 * E + 1 / ((j + 1 : ℕ) : ℝ)) < ⊤ :=
    ae_all_iff.mpr fun j => hfin_eta (1 / ((j + 1 : ℕ) : ℝ)) (by positivity)
  filter_upwards [hae_all] with q hq
  have hle_j (j : ℕ) : tailDiam (fun N => A N q) ≤ ENNReal.ofReal (2 * E + 1 / ((j + 1 : ℕ) : ℝ)) :=
    lrTailDiam_le_of_jumpCount_lt_top (fun N => A N q) _ (by positivity) (hq j)
  have hten : Tendsto (fun j : ℕ => ENNReal.ofReal (2 * E + 1 / ((j + 1 : ℕ) : ℝ)))
      atTop (𝓝 (ENNReal.ofReal (2 * E))) := by
    refine (ENNReal.continuous_ofReal.tendsto (2 * E)).comp ?_
    have hinv : Tendsto (fun j : ℕ => 1 / ((j + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.add hinv
  exact ge_of_tendsto hten (Eventually.of_forall hle_j)

private lemma lrScores_tail
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (hR : MeasurePreserving R ν ν)
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hkd : k ≤ d + 1)
    (hcomm : CommutingVerticalFamily S D)
    (hp_m : MeasurablePath p)
    (hp_rec : ∀ y, InRecurrenceStep d 1 (verticalPullbacks D y) (p y))
    (A : CellElementary (d := d) hk S D p)
    (M : ℕ) (hM : 1 ≤ M) (hAM : A.maxTerms ≤ M)
    (Z₀ : Set Z) (hZ₀ : MeasurableSet Z₀) (hZ₀ν : ν Z₀ = 1)
    (hZ₀inv : ∀ z ∈ Z₀, R z ∈ Z₀ ∧ R.symm z ∈ Z₀)
    (η : ℝ) (hη : 0 < η) (hreturn : lrReturnBound A Z₀ η) :
    ∀ᵐ q ∂(ν.prod mG),
      tailDiam (lrCellAvg A q) ≤ ENNReal.ofReal (2 * ((M : ℝ) + 1) * η) := by
  obtain ⟨C, c, hC, hc, hmodels⟩ :=
    lrFinite_scores mG hkd hcomm hp_rec A M hM hAM Z₀ hZ₀inv η hη hreturn
  have h := lrExact_tag_transfer ν mG S.toFun
    (measurePreserving_affineSkew hR S)
    (lrObservation A) (lrObservation_measurable hp_m A)
    A.modulus M A.modulus_pos hM Z₀ hZ₀ hZ₀ν
    (((M : ℝ) + 1) * η) C c (by positivity) hC hc hmodels
  filter_upwards [h] with q hq
  rw [mul_assoc]
  exact hq

end Scores

/-- Induction step (§3.6): for `1 ≤ k ≤ d + 1`, `OrderKConvergence d (k - 1)` implies
`OrderKStepOne d k`. -/
theorem orderKStepOne_succ (d k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d + 1) :
    OrderKConvergence d (k - 1) → OrderKStepOne d k := by
  intro hPrev Z _ _ ν _ R hR G _ _ _ _ _ _ _ _ mG _ _ hSep S D hcomm
    p hp_m hp_rec a ha_m ha_b
  let μ := ν.prod mG
  let U : Z × G → ℕ → ℂ := fun q N =>
    ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
      let qn := S.toFun^[n] q
      a qn.1 * (p qn.1 (n : ℤ)).eval qn.2
  let T : Z × G → ℕ → ℂ := fun q N =>
    ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
      let qn := S.toFun^[n] q
      (if qn.1 ∈ recurrentDomain (d := d) hk S D p then (0 : ℂ) else a qn.1) *
        (p qn.1 (n : ℤ)).eval qn.2
  have hS : Measurable S.toFun :=
    (measurePreserving_affineSkew (mG := mG) hR S).measurable
  have hU_m : ∀ N, Measurable (fun q => U q N) := by
    intro N
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro n _
    have hn := hS.iterate n
    exact (ha_m.comp hn.fst).mul ((hp_m (n : ℤ)).comp hn)
  have hU_b : ∀ q N, ‖U q N‖ ≤ 1 := by
    intro q N
    apply lrAvg_bound
    intro n
    dsimp only
    rw [norm_mul, AffineChar.norm_eval, mul_one]
    exact ha_b _
  have hT_b : ∀ q N, ‖T q N‖ ≤ 1 := by
    intro q N
    apply lrAvg_bound
    intro n
    dsimp only
    rw [norm_mul, AffineChar.norm_eval, mul_one]
    split
    · simp
    · exact ha_b _
  have hT : ∀ᵐ q ∂μ, tailDiam (T q) = 0 := by
    have htr := transient_pieces_tendsto_zero ν R hR mG hk hkd S D
      hcomm p hp_m hp_rec a ha_m ha_b
    filter_upwards [htr] with q hq
    exact (tendsto_iff_tailDiam_eq_zero (T q) ⟨1, hT_b q⟩).mp ⟨0, hq⟩
  have hzero : ∀ᵐ q ∂μ, tailDiam (U q) = 0 := by
    apply lrTail_ae_zero μ U hU_m
    intro η_tot htot
    obtain ⟨M, hM, happrox⟩ :=
      recurrent_approx_and_I6 ν R hR mG hSep hk hkd hPrev S D hcomm p
        hp_m hp_rec a ha_m ha_b (η_tot / 4) (by positivity)
    let η := η_tot / (16 * ((M : ℝ) + 1))
    have hη : 0 < η := by unfold η; positivity
    obtain ⟨ε, hε, hrecovery⟩ := uniform_recovery_from_I6 M k d hk hkd η hη
    obtain ⟨A, Z₀, hAM, hZ₀, hZ₀ν, hZ₀inv, herr, hI6⟩ := happrox ε hε
    have hreturn : lrReturnBound A Z₀ η := by
      intro y hy h hh hlabel r
      dsimp only
      intro hr hr'
      obtain ⟨B, c, q, hcB, hsB, hc, hq, he⟩ :=
        lrCell_pair_expansion hcomm hp_rec A y h r hr hr'
      have hn : A.maxTerms + A.maxTerms ≤ 2 * M := by omega
      have hmean : limsup (fun N : ℕ =>
          ((N : ℝ)⁻¹) * ∑ s ∈ Finset.Icc 1 N,
            ∫ x : G, ‖∑ j, c j * (q j (s : ℤ)).eval x‖ ^ 2 ∂mG)
          atTop ≤ 4 * ε ^ 2 := by
        simp only [he]
        exact hI6 y hy h hh hlabel r hr hr'
      have hrec := hrecovery mG B hcB hsB _ hn c hc q hq hmean
      intro s x
      simpa only [he] using hrec s x
    have hscore := lrScores_tail ν hR mG hkd hcomm hp_m hp_rec A M hM hAM
      Z₀ hZ₀ hZ₀ν hZ₀inv η hη hreturn
    let E : Z × G → ℕ → ℂ := fun q N =>
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        let qn := S.toFun^[n] q
        ((if qn.1 ∈ recurrentDomain (d := d) hk S D p then a qn.1 else 0) -
          A.eval qn.1 (n : ℤ) qn.2) * (p qn.1 (n : ℤ)).eval qn.2
    have hE : (∫⁻ q, tailDiam (E q) ∂μ) ≤ ENNReal.ofReal (η_tot / 4) := herr
    have hsplit : ∀ q, U q =
        fun N => T q N + (E q N + lrCellAvg A q N) := by
      intro q
      funext N
      unfold U T E lrCellAvg
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro n _
      dsimp only
      split <;> ring
    have hηeq : 2 * ((M : ℝ) + 1) * η = η_tot / 8 := by
      unfold η
      have hne : (M : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      <;> ring
    have hpoint : ∀ᵐ q ∂μ,
        tailDiam (U q) ≤ ENNReal.ofReal (η_tot / 8) + tailDiam (E q) := by
      filter_upwards [hT, hscore] with q hq hsq
      rw [hηeq] at hsq
      rw [hsplit q]
      calc
        _ ≤ tailDiam (T q) + tailDiam (fun N => E q N + lrCellAvg A q N) :=
          lrTail_add _ _
        _ ≤ tailDiam (T q) + (tailDiam (E q) + tailDiam (lrCellAvg A q)) :=
          add_le_add le_rfl (lrTail_add _ _)
        _ ≤ 0 + (tailDiam (E q) + ENNReal.ofReal (η_tot / 8)) :=
          add_le_add hq.le (add_le_add le_rfl hsq)
        _ = _ := by rw [zero_add, add_comm]
    calc
      _ ≤ ∫⁻ q, ENNReal.ofReal (η_tot / 8) + tailDiam (E q) ∂μ :=
        lintegral_mono_ae hpoint
      _ = ENNReal.ofReal (η_tot / 8) + ∫⁻ q, tailDiam (E q) ∂μ := by
        rw [lintegral_add_left measurable_const]
        simp [μ]
      _ ≤ ENNReal.ofReal (η_tot / 8) + ENNReal.ofReal (η_tot / 4) :=
        add_le_add le_rfl hE
      _ ≤ ENNReal.ofReal η_tot := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  filter_upwards [hzero] with q hq
  exact (tendsto_iff_tailDiam_eq_zero (U q) ⟨1, hU_b q⟩).mpr hq

end

end AbelianAffine
