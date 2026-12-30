-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Defs
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# From standard spaces and invertible maps to general systems

The property `P(r)` speaks of commuting bimeasurable bijections of standard probability spaces.
It implies the same statement for measure-preserving maps of any probability space which commute
almost everywhere. The values of the functions along the orbits form a stationary field indexed by
`ℕ^r`, which extends to a stationary field indexed by `ℤ^r`, and the shifts of that field are
commuting bijections of a standard space.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PoissonSuspensions

/-- Theorem 1.1 of Guo, Xiao and Zhang, *Pointwise convergence of bilinear ergodic averages for
commuting transformations*: for commuting probability-preserving transformations `S, Q` of a
probability space, `1 ≤ p, q ≤ ∞` with `1/p + 1/q ≤ 1`, `F ∈ L^p` and `G ∈ L^q`, the averages
`(1/N) ∑_{n=1}^N F(S^n x) G(Q^n x)` converge for almost every `x`. -/
def PairTheorem : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (S Q : X → X),
    MeasurePreserving S μ μ → MeasurePreserving Q μ μ → S ∘ Q = Q ∘ S →
    ∀ p q : ℝ≥0∞, 1 ≤ p → 1 ≤ q → p⁻¹ + q⁻¹ ≤ 1 →
    ∀ F G : X → ℂ, MemLp F p μ → MemLp G q μ →
      ∀ᵐ x ∂μ, CesaroConverges fun n => F (S^[n] x) * G (Q^[n] x)

private def basisNat {r : ℕ} (j : Fin r) (n : ℕ) : Fin r → ℕ :=
  fun i => if i = j then n else 0

private def basisInt {r : ℕ} (j : Fin r) (n : ℤ) : Fin r → ℤ :=
  fun i => if i = j then n else 0

private def restrictNat {r : ℕ} (m : Fin r → ℕ) (k : ℕ) : Fin r → ℕ :=
  fun i => if i.val < k then m i else 0

private def iterMultiUpTo {X : Type*} {r : ℕ} (T : Fin r → X → X) (m : Fin r → ℕ) :
    (k : ℕ) → k ≤ r → X → X
  | 0, _, x => x
  | k + 1, hk, x => (T ⟨k, hk⟩)^[m ⟨k, hk⟩] (iterMultiUpTo T m k (Nat.le_of_succ_le hk) x)

private def iterMulti {X : Type*} {r : ℕ} (T : Fin r → X → X) (m : Fin r → ℕ) (x : X) : X :=
  iterMultiUpTo T m r le_rfl x

private lemma iterMultiUpTo_congr {X : Type*} {r : ℕ} (T : Fin r → X → X)
    {m₁ m₂ : Fin r → ℕ} :
    ∀ (k : ℕ) (hk : k ≤ r), (∀ i : Fin r, i.val < k → m₁ i = m₂ i) →
      ∀ x, iterMultiUpTo T m₁ k hk x = iterMultiUpTo T m₂ k hk x
  | 0, _, _, _ => rfl
  | k + 1, hk, hm, x => by
    simp only [iterMultiUpTo]
    rw [hm ⟨k, hk⟩ (Nat.lt_succ_self k)]
    rw [iterMultiUpTo_congr T k (Nat.le_of_succ_le hk)
      (fun i hi => hm i (Nat.lt_succ_of_lt hi)) x]

private lemma iterMultiUpTo_basisNat {X : Type*} {r : ℕ} (T : Fin r → X → X)
    (j : Fin r) (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r) (x : X),
      iterMultiUpTo T (basisNat j n) k hk x = if j.val < k then (T j)^[n] x else x
  | 0, _, x => by simp [iterMultiUpTo]
  | k + 1, hk, x => by
    simp only [iterMultiUpTo, iterMultiUpTo_basisNat T j n k (Nat.le_of_succ_le hk) x]
    by_cases hlt : j.val < k
    · have hne : (⟨k, hk⟩ : Fin r) ≠ j := fun h => by
        have : k = j.val := congrArg Fin.val h; omega
      have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [basisNat, hne, hlt, hlt']
    · by_cases heq : j.val = k
      · have hjeq : (⟨k, hk⟩ : Fin r) = j := Fin.ext heq.symm
        have hlt' : j.val < k + 1 := by omega
        simp [basisNat, hjeq, hlt, hlt']
      · have hne : (⟨k, hk⟩ : Fin r) ≠ j := fun h => heq (congrArg Fin.val h).symm
        have hlt' : ¬ j.val < k + 1 := by omega
        simp [basisNat, hne, hlt, hlt']

private lemma iterMulti_basisNat {X : Type*} {r : ℕ} (T : Fin r → X → X)
    (j : Fin r) (n : ℕ) (x : X) :
    iterMulti T (basisNat j n) x = (T j)^[n] x := by
  simp [iterMulti, iterMultiUpTo_basisNat, j.isLt]

private lemma mp_iterate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → X} (hg : MeasurePreserving g μ μ) : ∀ n : ℕ, MeasurePreserving g^[n] μ μ
  | 0 => MeasurePreserving.id μ
  | n + 1 => by
    rw [Function.iterate_succ]
    exact (mp_iterate hg n).comp hg

private lemma measurePreserving_iterMultiUpTo {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ) (m : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r), MeasurePreserving (iterMultiUpTo T m k hk) μ μ
  | 0, _ => MeasurePreserving.id μ
  | k + 1, hk =>
    (mp_iterate (hT ⟨k, hk⟩) (m ⟨k, hk⟩)).comp
      (measurePreserving_iterMultiUpTo hT m k (Nat.le_of_succ_le hk))

private lemma measurePreserving_iterMulti {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ) (m : Fin r → ℕ) :
    MeasurePreserving (iterMulti T m) μ μ :=
  measurePreserving_iterMultiUpTo hT m r le_rfl

private lemma ae_comp_of_mp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → X} (hg : MeasurePreserving g μ μ) {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, P (g x) :=
  hg.quasiMeasurePreserving.ae hP

private lemma ae_comm_iterate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x)) (i j : Fin r) :
    ∀ n : ℕ, ∀ᵐ x ∂μ, T i ((T j)^[n] x) = (T j)^[n] (T i x)
  | 0 => Filter.Eventually.of_forall fun _ => rfl
  | n + 1 => by
    have ih := ae_comm_iterate hT hcomm i j n
    have hstep := ae_comp_of_mp (mp_iterate (hT j) n) (hcomm i j)
    filter_upwards [ih, hstep] with x hx1 hx2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hx2, hx1]

private lemma iterMultiUpTo_comp_T_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    (m : Fin r → ℕ) (j : Fin r) :
    ∀ (k : ℕ) (hk : k ≤ r), ∀ᵐ x ∂μ,
      iterMultiUpTo T m k hk (T j x) =
        if j.val < k then iterMultiUpTo T (m + basisNat j 1) k hk x
        else T j (iterMultiUpTo T m k hk x)
  | 0, _ => Filter.Eventually.of_forall fun _ => by simp [iterMultiUpTo]
  | k + 1, hk => by
    have hk' : k ≤ r := Nat.le_of_succ_le hk
    have ih := iterMultiUpTo_comp_T_ae hT hcomm m j k hk'
    by_cases hlt : j.val < k
    · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
      have hne : (⟨k, hk⟩ : Fin r) ≠ j := fun h => by
        have : k = j.val := congrArg Fin.val h; omega
      filter_upwards [ih] with x hx
      rw [ite_eq_left hlt] at hx
      rw [ite_eq_left hlt']
      simp only [iterMultiUpTo, Pi.add_apply, basisNat, hne, ite_false, add_zero, hx]
    · by_cases heq : j.val = k
      · have hlt' : j.val < k + 1 := by omega
        have hjeq : (⟨k, hk⟩ : Fin r) = j := Fin.ext heq.symm
        have hcongr : ∀ x, iterMultiUpTo T (m + basisNat j 1) k hk' x =
            iterMultiUpTo T m k hk' x := by
          intro x
          apply iterMultiUpTo_congr T k hk'
          intro l hl
          have hln : l ≠ j := fun h => by subst h; omega
          simp [basisNat, hln]
        filter_upwards [ih] with x hx
        rw [ite_eq_right hlt] at hx
        rw [ite_eq_left hlt']
        simp only [iterMultiUpTo, hcongr x, hx, hjeq, Pi.add_apply, basisNat, ite_true]
        rw [← Function.iterate_succ_apply]
      · have hlt' : ¬ j.val < k + 1 := by omega
        have hcomm_k := ae_comp_of_mp (measurePreserving_iterMultiUpTo hT m k hk')
          (ae_comm_iterate hT hcomm j ⟨k, hk⟩ (m ⟨k, hk⟩))
        filter_upwards [ih, hcomm_k] with x hx hcx
        rw [ite_eq_right hlt] at hx
        rw [ite_eq_right hlt']
        simp only [iterMultiUpTo, hx]
        exact hcx.symm

private lemma iterMulti_comp_T_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    (m : Fin r → ℕ) (j : Fin r) :
    ∀ᵐ x ∂μ, iterMulti T m (T j x) = iterMulti T (m + basisNat j 1) x := by
  have h := iterMultiUpTo_comp_T_ae hT hcomm m j r le_rfl
  filter_upwards [h] with x hx
  simpa only [iterMulti, ite_eq_left j.isLt] using hx

private lemma iterMulti_comp_T_iter_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    (j : Fin r) :
    ∀ (n : ℕ) (m : Fin r → ℕ),
      ∀ᵐ x ∂μ, iterMulti T m ((T j)^[n] x) = iterMulti T (m + basisNat j n) x
  | 0, m => Filter.Eventually.of_forall fun x => by
    have h0 : m + basisNat j 0 = m := by funext i; simp [basisNat]
    simp [h0]
  | n + 1, m => by
    have h1 := ae_comp_of_mp (mp_iterate (hT j) n) (iterMulti_comp_T_ae hT hcomm m j)
    have h2 := iterMulti_comp_T_iter_ae hT hcomm j n (m + basisNat j 1)
    have hadd : (m + basisNat j 1) + basisNat j n = m + basisNat j (n + 1) := by
      funext i
      simp only [Pi.add_apply, basisNat]
      split_ifs <;> omega
    filter_upwards [h1, h2] with x hx1 hx2
    rw [Function.iterate_succ_apply', hx1, hx2, hadd]

private lemma iterMulti_comp_iterMultiUpTo_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    (m' : Fin r → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ r) (m : Fin r → ℕ),
      ∀ᵐ x ∂μ, iterMulti T m (iterMultiUpTo T m' k hk x) = iterMulti T (m + restrictNat m' k) x
  | 0, _, m => Filter.Eventually.of_forall fun x => by
    have h0 : m + restrictNat m' 0 = m := by funext i; simp [restrictNat]
    simp [iterMultiUpTo, h0]
  | k + 1, hk, m => by
    have hk' : k ≤ r := Nat.le_of_succ_le hk
    let j : Fin r := ⟨k, hk⟩
    have h1 := ae_comp_of_mp (measurePreserving_iterMultiUpTo hT m' k hk')
      (iterMulti_comp_T_iter_ae hT hcomm j (m' j) m)
    have h2 := iterMulti_comp_iterMultiUpTo_ae hT hcomm m' k hk' (m + basisNat j (m' j))
    have hadd : (m + basisNat j (m' j)) + restrictNat m' k = m + restrictNat m' (k + 1) := by
      funext i
      simp only [Pi.add_apply, basisNat, restrictNat, j]
      by_cases hi : i.val < k
      · have hne : i ≠ ⟨k, hk⟩ := fun h => by have : i.val = k := congrArg Fin.val h; omega
        have hi' : i.val < k + 1 := Nat.lt_succ_of_lt hi
        simp [hi, hi', hne]
      · by_cases heq : i.val = k
        · have hieq : i = ⟨k, hk⟩ := Fin.ext heq
          have hi' : i.val < k + 1 := by omega
          simp [hi, hi', hieq]
        · have hne : i ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
          have hi' : ¬ i.val < k + 1 := by omega
          simp [hi, hi', hne]
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [iterMultiUpTo]
    rw [hx1, hx2, hadd]

private lemma iterMulti_comp_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℕ} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    (m m' : Fin r → ℕ) :
    ∀ᵐ x ∂μ, iterMulti T m (iterMulti T m' x) = iterMulti T (m + m') x := by
  have h := iterMulti_comp_iterMultiUpTo_ae hT hcomm m' r le_rfl m
  have hr : restrictNat m' r = m' := by funext i; simp [restrictNat, i.isLt]
  simpa only [iterMulti, hr] using h

private def fieldVal {r : ℕ} {X : Type*} (T : Fin r → X → X) (f : Fin r → X → ℂ)
    (x : X) (m : Fin r → ℕ) : Fin r → ℂ :=
  fun j => f j (iterMulti T m x)

private lemma measurable_fieldVal {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    {f : Fin r → X → ℂ} (hf : ∀ j, Measurable (f j)) (m : Fin r → ℕ) :
    Measurable fun x => fieldVal T f x m :=
  measurable_pi_lambda fun j => (hf j).comp (measurePreserving_iterMulti hT m).measurable

private def shiftToNat {r : ℕ} (c : ℕ) (z : Fin r → ℤ) : Fin r → ℕ :=
  fun j => (z j + (c : ℤ)).toNat

private def shiftOffset {r : ℕ} (J : Finset (Fin r → ℤ)) : ℕ :=
  J.sup fun z => Finset.univ.sup fun j : Fin r => (-z j).toNat

private lemma shiftOffset_spec {r : ℕ} (J : Finset (Fin r → ℤ)) {z : Fin r → ℤ} (hz : z ∈ J)
    (j : Fin r) : 0 ≤ z j + (shiftOffset J : ℤ) := by
  have h1a : (-z j).toNat ≤ Finset.univ.sup fun k : Fin r => (-z k).toNat :=
    Finset.le_sup (f := fun k : Fin r => (-z k).toNat) (Finset.mem_univ j)
  have h1b : (Finset.univ.sup fun k : Fin r => (-z k).toNat) ≤ shiftOffset J :=
    Finset.le_sup (f := fun w : Fin r → ℤ => Finset.univ.sup fun k : Fin r => (-w k).toNat) hz
  have h1 : (-z j).toNat ≤ shiftOffset J := le_trans h1a h1b
  by_cases h : 0 ≤ -z j
  · have h2 : ((-z j).toNat : ℤ) = -z j := Int.toNat_of_nonneg h
    omega
  · omega

private lemma shiftToNat_add {r : ℕ} {c d : ℕ} {z : Fin r → ℤ}
    (hz : ∀ j, 0 ≤ z j + (c : ℤ)) :
    shiftToNat (c + d) z = shiftToNat c z + fun _ => d := by
  funext j
  simp only [shiftToNat, Pi.add_apply]
  have h1 := hz j
  have h2 : 0 ≤ z j + ((c + d : ℕ) : ℤ) := by omega
  have hc : ((z j + (c : ℤ)).toNat : ℤ) = z j + (c : ℤ) := Int.toNat_of_nonneg h1
  have hcd : ((z j + ((c + d : ℕ) : ℤ)).toNat : ℤ) = z j + ((c + d : ℕ) : ℤ) :=
    Int.toNat_of_nonneg h2
  omega

private lemma shiftToNat_add_basisInt {r : ℕ} {c : ℕ} {z : Fin r → ℤ} (j : Fin r)
    (hz : ∀ k, 0 ≤ z k + (c : ℤ)) :
    shiftToNat c (z + basisInt j 1) = shiftToNat c z + basisNat j 1 := by
  funext k
  simp only [shiftToNat, Pi.add_apply, basisInt, basisNat]
  split_ifs
  · have h1 := hz k
    have h2 : 0 ≤ z k + 1 + (c : ℤ) := by omega
    have hc1 : ((z k + (c : ℤ)).toNat : ℤ) = z k + (c : ℤ) := Int.toNat_of_nonneg h1
    have hc2 : ((z k + 1 + (c : ℤ)).toNat : ℤ) = z k + 1 + (c : ℤ) := Int.toNat_of_nonneg h2
    omega
  · simp

private lemma shiftToNat_zero_basisInt {r : ℕ} (j : Fin r) (n : ℕ) :
    shiftToNat 0 (basisInt j (n : ℤ)) = basisNat j n := by
  funext k
  simp only [shiftToNat, basisInt, basisNat, Nat.cast_zero, add_zero]
  split_ifs <;> simp

private abbrev ValAt (r : ℕ) (_ : Fin r → ℤ) : Type := Fin r → ℂ

private abbrev ValAtNat (r : ℕ) (_ : ℕ) : Type := Fin r → ℂ

private lemma measurable_finset_restrict {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (I : Finset ι) :
    Measurable (I.restrict : (∀ i, α i) → (∀ i : I, α i.1)) :=
  measurable_pi_lambda fun i => by
    have h : (fun f : ∀ j, α j => I.restrict f i) = fun f => f i.1 :=
      funext fun f => by first | rfl | simp
    rw [h]
    exact measurable_pi_apply i.1

private lemma measurable_finset_restrict₂ {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {I J : Finset ι} (hJI : J ⊆ I) :
    Measurable (Finset.restrict₂ hJI : (∀ i : I, α i.1) → (∀ j : J, α j.1)) :=
  measurable_pi_lambda fun j => by
    have h : (fun f : ∀ i : I, α i.1 => Finset.restrict₂ hJI f j) = fun f => f ⟨j.1, hJI j.2⟩ :=
      funext fun f => by first | rfl | simp
    rw [h]
    exact measurable_pi_apply (⟨j.1, hJI j.2⟩ : I)

private def evalFinset {r : ℕ} {X : Type*} (T : Fin r → X → X) (f : Fin r → X → ℂ)
    (J : Finset (Fin r → ℤ)) (c : ℕ) (x : X) : ∀ z : J, ValAt r z.1 :=
  fun z => fieldVal T f x (shiftToNat c z.1)

private lemma measurable_evalFinset {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    {f : Fin r → X → ℂ} (hf : ∀ j, Measurable (f j))
    (J : Finset (Fin r → ℤ)) (c : ℕ) :
    Measurable (evalFinset T f J c) :=
  measurable_pi_lambda fun z => measurable_fieldVal hT hf (shiftToNat c z.1)

private noncomputable def projFamily {r : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : Fin r → X → X) (f : Fin r → X → ℂ) (J : Finset (Fin r → ℤ)) :
    Measure (∀ z : J, ValAt r z.1) :=
  μ.map (evalFinset T f J (shiftOffset J))

private lemma evalFinset_map_add {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    {f : Fin r → X → ℂ} (hf : ∀ j, Measurable (f j))
    (J : Finset (Fin r → ℤ)) {c : ℕ} (hc : ∀ z ∈ J, ∀ j, 0 ≤ z j + (c : ℤ)) (d : ℕ) :
    μ.map (evalFinset T f J (c + d)) = μ.map (evalFinset T f J c) := by
  let D : Fin r → ℕ := fun _ => d
  have hae : ∀ᵐ x ∂μ, evalFinset T f J (c + d) x = evalFinset T f J c (iterMulti T D x) := by
    have hall : ∀ᵐ x ∂μ, ∀ z : J,
        iterMulti T (shiftToNat c z.1) (iterMulti T D x) =
        iterMulti T (shiftToNat c z.1 + D) x :=
      ae_all_iff.mpr fun z => iterMulti_comp_ae hT hcomm (shiftToNat c z.1) D
    filter_upwards [hall] with x hx
    funext z j
    simp only [evalFinset, fieldVal]
    rw [shiftToNat_add (hc z.1 z.2), ← hx z]
  rw [Measure.map_congr hae]
  change μ.map (evalFinset T f J c ∘ iterMulti T D) = μ.map (evalFinset T f J c)
  rw [← Measure.map_map (measurable_evalFinset hT hf J c)
        (measurePreserving_iterMulti hT D).measurable,
      (measurePreserving_iterMulti hT D).map_eq]

private lemma projFamily_eq_map {r : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    {f : Fin r → X → ℂ} (hf : ∀ j, Measurable (f j))
    (J : Finset (Fin r → ℤ)) {c : ℕ} (hc : ∀ z ∈ J, ∀ j, 0 ≤ z j + (c : ℤ)) :
    projFamily μ T f J = μ.map (evalFinset T f J c) := by
  unfold projFamily
  rw [← evalFinset_map_add hT hcomm hf J (fun z hz => shiftOffset_spec J hz) c,
      Nat.add_comm (shiftOffset J) c,
      evalFinset_map_add hT hcomm hf J hc (shiftOffset J)]

private lemma projFamily_restrict₂ {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    {f : Fin r → X → ℂ} (hf : ∀ j, Measurable (f j))
    {A B : Finset (Fin r → ℤ)} (hBA : B ⊆ A) :
    (projFamily μ T f A).map (Finset.restrict₂ hBA) = projFamily μ T f B := by
  have hrest : Measurable (Finset.restrict₂ hBA :
      (∀ z : A, ValAt r z.1) → (∀ z : B, ValAt r z.1)) :=
    measurable_finset_restrict₂ hBA
  rw [projFamily, Measure.map_map hrest (measurable_evalFinset hT hf A (shiftOffset A))]
  have hcomp : (Finset.restrict₂ hBA : (∀ z : A, ValAt r z.1) → (∀ z : B, ValAt r z.1)) ∘
      evalFinset T f A (shiftOffset A) = evalFinset T f B (shiftOffset A) :=
    funext fun x => funext fun z => by first | rfl | simp [evalFinset]
  rw [hcomp, ← projFamily_eq_map hT hcomm hf B (fun z hz => shiftOffset_spec A (hBA hz))]

private lemma isProjectiveMeasureFamily_projFamily {r : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    {f : Fin r → X → ℂ} (hf : ∀ j, Measurable (f j)) :
    IsProjectiveMeasureFamily (projFamily μ T f) := by
  intro I J h
  first
    | exact projFamily_restrict₂ hT hcomm hf h
    | exact (projFamily_restrict₂ hT hcomm hf h).symm

private def shiftEquiv {r : ℕ} (j : Fin r) :
    (∀ z : Fin r → ℤ, ValAt r z) ≃ᵐ (∀ z : Fin r → ℤ, ValAt r z) where
  toFun ψ z := ψ (z + basisInt j 1)
  invFun ψ z := ψ (z - basisInt j 1)
  left_inv ψ := by
    funext z
    change ψ (z - basisInt j 1 + basisInt j 1) = ψ z
    rw [sub_add_cancel]
  right_inv ψ := by
    funext z
    change ψ (z + basisInt j 1 - basisInt j 1) = ψ z
    rw [add_sub_cancel_right]
  measurable_toFun := measurable_pi_lambda fun z => measurable_pi_apply (z + basisInt j 1)
  measurable_invFun := measurable_pi_lambda fun z => measurable_pi_apply (z - basisInt j 1)

private lemma shiftEquiv_apply {r : ℕ} (j : Fin r)
    (ψ : ∀ z : Fin r → ℤ, ValAt r z) (z : Fin r → ℤ) :
    shiftEquiv j ψ z = ψ (z + basisInt j 1) := rfl

private lemma shiftEquiv_comm {r : ℕ} (i j : Fin r) (ψ : ∀ z : Fin r → ℤ, ValAt r z) :
    shiftEquiv i (shiftEquiv j ψ) = shiftEquiv j (shiftEquiv i ψ) := by
  funext z
  simp only [shiftEquiv_apply]
  rw [add_right_comm]

private lemma shiftEquiv_iterate {r : ℕ} (j : Fin r) (n : ℕ)
    (ψ : ∀ z : Fin r → ℤ, ValAt r z) (z : Fin r → ℤ) :
    ((shiftEquiv j)^[n] ψ) z = ψ (z + basisInt j (n : ℤ)) := by
  induction n generalizing z with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have h0 : z = z + basisInt j ((0 : ℕ) : ℤ) := by funext k; simp [basisInt]
    exact congrArg (fun w : Fin r → ℤ => (ψ w : Fin r → ℂ)) h0
  | succ n ih =>
    rw [Function.iterate_succ_apply', shiftEquiv_apply, ih]
    have hadd : (z + basisInt j 1) + basisInt j (n : ℤ) = z + basisInt j ((n + 1 : ℕ) : ℤ) := by
      funext k
      simp only [Pi.add_apply, basisInt]
      split_ifs <;> omega
    rw [hadd]

private noncomputable def cutoff (C : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ C then z else 0

private lemma measurable_cutoff (C : ℝ) : Measurable (cutoff C) :=
  Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
    measurable_id measurable_const

private lemma measurableSet_exists_tendsto_complex {α : Type*} [MeasurableSpace α]
    {g : ℕ → α → ℂ} (hg : ∀ n, Measurable (g n)) :
    MeasurableSet {x | ∃ L : ℂ, Tendsto (fun n => g n x) atTop (𝓝 L)} := by
  have hset : {x | ∃ L : ℂ, Tendsto (fun n => g n x) atTop (𝓝 L)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, {x | ‖g m x - g N x‖ < (1 : ℝ) / ((k : ℝ) + 1)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨L, hL⟩ k
      have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) :=
        div_pos zero_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one)
      rcases Metric.cauchySeq_iff'.mp hL.cauchySeq ((1 : ℝ) / ((k : ℝ) + 1)) hpos with ⟨N, hN⟩
      exact ⟨N, fun m hm => by simpa only [dist_eq_norm] using hN m hm⟩
    · intro h
      have hc : CauchySeq (fun n => g n x) := by
        rw [Metric.cauchySeq_iff']
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        refine ⟨N, fun m hm => lt_trans ?_ hk⟩
        rw [dist_eq_norm]
        exact hN m hm
      exact cauchySeq_tendsto_of_complete hc
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun N =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_lt (continuous_norm.measurable.comp ((hg m).sub (hg N))) measurable_const

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) := by
  constructor
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- `P(r)` for maps of an arbitrary probability space that commute almost everywhere. -/
theorem PointwiseTheorem.ae_cesaroConverges {r : ℕ} (hr : PointwiseTheorem r)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : Fin r → X → X} (hT : ∀ j, MeasurePreserving (T j) μ μ)
    (hcomm : ∀ i j, ∀ᵐ x ∂μ, T i (T j x) = T j (T i x))
    {f : Fin r → X → ℂ} (hf : ∀ j, Measurable (f j)) (hb : ∀ j, ∃ C : ℝ, ∀ x, ‖f j x‖ ≤ C) :
    ∀ᵐ x ∂μ, CesaroConverges fun n => ∏ j, f j ((T j)^[n] x) := by
  let P := projFamily μ T f
  have hP_fam : IsProjectiveMeasureFamily P :=
    isProjectiveMeasureFamily_projFamily hT hcomm hf
  have hP_prob : ∀ J, IsProbabilityMeasure (P J) := fun J =>
    isProbabilityMeasure_map_of_measurable (measurable_evalFinset hT hf J (shiftOffset J))
  let Q : Measure (∀ z : Fin r → ℤ, ValAt r z) := MeasureTheory.projectiveLimit P hP_fam
  have hQ : IsProjectiveLimit Q P := isProjectiveLimit_projectiveLimit hP_fam
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    have h0 : Q.map (∅ : Finset (Fin r → ℤ)).restrict = P ∅ := by
      have := hQ ∅
      first | exact this | exact this.symm
    have hrest : Measurable ((∅ : Finset (Fin r → ℤ)).restrict :
        (∀ z : Fin r → ℤ, ValAt r z) → (∀ z : (∅ : Finset (Fin r → ℤ)), ValAt r z.1)) :=
      measurable_finset_restrict ∅
    calc Q Set.univ
        = (Q.map (∅ : Finset (Fin r → ℤ)).restrict) Set.univ := by
          rw [Measure.map_apply hrest MeasurableSet.univ, Set.preimage_univ]
      _ = P ∅ Set.univ := by rw [h0]
      _ = 1 := measure_univ
  have hQ_mp : ∀ j : Fin r, MeasurePreserving (shiftEquiv j) Q Q := by
    intro j
    refine ⟨(shiftEquiv j).measurable, ?_⟩
    have : IsProbabilityMeasure (Q.map (shiftEquiv j)) :=
      isProbabilityMeasure_map_of_measurable (shiftEquiv j).measurable
    have hQ_shift : IsProjectiveLimit (Q.map (shiftEquiv j)) P := by
      intro J
      let J' : Finset (Fin r → ℤ) := J.image (fun z => z + basisInt j 1)
      let reindex : (∀ z : J', ValAt r z.1) → (∀ z : J, ValAt r z.1) :=
        fun v z => v ⟨z.1 + basisInt j 1, Finset.mem_image_of_mem _ z.2⟩
      have hreindex : Measurable reindex :=
        measurable_pi_lambda fun z =>
          measurable_pi_apply (⟨z.1 + basisInt j 1, Finset.mem_image_of_mem _ z.2⟩ : J')
      have hrestJ : Measurable (J.restrict :
          (∀ z : Fin r → ℤ, ValAt r z) → (∀ z : J, ValAt r z.1)) :=
        measurable_finset_restrict J
      have hrestJ' : Measurable (J'.restrict :
          (∀ z : Fin r → ℤ, ValAt r z) → (∀ z : J', ValAt r z.1)) :=
        measurable_finset_restrict J'
      let c : ℕ := shiftOffset J + shiftOffset J'
      have hcJ : ∀ z ∈ J, ∀ k, 0 ≤ z k + (c : ℤ) := fun z hz k => by
        have h1 := shiftOffset_spec J hz k
        have h2 : shiftOffset J ≤ c := Nat.le_add_right _ _
        omega
      have hcJ' : ∀ z ∈ J', ∀ k, 0 ≤ z k + (c : ℤ) := fun z hz k => by
        have h1 := shiftOffset_spec J' hz k
        have h2 : shiftOffset J' ≤ c := Nat.le_add_left _ _
        omega
      have hQJ' : Q.map J'.restrict = projFamily μ T f J' := by
        have := hQ J'
        first | exact this | exact this.symm
      have hae : ∀ᵐ x ∂μ,
          (reindex ∘ evalFinset T f J' c) x = (evalFinset T f J c ∘ T j) x := by
        have hall : ∀ᵐ x ∂μ, ∀ z : J,
            iterMulti T (shiftToNat c z.1) (T j x) =
            iterMulti T (shiftToNat c z.1 + basisNat j 1) x :=
          ae_all_iff.mpr fun z => iterMulti_comp_T_ae hT hcomm (shiftToNat c z.1) j
        filter_upwards [hall] with x hx
        funext z k
        simp only [Function.comp_apply, reindex, evalFinset, fieldVal]
        rw [shiftToNat_add_basisInt j (hcJ z.1 z.2), ← hx z]
      have heq : (Q.map (shiftEquiv j)).map J.restrict = P J := by
        dsimp only [P]
        rw [Measure.map_map hrestJ (shiftEquiv j).measurable]
        have hcomp : (J.restrict : (∀ z : Fin r → ℤ, ValAt r z) → (∀ z : J, ValAt r z.1)) ∘
            ⇑(shiftEquiv j) = reindex ∘ J'.restrict :=
          funext fun ψ => funext fun z => by first | rfl | simp [shiftEquiv_apply, reindex]
        rw [hcomp, ← Measure.map_map hreindex hrestJ', hQJ',
            projFamily_eq_map hT hcomm hf J' hcJ',
            Measure.map_map hreindex (measurable_evalFinset hT hf J' c),
            Measure.map_congr hae,
            ← Measure.map_map (measurable_evalFinset hT hf J c) (hT j).measurable,
            (hT j).map_eq,
            ← projFamily_eq_map hT hcomm hf J hcJ]
      first | exact heq | exact heq.symm
    exact hQ_shift.unique hQ
  choose Cfun hCfun using hb
  let C : ℝ := ∑ j : Fin r, max (Cfun j) 0
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun j _ => le_max_right _ _
  have hC : ∀ j x, ‖f j x‖ ≤ C := fun j x =>
    le_trans (hCfun j x) <| le_trans (le_max_left _ _) <|
      Finset.single_le_sum (fun k _ => le_max_right _ _) (Finset.mem_univ j)
  let F : Fin r → (∀ z : Fin r → ℤ, ValAt r z) → ℂ := fun j ψ => cutoff C (ψ 0 j)
  have hF_meas : ∀ j, Measurable (F j) := fun j =>
    (measurable_cutoff C).comp ((measurable_pi_apply j).comp (measurable_pi_apply (0 : Fin r → ℤ)))
  have hF_bound : ∀ j, ∃ C' : ℝ, ∀ ψ, ‖F j ψ‖ ≤ C' := fun j =>
    ⟨C, fun ψ => by
      dsimp only [F, cutoff]
      split_ifs with h
      · exact h
      · simpa using hC_nonneg⟩
  have hconv_Q := hr (∀ z : Fin r → ℤ, ValAt r z) Q shiftEquiv hQ_mp shiftEquiv_comm F
    hF_meas hF_bound
  let Φ_Q : (∀ z : Fin r → ℤ, ValAt r z) → (∀ n : ℕ, ValAtNat r n) :=
    fun ψ n j => ψ (basisInt j (n : ℤ)) j
  let Φ_X : X → (∀ n : ℕ, ValAtNat r n) :=
    fun x n j => f j ((T j)^[n] x)
  have hΦQ : Measurable Φ_Q :=
    measurable_pi_lambda fun n => measurable_pi_lambda fun j =>
      (measurable_pi_apply j).comp (measurable_pi_apply (basisInt j (n : ℤ)))
  have hΦX : Measurable Φ_X :=
    measurable_pi_lambda fun n => measurable_pi_lambda fun j =>
      (hf j).comp (mp_iterate (hT j) n).measurable
  have : IsProbabilityMeasure (Q.map Φ_Q) := isProbabilityMeasure_map_of_measurable hΦQ
  have : IsProbabilityMeasure (μ.map Φ_X) := isProbabilityMeasure_map_of_measurable hΦX
  let R : ∀ K : Finset ℕ, Measure (∀ n : K, ValAtNat r n.1) :=
    fun K => (μ.map Φ_X).map K.restrict
  have : ∀ K : Finset ℕ, IsProbabilityMeasure (R K) := fun K =>
    isProbabilityMeasure_map_of_measurable (measurable_finset_restrict (α := ValAtNat r) K)
  have hR_X : IsProjectiveLimit (μ.map Φ_X) R := fun _ => rfl
  have hR_Q : IsProjectiveLimit (Q.map Φ_Q) R := by
    intro K
    let J : Finset (Fin r → ℤ) :=
      K.biUnion fun n => Finset.univ.image fun j : Fin r => basisInt j (n : ℤ)
    have hmem : ∀ {n : ℕ}, n ∈ K → ∀ j : Fin r, basisInt j (n : ℤ) ∈ J := fun {n} hn j =>
      Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    have hc0 : ∀ z ∈ J, ∀ k : Fin r, 0 ≤ z k + (0 : ℤ) := by
      intro z hz k
      rcases Finset.mem_biUnion.mp hz with ⟨n, _, hzn⟩
      rcases Finset.mem_image.mp hzn with ⟨j, _, rfl⟩
      simp only [basisInt, add_zero]
      split_ifs <;> omega
    let extract : (∀ z : J, ValAt r z.1) → (∀ n : K, ValAtNat r n.1) :=
      fun v n j => v ⟨basisInt j (n.1 : ℤ), hmem n.2 j⟩ j
    have hextract : Measurable extract :=
      measurable_pi_lambda fun n => measurable_pi_lambda fun j =>
        (measurable_pi_apply j).comp
          (measurable_pi_apply (⟨basisInt j (n.1 : ℤ), hmem n.2 j⟩ : J))
    have hrestK : Measurable (K.restrict :
        (∀ n : ℕ, ValAtNat r n) → (∀ n : K, ValAtNat r n.1)) :=
      measurable_finset_restrict K
    have hrestJ : Measurable (J.restrict :
        (∀ z : Fin r → ℤ, ValAt r z) → (∀ z : J, ValAt r z.1)) :=
      measurable_finset_restrict J
    have hQJ : Q.map J.restrict = projFamily μ T f J := by
      have := hQ J
      first | exact this | exact this.symm
    have hcomp_Q : (K.restrict : (∀ n : ℕ, ValAtNat r n) → (∀ n : K, ValAtNat r n.1)) ∘ Φ_Q =
        extract ∘ J.restrict :=
      funext fun ψ => funext fun n => by first | rfl | simp [Φ_Q, extract]
    have hcomp_X : extract ∘ evalFinset T f J 0 =
        (K.restrict : (∀ n : ℕ, ValAtNat r n) → (∀ n : K, ValAtNat r n.1)) ∘ Φ_X := by
      funext x n j
      simp only [Function.comp_apply, extract, evalFinset, fieldVal, Φ_X,
        shiftToNat_zero_basisInt, iterMulti_basisNat]
      first | rfl | simp
    have heq : (Q.map Φ_Q).map K.restrict = R K := by
      dsimp only [R]
      rw [Measure.map_map hrestK hΦQ, hcomp_Q, ← Measure.map_map hextract hrestJ, hQJ,
          projFamily_eq_map hT hcomm hf J hc0,
          Measure.map_map hextract (measurable_evalFinset hT hf J 0),
          hcomp_X, ← Measure.map_map hrestK hΦX]
    first | exact heq | exact heq.symm
  have hlaw : Q.map Φ_Q = μ.map Φ_X := hR_Q.unique hR_X
  let S : Set (∀ n : ℕ, ValAtNat r n) :=
    {v | CesaroConverges fun n => ∏ j, cutoff C (v n j)}
  have hS : MeasurableSet S := by
    change MeasurableSet {v : ∀ n : ℕ, ValAtNat r n |
      ∃ L : ℂ, Tendsto (fun N => average (fun n => ∏ j, cutoff C (v n j)) N) atTop (𝓝 L)}
    apply measurableSet_exists_tendsto_complex
    intro N
    simp only [average]
    refine measurable_const.mul ?_
    refine Finset.measurable_sum (Finset.Icc 1 N) fun n _ => ?_
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    exact (measurable_cutoff C).comp ((measurable_pi_apply j).comp (measurable_pi_apply n))
  have hconv_Q' : ∀ᵐ ψ ∂Q, Φ_Q ψ ∈ S := by
    filter_upwards [hconv_Q] with ψ hψ
    have heq : (fun n => ∏ j, cutoff C (Φ_Q ψ n j)) =
        (fun n => ∏ j, F j ((shiftEquiv j)^[n] ψ)) := by
      funext n
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [F, Φ_Q, shiftEquiv_iterate, zero_add]
    simpa only [S, Set.mem_ofPred_eq, heq] using hψ
  have hS_Q : (Q.map Φ_Q) Sᶜ = 0 := by
    rw [Measure.map_apply hΦQ hS.compl]
    exact ae_iff.mp hconv_Q'
  have hS_X : (μ.map Φ_X) Sᶜ = 0 := by
    rw [← hlaw]
    exact hS_Q
  have hconv_X_cut : ∀ᵐ x ∂μ, Φ_X x ∈ S := by
    rw [ae_iff]
    change μ (Φ_X ⁻¹' Sᶜ) = 0
    rw [← Measure.map_apply hΦX hS.compl]
    exact hS_X
  filter_upwards [hconv_X_cut] with x hx
  have heq : (fun n => ∏ j, cutoff C (Φ_X x n j)) =
      (fun n => ∏ j, f j ((T j)^[n] x)) := by
    funext n
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Φ_X, cutoff, ite_eq_left (hC j ((T j)^[n] x))]
  simpa only [S, Set.mem_ofPred_eq, heq] using hx

/-- `P(r)` implies `P(2)` for `r ≥ 2`. -/
theorem PointwiseTheorem.two {r : ℕ} (hr : PointwiseTheorem r) (h2 : 2 ≤ r) :
    PointwiseTheorem 2 := by
  intro X _ _ μ _ T hT hcomm f hf hb
  let T' : Fin r → X ≃ᵐ X := fun j =>
    if j.val = 0 then T 0 else if j.val = 1 then T 1 else MeasurableEquiv.refl X
  let f' : Fin r → X → ℂ := fun j =>
    if j.val = 0 then f 0 else if j.val = 1 then f 1 else fun _ => 1
  have hT' : ∀ j, MeasurePreserving (T' j) μ μ := by
    intro j
    dsimp only [T']
    split_ifs
    · exact hT 0
    · exact hT 1
    · refine ⟨(MeasurableEquiv.refl X).measurable, ?_⟩
      have h : (⇑(MeasurableEquiv.refl X) : X → X) = id := funext fun _ => by simp
      rw [h, Measure.map_id]
  have hcomm' : ∀ i j x, T' i (T' j x) = T' j (T' i x) := by
    intro i j x
    dsimp only [T']
    split_ifs <;> first | rfl | exact hcomm _ _ x | (simp; done)
  have hf' : ∀ j, Measurable (f' j) := by
    intro j
    dsimp only [f']
    split_ifs
    · exact hf 0
    · exact hf 1
    · exact measurable_const
  have hb' : ∀ j, ∃ C : ℝ, ∀ x, ‖f' j x‖ ≤ C := by
    intro j
    dsimp only [f']
    split_ifs
    · exact hb 0
    · exact hb 1
    · exact ⟨1, fun _ => by simp⟩
  have hprod : ∀ x n, ∏ j : Fin r, f' j ((T' j)^[n] x) = ∏ j : Fin 2, f j ((T j)^[n] x) := by
    intro x n
    let j₀ : Fin r := ⟨0, by omega⟩
    let j₁ : Fin r := ⟨1, by omega⟩
    have hjne : j₀ ≠ j₁ := by
      intro h
      have := congrArg Fin.val h
      simp [j₀, j₁] at this
    rw [← Finset.prod_subset (Finset.subset_univ ({j₀, j₁} : Finset (Fin r)))]
    · rw [Finset.prod_pair hjne, Fin.prod_univ_two]
      simp [f', T', j₀, j₁]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext h)
      have h1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext h)
      simp [f', h0, h1]
  have hres := hr X μ T' hT' hcomm' f' hf' hb'
  filter_upwards [hres] with x hx
  simpa only [hprod x] using hx

/-- The theorem of Guo, Xiao and Zhang implies `P(2)`. -/
theorem PairTheorem.pointwiseTheorem_two (h : PairTheorem) : PointwiseTheorem 2 := by
  intro X _ _ μ _ T hT hcomm f hf hb
  obtain ⟨C₀, hC₀⟩ := hb 0
  obtain ⟨C₁, hC₁⟩ := hb 1
  have hcomm' : (T 0 : X → X) ∘ (T 1 : X → X) = (T 1 : X → X) ∘ (T 0 : X → X) := by
    funext x
    exact hcomm 0 1 x
  have hF : MemLp (f 0) ⊤ μ :=
    memLp_top_of_bound (hf 0).aestronglyMeasurable C₀ (Filter.Eventually.of_forall hC₀)
  have hG : MemLp (f 1) ⊤ μ :=
    memLp_top_of_bound (hf 1).aestronglyMeasurable C₁ (Filter.Eventually.of_forall hC₁)
  have hres := h X μ (T 0) (T 1) (hT 0) (hT 1) hcomm' ⊤ ⊤ le_top le_top
    (by simp) (f 0) (f 1) hF hG
  filter_upwards [hres] with x hx
  simpa only [Fin.prod_univ_two] using hx

end PoissonSuspensions
