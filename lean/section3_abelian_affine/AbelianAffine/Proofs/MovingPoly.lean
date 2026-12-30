-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import AbelianAffine.Proofs.Weyl
public import AbelianAffine.Proofs.DyadicEntropy

/-!
# Theorem 1: Moving Polynomial Phase Jump Bound and Almost Sure Convergence

Combines `correlated_poly_covering` (from `Weyl.lean`) with `lem_2_grouping` (from
`DyadicEntropy.lean`) via greedy dyadic-tree grouping and finite-horizon invariance transfer
to prove Theorem 1 (`thm:movingpoly`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace AbelianAffine

/-! ### 1. Combinatorial, dyadic-cell, and bounded-search helpers -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun x _ _ => hf x)) le_rfl

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

private lemma mem_dyadicCell_iff (M k q v : ℕ) :
    v ∈ dyadicCell M k q ↔ v / 2 ^ (M - k) = q := by
  have hpos : 0 < 2 ^ (M - k) := Nat.pow_pos (by norm_num)
  simp only [dyadicCell, Finset.mem_Ico, ← Nat.le_div_iff_mul_le hpos,
    ← Nat.div_lt_iff_lt_mul hpos]
  omega

private lemma card_dyadicCell (M k q : ℕ) :
    (dyadicCell M k q).card = 2 ^ (M - k) := by
  simp only [dyadicCell, Nat.card_Ico]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

private lemma div_lt_two_pow {M k v : ℕ} (hk : k ≤ M) (hv : v < 2 ^ M) :
    v / 2 ^ (M - k) < 2 ^ k := by
  have hpos : 0 < 2 ^ (M - k) := Nat.pow_pos (by norm_num)
  rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, Nat.add_sub_of_le hk]
  exact hv

private lemma lt_two_pow_of_mem_dyadicCell {M k q v : ℕ} (hk : k ≤ M) (hq : q < 2 ^ k)
    (hv : v ∈ dyadicCell M k q) : v < 2 ^ M := by
  simp only [dyadicCell, Finset.mem_Ico] at hv
  have hle : q + 1 ≤ 2 ^ k := hq
  calc v < (q + 1) * 2 ^ (M - k) := hv.2
    _ ≤ 2 ^ k * 2 ^ (M - k) := Nat.mul_le_mul_right _ hle
    _ = 2 ^ M := by rw [← pow_add, Nat.add_sub_of_le hk]

open Classical in
private noncomputable def findBelow (p : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | N + 1 => if p 0 then 0 else findBelow (fun k => p (k + 1)) N + 1

open Classical in
private lemma findBelow_le (p : ℕ → Prop) (N : ℕ) : findBelow p N ≤ N := by
  induction N generalizing p with
  | zero => simp [findBelow]
  | succ N ih =>
    simp only [findBelow]
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

open Classical in
private lemma le_findBelow_iff (p : ℕ → Prop) {N m : ℕ} (hm : m ≤ N) :
    m ≤ findBelow p N ↔ ∀ j < m, ¬ p j := by
  induction N generalizing p m with
  | zero =>
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst hm0
    simp [findBelow]
  | succ N ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hmN : m ≤ N := Nat.le_of_succ_le_succ hm
      simp only [findBelow]
      split_ifs with hp0
      · constructor
        · intro h
          exact absurd h (Nat.not_succ_le_zero m)
        · intro h
          exact absurd hp0 (h 0 (Nat.zero_lt_succ m))
      · rw [Nat.succ_le_succ_iff, ih _ hmN]
        constructor
        · intro h j hj
          cases j with
          | zero => exact hp0
          | succ j => exact h j (Nat.lt_of_succ_lt_succ hj)
        · intro h j hj
          exact h (j + 1) (Nat.succ_lt_succ hj)

open Classical in
private lemma findBelow_spec (p : ℕ → Prop) {N : ℕ} (h : findBelow p N < N) :
    p (findBelow p N) ∧ ∀ j < findBelow p N, ¬ p j := by
  refine ⟨?_, (le_findBelow_iff p (le_of_lt h)).mp le_rfl⟩
  induction N generalizing p with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    simp only [findBelow] at h ⊢
    split_ifs at h ⊢ with hp0
    · exact hp0
    · exact ih _ (Nat.lt_of_succ_lt_succ h)

private lemma findBelow_eq_iff (p : ℕ → Prop) {N k : ℕ} (hk : k < N) :
    findBelow p N = k ↔ p k ∧ ∀ j < k, ¬ p j := by
  constructor
  · rintro rfl
    exact findBelow_spec p hk
  · rintro ⟨hpk, hmin⟩
    have hle : k ≤ findBelow p N := (le_findBelow_iff p (le_of_lt hk)).mpr hmin
    by_contra hne
    have hlt : k < findBelow p N := lt_of_le_of_ne hle (Ne.symm hne)
    have hfb_le : findBelow p N ≤ N := findBelow_le p N
    have hmin' : ∀ j < findBelow p N, ¬ p j := (le_findBelow_iff p hfb_le).mp le_rfl
    exact hmin' k hlt hpk

/-! ### 2. Greedy dyadic-tree grouping from `correlated_poly_covering` -/

private noncomputable def dyadicCutoff (r : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (r + 1)

private lemma dyadicCutoff_pos (r : ℕ) : 0 < dyadicCutoff r :=
  pow_pos (by norm_num) (r + 1)

private lemma dyadicCutoff_lt_one (r : ℕ) : dyadicCutoff r < 1 := by
  unfold dyadicCutoff
  rw [pow_succ]
  have hle : ((2 : ℝ)⁻¹) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

open Classical in
private noncomputable def polyBall {d : ℕ} (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (t : ℝ) (U : Finset ℕ) (γ : Fin (d + 1) → ℝ) : Finset ℕ :=
  U.filter (fun v => ∀ u ∈ I,
    ‖ePhase (evalPoly (β v) (u : ℤ)) - ePhase (evalPoly γ (u : ℤ))‖ ≤ t)

open Classical in
private lemma polyBall_subset {d : ℕ} (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (t : ℝ) (U : Finset ℕ) (γ : Fin (d + 1) → ℝ) :
    polyBall β I t U γ ⊆ U :=
  Finset.filter_subset _ _

open Classical in
private lemma mem_polyBall_iff {d : ℕ} {β : ℕ → Fin (d + 1) → ℝ}
    {I : Finset ℕ} {t : ℝ} {U : Finset ℕ} {γ : Fin (d + 1) → ℝ} {v : ℕ} :
    v ∈ polyBall β I t U γ ↔
      v ∈ U ∧ ∀ u ∈ I, ‖ePhase (evalPoly (β v) (u : ℤ)) - ePhase (evalPoly γ (u : ℤ))‖ ≤ t := by
  simp [polyBall]

private def HasHeavyBall {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U : Finset ℕ) : Prop :=
  ∃ γ : Fin (d + 1) → ℝ, δ * (I.card : ℝ) ≤ ∑ v ∈ polyBall β I t U γ, b v

open Classical in
private noncomputable def cellRem {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U₀ : Finset ℕ) : ℕ → Finset ℕ
  | 0 => U₀
  | s + 1 =>
    if h : HasHeavyBall b β I δ t (cellRem b β I δ t U₀ s) then
      cellRem b β I δ t U₀ s \ polyBall β I t (cellRem b β I δ t U₀ s) (Classical.choose h)
    else
      cellRem b β I δ t U₀ s

open Classical in
private noncomputable def cellPoly {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U₀ : Finset ℕ) (s : ℕ) : Fin (d + 1) → ℝ :=
  if h : HasHeavyBall b β I δ t (cellRem b β I δ t U₀ s) then
    Classical.choose h
  else
    0

open Classical in
private noncomputable def cellGroup {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U₀ : Finset ℕ) (s : ℕ) : Finset ℕ :=
  if h : HasHeavyBall b β I δ t (cellRem b β I δ t U₀ s) then
    polyBall β I t (cellRem b β I δ t U₀ s) (Classical.choose h)
  else
    ∅

open Classical in
private lemma cellGroup_subset {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U₀ : Finset ℕ) (s : ℕ) :
    cellGroup b β I δ t U₀ s ⊆ cellRem b β I δ t U₀ s := by
  simp only [cellGroup]
  split_ifs with h
  · exact polyBall_subset _ _ _ _ _
  · exact Finset.empty_subset _

open Classical in
private lemma cellRem_succ {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U₀ : Finset ℕ) (s : ℕ) :
    cellRem b β I δ t U₀ (s + 1) = cellRem b β I δ t U₀ s \ cellGroup b β I δ t U₀ s := by
  simp only [cellRem, cellGroup]
  split_ifs <;> simp

private lemma cellRem_subset_of_le {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U₀ : Finset ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    cellRem b β I δ t U₀ s₂ ⊆ cellRem b β I δ t U₀ s₁ := by
  induction s₂ with
  | zero =>
    have hs0 : s₁ = 0 := Nat.eq_zero_of_le_zero hs
    subst hs0
    exact Finset.Subset.rfl
  | succ s₂ ih =>
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact Finset.Subset.rfl
    · rw [cellRem_succ]
      exact Finset.sdiff_subset.trans (ih (Nat.le_of_lt_succ hlt))

private lemma cellRem_subset_init {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U₀ : Finset ℕ) (s : ℕ) :
    cellRem b β I δ t U₀ s ⊆ U₀ :=
  cellRem_subset_of_le b β I δ t U₀ (Nat.zero_le s)

private lemma not_mem_cellGroup_both {d : ℕ} {b : ℕ → ℝ} {β : ℕ → Fin (d + 1) → ℝ}
    {I : Finset ℕ} {δ t : ℝ} {U₀ : Finset ℕ} {s₁ s₂ v : ℕ}
    (hs : s₁ < s₂) (hv1 : v ∈ cellGroup b β I δ t U₀ s₁) :
    v ∉ cellGroup b β I δ t U₀ s₂ := by
  intro hv2
  have hsub : cellRem b β I δ t U₀ s₂ ⊆ cellRem b β I δ t U₀ (s₁ + 1) :=
    cellRem_subset_of_le b β I δ t U₀ (Nat.succ_le_of_lt hs)
  have hv_rem : v ∈ cellRem b β I δ t U₀ (s₁ + 1) :=
    hsub (cellGroup_subset b β I δ t U₀ s₂ hv2)
  rw [cellRem_succ, Finset.mem_sdiff] at hv_rem
  exact hv_rem.2 hv1

private lemma mem_sdiff_cellRem_iff {d : ℕ} (b : ℕ → ℝ) (β : ℕ → Fin (d + 1) → ℝ)
    (I : Finset ℕ) (δ t : ℝ) (U₀ : Finset ℕ) (n v : ℕ) :
    v ∈ U₀ \ cellRem b β I δ t U₀ n ↔ ∃ s < n, v ∈ cellGroup b β I δ t U₀ s := by
  induction n with
  | zero => simp [cellRem]
  | succ n ih =>
    rw [cellRem_succ]
    have hG_sub_R : cellGroup b β I δ t U₀ n ⊆ cellRem b β I δ t U₀ n :=
      cellGroup_subset b β I δ t U₀ n
    have hR_sub_U : cellRem b β I δ t U₀ n ⊆ U₀ :=
      cellRem_subset_init b β I δ t U₀ n
    have hsplit : v ∈ U₀ \ (cellRem b β I δ t U₀ n \ cellGroup b β I δ t U₀ n) ↔
        v ∈ U₀ \ cellRem b β I δ t U₀ n ∨ v ∈ cellGroup b β I δ t U₀ n := by
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨hvU, hnot⟩
        by_cases hvR : v ∈ cellRem b β I δ t U₀ n
        · exact Or.inr (by_contra fun hvG => hnot ⟨hvR, hvG⟩)
        · exact Or.inl ⟨hvU, hvR⟩
      · rintro (⟨hvU, hvR⟩ | hvG)
        · exact ⟨hvU, fun h => hvR h.1⟩
        · exact ⟨hR_sub_U (hG_sub_R hvG), fun h => h.2 hvG⟩
    rw [hsplit, ih]
    constructor
    · rintro (⟨s, hs, hvs⟩ | hvn)
      · exact ⟨s, Nat.lt_succ_of_lt hs, hvs⟩
      · exact ⟨n, Nat.lt_succ_self n, hvn⟩
    · rintro ⟨s, hs, hvs⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hlt
      · exact Or.inr hvs
      · exact Or.inl ⟨s, hlt, hvs⟩

open Classical in
private lemma cellGroup_spec {d : ℕ} {b : ℕ → ℝ} {β : ℕ → Fin (d + 1) → ℝ}
    {I : Finset ℕ} {δ t : ℝ} {U₀ : Finset ℕ} {s v : ℕ}
    (hv : v ∈ cellGroup b β I δ t U₀ s) :
    δ * (I.card : ℝ) ≤ ∑ w ∈ cellGroup b β I δ t U₀ s, b w ∧
      ∀ u ∈ I,
        ‖ePhase (evalPoly (β v) (u : ℤ)) -
          ePhase (evalPoly (cellPoly b β I δ t U₀ s) (u : ℤ))‖ ≤ t := by
  by_cases h : HasHeavyBall b β I δ t (cellRem b β I δ t U₀ s)
  · have hgrp : cellGroup b β I δ t U₀ s =
        polyBall β I t (cellRem b β I δ t U₀ s) (Classical.choose h) := by
      simp [cellGroup, h]
    have hpoly : cellPoly b β I δ t U₀ s = Classical.choose h := by
      simp [cellPoly, h]
    rw [hgrp] at hv
    rw [hgrp, hpoly]
    exact ⟨Classical.choose_spec h, (mem_polyBall_iff.mp hv).2⟩
  · simp [cellGroup, h] at hv

open Classical in
private lemma not_hasHeavyBall_cellRem_card {d : ℕ} {b : ℕ → ℝ} {β : ℕ → Fin (d + 1) → ℝ}
    {I : Finset ℕ} {δ t : ℝ} {U₀ : Finset ℕ}
    (hδ : 0 < δ) (hI : 0 < I.card) (hU₀ : U₀ ⊆ I) :
    ¬ HasHeavyBall b β I δ t (cellRem b β I δ t U₀ I.card) := by
  have habsorb : ∀ {s m : ℕ}, s ≤ m →
      ¬ HasHeavyBall b β I δ t (cellRem b β I δ t U₀ s) →
      cellRem b β I δ t U₀ m = cellRem b β I δ t U₀ s := by
    intro s m hsm hnot
    induction m with
    | zero =>
      have hs0 : s = 0 := Nat.eq_zero_of_le_zero hsm
      subst hs0
      rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hsm with rfl | hlt
      · rfl
      · have hm_eq : cellRem b β I δ t U₀ m = cellRem b β I δ t U₀ s :=
          ih (Nat.le_of_lt_succ hlt)
        have hnot_m : ¬ HasHeavyBall b β I δ t (cellRem b β I δ t U₀ m) := by
          rwa [hm_eq]
        rw [cellRem_succ]
        simp [cellGroup, hm_eq, hnot]
  have hdec : ∀ n : ℕ,
      (∀ s < n, HasHeavyBall b β I δ t (cellRem b β I δ t U₀ s)) →
      (cellRem b β I δ t U₀ n).card + n ≤ U₀.card := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [cellRem]
    | succ n ih =>
      intro hall
      have hn : HasHeavyBall b β I δ t (cellRem b β I δ t U₀ n) :=
        hall n (Nat.lt_succ_self n)
      have hih : (cellRem b β I δ t U₀ n).card + n ≤ U₀.card :=
        ih (fun s hs => hall s (Nat.lt_succ_of_lt hs))
      let G := cellGroup b β I δ t U₀ n
      have hG_eq : G = polyBall β I t (cellRem b β I δ t U₀ n) (Classical.choose hn) := by
        simp [G, cellGroup, hn]
      have hG_heavy : δ * (I.card : ℝ) ≤ ∑ w ∈ G, b w := by
        rw [hG_eq]
        exact Classical.choose_spec hn
      have hpos_prod : 0 < δ * (I.card : ℝ) :=
        mul_pos hδ (Nat.cast_pos.mpr hI)
      have hG_ne : G ≠ ∅ := by
        intro hG0
        rw [hG0, Finset.sum_empty] at hG_heavy
        linarith
      have hG_pos : 0 < G.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hG_ne)
      have hcard_eq : (cellRem b β I δ t U₀ (n + 1)).card + G.card =
          (cellRem b β I δ t U₀ n).card := by
        rw [cellRem_succ]
        exact Finset.card_sdiff_add_card_eq_card (cellGroup_subset b β I δ t U₀ n)
      omega
  intro hbad
  have hall : ∀ s < I.card + 1, HasHeavyBall b β I δ t (cellRem b β I δ t U₀ s) := by
    intro s hs
    by_contra hnot_s
    have heq := habsorb (Nat.le_of_lt_succ hs) hnot_s
    rw [← heq] at hnot_s
    exact hnot_s hbad
  have hle1 := hdec (I.card + 1) hall
  have hle2 : U₀.card ≤ I.card := Finset.card_le_card hU₀
  omega

private noncomputable def unassignedAt (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (δ t : ℝ) : ℕ → Finset ℕ
  | 0 => Finset.range (2 ^ M)
  | k + 1 =>
    (Finset.range (2 ^ k)).biUnion (fun q =>
      let I := dyadicCell M k q
      let U₀ := I.filter (fun v => v ∈ unassignedAt M b β δ t k)
      cellRem b β I δ t U₀ I.card)

private noncomputable def cellInitAt (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (δ t : ℝ) (k q : ℕ) : Finset ℕ :=
  (dyadicCell M k q).filter (fun v => v ∈ unassignedAt M b β δ t k)

private noncomputable def cellFinalAt (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (δ t : ℝ) (k q : ℕ) : Finset ℕ :=
  cellRem b β (dyadicCell M k q) δ t (cellInitAt M b β δ t k q) (dyadicCell M k q).card

private lemma unassignedAt_succ_subset (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (δ t : ℝ) (k : ℕ) :
    unassignedAt M b β δ t (k + 1) ⊆ unassignedAt M b β δ t k := by
  intro v hv
  simp only [unassignedAt, Finset.mem_biUnion, Finset.mem_range] at hv
  rcases hv with ⟨q, _, hv_rem⟩
  have hv_init := cellRem_subset_init b β (dyadicCell M k q) δ t _ _ hv_rem
  exact (Finset.mem_filter.mp hv_init).2

private lemma unassignedAt_subset_of_le (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (δ t : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    unassignedAt M b β δ t k₂ ⊆ unassignedAt M b β δ t k₁ := by
  induction k₂ with
  | zero =>
    have hk0 : k₁ = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact Finset.Subset.rfl
  | succ k₂ ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (unassignedAt_succ_subset M b β δ t k₂).trans (ih (Nat.le_of_lt_succ hlt))

private lemma mem_unassignedAt_succ_iff {M : ℕ} {d : ℕ} {b : ℕ → ℝ}
    {β : ℕ → Fin (d + 1) → ℝ} {δ t : ℝ} {k v : ℕ}
    (hk : k ≤ M) (hv : v < 2 ^ M) :
    v ∈ unassignedAt M b β δ t (k + 1) ↔
      v ∈ cellFinalAt M b β δ t k (v / 2 ^ (M - k)) := by
  simp only [unassignedAt, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨q, _, hv_rem⟩
    have hv_init := cellRem_subset_init b β (dyadicCell M k q) δ t _ _ hv_rem
    have hv_cell : v ∈ dyadicCell M k q := (Finset.mem_filter.mp hv_init).1
    have hq_eq : v / 2 ^ (M - k) = q := (mem_dyadicCell_iff M k q v).mp hv_cell
    rw [hq_eq]
    exact hv_rem
  · intro hv_fin
    exact ⟨v / 2 ^ (M - k), div_lt_two_pow hk hv, hv_fin⟩

private noncomputable def sysBirthLevel (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (a : ℝ) (r v : ℕ) : ℕ :=
  if v < 2 ^ M then
    findBelow (fun k => v ∉ unassignedAt M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a) (k + 1))
      (M + 1)
  else
    M + 1

private noncomputable def sysStep (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (a : ℝ) (r v : ℕ) : ℕ :=
  let k := sysBirthLevel M b β a r v
  let q := v / 2 ^ (M - k)
  let I := dyadicCell M k q
  let δ := dyadicCutoff r
  let t := δ ^ a
  let U₀ := cellInitAt M b β δ t k q
  findBelow (fun s => v ∈ cellGroup b β I δ t U₀ s) I.card

private noncomputable def sysLabel (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (a : ℝ) (r v : ℕ) : ℕ :=
  let k := sysBirthLevel M b β a r v
  let q := v / 2 ^ (M - k)
  Nat.pair k (Nat.pair q (sysStep M b β a r v))

private noncomputable def sysRep (M : ℕ) {d : ℕ} (b : ℕ → ℝ)
    (β : ℕ → Fin (d + 1) → ℝ) (a : ℝ) (r p u : ℕ) (_ : Unit) : ℂ :=
  let k := (Nat.unpair p).1
  let qs := (Nat.unpair p).2
  let q := (Nat.unpair qs).1
  let s := (Nat.unpair qs).2
  let I := dyadicCell M k q
  let δ := dyadicCutoff r
  let t := δ ^ a
  let U₀ := cellInitAt M b β δ t k q
  ePhase (evalPoly (cellPoly b β I δ t U₀ s) (u : ℤ))

private lemma lt_sysBirthLevel_iff {M : ℕ} {d : ℕ} {b : ℕ → ℝ}
    {β : ℕ → Fin (d + 1) → ℝ} {a : ℝ} {r k v : ℕ}
    (hk : k ≤ M) (hv : v < 2 ^ M) :
    k < sysBirthLevel M b β a r v ↔
      v ∈ unassignedAt M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a) (k + 1) := by
  simp only [sysBirthLevel, if_pos hv]
  change k + 1 ≤ findBelow _ (M + 1) ↔ _
  rw [le_findBelow_iff _ (Nat.succ_le_succ hk)]
  constructor
  · intro h
    have hk' := h k (Nat.lt_succ_self k)
    exact by_contra fun hnot => hk' hnot
  · intro hv_un j hj hnot_j
    have hsub := unassignedAt_subset_of_le M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a)
      (Nat.succ_le_succ (Nat.le_of_lt_succ hj))
    exact hnot_j (hsub hv_un)

private lemma sysBirthLevel_le_M_spec {M : ℕ} {d : ℕ} {b : ℕ → ℝ}
    {β : ℕ → Fin (d + 1) → ℝ} {a : ℝ} {r v : ℕ}
    (hv : v < 2 ^ M) (hk : sysBirthLevel M b β a r v ≤ M) :
    let k := sysBirthLevel M b β a r v
    let q := v / 2 ^ (M - k)
    let I := dyadicCell M k q
    let δ := dyadicCutoff r
    let t := δ ^ a
    let U₀ := cellInitAt M b β δ t k q
    sysStep M b β a r v < I.card ∧
      v ∈ cellGroup b β I δ t U₀ (sysStep M b β a r v) := by
  set k := sysBirthLevel M b β a r v
  set q := v / 2 ^ (M - k)
  set I := dyadicCell M k q
  set δ := dyadicCutoff r
  set t := δ ^ a
  set U₀ := cellInitAt M b β δ t k q
  have hv_in_k : v ∈ unassignedAt M b β δ t k := by
    cases hkeq : k with
    | zero =>
      simp [unassignedAt, hv]
    | succ k' =>
      have hk'_lt : k' < sysBirthLevel M b β a r v := by
        change k' < k
        omega
      have hk'_le : k' ≤ M := by omega
      exact (lt_sysBirthLevel_iff hk'_le hv).mp hk'_lt
  have hv_not_succ : v ∉ unassignedAt M b β δ t (k + 1) := by
    have hk_eq : k = findBelow (fun j => v ∉ unassignedAt M b β δ t (j + 1)) (M + 1) := by
      dsimp only [k, sysBirthLevel, δ, t]
      rw [if_pos hv]
    have hfb_lt : findBelow (fun j => v ∉ unassignedAt M b β δ t (j + 1)) (M + 1) < M + 1 := by
      rw [← hk_eq]
      exact Nat.lt_succ_of_le hk
    have hspec := (findBelow_spec (fun j => v ∉ unassignedAt M b β δ t (j + 1)) hfb_lt).1
    rwa [← hk_eq] at hspec
  have hv_cell : v ∈ I := (mem_dyadicCell_iff M k q v).mpr rfl
  have hv_U₀ : v ∈ U₀ := Finset.mem_filter.mpr ⟨hv_cell, hv_in_k⟩
  have hv_not_fin : v ∉ cellFinalAt M b β δ t k q := by
    intro hfin
    exact hv_not_succ ((mem_unassignedAt_succ_iff hk hv).mpr hfin)
  have hv_sdiff : v ∈ U₀ \ cellRem b β I δ t U₀ I.card :=
    Finset.mem_sdiff.mpr ⟨hv_U₀, hv_not_fin⟩
  rcases (mem_sdiff_cellRem_iff b β I δ t U₀ I.card v).mp hv_sdiff with ⟨s₀, hs₀, hvs₀⟩
  have hstep_lt : sysStep M b β a r v < I.card := by
    by_contra hge
    have hle : I.card ≤ sysStep M b β a r v := le_of_not_gt hge
    have hnone := (le_findBelow_iff (fun s => v ∈ cellGroup b β I δ t U₀ s) le_rfl).mp hle
    exact hnone s₀ hs₀ hvs₀
  have hstep_mem : v ∈ cellGroup b β I δ t U₀ (sysStep M b β a r v) :=
    (findBelow_spec (fun s => v ∈ cellGroup b β I δ t U₀ s) hstep_lt).1
  exact ⟨hstep_lt, hstep_mem⟩

private lemma eq_of_mem_cellGroup {M : ℕ} {d : ℕ} {b : ℕ → ℝ}
    {β : ℕ → Fin (d + 1) → ℝ} {a : ℝ} {r k q s w : ℕ}
    (hk : k ≤ M) (hq : q < 2 ^ k) (hs : s < (dyadicCell M k q).card)
    (hw : w ∈ cellGroup b β (dyadicCell M k q) (dyadicCutoff r) ((dyadicCutoff r) ^ a)
      (cellInitAt M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a) k q) s) :
    w ∈ dyadicCell M k q ∧
      sysBirthLevel M b β a r w = k ∧
      sysStep M b β a r w = s := by
  set I := dyadicCell M k q
  set δ := dyadicCutoff r
  set t := δ ^ a
  set U₀ := cellInitAt M b β δ t k q
  have hw_U₀ : w ∈ U₀ :=
    cellRem_subset_init b β I δ t U₀ s (cellGroup_subset b β I δ t U₀ s hw)
  have hw_I : w ∈ I := (Finset.mem_filter.mp hw_U₀).1
  have hw_un_k : w ∈ unassignedAt M b β δ t k := (Finset.mem_filter.mp hw_U₀).2
  have hw_2M : w < 2 ^ M := lt_two_pow_of_mem_dyadicCell hk hq hw_I
  have hw_div : w / 2 ^ (M - k) = q := (mem_dyadicCell_iff M k q w).mp hw_I
  have hw_sdiff : w ∈ U₀ \ cellRem b β I δ t U₀ I.card :=
    (mem_sdiff_cellRem_iff b β I δ t U₀ I.card w).mpr ⟨s, hs, hw⟩
  have hw_not_fin : w ∉ cellFinalAt M b β δ t k q := (Finset.mem_sdiff.mp hw_sdiff).2
  have hw_not_succ : w ∉ unassignedAt M b β δ t (k + 1) := by
    rw [mem_unassignedAt_succ_iff hk hw_2M, hw_div]
    exact hw_not_fin
  have hbirth : sysBirthLevel M b β a r w = k := by
    simp only [sysBirthLevel, if_pos hw_2M]
    refine (findBelow_eq_iff _ (Nat.lt_succ_of_le hk)).mpr ⟨hw_not_succ, ?_⟩
    intro j hj hnot_j
    have hsub := unassignedAt_subset_of_le M b β δ t (Nat.succ_le_of_lt hj)
    exact hnot_j (hsub hw_un_k)
  have hstep : sysStep M b β a r w = s := by
    simp only [sysStep, hbirth, hw_div]
    refine (findBelow_eq_iff _ hs).mpr ⟨hw, ?_⟩
    intro j hj hw_j
    exact not_mem_cellGroup_both hj hw_j hw
  exact ⟨hw_I, hbirth, hstep⟩

open Classical in
private lemma greedy_residual_bound {d : ℕ} (M : ℕ)
    (b : ℕ → ℝ) (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ 1)
    (β : ℕ → Fin (d + 1) → ℝ)
    (C_cov : ℝ) (hC_cov1 : 1 ≤ C_cov)
    (h_cov : ∀ (a₀ L : ℕ) (ρ t : ℝ) (α : Fin (d + 1) → ℝ),
      1 ≤ L → 0 < ρ → ρ < 1 → 0 < t → t < 1 →
      ∃ (S : Finset (Fin (d + 1) → ℝ)),
        (S.card : ℝ) ≤ C_cov * (ρ * t) ^ (-C_cov) ∧
        ∀ γ₀ : Fin (d + 1) → ℝ,
          ρ ≤ ‖((L : ℂ)⁻¹) * ∑ u ∈ Finset.Ico a₀ (a₀ + L),
            ePhase (evalPoly α (u : ℤ)) * starRingEnd ℂ (ePhase (evalPoly γ₀ (u : ℤ)))‖ →
          ∃ γ ∈ S, ∀ u ∈ Finset.Ico a₀ (a₀ + L),
            ‖ePhase (evalPoly γ₀ (u : ℤ)) - ePhase (evalPoly γ (u : ℤ))‖ ≤ t)
    (r k q : ℕ) (hk : k ≤ M) (hq : q < 2 ^ k)
    (B : Finset ℕ) (hB : B ⊆ dyadicCell M k q) :
    (((dyadicCell M k q).card : ℝ)⁻¹) *
      ∑ u ∈ dyadicCell M k q,
        ∫ _x : Unit, ‖(((dyadicCell M k q).card : ℂ)⁻¹) *
          ∑ v ∈ B.filter (fun v => k < sysBirthLevel M b β (1 / (1 + 2 * C_cov)) r v),
            (b v : ℂ) * ePhase (evalPoly (β v) (u : ℤ))‖ ^ 2 ∂(Measure.dirac ())
      ≤ (1 + C_cov) * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ (1 / (1 + 2 * C_cov)) := by
  set a : ℝ := 1 / (1 + 2 * C_cov)
  set I : Finset ℕ := dyadicCell M k q
  set L : ℕ := 2 ^ (M - k)
  set δ : ℝ := dyadicCutoff r
  set t : ℝ := δ ^ a
  have hI_card : I.card = L := card_dyadicCell M k q
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ (by norm_num)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hL1)
  have hδ0 : 0 < δ := dyadicCutoff_pos r
  have hδ1 : δ < 1 := dyadicCutoff_lt_one r
  have ha0 : 0 < a := div_pos one_pos (by linarith)
  have ht0 : 0 < t := Real.rpow_pos_of_pos hδ0 a
  have ht1 : t < 1 := Real.rpow_lt_one hδ0.le hδ1 ha0
  set U : Finset ℕ := B.filter (fun v => k < sysBirthLevel M b β a r v)
  have hU_sub_I : U ⊆ I := (Finset.filter_subset _ _).trans hB
  have hU_sub_final : U ⊆ cellFinalAt M b β δ t k q := by
    intro v hv
    have hv_filt := Finset.mem_filter.mp hv
    have hvI : v ∈ I := hB hv_filt.1
    have hv2M : v < 2 ^ M := lt_two_pow_of_mem_dyadicCell hk hq hvI
    have hv_un : v ∈ unassignedAt M b β δ t (k + 1) :=
      (lt_sysBirthLevel_iff hk hv2M).mp hv_filt.2
    have hv_div : v / 2 ^ (M - k) = q := (mem_dyadicCell_iff M k q v).mp hvI
    rw [mem_unassignedAt_succ_iff hk hv2M, hv_div] at hv_un
    exact hv_un
  have hnot_heavy : ¬ HasHeavyBall b β I δ t (cellFinalAt M b β δ t k q) :=
    not_hasHeavyBall_cellRem_card hδ0
      (by rw [hI_card]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hL1)
      (Finset.filter_subset _ _)
  have hball_le : ∀ γ : Fin (d + 1) → ℝ, ∑ w ∈ polyBall β I t U γ, b w ≤ δ * (L : ℝ) := by
    intro γ
    have hsub_ball : polyBall β I t U γ ⊆ polyBall β I t (cellFinalAt M b β δ t k q) γ := by
      intro w hw
      rw [mem_polyBall_iff] at hw ⊢
      exact ⟨hU_sub_final hw.1, hw.2⟩
    have hlt_final :
        ∑ w ∈ polyBall β I t (cellFinalAt M b β δ t k q) γ, b w < δ * (I.card : ℝ) := by
      by_contra hge
      exact hnot_heavy ⟨γ, le_of_not_gt hge⟩
    rw [hI_card] at hlt_final
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_ball (fun w _ _ => hb0 w)).trans
      (le_of_lt hlt_final)
  let ψ : ℕ → ℕ → ℂ := fun v u => ePhase (evalPoly (β v) (u : ℤ))
  let Zc : ℕ → ℂ := fun u => ∑ v ∈ U, (b v : ℂ) * ψ v u
  have hdirac : ((I.card : ℝ)⁻¹) * ∑ u ∈ I,
      ∫ _x : Unit, ‖((I.card : ℂ)⁻¹) * Zc u‖ ^ 2 ∂(Measure.dirac ()) =
      ((L : ℝ)⁻¹) ^ 3 * ∑ u ∈ I, ‖Zc u‖ ^ 2 := by
    have hint : ∀ u ∈ I,
        ∫ _x : Unit, ‖((I.card : ℂ)⁻¹) * Zc u‖ ^ 2 ∂(Measure.dirac ()) =
          ((L : ℝ)⁻¹) ^ 2 * ‖Zc u‖ ^ 2 := by
      intro u _
      rw [integral_dirac' _ () stronglyMeasurable_const, hI_card, norm_mul, norm_inv,
        Complex.norm_natCast, mul_pow]
    rw [Finset.sum_congr rfl hint, ← Finset.mul_sum, hI_card]
    ring
  rw [hdirac]
  set T : ℝ := ∑ u ∈ I, ‖Zc u‖ ^ 2
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hTc : (T : ℂ) = ∑ v ∈ U, ∑ w ∈ U,
      (b v : ℂ) * (b w : ℂ) * ∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u) := by
    simp only [T, Complex.ofReal_sum, Complex.ofReal_pow]
    have h1 : ∀ u ∈ I, (‖Zc u‖ : ℂ) ^ 2 =
        ∑ v ∈ U, ∑ w ∈ U, (b v : ℂ) * (b w : ℂ) * (ψ v u * starRingEnd ℂ (ψ w u)) := by
      intro u _
      rw [← Complex.mul_conj' (Zc u)]
      simp only [Zc, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
  let corr : ℕ → ℕ → ℝ := fun v w =>
    ‖((L : ℂ)⁻¹) * ∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖
  have hT_le_corr : T ≤ (L : ℝ) * ∑ v ∈ U, b v * ∑ w ∈ U, b w * corr v w := by
    have hnormT : T = ‖(T : ℂ)‖ := (Complex.norm_of_nonneg hT0).symm
    rw [hnormT, hTc]
    calc ‖∑ v ∈ U, ∑ w ∈ U, (b v : ℂ) * (b w : ℂ) * ∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖
        ≤ ∑ v ∈ U, ‖∑ w ∈ U, (b v : ℂ) * (b w : ℂ) * ∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ v ∈ U, ∑ w ∈ U, ‖(b v : ℂ) * (b w : ℂ) * ∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖ :=
          Finset.sum_le_sum fun v _ => norm_sum_le _ _
      _ = (L : ℝ) * ∑ v ∈ U, b v * ∑ w ∈ U, b w * corr v w := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [corr]
          rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast,
            Complex.norm_of_nonneg (hb0 v), Complex.norm_of_nonneg (hb0 w)]
          calc (b v * b w) * ‖∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖
              = ((L : ℝ) * (L : ℝ)⁻¹) *
                  ((b v * b w) * ‖∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖) := by
                  rw [mul_inv_cancel₀ hL_pos.ne', one_mul]
            _ = (L : ℝ) *
                  (b v * (b w * ((L : ℝ)⁻¹ * ‖∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖))) := by
                  ring
  have hcorr_le_one : ∀ v w, corr v w ≤ 1 := fun v w => by
    dsimp only [corr]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_norm : ‖∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖ ≤ (L : ℝ) := by
      calc ‖∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖
          ≤ ∑ u ∈ I, ‖ψ v u * starRingEnd ℂ (ψ w u)‖ := norm_sum_le _ _
        _ = ∑ _u ∈ I, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [norm_mul, Complex.norm_conj, norm_ePhase, norm_ePhase, mul_one]
        _ = (L : ℝ) := by simp [hI_card]
    calc ((L : ℝ)⁻¹) * ‖∑ u ∈ I, ψ v u * starRingEnd ℂ (ψ w u)‖
        ≤ ((L : ℝ)⁻¹) * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hL_pos.le)
      _ = 1 := inv_mul_cancel₀ hL_pos.ne'
  have hexp_eq : (t * t) ^ (-C_cov) * δ = t := by
    have haD : a * (1 + 2 * C_cov) = 1 := one_div_mul_cancel (by linarith)
    have ha_eq : 2 * a * (-C_cov) + 1 = a := by
      calc 2 * a * (-C_cov) + 1
          = 2 * a * (-C_cov) + a * (1 + 2 * C_cov) := by rw [haD]
        _ = a := by ring
    dsimp only [t]
    calc (δ ^ a * δ ^ a) ^ (-C_cov) * δ
        = (δ ^ (a + a)) ^ (-C_cov) * δ := by rw [← Real.rpow_add hδ0 a a]
      _ = (δ ^ (2 * a)) ^ (-C_cov) * δ := by rw [← two_mul]
      _ = δ ^ (2 * a * (-C_cov)) * δ ^ (1 : ℝ) := by
          rw [← Real.rpow_mul hδ0.le (2 * a) (-C_cov), Real.rpow_one δ]
      _ = δ ^ (2 * a * (-C_cov) + 1) := (Real.rpow_add hδ0 _ _).symm
      _ = δ ^ a := by rw [ha_eq]
  have hI_ico : I = Finset.Ico (q * L) (q * L + L) := by
    simp only [I, dyadicCell, L]
    congr 1
    ring
  have hinner_le : ∀ v ∈ U, ∑ w ∈ U, b w * corr v w ≤ (1 + C_cov) * t * (L : ℝ) := by
    intro v _
    let U_hi := U.filter (fun w => t ≤ corr v w)
    let U_lo := U.filter (fun w => ¬ (t ≤ corr v w))
    have hsplit : ∑ w ∈ U, b w * corr v w =
        ∑ w ∈ U_hi, b w * corr v w + ∑ w ∈ U_lo, b w * corr v w :=
      (Finset.sum_filter_add_sum_filter_not U (fun w => t ≤ corr v w)
        (fun w => b w * corr v w)).symm
    have hlo_le : ∑ w ∈ U_lo, b w * corr v w ≤ (L : ℝ) * t := by
      have hterm : ∀ w ∈ U_lo, b w * corr v w ≤ t := by
        intro w hw
        have hw_not : ¬ (t ≤ corr v w) := (Finset.mem_filter.mp hw).2
        have hcw_le : corr v w ≤ t := le_of_not_ge hw_not
        have hcw_nn : 0 ≤ corr v w := norm_nonneg _
        calc b w * corr v w ≤ 1 * t := mul_le_mul (hb1 w) hcw_le hcw_nn zero_le_one
          _ = t := one_mul t
      have hcard_lo : (U_lo.card : ℝ) ≤ (L : ℝ) := by
        rw [← hI_card]
        exact Nat.cast_le.mpr (Finset.card_le_card ((Finset.filter_subset _ _).trans hU_sub_I))
      calc ∑ w ∈ U_lo, b w * corr v w
          ≤ ∑ _w ∈ U_lo, t := Finset.sum_le_sum hterm
        _ = (U_lo.card : ℝ) * t := by simp
        _ ≤ (L : ℝ) * t := mul_le_mul_of_nonneg_right hcard_lo ht0.le
    rcases h_cov (q * L) L t t (β v) hL1 ht0 ht1 ht0 ht1 with ⟨S, hS_card, hS_cov⟩
    have hhi_sub : U_hi ⊆ S.biUnion (fun γ => polyBall β I t U γ) := by
      intro w hw
      have hw_filt := Finset.mem_filter.mp hw
      have hw_corr : t ≤ corr v w := hw_filt.2
      dsimp only [corr, ψ] at hw_corr
      rw [hI_ico] at hw_corr
      rcases hS_cov (β w) hw_corr with ⟨γ, hγS, hγ_approx⟩
      rw [← hI_ico] at hγ_approx
      exact Finset.mem_biUnion.mpr ⟨γ, hγS, mem_polyBall_iff.mpr ⟨hw_filt.1, hγ_approx⟩⟩
    have hhi_le : ∑ w ∈ U_hi, b w * corr v w ≤ C_cov * t * (L : ℝ) := by
      calc ∑ w ∈ U_hi, b w * corr v w
          ≤ ∑ w ∈ U_hi, b w * 1 :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hcorr_le_one v w) (hb0 w)
        _ = ∑ w ∈ U_hi, b w := by simp
        _ ≤ ∑ w ∈ S.biUnion (fun γ => polyBall β I t U γ), b w :=
            Finset.sum_le_sum_of_subset_of_nonneg hhi_sub (fun w _ _ => hb0 w)
        _ ≤ ∑ γ ∈ S, ∑ w ∈ polyBall β I t U γ, b w :=
            sum_biUnion_le_of_nonneg hb0
        _ ≤ ∑ _γ ∈ S, δ * (L : ℝ) :=
            Finset.sum_le_sum fun γ _ => hball_le γ
        _ = (S.card : ℝ) * (δ * (L : ℝ)) := by simp
        _ ≤ (C_cov * (t * t) ^ (-C_cov)) * (δ * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hS_card (mul_nonneg hδ0.le hL_pos.le)
        _ = C_cov * ((t * t) ^ (-C_cov) * δ) * (L : ℝ) := by ring
        _ = C_cov * t * (L : ℝ) := by rw [hexp_eq]
    rw [hsplit]
    linarith
  have houter_le : ∑ v ∈ U, b v * ∑ w ∈ U, b w * corr v w ≤
      (L : ℝ) * ((1 + C_cov) * t * (L : ℝ)) := by
    have hconst_nn : 0 ≤ (1 + C_cov) * t * (L : ℝ) :=
      mul_nonneg (mul_nonneg (by linarith) ht0.le) hL_pos.le
    have hcard_U : (U.card : ℝ) ≤ (L : ℝ) := by
      rw [← hI_card]
      exact Nat.cast_le.mpr (Finset.card_le_card hU_sub_I)
    calc ∑ v ∈ U, b v * ∑ w ∈ U, b w * corr v w
        ≤ ∑ _v ∈ U, 1 * ((1 + C_cov) * t * (L : ℝ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hsum_nn : 0 ≤ ∑ w ∈ U, b w * corr v w :=
            Finset.sum_nonneg fun w _ => mul_nonneg (hb0 w) (norm_nonneg _)
          exact mul_le_mul (hb1 v) (hinner_le v hv) hsum_nn zero_le_one
      _ = (U.card : ℝ) * ((1 + C_cov) * t * (L : ℝ)) := by simp
      _ ≤ (L : ℝ) * ((1 + C_cov) * t * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_U hconst_nn
  have hT_bound : T ≤ (L : ℝ) ^ 3 * ((1 + C_cov) * t) := by
    calc T ≤ (L : ℝ) * ∑ v ∈ U, b v * ∑ w ∈ U, b w * corr v w := hT_le_corr
      _ ≤ (L : ℝ) * ((L : ℝ) * ((1 + C_cov) * t * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left houter_le hL_pos.le
      _ = (L : ℝ) ^ 3 * ((1 + C_cov) * t) := by ring
  calc ((L : ℝ)⁻¹) ^ 3 * T
      ≤ ((L : ℝ)⁻¹) ^ 3 * ((L : ℝ) ^ 3 * ((1 + C_cov) * t)) :=
        mul_le_mul_of_nonneg_left hT_bound (pow_nonneg (inv_nonneg.mpr hL_pos.le) 3)
    _ = (((L : ℝ)⁻¹ * (L : ℝ)) ^ 3) * ((1 + C_cov) * t) := by ring
    _ = (1 + C_cov) * t := by rw [inv_mul_cancel₀ hL_pos.ne']; ring

private noncomputable def greedyGroupingSystem {d : ℕ} (M : ℕ)
    (b : ℕ → ℝ) (hb0 : ∀ v, 0 ≤ b v) (hb1 : ∀ v, b v ≤ 1)
    (β : ℕ → Fin (d + 1) → ℝ)
    (C_cov : ℝ) (hC_cov1 : 1 ≤ C_cov)
    (h_cov : ∀ (a₀ L : ℕ) (ρ t : ℝ) (α : Fin (d + 1) → ℝ),
      1 ≤ L → 0 < ρ → ρ < 1 → 0 < t → t < 1 →
      ∃ (S : Finset (Fin (d + 1) → ℝ)),
        (S.card : ℝ) ≤ C_cov * (ρ * t) ^ (-C_cov) ∧
        ∀ γ₀ : Fin (d + 1) → ℝ,
          ρ ≤ ‖((L : ℂ)⁻¹) * ∑ u ∈ Finset.Ico a₀ (a₀ + L),
            ePhase (evalPoly α (u : ℤ)) * starRingEnd ℂ (ePhase (evalPoly γ₀ (u : ℤ)))‖ →
          ∃ γ ∈ S, ∀ u ∈ Finset.Ico a₀ (a₀ + L),
            ‖ePhase (evalPoly γ₀ (u : ℤ)) - ePhase (evalPoly γ (u : ℤ))‖ ≤ t) :
    DyadicGroupingSystem M (Measure.dirac ()) b
      (fun v u _ => ePhase (evalPoly (β v) (u : ℤ)))
      (1 + C_cov) (1 / (1 + 2 * C_cov)) where
  hC := by linarith
  ha := div_pos one_pos (by linarith)
  hb_nonneg := hb0
  hb_le_one := hb1
  hφ_meas := fun _ _ => measurable_const
  hφ_bound := fun v u _ => (norm_ePhase (evalPoly (β v) (u : ℤ))).le
  birthLevel := sysBirthLevel M b β (1 / (1 + 2 * C_cov))
  label := sysLabel M b β (1 / (1 + 2 * C_cov))
  rep := sysRep M b β (1 / (1 + 2 * C_cov))
  hrep_meas := fun _ _ _ => measurable_const
  hrep_bound := fun _ _ _ _ => (norm_ePhase _).le
  birth_node_unique := fun _ _ _ _ _ _ _ hlab => by
    have h1 := Nat.pair_eq_pair.mp hlab
    have h2 := Nat.pair_eq_pair.mp h1.2
    exact ⟨h1.1, h2.1⟩
  birth_weight := fun r v hv hk => by
    set a : ℝ := 1 / (1 + 2 * C_cov)
    set k : ℕ := sysBirthLevel M b β a r v
    set q : ℕ := v / 2 ^ (M - k)
    set I : Finset ℕ := dyadicCell M k q
    set δ : ℝ := dyadicCutoff r
    set t : ℝ := δ ^ a
    set U₀ : Finset ℕ := cellInitAt M b β δ t k q
    set s : ℕ := sysStep M b β a r v
    have hspec := sysBirthLevel_le_M_spec hv hk
    have hs_lt : s < I.card := hspec.1
    have hv_grp : v ∈ cellGroup b β I δ t U₀ s := hspec.2
    have hheavy : δ * (I.card : ℝ) ≤ ∑ w ∈ cellGroup b β I δ t U₀ s, b w :=
      (cellGroup_spec hv_grp).1
    have hq : q < 2 ^ k := div_lt_two_pow hk hv
    have hsub : cellGroup b β I δ t U₀ s ⊆
        I.filter (fun w => sysBirthLevel M b β a r w = k ∧
          sysLabel M b β a r w = sysLabel M b β a r v) := by
      intro w hw
      rcases eq_of_mem_cellGroup hk hq hs_lt hw with ⟨hw_I, hw_birth, hw_step⟩
      have hw_div : w / 2 ^ (M - k) = q := (mem_dyadicCell_iff M k q w).mp hw_I
      refine Finset.mem_filter.mpr ⟨hw_I, hw_birth, ?_⟩
      simp only [sysLabel, hw_birth, hw_div, hw_step]
      rfl
    have hcard_eq : (I.card : ℝ) = (2 ^ (M - k) : ℝ) := by
      rw [card_dyadicCell, Nat.cast_pow, Nat.cast_ofNat]
    calc ((2 : ℝ)⁻¹ ^ (r + 1)) * (2 ^ (M - k) : ℝ)
        = δ * (I.card : ℝ) := by rw [hcard_eq]; rfl
      _ ≤ ∑ w ∈ cellGroup b β I δ t U₀ s, b w := hheavy
      _ ≤ ∑ w ∈ I.filter (fun w => sysBirthLevel M b β a r w = k ∧
            sysLabel M b β a r w = sysLabel M b β a r v), b w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hb0 w)
  approx_on_birth := fun r v hv hk u hu _ => by
    set a : ℝ := 1 / (1 + 2 * C_cov)
    have hv_grp := (sysBirthLevel_le_M_spec (a := a) hv hk).2
    have happrox := (cellGroup_spec hv_grp).2 u hu
    simpa only [sysRep, sysLabel, Nat.unpair_pair, dyadicCutoff] using happrox
  residual_bound := fun r k q hk hq B hB =>
    greedy_residual_bound M b hb0 hb1 β C_cov hC_cov1 h_cov r k q hk hq B hB
  root_exhaust := by
    classical
    set a : ℝ := 1 / (1 + 2 * C_cov)
    let rv : ℕ → ℕ := fun v =>
      if 0 < b v then Classical.choose (exists_nat_ge ((2 : ℝ) ^ M / b v)) else 0
    refine ⟨∑ v ∈ Finset.range (2 ^ M), rv v, ?_⟩
    intro r hr v hv hbv
    have hrv_le_sum : rv v ≤ ∑ w ∈ Finset.range (2 ^ M), rv w := by
      simpa using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hv))
        (fun _ _ _ => Nat.zero_le _)
    have hrv_le_r : rv v ≤ r := hrv_le_sum.trans hr
    have hrv_ge : (2 : ℝ) ^ M / b v ≤ (rv v : ℝ) := by
      simp only [rv, if_pos hbv]
      exact Classical.choose_spec (exists_nat_ge ((2 : ℝ) ^ M / b v))
    have hr_lt_pow : r ≤ 2 ^ (r + 1) :=
      (Nat.le_succ r).trans (Nat.lt_two_pow_self).le
    have hdiv_le : (2 : ℝ) ^ M / b v ≤ (2 : ℝ) ^ (r + 1) := by
      calc (2 : ℝ) ^ M / b v ≤ (rv v : ℝ) := hrv_ge
        _ ≤ (r : ℝ) := Nat.cast_le.mpr hrv_le_r
        _ ≤ ((2 ^ (r + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hr_lt_pow
        _ = (2 : ℝ) ^ (r + 1) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    have hpow_le : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (r + 1) * b v :=
      (div_le_iff₀ hbv).mp hdiv_le
    have hδ_le : dyadicCutoff r * (2 : ℝ) ^ M ≤ b v := by
      unfold dyadicCutoff
      calc ((2 : ℝ)⁻¹ ^ (r + 1)) * (2 : ℝ) ^ M
          ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) * ((2 : ℝ) ^ (r + 1) * b v) :=
            mul_le_mul_of_nonneg_left hpow_le (pow_nonneg (by norm_num) _)
        _ = (((2 : ℝ)⁻¹ * 2) ^ (r + 1)) * b v := by rw [← mul_assoc, ← mul_pow]
        _ = b v := by norm_num
    by_contra hne0
    have hpos_birth : 0 < sysBirthLevel M b β a r v := Nat.pos_of_ne_zero hne0
    have hv_un1 : v ∈ unassignedAt M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a) 1 :=
      (lt_sysBirthLevel_iff (Nat.zero_le M) hv).mp hpos_birth
    have hdiv0 : v / 2 ^ (M - 0) = 0 := by
      rw [Nat.sub_zero]
      exact Nat.div_eq_of_lt hv
    have hv_fin0 : v ∈ cellFinalAt M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a) 0 0 := by
      have hm := (mem_unassignedAt_succ_iff (Nat.zero_le M) hv).mp hv_un1
      rwa [hdiv0] at hm
    set I₀ := dyadicCell M 0 0
    have hI₀_card : (I₀.card : ℝ) = (2 : ℝ) ^ M := by
      rw [card_dyadicCell, Nat.sub_zero, Nat.cast_pow, Nat.cast_ofNat]
    have ht_nonneg : 0 ≤ (dyadicCutoff r) ^ a :=
      Real.rpow_nonneg (dyadicCutoff_pos r).le a
    have hv_ball : v ∈ polyBall β I₀ ((dyadicCutoff r) ^ a)
        (cellFinalAt M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a) 0 0) (β v) := by
      refine mem_polyBall_iff.mpr ⟨hv_fin0, fun u _ => ?_⟩
      rw [sub_self, norm_zero]
      exact ht_nonneg
    have hsum_ge : dyadicCutoff r * (I₀.card : ℝ) ≤
        ∑ w ∈ polyBall β I₀ ((dyadicCutoff r) ^ a)
          (cellFinalAt M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a) 0 0) (β v), b w := by
      rw [hI₀_card]
      calc dyadicCutoff r * (2 : ℝ) ^ M ≤ b v := hδ_le
        _ ≤ ∑ w ∈ polyBall β I₀ ((dyadicCutoff r) ^ a)
              (cellFinalAt M b β (dyadicCutoff r) ((dyadicCutoff r) ^ a) 0 0) (β v), b w := by
            simpa using Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.singleton_subset_iff.mpr hv_ball) (fun w _ _ => hb0 w)
    have hI₀_pos : 0 < I₀.card := by
      rw [card_dyadicCell, Nat.sub_zero]
      exact Nat.pow_pos (by norm_num)
    exact not_hasHeavyBall_cellRem_card (dyadicCutoff_pos r) hI₀_pos
      (Finset.filter_subset _ _) ⟨β v, hsum_ge⟩

/-! ### 3. Moving polynomial binomial phase rewrite -/

private noncomputable def siteWeight {Z : Type*} (R : Z → Z) (a : Z → ℂ) (z : Z) (v : ℕ) : ℝ :=
  ‖a (R^[v] z)‖

private noncomputable def siteArgPhase {Z : Type*} (R : Z → Z) (a : Z → ℂ) (z : Z) (v : ℕ) : ℝ :=
  Complex.arg (a (R^[v] z)) / (2 * Real.pi)

private noncomputable def sitePoly {Z : Type*} (R : Z → Z) {d : ℕ}
    (α : Fin (d + 1) → Z → ℝ) (a : Z → ℂ) (z : Z) (v : ℕ) (l : Fin (d + 1)) : ℝ :=
  (if (l : ℕ) = 0 then siteArgPhase R a z v else 0) +
    ∑ j : Fin (d + 1), α j (R^[v] z) *
      ((-1 : ℝ) ^ (l : ℕ) * (v : ℝ) ^ ((j : ℕ) - (l : ℕ)) * ((j : ℕ).choose (l : ℕ) : ℝ))

private noncomputable def sitePhase {Z : Type*} (R : Z → Z) {d : ℕ}
    (α : Fin (d + 1) → Z → ℝ) (a : Z → ℂ) (z : Z) (v u : ℕ) (_ : Unit) : ℂ :=
  ePhase (evalPoly (sitePoly R α a z v) (u : ℤ))

private lemma norm_mul_ePhase_arg (w : ℂ) :
    (‖w‖ : ℂ) * ePhase (Complex.arg w / (2 * Real.pi)) = w := by
  unfold ePhase
  have hc : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hexp : (2 : ℂ) * (Real.pi : ℂ) * Complex.I *
      (((Complex.arg w / (2 * Real.pi) : ℝ) : ℂ)) = (Complex.arg w : ℂ) * Complex.I := by
    push_cast
    calc (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((Complex.arg w : ℂ) / ((2 : ℂ) * (Real.pi : ℂ)))
        = (((2 : ℂ) * (Real.pi : ℂ)) *
            ((Complex.arg w : ℂ) / ((2 : ℂ) * (Real.pi : ℂ)))) * Complex.I := by ring
      _ = (Complex.arg w : ℂ) * Complex.I := by rw [mul_div_cancel₀ _ hc]
  rw [hexp]
  exact Complex.norm_mul_exp_arg_mul_I w

private lemma evalPoly_sitePoly {Z : Type*} (R : Z → Z) {d : ℕ}
    (α : Fin (d + 1) → Z → ℝ) (a : Z → ℂ) (z : Z) (v u : ℕ) :
    evalPoly (sitePoly R α a z v) (u : ℤ) =
      siteArgPhase R a z v +
        evalPoly (fun j => α j (R^[v] z)) ((v : ℤ) - (u : ℤ)) := by
  unfold evalPoly sitePoly
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Fin.sum_univ_succ]
    rw [if_pos (show ((0 : Fin (d + 1)) : ℕ) = 0 from rfl),
      show ((0 : Fin (d + 1)) : ℕ) = 0 from rfl, pow_zero, mul_one]
    have hrest : ∑ l : Fin d,
        (if (l.succ : ℕ) = 0 then siteArgPhase R a z v else 0) *
          ((u : ℤ) : ℝ) ^ (l.succ : ℕ) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg (by simp [Fin.val_succ]), zero_mul]
    rw [hrest, add_zero]
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    simp only [Int.cast_natCast]
    let F : ℕ → ℝ := fun l =>
      ((-1 : ℝ) ^ l * (v : ℝ) ^ ((j : ℕ) - l) * ((j : ℕ).choose l : ℝ)) * (u : ℝ) ^ l
    have hsumF : ∑ l : Fin (d + 1),
        (-1 : ℝ) ^ (l : ℕ) * ((v : ℝ) ^ ((j : ℕ) - (l : ℕ)) * (((j : ℕ).choose (l : ℕ) : ℝ) * (u : ℝ) ^ (l : ℕ))) =
        ∑ l : Fin (d + 1), F (l : ℕ) :=
      Finset.sum_congr rfl fun l _ => by dsimp only [F]; ring
    rw [hsumF]
    rw [← Finset.sum_range F]
    have hsub_range : Finset.range ((j : ℕ) + 1) ⊆ Finset.range (d + 1) :=
      Finset.range_mono (Nat.succ_le_of_lt j.isLt)
    have hzero_outside : ∀ l ∈ Finset.range (d + 1), l ∉ Finset.range ((j : ℕ) + 1) → F l = 0 := by
      intro l _ hl_not
      rw [Finset.mem_range] at hl_not
      have hlt : (j : ℕ) < l := by omega
      dsimp only [F]
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    rw [← Finset.sum_subset hsub_range hzero_outside]
    have hcast_sub : (((v : ℤ) - (u : ℤ) : ℤ) : ℝ) = (-(u : ℝ)) + (v : ℝ) := by
      push_cast
      ring
    rw [hcast_sub, add_pow (-(u : ℝ)) (v : ℝ) (j : ℕ)]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [F]
    have hneg : (-(u : ℝ)) ^ l = (-1 : ℝ) ^ l * (u : ℝ) ^ l := by
      rw [show -(u : ℝ) = (-1 : ℝ) * (u : ℝ) by ring, mul_pow]
    rw [hneg]
    ring

private lemma forwardAvg_eq_movingPolyAvg {Z : Type*} (R : Z → Z) {d : ℕ}
    (α : Fin (d + 1) → Z → ℝ) (a : Z → ℂ) (z : Z) (u N : ℕ) :
    forwardAvg (siteWeight R a z) (sitePhase R α a z) u N () =
      movingPolyAvg R α a N (R^[u] z) := by
  unfold forwardAvg intervalAvg movingPolyAvg
  have hcard : (Finset.Icc (u + 1) (u + N)).card = N := by
    rw [Nat.card_Icc]
    omega
  rw [hcard]
  congr 1
  symm
  refine Finset.sum_bij (fun n _ => u + n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    omega
  · intro n₁ _ n₂ _ heq
    omega
  · intro v hv
    simp only [Finset.mem_Icc] at hv ⊢
    exact ⟨v - u, ⟨by omega, by omega⟩, by omega⟩
  · intro n _
    dsimp only [siteWeight, sitePhase]
    rw [evalPoly_sitePoly, ePhase_add, ← mul_assoc]
    have hpolar : (‖a (R^[u + n] z)‖ : ℂ) * ePhase (siteArgPhase R a z (u + n)) =
        a (R^[u + n] z) :=
      norm_mul_ePhase_arg (a (R^[u + n] z))
    rw [hpolar]
    have hsub_int : ((u + n : ℕ) : ℤ) - (u : ℤ) = (n : ℤ) := by omega
    have hiter : R^[u + n] z = R^[n] (R^[u] z) := by
      rw [Nat.add_comm u n, Function.iterate_add_apply]
    rw [hsub_int, hiter]

/-! ### 4. Finite-horizon measurable jump selector and dyadic coverage counting -/

private structure CandStruct (K m : ℕ) where
  len : ℕ
  len_le : len ≤ m
  N : Fin len → ℕ
  N' : Fin len → ℕ
  bounds : ∀ i, 1 ≤ N i ∧ N i < N' i
  le_K : ∀ i, N' i ≤ K
  ordered : ∀ i j : Fin len, i < j → N' i ≤ N j

private def emptyCand (K m : ℕ) : CandStruct K m where
  len := 0
  len_le := Nat.zero_le m
  N := Fin.elim0
  N' := Fin.elim0
  bounds := fun i => Fin.elim0 i
  le_K := fun i => Fin.elim0 i
  ordered := fun i => Fin.elim0 i

private def ValidFor {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ) (c : CandStruct K m) : Prop :=
  ∀ i : Fin c.len, lam < ‖seq (c.N' i) - seq (c.N i)‖

private def CandStruct.toJumpList {K m : ℕ} {seq : ℕ → ℂ} {lam : ℝ}
    (c : CandStruct K m) (hv : ValidFor seq lam c) : JumpList seq lam m where
  len := c.len
  len_le := c.len_le
  N := c.N
  N' := c.N'
  bounds := c.bounds
  ordered := c.ordered
  large := hv

private def JumpList.congrSeq {seq₁ seq₂ : ℕ → ℂ} {lam : ℝ} {m : ℕ}
    (hseq : ∀ N, seq₁ N = seq₂ N) (L : JumpList seq₁ lam m) : JumpList seq₂ lam m where
  len := L.len
  len_le := L.len_le
  N := L.N
  N' := L.N'
  bounds := L.bounds
  ordered := L.ordered
  large := fun i => by
    rw [← hseq (L.N' i), ← hseq (L.N i)]
    exact L.large i

open Classical in
private noncomputable def candCoveredCount {K m : ℕ} (M u : ℕ) (c : CandStruct K m) : ℕ :=
  (Finset.univ.filter (fun i : Fin c.len => IsCovered M u (c.N i) ∧ IsCovered M u (c.N' i))).card

private def allVecs (K : ℕ) : (r : ℕ) → List (Fin r → ℕ)
  | 0 => [Fin.elim0]
  | r + 1 =>
    (List.range (K + 1)).flatMap (fun x =>
      (allVecs K r).map (fun f => Fin.cases x f))

private lemma mem_allVecs {K r : ℕ} (g : Fin r → ℕ) (hg : ∀ i, g i ≤ K) :
    g ∈ allVecs K r := by
  induction r with
  | zero =>
    have h0 : g = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [allVecs, h0]
  | succ r ih =>
    simp only [allVecs]
    rw [List.mem_flatMap]
    refine ⟨g 0, List.mem_range.mpr (Nat.lt_succ_of_le (hg 0)), ?_⟩
    rw [List.mem_map]
    refine ⟨fun i => g i.succ, ih _ (fun i => hg i.succ), ?_⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

open Classical in
private noncomputable def candsOfLen (K m r : ℕ) (hr : r ≤ m) : List (CandStruct K m) :=
  (allVecs K r).flatMap (fun N =>
    (allVecs K r).filterMap (fun N' =>
      if h : (∀ i, 1 ≤ N i ∧ N i < N' i) ∧ (∀ i, N' i ≤ K) ∧
          (∀ i j : Fin r, i < j → N' i ≤ N j) then
        some ⟨r, hr, N, N', h.1, h.2.1, h.2.2⟩
      else
        none))

open Classical in
private lemma len_of_mem_candsOfLen {K m r : ℕ} {hr : r ≤ m} {c : CandStruct K m}
    (hc : c ∈ candsOfLen K m r hr) : c.len = r := by
  rw [candsOfLen, List.mem_flatMap] at hc
  rcases hc with ⟨N, _, hc'⟩
  rw [List.mem_filterMap] at hc'
  rcases hc' with ⟨N', _, hif⟩
  split_ifs at hif with h <;> cases hif
  rfl

open Classical in
private lemma exists_mem_candsOfLen {K m r : ℕ} (hr : r ≤ m) {seq : ℕ → ℂ} {lam : ℝ}
    (N N' : Fin r → ℕ)
    (hb : ∀ i, 1 ≤ N i ∧ N i < N' i)
    (hK : ∀ i, N' i ≤ K)
    (hord : ∀ i j : Fin r, i < j → N' i ≤ N j)
    (hval : ∀ i, lam < ‖seq (N' i) - seq (N i)‖) :
    ∃ c ∈ candsOfLen K m r hr, ValidFor seq lam c := by
  have hNK : ∀ i, N i ≤ K := fun i => le_trans (le_of_lt (hb i).2) (hK i)
  have hcond : (∀ i, 1 ≤ N i ∧ N i < N' i) ∧ (∀ i, N' i ≤ K) ∧
      (∀ i j : Fin r, i < j → N' i ≤ N j) := ⟨hb, hK, hord⟩
  let c : CandStruct K m := ⟨r, hr, N, N', hb, hK, hord⟩
  refine ⟨c, ?_, hval⟩
  rw [candsOfLen, List.mem_flatMap]
  refine ⟨N, mem_allVecs N hNK, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨N', mem_allVecs N' hK, ?_⟩
  rw [dif_pos hcond]

private noncomputable def allCandsUpTo (K m : ℕ) : (r : ℕ) → r ≤ m → List (CandStruct K m)
  | 0, _ => candsOfLen K m 0 (Nat.zero_le m)
  | r + 1, hr => candsOfLen K m (r + 1) hr ++ allCandsUpTo K m r (Nat.le_of_succ_le hr)

open Classical in
private noncomputable def pickCand {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ) :
    List (CandStruct K m) → CandStruct K m
  | [] => emptyCand K m
  | c :: cs => if ValidFor seq lam c then c else pickCand seq lam cs

open Classical in
private lemma validFor_pickCand {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ)
    (cs : List (CandStruct K m)) : ValidFor seq lam (pickCand seq lam cs) := by
  induction cs with
  | nil =>
    intro i
    exact Fin.elim0 i
  | cons c cs ih =>
    simp only [pickCand]
    split_ifs with h
    · exact h
    · exact ih

open Classical in
private lemma pickCand_mem_of_exists {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ)
    {cs : List (CandStruct K m)} (cs' : List (CandStruct K m))
    (hex : ∃ c ∈ cs, ValidFor seq lam c) :
    pickCand seq lam (cs ++ cs') ∈ cs := by
  induction cs with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    cases hmem
  | cons c cs ih =>
    simp only [List.cons_append, pickCand]
    split_ifs with hc
    · exact List.mem_cons_self
    · rcases hex with ⟨c₀, hmem₀, hval₀⟩
      rcases List.mem_cons.mp hmem₀ with rfl | htail
      · exact absurd hval₀ hc
      · exact List.mem_cons_of_mem c (ih ⟨c₀, htail, hval₀⟩)

open Classical in
private lemma pickCand_append_of_forall_not {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ)
    {cs : List (CandStruct K m)} (cs' : List (CandStruct K m))
    (hall : ∀ c ∈ cs, ¬ ValidFor seq lam c) :
    pickCand seq lam (cs ++ cs') = pickCand seq lam cs' := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, pickCand]
    rw [if_neg (hall c List.mem_cons_self)]
    exact ih (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))

private lemma le_len_pickCand_allCandsUpTo {K m : ℕ} (seq : ℕ → ℂ) (lam : ℝ)
    (r_max : ℕ) (hr : r_max ≤ m) {r₀ : ℕ} (hr₀_le : r₀ ≤ r_max) (hr₀ : r₀ ≤ m)
    (hex : ∃ c ∈ candsOfLen K m r₀ hr₀, ValidFor seq lam c) :
    r₀ ≤ (pickCand seq lam (allCandsUpTo K m r_max hr)).len := by
  induction r_max with
  | zero =>
    have hr0 : r₀ = 0 := Nat.eq_zero_of_le_zero hr₀_le
    subst hr0
    exact Nat.zero_le _
  | succ r ih =>
    simp only [allCandsUpTo]
    by_cases hex1 : ∃ c ∈ candsOfLen K m (r + 1) hr, ValidFor seq lam c
    · have hmem := pickCand_mem_of_exists seq lam
        (allCandsUpTo K m r (Nat.le_of_succ_le hr)) hex1
      rw [len_of_mem_candsOfLen hmem]
      exact hr₀_le
    · have hall : ∀ c ∈ candsOfLen K m (r + 1) hr, ¬ ValidFor seq lam c :=
        fun c hc hvc => hex1 ⟨c, hc, hvc⟩
      rw [pickCand_append_of_forall_not seq lam _ hall]
      rcases eq_or_lt_of_le hr₀_le with rfl | hlt
      · exact absurd hex hex1
      · exact ih (Nat.le_of_succ_le hr) (Nat.le_of_lt_succ hlt)

open Classical in
private lemma measurable_map_pickCand {Z : Type*} [MeasurableSpace Z]
    {β : Type*} [MeasurableSpace β] {K m : ℕ}
    (A : ℕ → Z → ℂ) (hA : ∀ N, Measurable (A N)) (lam : ℝ)
    (F : CandStruct K m → β) (cs : List (CandStruct K m)) :
    Measurable (fun z : Z => F (pickCand (fun N => A N z) lam cs)) := by
  induction cs with
  | nil =>
    simp only [pickCand]
    exact measurable_const
  | cons c cs ih =>
    have hset : {z : Z | ValidFor (fun N => A N z) lam c} =
        ⋂ i : Fin c.len, {z : Z | lam < ‖A (c.N' i) z - A (c.N i) z‖} := by
      ext z
      simp [ValidFor]
    have hmeas_set : MeasurableSet {z : Z | ValidFor (fun N => A N z) lam c} := by
      rw [hset]
      refine MeasurableSet.iInter fun i => ?_
      have hnorm : Measurable (fun z : Z => ‖A (c.N' i) z - A (c.N i) z‖) :=
        continuous_norm.measurable.comp ((hA (c.N' i)).sub (hA (c.N i)))
      exact measurableSet_lt measurable_const hnorm
    have hfun : (fun z : Z => F (pickCand (fun N => A N z) lam (c :: cs))) =
        (fun z : Z => if ValidFor (fun N => A N z) lam c then F c
          else F (pickCand (fun N => A N z) lam cs)) := by
      funext z
      simp only [pickCand]
      exact apply_ite F _ _ _
    rw [hfun]
    exact Measurable.ite hmeas_set measurable_const ih

private noncomputable def chosenCand (K : ℕ) (lam : ℝ) (m : ℕ) (seq : ℕ → ℂ) : CandStruct K m :=
  pickCand seq lam (allCandsUpTo K m m le_rfl)

private noncomputable def chooseJumps (K : ℕ) (lam : ℝ) (m : ℕ) (seq : ℕ → ℂ) :
    JumpList seq lam m :=
  (chosenCand K lam m seq).toJumpList (validFor_pickCand seq lam _)

private lemma chosenCand_len_mono {K₁ K₂ m : ℕ} (hK : K₁ ≤ K₂) (seq : ℕ → ℂ) (lam : ℝ) :
    (chosenCand K₁ lam m seq).len ≤ (chosenCand K₂ lam m seq).len := by
  let c₁ := chosenCand K₁ lam m seq
  have hval₁ : ValidFor seq lam c₁ := validFor_pickCand seq lam _
  have hK₂ : ∀ i : Fin c₁.len, c₁.N' i ≤ K₂ := fun i => (c₁.le_K i).trans hK
  have hex := exists_mem_candsOfLen (K := K₂) c₁.len_le c₁.N c₁.N'
    c₁.bounds hK₂ c₁.ordered hval₁
  exact le_len_pickCand_allCandsUpTo seq lam m le_rfl c₁.len_le c₁.len_le hex

private lemma three_le_clog_eight {N : ℕ} (hN : 1 ≤ N) : 3 ≤ Nat.clog 2 (8 * N) := by
  calc 3 = Nat.clog 2 (2 ^ 3) := (Nat.clog_pow 2 3 Nat.one_lt_two).symm
    _ ≤ Nat.clog 2 (8 * N) := Nat.clog_mono_right 2 (by omega)

private lemma le_two_pow_clog_sub_three {N : ℕ} (hN : 1 ≤ N) :
    N ≤ 2 ^ (Nat.clog 2 (8 * N) - 3) := by
  have hl3 : 3 ≤ Nat.clog 2 (8 * N) := three_le_clog_eight hN
  have h8 : 8 * N ≤ 2 ^ Nat.clog 2 (8 * N) := Nat.le_pow_clog Nat.one_lt_two (8 * N)
  have hpow : 2 ^ Nat.clog 2 (8 * N) = 8 * 2 ^ (Nat.clog 2 (8 * N) - 3) := by
    calc 2 ^ Nat.clog 2 (8 * N)
        = 2 ^ (3 + (Nat.clog 2 (8 * N) - 3)) := by rw [Nat.add_sub_of_le hl3]
      _ = 2 ^ 3 * 2 ^ (Nat.clog 2 (8 * N) - 3) := pow_add 2 3 _
      _ = 8 * 2 ^ (Nat.clog 2 (8 * N) - 3) := by norm_num
  rw [hpow] at h8
  omega

private lemma isCovered_of_mod_add_lt {K N u : ℕ} (hN1 : 1 ≤ N) (hNK : N ≤ K)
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

open Classical in
private lemma card_not_isCovered_le {K N : ℕ} (hN1 : 1 ≤ N) (hNK : N ≤ K) :
    ((Finset.range (2 ^ Nat.clog 2 (8 * K))).filter
      (fun u => ¬ IsCovered (Nat.clog 2 (8 * K)) u N)).card
      ≤ 2 ^ (Nat.clog 2 (8 * K) - 3) := by
  classical
  set M := Nat.clog 2 (8 * K)
  set l := Nat.clog 2 (8 * N)
  set L := leastPow2Ge8 N
  have hl3 : 3 ≤ l := three_le_clog_eight hN1
  have hlM : l ≤ M := Nat.clog_mono_right 2 (by omega)
  have hNl : N ≤ 2 ^ (l - 3) := le_two_pow_clog_sub_three hN1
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
    have hnot_mod : ¬ (u % L + N < L) := fun hmod => hu.2 (isCovered_of_mod_add_lt hN1 hNK hmod)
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

open Classical in
private lemma three_mul_le_card_covered_both {K N N' : ℕ}
    (hN1 : 1 ≤ N) (hNK : N ≤ K) (hN'1 : 1 ≤ N') (hN'K : N' ≤ K) :
    3 * 2 ^ (Nat.clog 2 (8 * K) - 2) ≤
      ((Finset.range (2 ^ Nat.clog 2 (8 * K))).filter
        (fun u => IsCovered (Nat.clog 2 (8 * K)) u N ∧
          IsCovered (Nat.clog 2 (8 * K)) u N')).card := by
  set M := Nat.clog 2 (8 * K)
  have hK1 : 1 ≤ K := hN1.trans hNK
  have hM3 : 3 ≤ M := three_le_clog_eight hK1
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
  have hB1 : Bad1.card ≤ 2 ^ (M - 3) := card_not_isCovered_le hN1 hNK
  have hB2 : Bad2.card ≤ 2 ^ (M - 3) := card_not_isCovered_le hN'1 hN'K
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

open Classical in
private lemma three_mul_len_le_sum_candCoveredCount {K m : ℕ} (c : CandStruct K m) :
    3 * 2 ^ (Nat.clog 2 (8 * K) - 2) * c.len ≤
      ∑ u ∈ Finset.range (2 ^ Nat.clog 2 (8 * K)),
        candCoveredCount (Nat.clog 2 (8 * K)) u c := by
  set M := Nat.clog 2 (8 * K)
  have hsum_eq : ∑ u ∈ Finset.range (2 ^ M), candCoveredCount M u c =
      ∑ i : Fin c.len, ((Finset.range (2 ^ M)).filter
        (fun u => IsCovered M u (c.N i) ∧ IsCovered M u (c.N' i))).card := by
    simp only [candCoveredCount, Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum_eq]
  have hbound : ∀ i ∈ (Finset.univ : Finset (Fin c.len)),
      3 * 2 ^ (M - 2) ≤ ((Finset.range (2 ^ M)).filter
        (fun u => IsCovered M u (c.N i) ∧ IsCovered M u (c.N' i))).card := by
    intro i _
    have hb := c.bounds i
    have hK := c.le_K i
    exact three_mul_le_card_covered_both hb.1 (le_trans (le_of_lt hb.2) hK)
      (le_of_lt (lt_of_le_of_lt hb.1 hb.2)) hK
  calc 3 * 2 ^ (M - 2) * c.len
      = ∑ _i : Fin c.len, 3 * 2 ^ (M - 2) := by
          simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin c.len, ((Finset.range (2 ^ M)).filter
          (fun u => IsCovered M u (c.N i) ∧ IsCovered M u (c.N' i))).card :=
        Finset.sum_le_sum hbound

/-! ### 5. Analytical estimates and main theorems -/

private lemma one_add_log_div_le_two_mul_rpow {m : ℕ} (hm : 1 ≤ m) :
    (1 + Real.log (m : ℝ)) / (m : ℝ) ≤ 2 * (m : ℝ) ^ (-((1 : ℝ) / 2)) := by
  set x : ℝ := (m : ℝ)
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hm
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set y : ℝ := x ^ ((1 : ℝ) / 2)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hhalf_one : (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 := by norm_num
  have hhalf_zero : (1 : ℝ) / 2 + -((1 : ℝ) / 2) = 0 := by norm_num
  have hy_sq : y * y = x := by
    dsimp only [y]
    rw [← Real.rpow_add hx0, hhalf_one, Real.rpow_one]
  have hy_inv : y * x ^ (-((1 : ℝ) / 2)) = 1 := by
    dsimp only [y]
    rw [← Real.rpow_add hx0, hhalf_zero, Real.rpow_zero]
  have hlog_x : Real.log x = 2 * Real.log y := by
    rw [← hy_sq, Real.log_mul hy0.ne' hy0.ne']
    ring
  have hlog_y : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
  have hnum : 1 + Real.log x ≤ 2 * y := by linarith
  rw [div_le_iff₀ hx0]
  calc 1 + Real.log x
      ≤ 2 * y := hnum
    _ = 2 * y * (y * x ^ (-((1 : ℝ) / 2))) := by rw [hy_inv, mul_one]
    _ = 2 * x ^ (-((1 : ℝ) / 2)) * (y * y) := by ring
    _ = 2 * x ^ (-((1 : ℝ) / 2)) * x := by rw [hy_sq]

/-- Theorem 1 (`thm:movingpoly`), quantitative jump bound: on any probability-preserving system
`(Z, ν, R)` (not necessarily invertible), for any degree `d : ℕ`, measurable polynomial phase
coefficients `α : Fin (d + 1) → Z → ℝ` (allowing constant term), measurable `a : Z → ℂ` with
`|a| ≤ 1`, `0 < lam < 1`, and `m ≥ 1`,
`ν {z | J_lam(A)(z) ≥ m} ≤ C_d * lam ^ (-C_d) * m ^ (-c_d)`
with `C_d > 0, c_d > 0` depending only on `d`. -/
theorem thm_1_movingpoly_jump_bound (d : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
        (R : Z → Z) (_hR : MeasurePreserving R ν ν)
        (α : Fin (d + 1) → Z → ℝ) (_hα : ∀ j, Measurable (α j))
        (a : Z → ℂ) (_ha_m : Measurable a) (_ha_b : ∀ z, ‖a z‖ ≤ 1)
        (lam : ℝ) (_hlam0 : 0 < lam) (_hlam1 : lam < 1)
        (m : ℕ) (_hm : 1 ≤ m),
        (ν {z | (m : ℕ∞) ≤ jumpCount (movingPolyAvg R α a · z) lam}).toReal
          ≤ C * lam ^ (-C) * (m : ℝ) ^ (-c) := by
  rcases correlated_poly_covering d with ⟨C_cov, hC_cov1, h_cov⟩
  set C_sys : ℝ := 1 + C_cov
  set a_exp : ℝ := 1 / (1 + 2 * C_cov)
  have hC_sys : 0 < C_sys := by linarith
  have ha_exp : 0 < a_exp := div_pos one_pos (by linarith)
  rcases lem_2_grouping C_sys a_exp hC_sys ha_exp with ⟨C', hC'0, h_lem2⟩
  set C_d : ℝ := (8 / 3) * C'
  set c_d : ℝ := (1 : ℝ) / 2
  refine ⟨C_d, c_d, mul_pos (by norm_num) hC'0, by norm_num, ?_⟩
  intro Z _ ν _ R hR α hα a ha_m ha_b lam hlam0 hlam1 m hm
  let A : ℕ → Z → ℂ := fun N z => movingPolyAvg R α a N z
  have hA_meas : ∀ N : ℕ, Measurable (A N) := fun N => by
    unfold A movingPolyAvg
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_sum (Finset.Icc 1 N) fun n _ => ?_
    have hRn : Measurable (R^[n]) := hR.measurable.iterate n
    have ha_n : Measurable (fun z => a (R^[n] z)) := ha_m.comp hRn
    have hpoly_n : Measurable (fun z => evalPoly (fun j => α j (R^[n] z)) (n : ℤ)) := by
      unfold evalPoly
      refine Finset.measurable_sum Finset.univ fun j _ => ?_
      exact ((hα j).comp hRn).mul_const _
    exact ha_n.mul (measurable_ePhase.comp hpoly_n)
  set B : ℝ := C' * lam ^ (-C') * (1 + Real.log (m : ℝ))
  have hm_real1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le one_pos hm_real1
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg hC'0.le (Real.rpow_nonneg hlam0.le _))
    (add_nonneg zero_le_one (Real.log_nonneg hm_real1))
  let f_len : ℕ → Z → ℝ≥0∞ := fun k z =>
    ((chosenCand (k + 1) lam m (fun N => A N z)).len : ℝ≥0∞)
  have hf_meas : ∀ k : ℕ, Measurable (f_len k) := fun k =>
    measurable_map_pickCand A hA_meas lam (fun c => (c.len : ℝ≥0∞)) _
  have hf_bound : ∀ k : ℕ, ∫⁻ z, f_len k z ∂ν ≤ ENNReal.ofReal ((4 / 3) * B) := by
    intro k
    set K : ℕ := k + 1
    have hK1 : 1 ≤ K := Nat.succ_pos k
    set M : ℕ := Nat.clog 2 (8 * K)
    have hM3 : 3 ≤ M := three_le_clog_eight hK1
    let cand_K : Z → CandStruct K m := fun z => chosenCand K lam m (fun N => A N z)
    have hpointwise : ∀ z : Z,
        ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K (R^[u] z)) : ℝ≥0∞) ≤
          ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * B) := by
      intro z
      let sys_z : DyadicGroupingSystem M (Measure.dirac ())
          (siteWeight R a z) (sitePhase R α a z) C_sys a_exp :=
        greedyGroupingSystem M (siteWeight R a z) (fun _ => norm_nonneg _)
          (fun v => ha_b (R^[v] z)) (sitePoly R α a z) C_cov hC_cov1 h_cov
      let L_z : (u : ℕ) → (x : Unit) →
          JumpList (forwardAvg (siteWeight R a z) (sitePhase R α a z) u · x) lam m :=
        fun u _ => (chooseJumps K lam m (fun N => A N (R^[u] z))).congrSeq
          (fun N => (forwardAvg_eq_movingPolyAvg R α a z u N).symm)
      have hfun : ∀ u : ℕ, (fun x : Unit => (coveredJumpCount M u (L_z u x) : ℝ)) =
          (fun _ : Unit => (candCoveredCount M u (cand_K (R^[u] z)) : ℝ)) := by
        intro u
        funext ⟨⟩
        rfl
      have hlem := h_lem2 sys_z hm hlam0 hlam1 L_z (fun u _ => by rw [hfun u]; exact measurable_const)
      have hcov_eq : ∀ u : ℕ,
          ∫ x : Unit, (coveredJumpCount M u (L_z u x) : ℝ) ∂(Measure.dirac ()) =
            (candCoveredCount M u (cand_K (R^[u] z)) : ℝ) := by
        intro u
        rw [hfun u, integral_dirac' _ () stronglyMeasurable_const]
      simp_rw [hcov_eq] at hlem
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
      have hsum_real :
          ((∑ u ∈ Finset.range (2 ^ M), candCoveredCount M u (cand_K (R^[u] z)) : ℕ) : ℝ) ≤
            (2 : ℝ) ^ M * B := by
        rw [Nat.cast_sum]
        calc ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K (R^[u] z)) : ℝ)
            = (2 : ℝ) ^ M * (((2 : ℝ) ^ M)⁻¹ *
                ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K (R^[u] z)) : ℝ)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul]
          _ ≤ (2 : ℝ) ^ M * B := mul_le_mul_of_nonneg_left hlem hpow_pos.le
      have h2M_split : (2 : ℝ) ^ M * B = ((2 ^ (M - 2) : ℕ) : ℝ) * (4 * B) := by
        have hnat : 2 ^ M = 2 ^ (M - 2) * 4 := by
          calc 2 ^ M = 2 ^ ((M - 2) + 2) := by congr 1; omega
            _ = 2 ^ (M - 2) * 4 := by rw [pow_add]; norm_num
        calc (2 : ℝ) ^ M * B = ((2 ^ M : ℕ) : ℝ) * B := by rw [Nat.cast_pow, Nat.cast_ofNat]
          _ = ((2 ^ (M - 2) * 4 : ℕ) : ℝ) * B := by rw [hnat]
          _ = ((2 ^ (M - 2) : ℕ) : ℝ) * (4 * B) := by push_cast; ring
      have hofReal := ENNReal.ofReal_le_ofReal hsum_real
      rw [ENNReal.ofReal_natCast, Nat.cast_sum] at hofReal
      rw [h2M_split, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at hofReal
      exact hofReal
    have hmeas_cov : ∀ u : ℕ, Measurable (fun z : Z => (candCoveredCount M u (cand_K z) : ℝ≥0∞)) :=
      fun u => measurable_map_pickCand A hA_meas lam (fun c => (candCoveredCount M u c : ℝ≥0∞)) _
    have hint_upper :
        ∫⁻ z, ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K z) : ℝ≥0∞) ∂ν ≤
          ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * B) := by
      have hswap :
          ∫⁻ z, ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K z) : ℝ≥0∞) ∂ν =
            ∫⁻ z, ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K (R^[u] z)) : ℝ≥0∞) ∂ν := by
        have hmeas_cov_comp : ∀ u : ℕ,
            Measurable (fun z : Z => (candCoveredCount M u (cand_K (R^[u] z)) : ℝ≥0∞)) :=
          fun u => (hmeas_cov u).comp (hR.measurable.iterate u)
        rw [lintegral_finsetSum _ (fun u _ => hmeas_cov u),
          lintegral_finsetSum _ (fun u _ => hmeas_cov_comp u)]
        refine Finset.sum_congr rfl fun u _ => ?_
        exact ((hR.iterate u).lintegral_comp (hmeas_cov u)).symm
      rw [hswap]
      calc ∫⁻ z, ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K (R^[u] z)) : ℝ≥0∞) ∂ν
          ≤ ∫⁻ _z, ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * B) ∂ν :=
            lintegral_mono hpointwise
        _ = ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * B) := by
            rw [lintegral_const, measure_univ, mul_one]
    have hpointwise_lower : ∀ z : Z,
        ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) * f_len k z) ≤
          ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K z) : ℝ≥0∞) := by
      intro z
      have hnat_le := three_mul_len_le_sum_candCoveredCount (cand_K z)
      have hcast_le : ((3 * 2 ^ (M - 2) * (cand_K z).len : ℕ) : ℝ≥0∞) ≤
          ((∑ u ∈ Finset.range (2 ^ M), candCoveredCount M u (cand_K z) : ℕ) : ℝ≥0∞) :=
        Nat.cast_le.mpr hnat_le
      rw [Nat.cast_sum] at hcast_le
      calc ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) * f_len k z)
          = ((3 * 2 ^ (M - 2) * (cand_K z).len : ℕ) : ℝ≥0∞) := by
              dsimp only [f_len, cand_K, K]
              push_cast
              ring
        _ ≤ ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K z) : ℝ≥0∞) := hcast_le
    have hint_lower :
        ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) * ∫⁻ z, f_len k z ∂ν) ≤
          ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * B) := by
      calc ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) * ∫⁻ z, f_len k z ∂ν)
          = ∫⁻ z, ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * (((3 : ℕ) : ℝ≥0∞) * f_len k z) ∂ν := by
              rw [← lintegral_const_mul _ (hf_meas k),
                ← lintegral_const_mul _ ((hf_meas k).const_mul _)]
        _ ≤ ∫⁻ z, ∑ u ∈ Finset.range (2 ^ M), (candCoveredCount M u (cand_K z) : ℝ≥0∞) ∂ν :=
            lintegral_mono hpointwise_lower
        _ ≤ ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (4 * B) := hint_upper
    have hpow_ne0 : ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.pow_pos (by norm_num)))
    have hpow_netop : ((2 ^ (M - 2) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have h3_le : ((3 : ℕ) : ℝ≥0∞) * ∫⁻ z, f_len k z ∂ν ≤ ENNReal.ofReal (4 * B) :=
      (ENNReal.mul_le_mul_iff_right hpow_ne0 hpow_netop).mp hint_lower
    have h4_eq : ENNReal.ofReal (4 * B) =
        ((3 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((4 / 3) * B) := by
      have hreal : (4 : ℝ) * B = ((3 : ℕ) : ℝ) * ((4 / 3) * B) := by push_cast; ring
      rw [hreal, ENNReal.ofReal_mul (Nat.cast_nonneg 3), ENNReal.ofReal_natCast]
    rw [h4_eq] at h3_le
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (ENNReal.natCast_ne_top 3)).mp h3_le
  have hf_mono : Monotone f_len := by
    intro k₁ k₂ hk z
    exact Nat.cast_le.mpr (chosenCand_len_mono (Nat.add_le_add_right hk 1) _ _)
  let F_sup : Z → ℝ≥0∞ := fun z => ⨆ k : ℕ, f_len k z
  have hF_meas : Measurable F_sup := Measurable.iSup hf_meas
  have hF_int : ∫⁻ z, F_sup z ∂ν ≤ ENNReal.ofReal ((4 / 3) * B) := by
    dsimp only [F_sup]
    rw [lintegral_iSup hf_meas hf_mono]
    exact iSup_le hf_bound
  have hsub_event :
      {z : Z | (m : ℕ∞) ≤ jumpCount (fun N => A N z) lam} ⊆ {z : Z | (m : ℝ≥0∞) ≤ F_sup z} := by
    intro z hz
    rw [Set.mem_setOf_eq, coe_le_jumpCount_iff] at hz
    rcases hz with ⟨N, N', hb, hord, hlarge⟩
    let k₀ : ℕ := ∑ i : Fin m, N' i
    have hN'_le : ∀ i : Fin m, N' i ≤ k₀ + 1 := by
      intro i
      have hle_sum : N' i ≤ k₀ := by
        simpa [k₀] using Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
          (fun _ _ _ => Nat.zero_le _)
      exact hle_sum.trans (Nat.le_succ k₀)
    have hex := exists_mem_candsOfLen (K := k₀ + 1) (seq := fun N => A N z) (lam := lam)
      le_rfl N N' hb hN'_le hord hlarge
    have hlen_ge : m ≤ (chosenCand (k₀ + 1) lam m (fun N => A N z)).len :=
      le_len_pickCand_allCandsUpTo (fun N => A N z) lam m le_rfl le_rfl le_rfl hex
    have hfk₀ : (m : ℝ≥0∞) ≤ f_len k₀ z := Nat.cast_le.mpr hlen_ge
    exact hfk₀.trans (le_iSup (fun k => f_len k z) k₀)
  have hmarkov : (m : ℝ≥0∞) * ν {z : Z | (m : ℕ∞) ≤ jumpCount (fun N => A N z) lam} ≤
      ENNReal.ofReal ((4 / 3) * B) := by
    calc (m : ℝ≥0∞) * ν {z : Z | (m : ℕ∞) ≤ jumpCount (fun N => A N z) lam}
        ≤ (m : ℝ≥0∞) * ν {z : Z | (m : ℝ≥0∞) ≤ F_sup z} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub_event) zero_le
      _ ≤ ∫⁻ z, F_sup z ∂ν := mul_meas_ge_le_lintegral hF_meas (m : ℝ≥0∞)
      _ ≤ ENNReal.ofReal ((4 / 3) * B) := hF_int
  have hm_eq_ofReal : ENNReal.ofReal ((4 / 3) * B) =
      (m : ℝ≥0∞) * ENNReal.ofReal (((4 / 3) * B) / (m : ℝ)) := by
    have hreal : (4 / 3) * B = (m : ℝ) * (((4 / 3) * B) / (m : ℝ)) := by
      rw [mul_div_cancel₀ _ hm_pos.ne']
    conv_lhs => rw [hreal]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast]
  rw [hm_eq_ofReal] at hmarkov
  have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmeas_le : ν {z : Z | (m : ℕ∞) ≤ jumpCount (fun N => A N z) lam} ≤
      ENNReal.ofReal (((4 / 3) * B) / (m : ℝ)) :=
    (ENNReal.mul_le_mul_iff_right hm_ne0 (ENNReal.natCast_ne_top m)).mp hmarkov
  have htoReal :
      (ν {z : Z | (m : ℕ∞) ≤ jumpCount (fun N => A N z) lam}).toReal ≤
        ((4 / 3) * B) / (m : ℝ) :=
    ENNReal.toReal_le_of_le_ofReal
      (div_nonneg (mul_nonneg (by norm_num) hB0) hm_pos.le) hmeas_le
  have hlog_m : (1 + Real.log (m : ℝ)) / (m : ℝ) ≤ 2 * (m : ℝ) ^ (-c_d) :=
    one_add_log_div_le_two_mul_rpow hm
  have hlam_mono : lam ^ (-C') ≤ lam ^ (-C_d) :=
    Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1.le (by dsimp only [C_d]; linarith)
  calc (ν {z : Z | (m : ℕ∞) ≤ jumpCount (movingPolyAvg R α a · z) lam}).toReal
      ≤ ((4 / 3) * B) / (m : ℝ) := htoReal
    _ = ((4 / 3) * C' * lam ^ (-C')) * ((1 + Real.log (m : ℝ)) / (m : ℝ)) := by
        dsimp only [B]
        ring
    _ ≤ ((4 / 3) * C' * lam ^ (-C')) * (2 * (m : ℝ) ^ (-c_d)) :=
        mul_le_mul_of_nonneg_left hlog_m
          (mul_nonneg (mul_nonneg (by norm_num) hC'0.le) (Real.rpow_nonneg hlam0.le _))
    _ = (C_d * (m : ℝ) ^ (-c_d)) * lam ^ (-C') := by
        dsimp only [C_d]
        ring
    _ ≤ (C_d * (m : ℝ) ^ (-c_d)) * lam ^ (-C_d) :=
        mul_le_mul_of_nonneg_left hlam_mono
          (mul_nonneg (mul_nonneg (by norm_num) hC'0.le)
            (Real.rpow_nonneg (Nat.cast_nonneg m) _))
    _ = C_d * lam ^ (-C_d) * (m : ℝ) ^ (-c_d) := by ring

private lemma eq_zero_of_le_mul_rpow_neg {x K₀ c : ℝ} (hx0 : 0 ≤ x) (hK₀ : 0 < K₀) (hc : 0 < c)
    (h : ∀ m : ℕ, 1 ≤ m → x ≤ K₀ * (m : ℝ) ^ (-c)) : x = 0 := by
  by_contra hne
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hne)
  have hbase_pos : 0 < 2 * K₀ / x := div_pos (by linarith) hx_pos
  rcases exists_nat_gt ((2 * K₀ / x) ^ (1 / c)) with ⟨n, hn⟩
  let m : ℕ := max n 1
  have hm1 : 1 ≤ m := le_max_right n 1
  have hnm : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left n 1)
  have hlt_m : (2 * K₀ / x) ^ (1 / c) < (m : ℝ) := lt_of_lt_of_le hn hnm
  have hpow_lt : 2 * K₀ / x < (m : ℝ) ^ c := by
    calc 2 * K₀ / x
        = (2 * K₀ / x) ^ ((1 / c) * c) := by
            rw [one_div_mul_cancel hc.ne', Real.rpow_one]
      _ = ((2 * K₀ / x) ^ (1 / c)) ^ c := Real.rpow_mul hbase_pos.le (1 / c) c
      _ < (m : ℝ) ^ c :=
            Real.rpow_lt_rpow (Real.rpow_nonneg hbase_pos.le _) hlt_m hc
  have hm_c_pos : 0 < (m : ℝ) ^ c := lt_trans hbase_pos hpow_lt
  have hbound : x ≤ K₀ * (m : ℝ) ^ (-c) := h m hm1
  rw [Real.rpow_neg (Nat.cast_nonneg m), ← div_eq_mul_inv] at hbound
  have hmul1 : x * (m : ℝ) ^ c ≤ K₀ := (le_div_iff₀ hm_c_pos).mp hbound
  have hmul2 : 2 * K₀ < (m : ℝ) ^ c * x := (div_lt_iff₀ hx_pos).mp hpow_lt
  rw [mul_comm] at hmul2
  linarith

private lemma cauchySeq_of_finite_jumps {seq : ℕ → ℂ}
    (hfin : ∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧ ¬ HasJumps seq ((1 : ℝ) / ((k : ℝ) + 2)) m) :
    CauchySeq seq := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  by_contra hnot
  have hbad : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ dist (seq n) (seq N) := by
    intro N
    by_contra hN
    apply hnot
    exact ⟨N, fun n hn => lt_of_not_ge fun hge => hN ⟨n, hn, hge⟩⟩
  rcases exists_nat_gt (1 / ε) with ⟨k, hk⟩
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hlam_lt : (1 : ℝ) / ((k : ℝ) + 2) < ε := by
    rw [div_lt_iff₀ hk2_pos]
    have hk' : 1 < k * ε := (div_lt_iff₀ hε).mp hk
    linarith
  rcases hfin k with ⟨m, _, hm_not⟩
  let stepN : ℕ → ℕ := fun N => Classical.choose (hbad N)
  have hstep_le : ∀ N, N ≤ stepN N := fun N => (Classical.choose_spec (hbad N)).1
  have hstep_dist : ∀ N, ε ≤ dist (seq (stepN N)) (seq N) :=
    fun N => (Classical.choose_spec (hbad N)).2
  have hstep_lt : ∀ N, N < stepN N := fun N => by
    refine lt_of_le_of_ne (hstep_le N) ?_
    intro heq
    have hd := hstep_dist N
    rw [← heq, dist_self] at hd
    linarith
  let P : ℕ → ℕ := fun i => Nat.rec 1 (fun _ prev => stepN prev) i
  have hP_zero : P 0 = 1 := rfl
  have hP_succ : ∀ i, P (i + 1) = stepN (P i) := fun _ => rfl
  have hP_strict : StrictMono P := strictMono_nat_of_lt_succ fun i => by
    rw [hP_succ]
    exact hstep_lt (P i)
  have hP_ge_one : ∀ i, 1 ≤ P i := fun i => by
    rw [← hP_zero]
    exact hP_strict.monotone (Nat.zero_le i)
  refine hm_not ⟨fun i => P i.1, fun i => P (i.1 + 1), ?_, ?_, ?_⟩
  · intro i
    exact ⟨hP_ge_one i.1, hP_strict (Nat.lt_succ_self i.1)⟩
  · intro i j hij
    exact hP_strict.monotone (Nat.succ_le_of_lt hij)
  · intro i
    dsimp only
    rw [← dist_eq_norm, hP_succ]
    exact lt_of_lt_of_le hlam_lt (hstep_dist (P i.1))

/-- Theorem 1 (`thm:movingpoly`), almost sure convergence: on any probability-preserving system
`(Z, ν, R)`, for any degree `d : ℕ`, measurable polynomial phase coefficients `α`, and bounded
measurable `a : Z → ℂ`, the moving polynomial averages `movingPolyAvg R α a N z` converge
`ν`-almost surely. -/
theorem thm_1_movingpoly_ae_converges {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z → Z) (hR : MeasurePreserving R ν ν)
    (d : ℕ) (α : Fin (d + 1) → Z → ℝ) (hα : ∀ j, Measurable (α j))
    (a : Z → ℂ) (ha_m : Measurable a) (ha_b : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M) :
    ∀ᵐ z ∂ν, ∃ L : ℂ, Filter.Tendsto (fun N => movingPolyAvg R α a N z) Filter.atTop (𝓝 L) := by
  rcases ha_b with ⟨M₀, hM₀⟩
  set B : ℝ := max M₀ 1
  have hB1 : 1 ≤ B := le_max_right M₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB1
  have hBc_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
  let a' : Z → ℂ := fun z => ((B : ℂ)⁻¹) * a z
  have ha'_m : Measurable a' := ha_m.const_mul _
  have ha'_b : ∀ z, ‖a' z‖ ≤ 1 := fun z => by
    dsimp only [a']
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hB_pos.le]
    have haz : ‖a z‖ ≤ B := (hM₀ z).trans (le_max_left M₀ 1)
    calc B⁻¹ * ‖a z‖ ≤ B⁻¹ * B :=
        mul_le_mul_of_nonneg_left haz (inv_nonneg.mpr hB_pos.le)
      _ = 1 := inv_mul_cancel₀ hB_pos.ne'
  have havg_scale : ∀ (z : Z) (N : ℕ),
      movingPolyAvg R α a N z = (B : ℂ) * movingPolyAvg R α a' N z := by
    intro z N
    unfold movingPolyAvg
    dsimp only [a']
    rw [← mul_assoc, mul_comm (B : ℂ) ((N : ℂ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    calc a (R^[n] z) * ePhase (evalPoly (fun j => α j (R^[n] z)) (n : ℤ))
        = ((B : ℂ) * (B : ℂ)⁻¹) *
            (a (R^[n] z) * ePhase (evalPoly (fun j => α j (R^[n] z)) (n : ℤ))) := by
            rw [mul_inv_cancel₀ hBc_ne, one_mul]
      _ = (B : ℂ) * (((B : ℂ)⁻¹ * a (R^[n] z)) *
            ePhase (evalPoly (fun j => α j (R^[n] z)) (n : ℤ))) := by ring
  rcases thm_1_movingpoly_jump_bound d with ⟨C, c, hC, hc, hjump⟩
  have hae_fin : ∀ᵐ z ∂ν, ∀ k : ℕ, ∃ m : ℕ,
      1 ≤ m ∧ ¬ HasJumps (movingPolyAvg R α a' · z) ((1 : ℝ) / ((k : ℝ) + 2)) m := by
    rw [ae_all_iff]
    intro k
    set lam : ℝ := (1 : ℝ) / ((k : ℝ) + 2)
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlam0 : 0 < lam := div_pos one_pos (lt_trans one_pos hk2)
    have hlam1 : lam < 1 := (div_lt_one (lt_trans one_pos hk2)).mpr hk2
    rw [ae_iff]
    let E : Set Z := {z | ¬ ∃ m : ℕ,
      1 ≤ m ∧ ¬ HasJumps (movingPolyAvg R α a' · z) lam m}
    change ν E = 0
    have hK₀_pos : 0 < C * lam ^ (-C) := mul_pos hC (Real.rpow_pos_of_pos hlam0 _)
    have hE_toReal_le : ∀ m : ℕ, 1 ≤ m →
        (ν E).toReal ≤ (C * lam ^ (-C)) * (m : ℝ) ^ (-c) := by
      intro m hm
      have hsub : E ⊆ {z | (m : ℕ∞) ≤ jumpCount (movingPolyAvg R α a' · z) lam} := by
        intro z hz
        rw [Set.mem_setOf_eq, coe_le_jumpCount_iff]
        by_contra hnot_j
        exact hz ⟨m, hm, hnot_j⟩
      have hmono : (ν E).toReal ≤
          (ν {z | (m : ℕ∞) ≤ jumpCount (movingPolyAvg R α a' · z) lam}).toReal :=
        ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)
      exact hmono.trans (hjump ν R hR α hα a' ha'_m ha'_b lam hlam0 hlam1 m hm)
    have htoReal_zero : (ν E).toReal = 0 :=
      eq_zero_of_le_mul_rpow_neg ENNReal.toReal_nonneg hK₀_pos hc hE_toReal_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν E), htoReal_zero, ENNReal.ofReal_zero]
  filter_upwards [hae_fin] with z hz
  have hcauchy : CauchySeq (fun N => movingPolyAvg R α a' N z) :=
    cauchySeq_of_finite_jumps hz
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨L', hL'⟩
  refine ⟨(B : ℂ) * L', ?_⟩
  have hscaled := hL'.const_mul (B : ℂ)
  simpa only [← havg_scale z] using hscaled

/-- Theorem 1 implies `ScalarConvergenceProp d` for every `d : ℕ`. -/
theorem scalarConvergenceProp_of_thm_1 (d : ℕ) : ScalarConvergenceProp d := by
  intro Z _ _ ν _ R hR a ha_m ha_b θ hθ
  let α : Fin (d + 1) → Z → ℝ := Fin.cases (fun _ => 0) θ
  have hα : ∀ j : Fin (d + 1), Measurable (α j) := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simpa [α] using measurable_const
    · intro i
      simpa [α] using hθ i
  have heq : ∀ (z : Z) (N : ℕ),
      movingPolyAvg (R : Z → Z) α a N z =
        ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          a (R^[n] z) * ePhase (evalMovingPhase (fun j => θ j (R^[n] z)) n) := by
    intro z N
    unfold movingPolyAvg
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 2
    unfold evalPoly evalMovingPhase
    rw [Fin.sum_univ_succ]
    simp only [α, Fin.cases_zero, Fin.val_zero, pow_zero, zero_mul, zero_add,
      Fin.cases_succ, Fin.val_succ, Int.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  filter_upwards [thm_1_movingpoly_ae_converges ν (R : Z → Z) hR d α hα a ha_m ha_b] with z hz
  rcases hz with ⟨L, hL⟩
  exact ⟨L, by simpa only [heq z] using hL⟩

end AbelianAffine
