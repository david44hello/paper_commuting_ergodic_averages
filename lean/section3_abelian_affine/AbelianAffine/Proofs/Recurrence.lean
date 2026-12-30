-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AbelianAffine.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 6: Divisible-Cube Propagation and Uniform Zero Bound for Commuting Recurrences

Proves:
* `divisible_cube_propagation`: vanishing on a divisible cube `t + ∑ ε_j h_j` (`h_1 ∣ ... ∣ h_{k-1}`)
  forces vanishing on the full two-sided arithmetic progression `t + h_{k-1} ℤ`.
* `exists_divisible_cube_of_density`: any subset of `[0, N)` of density at least `δ > 0`
  contains a divisible cube of dimension `k - 1` with step `h_{k-1} ≤ C_k δ^{-C_k}` once
  `N ≥ C_k δ^{-C_k}`.
* `lem_6_recurrence`: Lemma 6 (`lem:recurrence`), uniform zero bound `≤ C_k N^{1 - c_k}`.
-/

@[expose] public section

open scoped Classical

namespace AbelianAffine

private def autPow {M : Type*} [AddCommGroup M] (B : M ≃+ M) : ℕ → (M ≃+ M)
  | 0 => AddEquiv.refl M
  | n + 1 => (autPow B n).trans B

@[simp]
private lemma autPow_zero {M : Type*} [AddCommGroup M] (B : M ≃+ M) (x : M) :
    autPow B 0 x = x := rfl

@[simp]
private lemma autPow_succ {M : Type*} [AddCommGroup M] (B : M ≃+ M) (n : ℕ) (x : M) :
    autPow B (n + 1) x = B (autPow B n x) := rfl

private lemma autPow_comm {M : Type*} [AddCommGroup M] (B C : M ≃+ M)
    (hBC : ∀ x, B (C x) = C (B x)) (n : ℕ) (x : M) :
    autPow B n (C x) = C (autPow B n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [autPow_succ, ih, hBC]

private def diffAutPow {M : Type*} [AddCommGroup M] (B : M ≃+ M) (s : ℕ) (f : ℤ → M) : ℤ → M :=
  fun n => f (n + (s : ℤ)) - autPow B s (f n)

private lemma diffAut_diffAutPow_comm {M : Type*} [AddCommGroup M]
    (B C : M ≃+ M) (hBC : ∀ x, B (C x) = C (B x)) (s : ℕ) (f : ℤ → M) :
    diffAut C (diffAutPow B s f) = diffAutPow B s (diffAut C f) := by
  funext n
  simp only [diffAut, diffAutPow, map_sub, autPow_comm B C hBC s (f n)]
  have hshift : n + (s : ℤ) + 1 = n + 1 + (s : ℤ) := by ring
  rw [hshift]
  exact sub_sub_sub_comm _ _ _ _

private lemma recurrenceOp_diffAutPow {M : Type*} [AddCommGroup M] :
    ∀ (m : ℕ) (A' : Fin m → M ≃+ M) (B : M ≃+ M)
      (_hcomm : ∀ i x, B (A' i x) = A' i (B x)) (s : ℕ) (f : ℤ → M),
      recurrenceOp A' (diffAutPow B s f) = diffAutPow B s (recurrenceOp A' f)
  | 0, _, _, _, _, _ => rfl
  | m + 1, A', B, hcomm, s, f => by
    simp only [recurrenceOp]
    rw [recurrenceOp_diffAutPow m (fun i => A' i.succ) B (fun i x => hcomm i.succ x) s f]
    exact diffAut_diffAutPow_comm B (A' 0) (hcomm 0) s (recurrenceOp (fun i => A' i.succ) f)

private lemma diffAutPow_eq_zero_of_diffAut_eq_zero {M : Type*} [AddCommGroup M]
    (B : M ≃+ M) (g : ℤ → M) (hg : diffAut B g = 0) (s : ℕ) :
    diffAutPow B s g = 0 := by
  have hstep : ∀ n : ℤ, g (n + 1) = B (g n) := fun n =>
    sub_eq_zero.mp (congrFun hg n)
  have hiter : ∀ (m : ℕ) (n : ℤ), g (n + (m : ℤ)) = autPow B m (g n) := by
    intro m
    induction m with
    | zero =>
      intro n
      simp only [Nat.cast_zero, add_zero, autPow_zero]
    | succ m ih =>
      intro n
      have hadd : n + ((m + 1 : ℕ) : ℤ) = (n + (m : ℤ)) + 1 := by push_cast; ring
      rw [hadd, hstep (n + (m : ℤ)), ih n, autPow_succ]
  funext n
  show g (n + (s : ℤ)) - autPow B s (g n) = 0
  rw [hiter s n, sub_self]

private lemma propagate_two_sided {M : Type*} [AddCommGroup M]
    (B : M ≃+ M) (f : ℤ → M) (t : ℤ) (s : ℕ)
    (hf0 : f t = 0)
    (hstep : ∀ m : ℤ, f (t + (m + 1) * (s : ℤ)) = B (f (t + m * (s : ℤ)))) :
    ∀ m : ℤ, f (t + m * (s : ℤ)) = 0 := by
  have hfwd : ∀ n : ℕ, f (t + (n : ℤ) * (s : ℤ)) = 0 := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero, hf0]
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [hcast, hstep (n : ℤ), ih, map_zero]
  have hbwd : ∀ n : ℕ, f (t + -(n : ℤ) * (s : ℤ)) = 0 := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, neg_zero, zero_mul, add_zero, hf0]
    | succ n ih =>
      have hcast : -((n + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) := by push_cast; ring
      rw [hcast]
      apply B.injective
      rw [← hstep (-((n : ℤ) + 1)), map_zero]
      have hsimpl : -((n : ℤ) + 1) + 1 = -(n : ℤ) := by ring
      rw [hsimpl]
      exact ih
  intro m
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact hfwd n
  · exact hbwd n

private def cubeStep : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _ => 1
  | r + 1, h => h (Fin.last r)

private lemma cubeStep_pos : ∀ (r : ℕ) (h : Fin r → ℕ), (∀ j, 0 < h j) → 0 < cubeStep r h
  | 0, _, _ => Nat.zero_lt_one
  | r₀ + 1, h, hpos => hpos (Fin.last r₀)

private lemma cubeStep_eq_sub2 :
    ∀ (r : ℕ) (h : Fin r → ℕ) (_hlast : 0 < (r + 1) - 1),
      cubeStep r h = h ⟨(r + 1) - 2, by omega⟩
  | 0, _, hlast => by omega
  | r₀ + 1, h, _ => by
    show h (Fin.last r₀) = h ⟨(r₀ + 1 + 1) - 2, _⟩
    apply congrArg h
    ext
    dsimp [Fin.last]
    omega

private lemma cubeStep_eq_one :
    ∀ (r : ℕ) (h : Fin r → ℕ) (_hk1 : r + 1 = 1),
      cubeStep r h = 1
  | 0, _, _ => rfl
  | _ + 1, _, hk1 => by omega

private lemma cubeStep_dvd_last :
    ∀ (r : ℕ) (h : Fin (r + 1) → ℕ)
      (_hdiv : ∀ (j : ℕ) (hj : j + 1 < r + 1), h ⟨j, by omega⟩ ∣ h ⟨j + 1, hj⟩),
      cubeStep r (fun j => h j.castSucc) ∣ h (Fin.last r)
  | 0, h, _ => one_dvd (h (Fin.last 0))
  | r₀ + 1, h, hdiv => hdiv r₀ (Nat.lt_succ_self (r₀ + 1))

private theorem divisible_cube_propagation_aux {M : Type*} [AddCommGroup M] :
    ∀ (r : ℕ) (A : Fin (r + 1) → M ≃+ M)
      (_hcomm : ∀ i j x, A i (A j x) = A j (A i x))
      (f : ℤ → M) (_hrec : recurrenceOp A f = 0)
      (t : ℤ) (h : Fin r → ℕ)
      (_hpos : ∀ j, 0 < h j)
      (_hdiv : ∀ (j : ℕ) (hj : j + 1 < r), h ⟨j, by omega⟩ ∣ h ⟨j + 1, hj⟩)
      (_hcube : ∀ ε : Fin r → Bool,
        f (t + ∑ j : Fin r, if ε j then (h j : ℤ) else 0) = 0)
      (m : ℤ),
      f (t + m * (cubeStep r h : ℤ)) = 0
  | 0, A, _hcomm, f, hrec, t, h, _hpos, _hdiv, hcube, m => by
    have hf0 : f t = 0 := by
      have hc := hcube (fun _ => false)
      simp at hc
      exact hc
    have hstep1 : ∀ n : ℤ, f (n + 1) = A 0 (f n) := fun n =>
      sub_eq_zero.mp (congrFun hrec n)
    refine propagate_two_sided (A 0) f t (cubeStep 0 h) hf0 (fun q => ?_) m
    dsimp [cubeStep]
    have hring : t + (q + 1) * (1 : ℤ) = (t + q * (1 : ℤ)) + 1 := by ring
    rw [hring]
    exact hstep1 (t + q * (1 : ℤ))
  | r + 1, A, hcomm, f, hrec, t, h, hpos, hdiv, hcube, m => by
    let s : ℕ := h (Fin.last r)
    let A' : Fin (r + 1) → M ≃+ M := fun i => A i.succ
    let g : ℤ → M := diffAutPow (A 0) s f
    let h' : Fin r → ℕ := fun j => h j.castSucc
    have hg_rec : recurrenceOp A' g = 0 := by
      dsimp [g]
      rw [recurrenceOp_diffAutPow (r + 1) A' (A 0) (fun i x => hcomm 0 i.succ x) s f]
      exact diffAutPow_eq_zero_of_diffAut_eq_zero (A 0) (recurrenceOp A' f) hrec s
    have hg_cube : ∀ ε' : Fin r → Bool,
        g (t + ∑ j : Fin r, if ε' j then (h' j : ℤ) else 0) = 0 := by
      intro ε'
      let u : ℤ := t + ∑ j : Fin r, if ε' j then (h' j : ℤ) else 0
      have hu0 : f u = 0 := by
        have hc := hcube (Fin.snoc (α := fun _ => Bool) ε' false)
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
        rw [if_neg (by decide), add_zero] at hc
        exact hc
      have hus : f (u + (s : ℤ)) = 0 := by
        have hc := hcube (Fin.snoc (α := fun _ => Bool) ε' true)
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ite_true] at hc
        rw [← add_assoc] at hc
        exact hc
      show f (u + (s : ℤ)) - autPow (A 0) s (f u) = 0
      rw [hus, hu0, map_zero, sub_self]
    have hg_ap : ∀ q : ℤ, g (t + q * (cubeStep r h' : ℤ)) = 0 :=
      divisible_cube_propagation_aux r A'
        (fun i j x => hcomm i.succ j.succ x) g hg_rec t h'
        (fun j => hpos j.castSucc)
        (fun j hj => hdiv j (Nat.lt_succ_of_lt hj))
        hg_cube
    have hdvd_step : cubeStep r h' ∣ s := cubeStep_dvd_last r h hdiv
    obtain ⟨d, hd⟩ := hdvd_step
    have hg_s : ∀ q : ℤ, g (t + q * (s : ℤ)) = 0 := by
      intro q
      have hmul : t + q * (s : ℤ) = t + (q * (d : ℤ)) * (cubeStep r h' : ℤ) := by
        rw [hd]
        push_cast
        ring
      rw [hmul]
      exact hg_ap (q * (d : ℤ))
    have hf0 : f t = 0 := by
      have hc := hcube (fun _ => false)
      simp at hc
      exact hc
    have hstep_s : ∀ q : ℤ, f (t + (q + 1) * (s : ℤ)) = autPow (A 0) s (f (t + q * (s : ℤ))) := by
      intro q
      have h0 : f ((t + q * (s : ℤ)) + (s : ℤ)) - autPow (A 0) s (f (t + q * (s : ℤ))) = 0 :=
        hg_s q
      have hring : t + (q + 1) * (s : ℤ) = (t + q * (s : ℤ)) + (s : ℤ) := by ring
      rw [hring]
      exact sub_eq_zero.mp h0
    exact propagate_two_sided (autPow (A 0) s) f t s hf0 hstep_s m

/-- Divisible cube propagation: if `∏_{i=1}^k (T - A_i) f = 0` for commuting automorphisms
`A_1, ..., A_k` of an abelian group `M`, and `f` vanishes on all vertices
`t + ∑_{j} ε_j h_j` (`ε_j ∈ {0, 1}`) with `0 < h_0 ∣ h_1 ∣ ... ∣ h_{k-2}`, then `f` vanishes
on `t + h_{k-2} ℤ` (or on all of `ℤ` for `k = 1`). -/
theorem divisible_cube_propagation {M : Type*} [AddCommGroup M]
    {k : ℕ} (hk : 1 ≤ k) (A : Fin k → M ≃+ M)
    (hcomm : ∀ i j x, A i (A j x) = A j (A i x))
    (f : ℤ → M) (hrec : recurrenceOp A f = 0)
    (t : ℤ) (h : Fin (k - 1) → ℕ)
    (hpos : ∀ j, 0 < h j)
    (hdiv : ∀ (j : ℕ) (hj : j + 1 < k - 1), h ⟨j, by omega⟩ ∣ h ⟨j + 1, hj⟩)
    (hcube : ∀ ε : Fin (k - 1) → Bool,
      f (t + ∑ j : Fin (k - 1), if ε j then (h j : ℤ) else 0) = 0) :
    ∃ step : ℕ, 0 < step ∧
      (∀ (hlast : 0 < k - 1), step = h ⟨k - 2, by omega⟩) ∧
      (k = 1 → step = 1) ∧
      ∀ m : ℤ, f (t + m * (step : ℤ)) = 0 := by
  cases k with
  | zero => omega
  | succ r =>
    exact ⟨cubeStep r h,
      cubeStep_pos r h hpos,
      cubeStep_eq_sub2 r h,
      cubeStep_eq_one r h,
      divisible_cube_propagation_aux r A hcomm f hrec t h hpos hdiv hcube⟩

private lemma exists_popular_shift (N L : ℕ) (hL : 2 ≤ L) (S : Finset ℕ)
    (hS : S ⊆ Finset.range N) :
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ h₀ < L ∧
      S.card ≤ (N / L + 1) + L * (S.filter (fun s => s + h₀ ∈ S)).card := by
  let P : ℕ → Prop := fun s => ∃ s' ∈ S, s < s' ∧ s' / L = s / L
  let S' : Finset ℕ := S.filter P
  let S_max : Finset ℕ := S.filter (fun s => ¬ P s)
  have hsplit : S'.card + S_max.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) P
  have hmax_le : S_max.card ≤ N / L + 1 := by
    rw [← Finset.card_range (N / L + 1)]
    refine Finset.card_le_card_of_injOn (fun s => s / L) ?_ ?_
    · intro s hs
      simp only [Finset.mem_coe, S_max, Finset.mem_filter] at hs
      have hsN : s < N := Finset.mem_range.mp (hS hs.1)
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hsN))
    · intro s₁ hs₁ s₂ hs₂ hdiv_eq
      simp only [Finset.mem_coe, S_max, Finset.mem_filter, P] at hs₁ hs₂
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · exact False.elim (hs₁.2 ⟨s₂, hs₂.1, hlt, hdiv_eq.symm⟩)
      · rfl
      · exact False.elim (hs₂.2 ⟨s₁, hs₁.1, hgt, hdiv_eq⟩)
  let T : ℕ → Finset ℕ := fun h => S.filter (fun s => s + h ∈ S)
  have hsub : S' ⊆ (Finset.Ico 1 L).biUnion T := by
    intro s hs
    simp only [S', Finset.mem_filter, P] at hs
    rcases hs with ⟨hsS, s', hs'S, hlt, hq⟩
    refine Finset.mem_biUnion.mpr ⟨s' - s, ?_, ?_⟩
    · rw [Finset.mem_Ico]
      refine ⟨by omega, ?_⟩
      have h1 := Nat.div_add_mod s' L
      have h2 := Nat.div_add_mod s L
      have h3 : s' % L < L := Nat.mod_lt s' (by omega)
      rw [hq] at h1
      omega
    · simp only [T, Finset.mem_filter]
      refine ⟨hsS, ?_⟩
      rw [Nat.add_sub_of_le (le_of_lt hlt)]
      exact hs'S
  have hIco_ne : (Finset.Ico 1 L).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨h₀, hh₀_mem, hh₀_max⟩ :=
    Finset.exists_max_image (Finset.Ico 1 L) (fun h => (T h).card) hIco_ne
  rw [Finset.mem_Ico] at hh₀_mem
  have hS'_le : S'.card ≤ L * (T h₀).card := by
    calc S'.card
      _ ≤ ((Finset.Ico 1 L).biUnion T).card := Finset.card_le_card hsub
      _ ≤ (Finset.Ico 1 L).card * (T h₀).card :=
          Finset.card_biUnion_le_card_mul (Finset.Ico 1 L) T (T h₀).card hh₀_max
      _ = (L - 1) * (T h₀).card := by rw [Nat.card_Ico]
      _ ≤ L * (T h₀).card := Nat.mul_le_mul_right _ (Nat.sub_le L 1)
  refine ⟨h₀, hh₀_mem.1, hh₀_mem.2, ?_⟩
  dsimp [T] at hS'_le
  omega

private lemma exists_popular_residue (N h₀ : ℕ) (hh₀ : 0 < h₀) (S₁ : Finset ℕ)
    (hS₁ : S₁ ⊆ Finset.range N) :
    ∃ a : ℕ, a < h₀ ∧
      S₁.card ≤ h₀ * ((Finset.range (N / h₀ + 1)).filter (fun q => a + q * h₀ ∈ S₁)).card := by
  let M : ℕ := N / h₀ + 1
  let Q : ℕ → Finset ℕ := fun a => (Finset.range M).filter (fun q => a + q * h₀ ∈ S₁)
  let F : ℕ → Finset ℕ := fun a => (Q a).image (fun q => a + q * h₀)
  have hsub : S₁ ⊆ (Finset.range h₀).biUnion F := by
    intro s hs
    have hsN : s < N := Finset.mem_range.mp (hS₁ hs)
    have hdiv : s % h₀ + (s / h₀) * h₀ = s := by
      have h := Nat.div_add_mod' s h₀
      omega
    refine Finset.mem_biUnion.mpr ⟨s % h₀, Finset.mem_range.mpr (Nat.mod_lt s hh₀), ?_⟩
    refine Finset.mem_image.mpr ⟨s / h₀, ?_, hdiv⟩
    simp only [Q, Finset.mem_filter, Finset.mem_range, M]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hsN)), ?_⟩
    rw [hdiv]
    exact hs
  have hrange_ne : (Finset.range h₀).Nonempty := ⟨0, Finset.mem_range.mpr hh₀⟩
  obtain ⟨a, ha_mem, ha_max⟩ :=
    Finset.exists_max_image (Finset.range h₀) (fun a => (Q a).card) hrange_ne
  refine ⟨a, Finset.mem_range.mp ha_mem, ?_⟩
  calc S₁.card
    _ ≤ ((Finset.range h₀).biUnion F).card := Finset.card_le_card hsub
    _ ≤ (Finset.range h₀).card * (Q a).card :=
        Finset.card_biUnion_le_card_mul (Finset.range h₀) F (Q a).card
          (fun r hr => Finset.card_image_le.trans (ha_max r hr))
    _ = h₀ * (Q a).card := by rw [Finset.card_range]

/-- Density pigeonholing for divisible cubes: any subset `S ⊆ [0, N)` of density at least `δ`
contains a divisible cube of dimension `r` with all steps bounded by `C_r δ^{-C_r}` once
`N ≥ C_r δ^{-C_r}`. -/
theorem exists_divisible_cube_of_density (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (N : ℕ) (δ : ℝ) (S : Finset ℕ),
        0 < δ → δ ≤ 1 → S ⊆ Finset.range N →
        δ * (N : ℝ) ≤ (S.card : ℝ) →
        C * δ ^ (-C) ≤ (N : ℝ) →
        ∃ (t : ℕ) (h : Fin r → ℕ),
          (∀ j, 0 < h j) ∧
          (∀ j, (h j : ℝ) ≤ C * δ ^ (-C)) ∧
          (∀ (j : ℕ) (hj : j + 1 < r), h ⟨j, by omega⟩ ∣ h ⟨j + 1, hj⟩) ∧
          (∀ ε : Fin r → Bool, t + ∑ j : Fin r, (if ε j then h j else 0) ∈ S) := by
  induction r with
  | zero =>
    refine ⟨1, le_rfl, fun N δ S hδ0 _hδ1 _hS hdens hN_large => ?_⟩
    have hpow_pos : (0 : ℝ) < 1 * δ ^ (-(1 : ℝ)) := by positivity
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hpow_pos hN_large
    have hScard : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (mul_pos hδ0 hNpos) hdens
    have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hScard)
    obtain ⟨t, ht⟩ := hSne
    refine ⟨t, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j hj => by omega, fun _ => ?_⟩
    simp [ht]
  | succ r ih =>
    obtain ⟨C_r, hCr, hIH⟩ := ih
    let C' : ℝ := 5 * C_r * (20 : ℝ) ^ C_r + 2 * C_r + 5
    have hterm_nonneg : (0 : ℝ) ≤ 5 * C_r * (20 : ℝ) ^ C_r := by positivity
    have hC'_ge_one : (1 : ℝ) ≤ C' := by dsimp [C']; linarith only [hCr, hterm_nonneg]
    refine ⟨C', hC'_ge_one, fun N δ S hδ0 hδ1 hS hdens hN_large => ?_⟩
    have hδ_ne : δ ≠ 0 := hδ0.ne'
    have hrpow_key : δ⁻¹ * δ ^ (-(2 * C_r)) ≤ δ ^ (-C') := by
      have hexp : -C' ≤ (-1 : ℝ) + (-(2 * C_r)) := by dsimp [C']; linarith only [hterm_nonneg]
      calc δ⁻¹ * δ ^ (-(2 * C_r))
        _ = δ ^ (-1 : ℝ) * δ ^ (-(2 * C_r)) := by rw [Real.rpow_neg_one]
        _ = δ ^ ((-1 : ℝ) + (-(2 * C_r))) := (Real.rpow_add hδ0 (-1 : ℝ) (-(2 * C_r))).symm
        _ ≤ δ ^ (-C') := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hexp
    have hrpow_inv : δ⁻¹ ≤ δ ^ (-C') := by
      have hexp : -C' ≤ (-1 : ℝ) := by dsimp [C']; linarith only [hCr, hterm_nonneg]
      calc δ⁻¹
        _ = δ ^ (-1 : ℝ) := (Real.rpow_neg_one δ).symm
        _ ≤ δ ^ (-C') := Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 hexp
    have h5_le_N : 5 / δ ≤ (N : ℝ) := by
      have h5_le_C' : (5 : ℝ) ≤ C' := by dsimp [C']; linarith only [hCr, hterm_nonneg]
      calc 5 / δ
        _ = 5 * δ⁻¹ := div_eq_mul_inv 5 δ
        _ ≤ C' * δ ^ (-C') := mul_le_mul h5_le_C' hrpow_inv (by positivity) (by positivity)
        _ ≤ (N : ℝ) := hN_large
    let L : ℕ := Nat.ceil (4 / δ)
    have hL_ge : 4 / δ ≤ (L : ℝ) := Nat.le_ceil (4 / δ)
    have h4_le_div : (4 : ℝ) ≤ 4 / δ := (le_div_iff₀ hδ0).mpr (by linarith only [hδ1])
    have hL4 : 4 ≤ L := by exact_mod_cast (h4_le_div.trans hL_ge)
    have hL_lt : (L : ℝ) < 4 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le_div : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith only [hδ1])
    have hL_lt_5 : (L : ℝ) < 5 / δ := by
      have hsum : 4 / δ + 1 / δ = 5 / δ := by ring
      linarith only [hL_lt, h1_le_div, hsum]
    have hLN : L < N := by exact_mod_cast (hL_lt_5.trans_le h5_le_N)
    obtain ⟨h₀, hh₀_ge1, hh₀_ltL, hcard1_nat⟩ :=
      exists_popular_shift N L (by omega) S hS
    let S₁ : Finset ℕ := S.filter (fun s => s + h₀ ∈ S)
    have hcard1_real : (S.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 + (L : ℝ) * (S₁.card : ℝ) := by
      have hcast : (S.card : ℝ) ≤ (((N / L + 1) + L * S₁.card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hcard1_nat
      push_cast at hcast
      linarith only [hcast]
    have hNL_bound : ((N / L : ℕ) : ℝ) ≤ δ * (N : ℝ) / 4 := by
      have hmul_nat : (N / L) * L ≤ N := Nat.div_mul_le_self N L
      have hmul_real : ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmul_nat
      have hδL : (4 : ℝ) ≤ δ * (L : ℝ) := by
        calc (4 : ℝ)
          _ = δ * (4 / δ) := (mul_div_cancel₀ 4 hδ_ne).symm
          _ ≤ δ * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge hδ0.le
      have h4NL : 4 * ((N / L : ℕ) : ℝ) ≤ δ * (N : ℝ) := by
        calc 4 * ((N / L : ℕ) : ℝ)
          _ ≤ (δ * (L : ℝ)) * ((N / L : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hδL (Nat.cast_nonneg _)
          _ = δ * (((N / L : ℕ) : ℝ) * (L : ℝ)) := by ring
          _ ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_left hmul_real hδ0.le
      linarith only [h4NL]
    have h5_le_δN : (5 : ℝ) ≤ δ * (N : ℝ) := by
      calc (5 : ℝ)
        _ = δ * (5 / δ) := (mul_div_cancel₀ 5 hδ_ne).symm
        _ ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_left h5_le_N hδ0.le
    have hLS₁ : δ * (N : ℝ) / 2 ≤ (L : ℝ) * (S₁.card : ℝ) := by
      linarith only [hdens, hcard1_real, hNL_bound, h5_le_δN]
    have hS₁_dens : (δ ^ 2 / 10) * (N : ℝ) ≤ (S₁.card : ℝ) := by
      have hstep : δ * (N : ℝ) / 2 ≤ (5 / δ) * (S₁.card : ℝ) :=
        hLS₁.trans (mul_le_mul_of_nonneg_right hL_lt_5.le (Nat.cast_nonneg _))
      have hmul : δ * (δ * (N : ℝ) / 2) ≤ δ * ((5 / δ) * (S₁.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep hδ0.le
      have hrhs : δ * ((5 / δ) * (S₁.card : ℝ)) = 5 * (S₁.card : ℝ) := by
        calc δ * ((5 / δ) * (S₁.card : ℝ))
          _ = (δ * (5 / δ)) * (S₁.card : ℝ) := by ring
          _ = 5 * (S₁.card : ℝ) := by rw [mul_div_cancel₀ 5 hδ_ne]
      rw [hrhs] at hmul
      have hring : δ * (δ * (N : ℝ) / 2) = 5 * ((δ ^ 2 / 10) * (N : ℝ)) := by ring
      linarith only [hmul, hring]
    have hS₁_sub : S₁ ⊆ Finset.range N := Finset.Subset.trans (Finset.filter_subset _ _) hS
    obtain ⟨a, _ha_lt, hcard2_nat⟩ :=
      exists_popular_residue N h₀ (by omega) S₁ hS₁_sub
    let M : ℕ := N / h₀ + 1
    let S₂ : Finset ℕ := (Finset.range M).filter (fun q => a + q * h₀ ∈ S₁)
    have hMh₀_bounds : N ≤ M * h₀ ∧ M * h₀ ≤ 2 * N := by
      have hdivN := Nat.div_add_mod' N h₀
      have hmodN : N % h₀ < h₀ := Nat.mod_lt N (by omega)
      have hNh₀_ge1 : 1 ≤ N / h₀ := by
        rcases Nat.eq_zero_or_pos (N / h₀) with h0 | hpos
        · rw [h0, zero_mul, zero_add] at hdivN
          omega
        · omega
      constructor
      · calc N
          _ = (N / h₀) * h₀ + N % h₀ := hdivN.symm
          _ ≤ (N / h₀) * h₀ + h₀ := Nat.add_le_add_left (le_of_lt hmodN) _
          _ = M * h₀ := by dsimp [M]; ring
      · calc M * h₀
          _ ≤ (2 * (N / h₀)) * h₀ := Nat.mul_le_mul_right h₀ (by dsimp [M]; omega)
          _ = 2 * ((N / h₀) * h₀) := by ring
          _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N h₀)
    have hN_le_Mh₀ : (N : ℝ) ≤ (M : ℝ) * (h₀ : ℝ) := by
      have h : (N : ℝ) ≤ ((M * h₀ : ℕ) : ℝ) := Nat.cast_le.mpr hMh₀_bounds.1
      push_cast at h
      exact h
    have hMh₀_le_2N : (M : ℝ) * (h₀ : ℝ) ≤ 2 * (N : ℝ) := by
      have h : ((M * h₀ : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := Nat.cast_le.mpr hMh₀_bounds.2
      push_cast at h
      exact h
    have hcard2_real : (S₁.card : ℝ) ≤ (h₀ : ℝ) * (S₂.card : ℝ) := by
      have h : (S₁.card : ℝ) ≤ ((h₀ * S₂.card : ℕ) : ℝ) := Nat.cast_le.mpr hcard2_nat
      push_cast at h
      exact h
    let δ' : ℝ := δ ^ 2 / 20
    have hδ'0 : 0 < δ' := by positivity
    have hδ'1 : δ' ≤ 1 := by
      have hsq : δ ^ 2 ≤ 1 := by
        rw [sq, ← one_mul (1 : ℝ)]
        exact mul_le_mul hδ1 hδ1 hδ0.le zero_le_one
      dsimp [δ']
      linarith only [hsq]
    have hS₂_dens : δ' * (M : ℝ) ≤ (S₂.card : ℝ) := by
      have hh₀_pos_real : (0 : ℝ) < (h₀ : ℝ) := by exact_mod_cast (by omega : 0 < h₀)
      apply le_of_mul_le_mul_left _ hh₀_pos_real
      calc (h₀ : ℝ) * (δ' * (M : ℝ))
        _ = (δ ^ 2 / 20) * ((M : ℝ) * (h₀ : ℝ)) := by dsimp [δ']; ring
        _ ≤ (δ ^ 2 / 20) * (2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hMh₀_le_2N (by positivity)
        _ = (δ ^ 2 / 10) * (N : ℝ) := by ring
        _ ≤ (S₁.card : ℝ) := hS₁_dens
        _ ≤ (h₀ : ℝ) * (S₂.card : ℝ) := hcard2_real
    have hδ'_rpow : (δ') ^ (-C_r) = (20 : ℝ) ^ C_r * δ ^ (-(2 * C_r)) := by
      calc (δ') ^ (-C_r)
        _ = (δ'⁻¹) ^ C_r := Real.rpow_neg_eq_inv_rpow δ' C_r
        _ = (20 / δ ^ 2) ^ C_r := by dsimp [δ']; rw [inv_div]
        _ = (20 : ℝ) ^ C_r / (δ ^ 2) ^ C_r :=
            Real.div_rpow (by norm_num) (by positivity) C_r
        _ = (20 : ℝ) ^ C_r / δ ^ (2 * C_r) := by
            rw [← Real.rpow_two δ, ← Real.rpow_mul hδ0.le 2 C_r]
        _ = (20 : ℝ) ^ C_r * (δ ^ (2 * C_r))⁻¹ := div_eq_mul_inv _ _
        _ = (20 : ℝ) ^ C_r * δ ^ (-(2 * C_r)) := by rw [← Real.rpow_neg hδ0.le (2 * C_r)]
    have hh₀_le_5 : (h₀ : ℝ) ≤ 5 / δ := by
      have hh₀L : (h₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_of_lt hh₀_ltL)
      exact hh₀L.trans hL_lt_5.le
    have h5Cr_le_C' : 5 * C_r * (20 : ℝ) ^ C_r ≤ C' := by dsimp [C']; linarith only [hCr]
    have hM_large : C_r * (δ') ^ (-C_r) ≤ (M : ℝ) := by
      have hδN_le_5M : δ * (N : ℝ) ≤ 5 * (M : ℝ) := by
        have hN_le_M5 : (N : ℝ) ≤ (M : ℝ) * (5 / δ) :=
          hN_le_Mh₀.trans (mul_le_mul_of_nonneg_left hh₀_le_5 (Nat.cast_nonneg _))
        calc δ * (N : ℝ)
          _ ≤ δ * ((M : ℝ) * (5 / δ)) := mul_le_mul_of_nonneg_left hN_le_M5 hδ0.le
          _ = (M : ℝ) * (δ * (5 / δ)) := by ring
          _ = 5 * (M : ℝ) := by rw [mul_div_cancel₀ 5 hδ_ne]; ring
      have hlow_N : (5 * C_r * (20 : ℝ) ^ C_r) * (δ⁻¹ * δ ^ (-(2 * C_r))) ≤ (N : ℝ) :=
        (mul_le_mul h5Cr_le_C' hrpow_key (by positivity) (by positivity)).trans hN_large
      have hlow_δN : 5 * (C_r * (δ') ^ (-C_r)) ≤ δ * (N : ℝ) := by
        rw [hδ'_rpow]
        calc 5 * (C_r * ((20 : ℝ) ^ C_r * δ ^ (-(2 * C_r))))
          _ = (δ * δ⁻¹) * (5 * C_r * (20 : ℝ) ^ C_r * δ ^ (-(2 * C_r))) := by
              rw [mul_inv_cancel₀ hδ_ne, one_mul]; ring
          _ = δ * ((5 * C_r * (20 : ℝ) ^ C_r) * (δ⁻¹ * δ ^ (-(2 * C_r)))) := by ring
          _ ≤ δ * (N : ℝ) := mul_le_mul_of_nonneg_left hlow_N hδ0.le
      linarith only [hlow_δN, hδN_le_5M]
    obtain ⟨q₀, h', h'pos, h'bound, h'div, h'cube⟩ :=
      hIH M δ' S₂ hδ'0 hδ'1 (Finset.filter_subset _ _) hS₂_dens hM_large
    let h_new : Fin (r + 1) → ℕ := Fin.cons (α := fun _ => ℕ) h₀ (fun j => h₀ * h' j)
    refine ⟨a + q₀ * h₀, h_new, ?_, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero =>
        simp only [h_new, Fin.cons_zero]
        omega
      | succ i =>
        simp only [h_new, Fin.cons_succ]
        exact Nat.mul_pos (by omega) (h'pos i)
    · intro j
      cases j using Fin.cases with
      | zero =>
        simp only [h_new, Fin.cons_zero]
        have h5_le_C' : (5 : ℝ) ≤ C' := by dsimp [C']; linarith only [hCr, hterm_nonneg]
        calc (h₀ : ℝ)
          _ ≤ 5 / δ := hh₀_le_5
          _ = 5 * δ⁻¹ := div_eq_mul_inv 5 δ
          _ ≤ C' * δ ^ (-C') := mul_le_mul h5_le_C' hrpow_inv (by positivity) (by positivity)
      | succ i =>
        simp only [h_new, Fin.cons_succ, Nat.cast_mul]
        calc (h₀ : ℝ) * (h' i : ℝ)
          _ ≤ (5 / δ) * (C_r * (δ') ^ (-C_r)) :=
              mul_le_mul hh₀_le_5 (h'bound i) (Nat.cast_nonneg _) (by positivity)
          _ = (5 * δ⁻¹) * (C_r * ((20 : ℝ) ^ C_r * δ ^ (-(2 * C_r)))) := by
              rw [div_eq_mul_inv 5 δ, hδ'_rpow]
          _ = (5 * C_r * (20 : ℝ) ^ C_r) * (δ⁻¹ * δ ^ (-(2 * C_r))) := by ring
          _ ≤ C' * δ ^ (-C') :=
              mul_le_mul h5Cr_le_C' hrpow_key (by positivity) (by positivity)
    · intro j hj
      cases j with
      | zero =>
        have h0 : (⟨0, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp
        have h1 : (⟨0 + 1, hj⟩ : Fin (r + 1)) = (⟨0, by omega⟩ : Fin r).succ := by ext; simp
        rw [h0, h1]
        simp only [h_new, Fin.cons_zero, Fin.cons_succ]
        exact Nat.dvd_mul_right h₀ _
      | succ j' =>
        have h1 : (⟨j' + 1, by omega⟩ : Fin (r + 1)) = (⟨j', by omega⟩ : Fin r).succ := by
          ext; simp
        have h2 : (⟨j' + 1 + 1, hj⟩ : Fin (r + 1)) = (⟨j' + 1, by omega⟩ : Fin r).succ := by
          ext; simp
        rw [h1, h2]
        simp only [h_new, Fin.cons_succ]
        exact Nat.mul_dvd_mul_left h₀ (h'div j' (by omega))
    · intro ε
      let ε' : Fin r → Bool := fun i => ε i.succ
      have hq_mem : q₀ + ∑ i : Fin r, (if ε' i then h' i else 0) ∈ S₂ := h'cube ε'
      have hs₁_mem : a + (q₀ + ∑ i : Fin r, (if ε' i then h' i else 0)) * h₀ ∈ S₁ :=
        (Finset.mem_filter.mp hq_mem).2
      have hS_pair : a + (q₀ + ∑ i : Fin r, (if ε' i then h' i else 0)) * h₀ ∈ S ∧
          a + (q₀ + ∑ i : Fin r, (if ε' i then h' i else 0)) * h₀ + h₀ ∈ S :=
        Finset.mem_filter.mp hs₁_mem
      rw [Fin.sum_univ_succ]
      simp only [h_new, Fin.cons_zero, Fin.cons_succ]
      have hsum_eq : (∑ i : Fin r, if ε i.succ then h₀ * h' i else 0) =
          (∑ i : Fin r, if ε' i then h' i else 0) * h₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : ε i.succ = true
        · have hi' : ε' i = true := hi
          rw [if_pos hi, if_pos hi', Nat.mul_comm]
        · have hi' : ¬ (ε' i = true) := hi
          rw [if_neg hi, if_neg hi', Nat.zero_mul]
      rw [hsum_eq]
      by_cases hε0 : ε 0 = true
      · rw [if_pos hε0]
        have h1 : (a + q₀ * h₀) + (h₀ + (∑ i : Fin r, if ε' i then h' i else 0) * h₀) =
            a + (q₀ + ∑ i : Fin r, (if ε' i then h' i else 0)) * h₀ + h₀ := by ring
        rw [h1]
        exact hS_pair.2
      · rw [if_neg hε0]
        have h0 : (a + q₀ * h₀) + (0 + (∑ i : Fin r, if ε' i then h' i else 0) * h₀) =
            a + (q₀ + ∑ i : Fin r, (if ε' i then h' i else 0)) * h₀ := by ring
        rw [h0]
        exact hS_pair.1

/-- Lemma 6 (`lem:recurrence`): if `A_1, ..., A_k` (`k ≥ 1`) are commuting automorphisms of an
abelian group `M` and `∏_{i=1}^k (T - A_i) f = 0` with `f` vanishing on no full two-sided
arithmetic progression, then `f` has at most `C_k N^{1 - c_k}` zeros on any interval of `N`
integers, with `C_k > 0, c_k > 0` depending only on `k`. -/
theorem lem_6_recurrence (k : ℕ) (hk : 1 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {M : Type*} [AddCommGroup M] (A : Fin k → M ≃+ M)
        (_hcomm : ∀ i j x, A i (A j x) = A j (A i x))
        (f : ℤ → M) (_hrec : recurrenceOp A f = 0) (_hnoAP : ¬ VanishesOnAP f)
        (a : ℤ) (N : ℕ) (_hN : 1 ≤ N),
        (((Finset.range N).filter (fun n : ℕ => f (a + (n : ℤ)) = 0)).card : ℝ)
          ≤ C * (N : ℝ) ^ (1 - c) := by
  obtain ⟨C₀, hC₀, hcube_dens⟩ := exists_divisible_cube_of_density (k - 1)
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀]
  let C : ℝ := C₀ + 1
  let c : ℝ := 1 / (2 * C₀)
  have hC_pos : 0 < C := by dsimp [C]; linarith only [hC₀]
  have hc_pos : 0 < c := by positivity
  refine ⟨C, c, hC_pos, hc_pos, ?_⟩
  intro M _ A hcomm f hrec hnoAP a N hN
  let S : Finset ℕ := (Finset.range N).filter (fun n : ℕ => f (a + (n : ℤ)) = 0)
  change (S.card : ℝ) ≤ C * (N : ℝ) ^ (1 - c)
  by_contra hgt
  rw [not_le] at hgt
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_ge1]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
    lt_trans (by positivity : (0 : ℝ) < C * (N : ℝ) ^ (1 - c)) hgt
  let δ : ℝ := (S.card : ℝ) / (N : ℝ)
  have hδ0 : 0 < δ := div_pos hS_pos hN_pos
  have hS_le_N : (S.card : ℝ) ≤ (N : ℝ) := by
    have hnat : S.card ≤ N :=
      (Finset.card_filter_le (Finset.range N) _).trans (le_of_eq (Finset.card_range N))
    exact_mod_cast hnat
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_iff₀ hN_pos, one_mul]
    exact hS_le_N
  have hdens_eq : δ * (N : ℝ) = (S.card : ℝ) := div_mul_cancel₀ (S.card : ℝ) hN_pos.ne'
  have hCNc_le_δ : C * (N : ℝ) ^ (-c) ≤ δ := by
    apply le_of_mul_le_mul_left _ hN_pos
    calc (N : ℝ) * (C * (N : ℝ) ^ (-c))
      _ = C * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-c)) := by rw [Real.rpow_one]; ring
      _ = C * (N : ℝ) ^ ((1 : ℝ) + (-c)) := by rw [← Real.rpow_add hN_pos (1 : ℝ) (-c)]
      _ = C * (N : ℝ) ^ (1 - c) := by rw [← sub_eq_add_neg]
      _ ≤ (S.card : ℝ) := hgt.le
      _ = (N : ℝ) * δ := by rw [← hdens_eq]; ring
  have hC₀_le_Cpow : C₀ ≤ C ^ C₀ := by
    have h1 : C₀ ≤ C := by dsimp [C]; linarith
    have h2 : C ≤ C ^ C₀ := Real.self_le_rpow_of_one_le (by dsimp [C]; linarith only [hC₀]) hC₀
    exact h1.trans h2
  have hC₀_Cneg_le_one : C₀ * C ^ (-C₀) ≤ 1 := by
    have hCpow_pos : 0 < C ^ C₀ := by positivity
    rw [Real.rpow_neg hC_pos.le C₀]
    calc C₀ * (C ^ C₀)⁻¹
      _ ≤ (C ^ C₀) * (C ^ C₀)⁻¹ := mul_le_mul_of_nonneg_right hC₀_le_Cpow (by positivity)
      _ = 1 := mul_inv_cancel₀ hCpow_pos.ne'
  have hN_large : C₀ * δ ^ (-C₀) ≤ (N : ℝ) := by
    have hCNc_pos : 0 < C * (N : ℝ) ^ (-c) := by positivity
    have hδ_rpow : δ ^ (-C₀) ≤ (C * (N : ℝ) ^ (-c)) ^ (-C₀) :=
      Real.rpow_le_rpow_of_nonpos hCNc_pos hCNc_le_δ (by linarith only [hC₀])
    have hcC₀ : (-c) * (-C₀) = (1 : ℝ) / 2 := by
      have h2c : (2 * C₀) * c = 1 := mul_div_cancel₀ 1 (by positivity)
      have hring : (2 * C₀) * c = 2 * ((-c) * (-C₀)) := by ring
      linarith only [h2c, hring]
    have hN_half : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) :=
      Real.rpow_le_self_of_one_le hN_ge1 (by norm_num)
    calc C₀ * δ ^ (-C₀)
      _ ≤ C₀ * (C * (N : ℝ) ^ (-c)) ^ (-C₀) :=
          mul_le_mul_of_nonneg_left hδ_rpow hC₀_pos.le
      _ = C₀ * (C ^ (-C₀) * ((N : ℝ) ^ (-c)) ^ (-C₀)) := by
          rw [Real.mul_rpow hC_pos.le (by positivity)]
      _ = (C₀ * C ^ (-C₀)) * (N : ℝ) ^ ((-c) * (-C₀)) := by
          rw [← Real.rpow_mul hN_pos.le (-c) (-C₀)]
          ring
      _ = (C₀ * C ^ (-C₀)) * (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [hcC₀]
      _ ≤ 1 * (N : ℝ) :=
          mul_le_mul hC₀_Cneg_le_one hN_half (by positivity) zero_le_one
      _ = (N : ℝ) := one_mul _
  obtain ⟨t, h, hpos, _hbound, hdiv, hmem⟩ :=
    hcube_dens N δ S hδ0 hδ1 (Finset.filter_subset _ _) hdens_eq.le hN_large
  let t₀ : ℤ := a + (t : ℤ)
  have hcube_f : ∀ ε : Fin (k - 1) → Bool,
      f (t₀ + ∑ j : Fin (k - 1), if ε j then (h j : ℤ) else 0) = 0 := by
    intro ε
    have hf0 : f (a + ((t + ∑ j : Fin (k - 1), (if ε j then h j else 0) : ℕ) : ℤ)) = 0 :=
      (Finset.mem_filter.mp (hmem ε)).2
    have hcast : a + ((t + ∑ j : Fin (k - 1), (if ε j then h j else 0) : ℕ) : ℤ) =
        t₀ + ∑ j : Fin (k - 1), if ε j then (h j : ℤ) else 0 := by
      rw [Nat.cast_add, Nat.cast_sum, ← add_assoc]
      refine congrArg (t₀ + ·) (Finset.sum_congr rfl (fun j _ => ?_))
      by_cases hj : ε j = true
      · rw [if_pos hj, if_pos hj]
      · rw [if_neg hj, if_neg hj, Nat.cast_zero]
    rwa [hcast] at hf0
  obtain ⟨step, hstep_pos, _, _, hvan⟩ :=
    divisible_cube_propagation hk A hcomm f hrec t₀ h hpos hdiv hcube_f
  exact hnoAP ⟨t₀, step, hstep_pos, hvan⟩

end AbelianAffine
