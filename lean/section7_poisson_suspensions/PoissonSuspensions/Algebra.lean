-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The coefficients assigned to the slots

`exists_slot_coefficients`: there are complex numbers `a_0, …, a_{r-1}` such that, for a uniform
random permutation `π` of the `k` indices, the mean of `∏_{j<r} (1 + a_j d_{π(j)})` is
`∏_i (1 + d_i)` whenever at most `r` of the numbers `d_i` are different from zero.
-/

@[expose] public section

namespace PoissonSuspensions

/-- A monic complex polynomial is the product of the factors `X + a_j`. -/
private lemma exists_factors (Q : Polynomial ℂ) (hQ : Q.Monic) :
    ∃ a : Fin Q.natDegree → ℂ, Q = ∏ j, (Polynomial.X + Polynomial.C (a j)) := by
  have hprod := (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ
  have hcard : Q.roots.card = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = Q.roots :=
    ⟨Q.roots.toList, Multiset.coe_toList _⟩
  have hlen : l.length = Q.natDegree := by rw [← hcard, ← hl, Multiset.coe_card]
  refine ⟨fun j => -l[(Fin.cast hlen.symm j).val], ?_⟩
  have hlist : Q = (l.map fun z => Polynomial.X - Polynomial.C z).prod := by
    conv_lhs => rw [hprod, ← hl]
    rw [Multiset.map_coe, Multiset.prod_coe]
  rw [← Equiv.prod_comp (finCongr hlen)]
  conv_lhs => rw [hlist, ← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [sub_eq_add_neg]

/-- Numbers whose elementary symmetric sums are the binomial coefficients `k choose l`. -/
private lemma exists_slot_roots (k r : ℕ) : ∃ a : Fin r → ℂ, ∀ l ≤ r,
    ∑ J ∈ (Finset.univ : Finset (Fin r)).powersetCard l, ∏ j ∈ J, a j = (k.choose l : ℂ) := by
  classical
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial ℂ, Q = ∑ l ∈ Finset.range (r + 1),
      Polynomial.C (k.choose l : ℂ) * Polynomial.X ^ (r - l) := ⟨_, rfl⟩
  have hcoeff : ∀ l ≤ r, Q.coeff (r - l) = (k.choose l : ℂ) := by
    intro l hl
    rw [hQ, Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
    · simp
    · intro m hm hne
      have hm' := Finset.mem_range.1 hm
      have hne' : r - l ≠ r - m := by omega
      simp [Polynomial.coeff_X_pow, hne']
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  have hdeg : Q.natDegree ≤ r := by
    rw [hQ]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  have hone : Q.coeff r = 1 := by simpa using hcoeff 0 (Nat.zero_le _)
  have hmonic : Q.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one r hdeg hone
  have hdeg' : Q.natDegree = r :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hone]; exact one_ne_zero)
  obtain ⟨a, ha⟩ : ∃ a : Fin r → ℂ, Q = ∏ j, (Polynomial.X + Polynomial.C (a j)) := by
    have hfactors := exists_factors Q hmonic
    rwa [hdeg'] at hfactors
  refine ⟨a, fun l hl => ?_⟩
  have hvieta := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin r)) a (k := r - l) (by simp)
  rw [← ha, hcoeff l hl, Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hl] at hvieta
  exact hvieta.symm

/-- The sum over all permutations of `∏_{i ∈ T} d (π i)` depends only on the number of elements of
`T`. -/
private lemma sum_perm_prod_eq {k : ℕ} (d : Fin k → ℂ) {T T' : Finset (Fin k)}
    (hT : T.card = T'.card) :
    ∑ π : Equiv.Perm (Fin k), ∏ i ∈ T', d (π i) = ∑ π : Equiv.Perm (Fin k), ∏ i ∈ T, d (π i) := by
  classical
  let τ : Equiv.Perm (Fin k) := (Finset.equivOfCardEq hT).extendSubtype
  have hτ : T.map τ.toEmbedding = T' := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by simp [hT])
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact (Finset.equivOfCardEq hT).extendSubtype_mem j hj
  symm
  rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← hτ, Finset.prod_map]
  rfl

/-- Symmetrization over all permutations. -/
private lemma choose_mul_sum_perm {k : ℕ} (d : Fin k → ℂ) (T : Finset (Fin k)) :
    (k.choose T.card : ℂ) * ∑ π : Equiv.Perm (Fin k), ∏ i ∈ T, d (π i) =
      (k.factorial : ℂ) * ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard T.card,
        ∏ i ∈ S, d i := by
  classical
  have hperm : ∀ π : Equiv.Perm (Fin k),
      ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard T.card, ∏ i ∈ S, d (π i) =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard T.card, ∏ i ∈ S, d i := by
    intro π
    rw [← Finset.esymm_map_val, ← Finset.esymm_map_val]
    congr 1
    change Multiset.map (d ∘ π) _ = _
    rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  calc (k.choose T.card : ℂ) * ∑ π : Equiv.Perm (Fin k), ∏ i ∈ T, d (π i)
      = ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard T.card,
          ∑ π : Equiv.Perm (Fin k), ∏ i ∈ S, d (π i) := by
        rw [Finset.sum_congr rfl fun S hS =>
          sum_perm_prod_eq d (Finset.mem_powersetCard.1 hS).2.symm]
        simp
    _ = _ := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun π _ => hperm π]
        simp [Fintype.card_perm]

/-- Factor `∏_{j<r} (1 + a_j t) = ∑_{l ≤ r} (k choose l) t^l`. If at most `r` of the numbers `d_i`
are nonzero, the mean over all permutations `π` of `∏_{j<r} (1 + a_j d_{π(j)})` is
`∏_i (1 + d_i)`. -/
theorem exists_slot_coefficients {k r : ℕ} (hr : r ≤ k) :
    ∃ a : Fin r → ℂ, ∀ d : Fin k → ℂ,
      (Finset.univ.filter fun i => d i ≠ 0).card ≤ r →
      ((k.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k),
        ∏ j : Fin r, (1 + a j * d (π (Fin.castLE hr j))) = ∏ i, (1 + d i) := by
  classical
  obtain ⟨a, ha⟩ := exists_slot_roots k r
  refine ⟨a, fun d hd => ?_⟩
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  set E : ℕ → ℂ := fun l => ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard l, ∏ i ∈ S, d i
    with hE
  have hslot : ∀ J : Finset (Fin r), ∑ π : Equiv.Perm (Fin k), ∏ j ∈ J, d (π (Fin.castLE hr j)) =
      (k.factorial : ℂ) * ((k.choose J.card : ℂ)⁻¹ * E J.card) := by
    intro J
    have hmap := choose_mul_sum_perm d (J.map (Fin.castLEEmb hr))
    have hJ : J.card ≤ k := (Finset.card_le_univ J).trans (by simpa using hr)
    have hne : (k.choose J.card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hJ).ne'
    simp only [Finset.card_map, Finset.prod_map] at hmap
    field_simp
    simpa [hE, mul_comm] using hmap
  have hleft : ((k.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k),
      ∏ j : Fin r, (1 + a j * d (π (Fin.castLE hr j))) = ∑ l ∈ Finset.range (r + 1), E l := by
    calc ((k.factorial : ℂ))⁻¹ * ∑ π : Equiv.Perm (Fin k),
          ∏ j : Fin r, (1 + a j * d (π (Fin.castLE hr j)))
        = ((k.factorial : ℂ))⁻¹ * ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
            (∏ j ∈ J, a j) * ∑ π : Equiv.Perm (Fin k), ∏ j ∈ J, d (π (Fin.castLE hr j)) := by
          congr 1
          simp_rw [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.mul_sum]
          exact Finset.sum_comm
      _ = ∑ J ∈ (Finset.univ : Finset (Fin r)).powerset,
            (∏ j ∈ J, a j) * ((k.choose J.card : ℂ)⁻¹ * E J.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [hslot J]
          field_simp
      _ = ∑ l ∈ Finset.range (r + 1), E l := by
          rw [Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hlr : l ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
          have hne : (k.choose l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (hlr.trans hr)).ne'
          rw [Finset.sum_congr rfl fun J hJ => by rw [(Finset.mem_powersetCard.1 hJ).2],
            ← Finset.sum_mul, ha l hlr]
          field_simp
  have hzero : ∀ l, r < l → E l = 0 := by
    intro l hl
    refine Finset.sum_eq_zero fun S hS => ?_
    by_contra hprod
    have hsub : S ⊆ Finset.univ.filter fun i => d i ≠ 0 := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.prod_ne_zero_iff.1 hprod i hi⟩
    have := Finset.card_le_card hsub
    rw [(Finset.mem_powersetCard.1 hS).2] at this
    omega
  rw [hleft, Finset.prod_one_add, Finset.sum_powerset, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_subset (fun l hl => ?_) fun l _ hl => hzero l ?_
  · exact Finset.mem_range.2 ((Finset.mem_range.1 hl).trans_le (by omega))
  · by_contra h
    exact hl (Finset.mem_range.2 (by omega))

end PoissonSuspensions
