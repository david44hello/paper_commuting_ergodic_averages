-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic

@[expose] public section

/-!
# Section 3: Distance to a conditional Bessel ball (Proposition 3 / `prop:word-distance`)

Proves Proposition 3 from first principles (zero external axioms or hypotheses):
1. For every `b ≥ 0`,
   `dist_2(f, K_b)^2 = lim_{H → ∞} (1/H) ∫ ∑_{ℓ=1}^H (s_ℓ(w) - b)_+^2 dν(w)`.
2. `f ∈ D = Bᗮ` if and only if there exist `W`-measurable subspaces of `ℂ^H` of dimension at most
   `r_H = o(H)` for which the mean squared distance of `v_H` to the subspace is `o(H)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace SpectralErgodicAverages

private noncomputable def step (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma step_pos (n : ℕ) : 0 < step n := by
  unfold step
  positivity

private lemma step_lim : Tendsto step atTop (𝓝 0) := by
  exact tendsto_one_div_add_atTop_nhds_zero_nat

private lemma slow_diagonal (a : ℕ → ℕ → ℝ) (L : ℝ)
    (ha : ∀ n, Tendsto (a n) atTop (𝓝 L)) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun H => a (k H) H) atTop (𝓝 L) := by
  classical
  let good : ℕ → ℕ → Prop := fun H n => dist (a n H) L < step n
  have hg : ∀ n, ∀ᶠ H in atTop, good H n := by
    intro n
    exact (Metric.tendsto_nhds.mp (ha n)) _ (step_pos n)
  let D : ℕ → Finset ℕ := fun H =>
    insert 0 ((Finset.range (H + 1)).filter (good H))
  have hD : ∀ H, (D H).Nonempty := fun H =>
    ⟨0, Finset.mem_insert_self _ _⟩
  let k : ℕ → ℕ := fun H => (D H).max' (hD H)
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n, hg n] with H hH hn
    have hm : n ∈ D H := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
    exact Finset.le_max' _ _ hm
  have hgood : ∀ᶠ H in atTop, good H (k H) := by
    filter_upwards [hg 0] with H h0
    have hm : k H ∈ D H := (D H).max'_mem (hD H)
    rcases Finset.mem_insert.mp hm with he | he
    · rw [he]
      exact h0
    · exact (Finset.mem_filter.mp he).2
  refine ⟨k, hk, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [hgood, (step_lim.comp hk).eventually (gt_mem_nhds hε)]
    with H hH hεH
  exact lt_trans hH hεH

/-! ## Intersections of bounded convex feasibility problems -/

private lemma nested_convex_hit
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (C : ℕ → Set E) (hc : ∀ n, IsClosed (C n))
    (hv : ∀ n, Convex ℝ (C n)) (hm : Antitone C)
    (x : E) (r : ℝ)
    (h : ∀ n, ∃ y ∈ C n, ‖x - y‖ ^ 2 ≤ r) :
    ∃ y, (∀ n, y ∈ C n) ∧ ‖x - y‖ ^ 2 ≤ r := by
  let D : Set ℝ := {a | ∃ n, ∀ y ∈ C n, a ≤ ‖x - y‖ ^ 2}
  have hD : D.Nonempty := by
    exact ⟨0, 0, fun y _ => sq_nonneg _⟩
  have hr : ∀ a ∈ D, a ≤ r := by
    rintro a ⟨n, hn⟩
    obtain ⟨y, hy, hyr⟩ := h n
    exact (hn y hy).trans hyr
  have hb : BddAbove D := ⟨r, hr⟩
  let L := sSup D
  have hL : L ≤ r := csSup_le hD hr
  have happ : ∀ n, ∃ y ∈ C n, ‖x - y‖ ^ 2 < L + step n := by
    intro n
    by_contra hn
    have hmem : L + step n ∈ D := by
      refine ⟨n, fun y hy => ?_⟩
      exact le_of_not_gt fun hy' => hn ⟨y, hy, hy'⟩
    have hle : L + step n ≤ L := le_csSup hb hmem
    exact (not_lt_of_ge hle) (lt_add_of_pos_right L (step_pos n))
  choose y hy hy' using happ
  have hcy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : 0 < ε ^ 2 / 8 := by positivity
    obtain ⟨a, ha, hal⟩ := exists_lt_of_lt_csSup hD
      (show L - ε ^ 2 / 8 < sSup D from sub_lt_self L hε2)
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (step_lim.eventually (gt_mem_nhds hε2))
    refine ⟨max N M, ?_⟩
    intro i hi j hj
    have hiN := (le_max_left N M).trans hi
    have hjN := (le_max_left N M).trans hj
    have hiM := (le_max_right N M).trans hi
    have hjM := (le_max_right N M).trans hj
    have hmid : (1 / 2 : ℝ) • y i + (1 / 2 : ℝ) • y j ∈ C N :=
      hv N (hm hiN (hy i)) (hm hjN (hy j))
        (by norm_num) (by norm_num) (by norm_num)
    have hlow := hN _ hmid
    have he :
        x - ((1 / 2 : ℝ) • y i + (1 / 2 : ℝ) • y j) =
          (1 / 2 : ℝ) • ((x - y i) + (x - y j)) := by
      module
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num :
      (0 : ℝ) < 1 / 2), mul_pow] at hlow
    have hp :
        ‖(x - y i) + (x - y j)‖ ^ 2 + ‖(x - y i) - (x - y j)‖ ^ 2 =
          2 * (‖x - y i‖ ^ 2 + ‖x - y j‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real (x - y i) (x - y j)]
      ring
    rw [show (x - y i) - (x - y j) = -(y i - y j) by abel,
      norm_neg] at hp
    rw [dist_eq_norm]
    have hi' : step i < ε ^ 2 / 8 := hM i hiM
    have hj' : step j < ε ^ 2 / 8 := hM j hjM
    have hs : ‖y i - y j‖ ^ 2 < ε ^ 2 := by
      nlinarith [hy' i, hy' j]
    nlinarith [norm_nonneg (y i - y j)]
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcy
  refine ⟨z, ?_, ?_⟩
  · intro n
    apply (hc n).mem_of_tendsto hz
    filter_upwards [eventually_ge_atTop n] with m hnm
    exact hm hnm (hy m)
  · have hlim : Tendsto (fun n => ‖x - y n‖ ^ 2) atTop
        (𝓝 (‖x - z‖ ^ 2)) :=
      ((tendsto_const_nhds.sub hz).norm.pow 2)
    have hlim' : Tendsto (fun n => L + step n) atTop (𝓝 (L + 0)) :=
      tendsto_const_nhds.add step_lim
    have hle : ‖x - z‖ ^ 2 ≤ L + 0 :=
      le_of_tendsto_of_tendsto' hlim hlim' fun n => (hy' n).le
    rw [add_zero] at hle
    exact hle.trans hL

section

variable {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y]

/-! ## Finite windows of Bessel inequalities -/

private def window (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (π : X → Y) (b : ℝ) (N : ℕ) : Set (Lp ℂ 2 μ) :=
  {u | ∀ᵐ w ∂(μ.map π), ∀ (s : Finset ℤ), (∀ n ∈ s, n.natAbs ≤ N) →
    ∀ d : ℤ → ℂ,
      MemLp (fun x => ∑ n ∈ s, d n * u (zpowMap S n x)) 2
        (condDistrib id π μ w) ∧
      (∫ x, ‖∑ n ∈ s, d n * u (zpowMap S n x)‖ ^ 2
        ∂(condDistrib id π μ w)) ≤ b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2}

variable {μ : Measure X} [IsProbabilityMeasure μ]
    {S : X ≃ᵐ X} {π : X → Y} {T : Y ≃ᵐ Y}

private lemma window_antitone (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (π : X → Y) (b : ℝ) :
    Antitone (window μ S π b) := by
  intro m n hmn u hu
  simp only [window, Set.mem_ofPred_eq] at hu ⊢
  filter_upwards [hu] with w hw
  intro s hs d
  exact hw s (fun k hk => (hs k hk).trans hmn) d

private lemma ball_iff_windows (b : ℝ) (hb : 0 ≤ b) (u : Lp ℂ 2 μ) :
    u ∈ condBesselBall μ S π b ↔ ∀ N, u ∈ window μ S π b N := by
  constructor
  · intro hu N
    filter_upwards [hu.2.2] with w hw
    exact fun s _ d => hw s d
  · intro hu
    refine ⟨hb, Lp.memLp u, ?_⟩
    have hall : ∀ᵐ w ∂(μ.map π), ∀ N : ℕ,
        ∀ (s : Finset ℤ), (∀ n ∈ s, n.natAbs ≤ N) →
        ∀ d : ℤ → ℂ,
          MemLp (fun x => ∑ n ∈ s, d n * u (zpowMap S n x)) 2
            (condDistrib id π μ w) ∧
          (∫ x, ‖∑ n ∈ s, d n * u (zpowMap S n x)‖ ^ 2
            ∂(condDistrib id π μ w)) ≤ b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2 :=
      ae_all_iff.mpr hu
    filter_upwards [hall] with w hw
    intro s d
    exact hw (s.sup Int.natAbs) s (fun n hn => Finset.le_sup hn) d

omit [StandardBorelSpace X] [Nonempty X] in
private lemma zpow_nat_fun (R : X ≃ᵐ X) (m : ℕ) :
    ⇑(zpowMap R (m : ℤ)) = R^[m] := by
  change ⇑((R.toEquiv : Equiv.Perm X) ^ (m : ℤ)) = R^[m]
  simp [Equiv.Perm.coe_pow]

omit [StandardBorelSpace X] [Nonempty X] in
private lemma zpow_neg_fun (R : X ≃ᵐ X) (m : ℕ) :
    ⇑(zpowMap R (Int.negSucc m)) = R.symm^[m + 1] := by
  change ⇑((R.toEquiv : Equiv.Perm X) ^ (Int.negSucc m)) = R.symm^[m + 1]
  simp [zpow_negSucc, ← inv_pow, Equiv.Perm.coe_pow]

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma zpow_preserving (hS : MeasurePreserving S μ μ) (n : ℤ) :
    MeasurePreserving (zpowMap S n) μ μ := by
  cases n with
  | ofNat m =>
    change MeasurePreserving (zpowMap S (m : ℤ)) μ μ
    rw [zpow_nat_fun S m]
    exact hS.iterate m
  | negSucc m =>
    rw [zpow_neg_fun]
    have hinv : MeasurePreserving S.symm μ μ := by
      refine ⟨S.symm.measurable, ?_⟩
      calc
        μ.map S.symm = (μ.map S).map S.symm := by rw [hS.map_eq]
        _ = μ.map (S.symm ∘ S) :=
          Measure.map_map S.symm.measurable S.measurable
        _ = μ := by
          rw [show S.symm ∘ S = id by ext x; simp, Measure.map_id]
    exact hinv.iterate (m + 1)

omit [StandardBorelSpace X] [Nonempty X] in
private lemma zpow_comp_apply (R : X ≃ᵐ X) (m n : ℤ) (x : X) :
    zpowMap R m (zpowMap R n x) = zpowMap R (m + n) x := by
  have he : ∀ (k : ℤ) (y : X),
      zpowMap R k y = ((R.toEquiv : Equiv.Perm X) ^ k) y := by
    intro k y
    cases k <;> rfl
  rw [he, he, he, zpow_add]
  rfl

omit [StandardBorelSpace X] [Nonempty X] in
private lemma zpow_semiconj (hsemi : ∀ x : X, π (S x) = T (π x))
    (n : ℤ) (x : X) :
    π (zpowMap S n x) = zpowMap T n (π x) := by
  cases n with
  | ofNat m =>
    change π (zpowMap S (m : ℤ) x) = zpowMap T (m : ℤ) (π x)
    rw [zpow_nat_fun S m, zpow_nat_fun T m]
    exact (show Function.Semiconj π S T from hsemi).iterate_right m x
  | negSucc m =>
    rw [zpow_neg_fun, zpow_neg_fun]
    have hinv : Function.Semiconj π S.symm T.symm := by
      intro y
      apply T.injective
      rw [← hsemi, S.apply_symm_apply, T.apply_symm_apply]
    exact hinv.iterate_right (m + 1) x

omit [StandardBorelSpace X] [Nonempty X] in
private lemma lp_sq_integrable {ν : Measure X} {g : X → ℂ}
    (hg : MemLp g 2 ν) : Integrable (fun x => ‖g x‖ ^ 2) ν := by
  exact (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg

omit [StandardBorelSpace X] [Nonempty X] in
private lemma lp_sq_identity {ν : Measure X} (v : Lp ℂ 2 ν) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

omit [StandardBorelSpace X] [Nonempty X] in
private lemma lp_sum_ae {ν : Measure X} {ι : Type}
    (s : Finset ι) (d : ι → ℂ) (v : ι → Lp ℂ 2 ν) :
    ⇑(∑ i ∈ s, d i • v i) =ᵐ[ν] fun x => ∑ i ∈ s, d i * v i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.coeFn_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (d i • v i) (∑ j ∈ s, d j • v j),
      Lp.coeFn_smul (d i) (v i), ih] with x ha hb hc
    rw [ha, Pi.add_apply, hb, hc, Pi.smul_apply, smul_eq_mul]

omit [StandardBorelSpace X] [Nonempty X] in
private lemma lp_represent_sum {ν : Measure X} {ι : Type}
    (s : Finset ι) (g : ι → X → ℂ)
    (hg : ∀ i ∈ s, MemLp (g i) 2 ν) :
    ∃ v : ι → Lp ℂ 2 ν, ∀ d : ι → ℂ,
      ⇑(∑ i ∈ s, d i • v i) =ᵐ[ν] fun x => ∑ i ∈ s, d i * g i x := by
  classical
  let v : ι → Lp ℂ 2 ν := fun i =>
    if hi : i ∈ s then (hg i hi).toLp (g i) else 0
  refine ⟨v, fun d => (lp_sum_ae s d v).trans ?_⟩
  have hv : ∀ᵐ x ∂ν, ∀ i : ↥s, v i x = g i x := by
    apply ae_all_iff.mpr
    intro i
    change ⇑(v i) =ᵐ[ν] g i
    simp only [v, i.property, ↓reduceDIte]
    exact (hg i i.property).coeFn_toLp
  filter_upwards [hv] with x hx
  exact Finset.sum_congr rfl fun i hi => by rw [hx ⟨i, hi⟩]

private def fiberTest (ν : Measure X) (g : ℤ → X → ℂ)
    (s : Finset ℤ) (b : ℝ) (d : ℤ → ℂ) : Prop :=
  MemLp (fun x => ∑ i ∈ s, d i * g i x) 2 ν ∧
  (∫ x, ‖∑ i ∈ s, d i * g i x‖ ^ 2 ∂ν) ≤
    b ^ 2 * ∑ i ∈ s, ‖d i‖ ^ 2

omit [StandardBorelSpace X] [Nonempty X] in
private lemma fiberTest_all (ν : Measure Y) (κ : Y → Measure X)
    (g : ℤ → X → ℂ) (s : Finset ℤ) (b : ℝ)
    (h : ∀ d : ℤ → ℂ, ∀ᵐ w ∂ν, fiberTest (κ w) g s b d) :
    ∀ᵐ w ∂ν, ∀ d : ℤ → ℂ, fiberTest (κ w) g s b d := by
  classical
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense (ℤ → ℂ)
  let _ : Countable D := hD.to_subtype
  have hD' : ∀ᵐ w ∂ν, ∀ d : D, fiberTest (κ w) g s b d :=
    ae_all_iff.mpr fun d => h d
  have hi : ∀ᵐ w ∂ν, ∀ i : ℤ,
      fiberTest (κ w) g s b (fun j => if j = i then 1 else 0) :=
    ae_all_iff.mpr fun i => h _
  filter_upwards [hD', hi] with w hw hiw
  have hg : ∀ i ∈ s, MemLp (g i) 2 (κ w) := by
    intro i his
    have ht := (hiw i).1
    simpa [ite_mul, his] using ht
  obtain ⟨v, hv⟩ := lp_represent_sum s g hg
  let C : Set (ℤ → ℂ) := {d |
    ‖∑ i ∈ s, d i • v i‖ ^ 2 ≤ b ^ 2 * ∑ i ∈ s, ‖d i‖ ^ 2}
  have he : ∀ d, fiberTest (κ w) g s b d ↔ d ∈ C := by
    intro d
    have hm := (memLp_congr_ae (hv d)).mp (Lp.memLp _)
    have hn : ‖∑ i ∈ s, d i • v i‖ ^ 2 =
        ∫ x, ‖∑ i ∈ s, d i * g i x‖ ^ 2 ∂(κ w) := by
      rw [lp_sq_identity]
      apply integral_congr_ae
      filter_upwards [hv d] with x hx
      rw [hx]
    simp only [fiberTest, C, Set.mem_ofPred_eq, hn, and_iff_right hm]
  have hc : IsClosed C := by
    unfold C
    apply isClosed_le <;> fun_prop
  have hsub : D ⊆ C := fun d hmem => (he d).mp (hw ⟨d, hmem⟩)
  intro d
  exact (he d).mpr (closure_minimal hsub hc (hd d))

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma joint_integrable {V : Type} [NormedAddCommGroup V]
    (hπ : Measurable π) {g : X → V} (hg : Integrable g μ) :
    Integrable (fun p : Y × X => g p.2)
      (μ.map (fun x => (π x, id x))) := by
  have hp : MeasurePreserving (Prod.snd : Y × X → X)
      (μ.map (fun x => (π x, id x))) μ := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd (by fun_prop :
      Measurable (fun x => (π x, id x)))]
    exact Measure.map_id
  exact memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hg).comp_measurePreserving hp)

private lemma joint_integral (hπ : Measurable π)
    (F : Y × X → ℝ)
    (hF : Integrable F (μ.map (fun x => (π x, id x)))) :
    (∫ p, F p ∂(μ.map (fun x => (π x, id x)))) =
      ∫ w, ∫ x, F (w, x) ∂(condDistrib id π μ w) ∂(μ.map π) := by
  have hid : AEMeasurable (id : X → X) μ := measurable_id.aemeasurable
  rw [← compProd_map_condDistrib hπ.aemeasurable hid] at hF ⊢
  exact Measure.integral_compProd hF

private lemma fiber_memLp (hπ : Measurable π)
    {g : X → ℂ} (hg : MemLp g 2 μ) :
    ∀ᵐ w ∂(μ.map π), MemLp g 2 (condDistrib id π μ w) := by
  have hid : AEMeasurable (id : X → X) μ := measurable_id.aemeasurable
  have hi := (joint_integrable hπ (hg.integrable (by norm_num))).condDistrib_ae_map
    hπ.aemeasurable hid
  have hs := (joint_integrable hπ (lp_sq_integrable hg)).condDistrib_ae_map
    hπ.aemeasurable hid
  filter_upwards [hi, hs] with w hw hw'
  exact (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).mpr hw'

private lemma fiber_integral (hπ : Measurable π)
    {g : X → ℝ} (hg : Integrable g μ) :
    Integrable (fun w => ∫ x, g x ∂(condDistrib id π μ w)) (μ.map π) ∧
    ∀ E : Set Y, MeasurableSet E →
      (∫ w in E, ∫ x, g x ∂(condDistrib id π μ w) ∂(μ.map π)) =
        ∫ x in π ⁻¹' E, g x ∂μ := by
  have hid : AEMeasurable (id : X → X) μ := measurable_id.aemeasurable
  have hj := joint_integrable hπ hg
  refine ⟨hj.integral_condDistrib_map hπ.aemeasurable hid, ?_⟩
  intro E hE
  let F : Y × X → ℝ :=
    (Prod.fst ⁻¹' E).indicator (fun p => g p.2)
  have hF : Integrable F (μ.map (fun x => (π x, id x))) :=
    hj.indicator (measurable_fst hE)
  calc
    _ = ∫ w, E.indicator
        (fun y => ∫ x, g x ∂(condDistrib id π μ y)) w ∂(μ.map π) :=
      (integral_indicator hE).symm
    _ = ∫ w, ∫ x, F (w, x) ∂(condDistrib id π μ w) ∂(μ.map π) := by
      apply integral_congr_ae
      filter_upwards with w
      by_cases hw : w ∈ E <;> simp [F, Set.indicator, hw]
    _ = ∫ p, F p ∂(μ.map (fun x => (π x, id x))) :=
      (joint_integral hπ F hF).symm
    _ = ∫ x, F (π x, id x) ∂μ :=
      integral_map (by fun_prop : AEMeasurable (fun x => (π x, id x)) μ)
        hF.aestronglyMeasurable
    _ = _ := by
      rw [← integral_indicator (hπ hE)]
      rfl

private lemma fiber_integral_total (hπ : Measurable π)
    {g : X → ℝ} (hg : Integrable g μ) :
    (∫ w, ∫ x, g x ∂(condDistrib id π μ w) ∂(μ.map π)) =
      ∫ x, g x ∂μ := by
  simpa using (fiber_integral hπ hg).2 Set.univ MeasurableSet.univ

private lemma ae_le_const_of_set_integral
    {ν : Measure Y} [IsFiniteMeasure ν] {v : Y → ℝ}
    (hv : Integrable v ν) (a : ℝ)
    (h : ∀ E : Set Y, MeasurableSet E →
      (∫ w in E, v w ∂ν) ≤ a * (ν E).toReal) :
    ∀ᵐ w ∂ν, v w ≤ a := by
  let vm := hv.aestronglyMeasurable.mk v
  have hm : Measurable vm := hv.aestronglyMeasurable.measurable_mk
  have he : v =ᵐ[ν] vm := hv.aestronglyMeasurable.ae_eq_mk
  let A : Set Y := {w | a < vm w}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hm
  have hi : Integrable (fun w => v w - a) (ν.restrict A) :=
    hv.integrableOn.sub (integrable_const a)
  have hn : 0 ≤ᵐ[ν.restrict A] (fun w => v w - a) := by
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae he] with w hw hw'
    change a < vm w at hw
    change 0 ≤ v w - a
    rw [hw']
    exact sub_nonneg.mpr hw.le
  have hz : (∫ w in A, v w - a ∂ν) = 0 := by
    apply le_antisymm
    · rw [integral_sub hv.integrableOn (integrable_const a), sub_nonpos,
        setIntegral_const, smul_eq_mul, mul_comm]
      exact h A hA
    · exact integral_nonneg_of_ae hn
  have heq : ∀ᵐ w ∂(ν.restrict A), v w - a = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  rw [ae_restrict_iff' hA] at heq
  filter_upwards [he, heq] with w hw hz'
  by_contra hwa
  have hmem : w ∈ A := by
    change a < vm w
    rw [← hw]
    exact lt_of_not_ge hwa
  have hh : v w - a = 0 := hz' hmem
  exact hwa (sub_eq_zero.mp hh).le

private lemma integrated_fiber_test (hπ : Measurable π)
    (g : X → ℂ) (hg : MemLp g 2 μ) (a : ℝ) :
    (∀ᵐ w ∂(μ.map π), MemLp g 2 (condDistrib id π μ w) ∧
      (∫ x, ‖g x‖ ^ 2 ∂(condDistrib id π μ w)) ≤ a) ↔
    ∀ E : Set Y, MeasurableSet E →
      (∫ x in π ⁻¹' E, ‖g x‖ ^ 2 ∂μ) ≤ a * (μ (π ⁻¹' E)).toReal := by
  obtain ⟨hi, he⟩ := fiber_integral hπ (lp_sq_integrable hg)
  constructor
  · intro h E hE
    rw [← he E hE, ← Measure.map_apply hπ hE]
    calc
      _ ≤ ∫ _w in E, a ∂(μ.map π) := by
        apply integral_mono_ae hi.integrableOn (integrable_const a)
        filter_upwards [ae_restrict_of_ae h] with w hw
        exact hw.2
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        rfl
  · intro h
    have hle := ae_le_const_of_set_integral hi a (by
      intro E hE
      rw [he E hE, Measure.map_apply hπ hE]
      exact h E hE)
    filter_upwards [fiber_memLp hπ hg, hle] with w hw hw'
    exact ⟨hw, hw'⟩

private def cutShifts (μ : Measure X) (S : X ≃ᵐ X) (A : Set X)
    (U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) : Prop :=
  ∀ (n : ℤ) (u : Lp ℂ 2 μ),
    ⇑(U n u) =ᵐ[μ] A.indicator (fun x => u (zpowMap S n x))

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma exists_cutShifts (hS : MeasurePreserving S μ μ)
    (A : Set X) (hA : MeasurableSet A) :
    ∃ U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ), cutShifts μ S A U := by
  classical
  have hex : ∀ n : ℤ, ∃ L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      ∀ u, ⇑(L u) =ᵐ[μ] A.indicator (fun x => u (zpowMap S n x)) := by
    intro n
    let Z := zpowMap S n
    have hZ : MeasurePreserving Z μ μ := zpow_preserving hS n
    let F : Lp ℂ 2 μ → Lp ℂ 2 μ := fun u =>
      (((Lp.memLp u).comp_measurePreserving hZ).indicator
        hA.nullMeasurableSet).toLp _
    have hF : ∀ u, ⇑(F u) =ᵐ[μ] A.indicator (fun x => u (Z x)) := by
      intro u
      exact (((Lp.memLp u).comp_measurePreserving hZ).indicator
        hA.nullMeasurableSet).coeFn_toLp
    let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
      { toFun := F
        map_add' := by
          intro u v
          apply Lp.ext
          filter_upwards [hF (u + v), hF u, hF v,
            Lp.coeFn_add (F u) (F v),
            hZ.quasiMeasurePreserving.ae (Lp.coeFn_add u v)]
            with x h1 h2 h3 h4 h5
          rw [h1, h4, Pi.add_apply, h2, h3]
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx, h5]
            rfl
          · simp [hx]
        map_smul' := by
          intro c u
          change F (c • u) = c • F u
          apply Lp.ext
          filter_upwards [hF (c • u), hF u, Lp.coeFn_smul c (F u),
            hZ.quasiMeasurePreserving.ae (Lp.coeFn_smul c u)]
            with x h1 h2 h3 h4
          rw [h1, h3, Pi.smul_apply, h2]
          by_cases hx : x ∈ A
          · simp only [Set.indicator_of_mem hx, h4]
            rfl
          · simp [hx] }
    have hnorm : ∀ u, ‖L u‖ ≤ 1 * ‖u‖ := by
      intro u
      rw [one_mul]
      have hs : ‖F u‖ ^ 2 ≤ ‖Lp.compMeasurePreserving Z hZ u‖ ^ 2 := by
        rw [lp_sq_identity, lp_sq_identity]
        apply integral_mono_ae (lp_sq_integrable (Lp.memLp _))
          (lp_sq_integrable (Lp.memLp _))
        filter_upwards [hF u, Lp.coeFn_compMeasurePreserving u hZ]
          with x hx hy
        rw [hx, hy]
        by_cases ha : x ∈ A
        · simp [ha]
        · simp [ha]
      rw [Lp.norm_compMeasurePreserving] at hs
      change ‖F u‖ ≤ ‖u‖
      nlinarith only [hs, norm_nonneg u]
    exact ⟨L.mkContinuous 1 hnorm, hF⟩
  choose U hU using hex
  exact ⟨U, hU⟩

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma cutShifts_sq (A : Set X) (hA : MeasurableSet A)
    (U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) (hU : cutShifts μ S A U)
    (u : Lp ℂ 2 μ) (s : Finset ℤ) (d : ℤ → ℂ) :
    ‖∑ n ∈ s, d n • U n u‖ ^ 2 =
      ∫ x in A, ‖∑ n ∈ s, d n * u (zpowMap S n x)‖ ^ 2 ∂μ := by
  classical
  have hu : ∀ᵐ x ∂μ, ∀ n : ℤ,
      U n u x = A.indicator (fun y => u (zpowMap S n y)) x :=
    ae_all_iff.mpr fun n => hU n u
  rw [lp_sq_identity, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [lp_sum_ae s d (fun n => U n u), hu] with x hx hy
  rw [hx]
  by_cases ha : x ∈ A <;> simp [hy, ha]

private lemma window_cut_iff (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) (N : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (u : Lp ℂ 2 μ) :
    u ∈ window μ S π b N ↔
      ∀ (s : Finset ℤ), (∀ n ∈ s, n.natAbs ≤ N) →
        ∀ (d : ℤ → ℂ) (E : Set Y), MeasurableSet E →
        ∀ U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
          cutShifts μ S (π ⁻¹' E) U →
          ‖∑ n ∈ s, d n • U n u‖ ≤
            b * Real.sqrt ((∑ n ∈ s, ‖d n‖ ^ 2) * (μ (π ⁻¹' E)).toReal) := by
  let g : ℤ → X → ℂ := fun n x => u (zpowMap S n x)
  have hg : ∀ n, MemLp (g n) 2 μ :=
    fun n => (Lp.memLp u).comp_measurePreserving (zpow_preserving hS n)
  have he (s : Finset ℤ) (d : ℤ → ℂ) :
      (∀ᵐ w ∂(μ.map π), fiberTest (condDistrib id π μ w) g s b d) ↔
        ∀ E : Set Y, MeasurableSet E →
        ∀ U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
          cutShifts μ S (π ⁻¹' E) U →
          ‖∑ n ∈ s, d n • U n u‖ ≤
            b * Real.sqrt ((∑ n ∈ s, ‖d n‖ ^ 2) * (μ (π ⁻¹' E)).toReal) := by
    obtain ⟨v, hv⟩ := lp_represent_sum s g (fun n _ => hg n)
    have hm := (memLp_congr_ae (hv d)).mp (Lp.memLp _)
    refine (integrated_fiber_test hπ _ hm (b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2)).trans ?_
    have hsq (E : Set Y) (hE : MeasurableSet E)
        (U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ))
        (hU : cutShifts μ S (π ⁻¹' E) U) :
        ‖∑ n ∈ s, d n • U n u‖ ≤
            b * Real.sqrt ((∑ n ∈ s, ‖d n‖ ^ 2) * (μ (π ⁻¹' E)).toReal) ↔
          (∫ x in π ⁻¹' E, ‖∑ n ∈ s, d n * g n x‖ ^ 2 ∂μ) ≤
            (b ^ 2 * ∑ n ∈ s, ‖d n‖ ^ 2) * (μ (π ⁻¹' E)).toReal := by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (Real.sqrt_nonneg _)),
        cutShifts_sq _ (hπ hE) U hU, mul_pow, Real.sq_sqrt (by positivity),
        mul_assoc]
    constructor
    · intro h E hE U hU
      exact (hsq E hE U hU).mpr (h E hE)
    · intro h E hE
      obtain ⟨U, hU⟩ := exists_cutShifts hS _ (hπ hE)
      exact (hsq E hE U hU).mp (h E hE U hU)
  constructor
  · intro hu s hs d
    apply (he s d).mp
    simp only [window, Set.mem_ofPred_eq] at hu
    filter_upwards [hu] with w hw
    exact hw s hs d
  · intro hu
    simp only [window, Set.mem_ofPred_eq]
    apply ae_all_iff.mpr
    intro s
    by_cases hs : ∀ n ∈ s, n.natAbs ≤ N
    · have ht := fiberTest_all (μ.map π) (condDistrib id π μ) g s b
        (fun d => (he s d).mpr (hu s hs d))
      filter_upwards [ht] with w hw
      exact fun _ d => hw d
    · exact Eventually.of_forall fun _ h => (hs h).elim

/-- Integrated testing operators arise by restricting finite sums of Koopman
operators to inverse images of measurable base sets. -/
private lemma window_operators
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π) (N : ℕ) :
    ∃ A : Set ((Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × ℝ),
      ∀ b : ℝ, 0 ≤ b → ∀ u : Lp ℂ 2 μ,
        u ∈ window μ S π b N ↔ ∀ p ∈ A, ‖p.1 u‖ ≤ b * |p.2| := by
  let A : Set ((Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) × ℝ) :=
    {p | ∃ s : Finset ℤ, (∀ n ∈ s, n.natAbs ≤ N) ∧
      ∃ (d : ℤ → ℂ) (E : Set Y), MeasurableSet E ∧
      ∃ U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
        cutShifts μ S (π ⁻¹' E) U ∧
        p = (∑ n ∈ s, d n • U n,
          Real.sqrt ((∑ n ∈ s, ‖d n‖ ^ 2) * (μ (π ⁻¹' E)).toReal))}
  refine ⟨A, ?_⟩
  intro b hb u
  rw [window_cut_iff hS hπ N b hb u]
  have ev (s : Finset ℤ) (d : ℤ → ℂ)
      (U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) :
      (∑ n ∈ s, d n • U n) u = ∑ n ∈ s, d n • U n u := by
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; rfl
    | @insert n s hn ih =>
      rw [Finset.sum_insert hn, Finset.sum_insert hn, ← ih]; rfl
  constructor
  · intro h p hp
    obtain ⟨s, hs, d, E, hE, U, hU, rfl⟩ := hp
    simpa only [ev, abs_of_nonneg (Real.sqrt_nonneg _)] using h s hs d E hE U hU
  · intro h s hs d E hE U hU
    have hp : (∑ n ∈ s, d n • U n,
        Real.sqrt ((∑ n ∈ s, ‖d n‖ ^ 2) * (μ (π ⁻¹' E)).toReal)) ∈ A :=
      ⟨s, hs, d, E, hE, U, hU, rfl⟩
    simpa only [ev, abs_of_nonneg (Real.sqrt_nonneg _)] using h _ hp

private lemma window_closed (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) (b : ℝ) (hb : 0 ≤ b) (N : ℕ) :
    IsClosed (window μ S π b N) := by
  obtain ⟨A, hA⟩ := window_operators hS hπ N
  have he : window μ S π b N =
      ⋂ p ∈ A, {u : Lp ℂ 2 μ | ‖p.1 u‖ ≤ b * |p.2|} := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact hA b hb u
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_le p.1.continuous.norm continuous_const

private lemma window_convex (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) (b : ℝ) (hb : 0 ≤ b) (N : ℕ) :
    Convex ℝ (window μ S π b N) := by
  obtain ⟨A, hA⟩ := window_operators hS hπ N
  intro u hu v hv a c ha hc hac
  apply (hA b hb _).mpr
  intro p hp
  have hu' := (hA b hb u).mp hu p hp
  have hv' := (hA b hb v).mp hv p hp
  let L := p.1.restrictScalars ℝ
  change ‖L (a • u + c • v)‖ ≤ _
  rw [map_add, map_smul, map_smul]
  calc
    _ ≤ ‖a • L u‖ + ‖c • L v‖ := norm_add_le _ _
    _ = a * ‖p.1 u‖ + c * ‖p.1 v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hc]
      rfl
    _ ≤ a * (b * |p.2|) + c * (b * |p.2|) :=
      add_le_add (mul_le_mul_of_nonneg_left hu' ha)
        (mul_le_mul_of_nonneg_left hv' hc)
    _ = b * |p.2| := by rw [← add_mul, hac, one_mul]

private lemma zero_mem_ball (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) (b : ℝ) (hb : 0 ≤ b) :
    (0 : Lp ℂ 2 μ) ∈ condBesselBall μ S π b := by
  apply (ball_iff_windows b hb _).mpr
  intro N
  obtain ⟨A, hA⟩ := window_operators hS hπ N
  apply (hA b hb _).mpr
  intro p hp
  rw [map_zero, norm_zero]
  exact mul_nonneg hb (abs_nonneg _)

private lemma smul_mem_ball (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) {b : ℝ} {u : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBall μ S π b) (c : ℂ) :
    c • u ∈ condBesselBall μ S π (‖c‖ * b) := by
  have hb : 0 ≤ b := hu.1
  have hcb := mul_nonneg (norm_nonneg c) hb
  apply (ball_iff_windows _ hcb _).mpr
  intro N
  obtain ⟨A, hA⟩ := window_operators hS hπ N
  apply (hA _ hcb _).mpr
  intro p hp
  have hu' := (hA b hb u).mp ((ball_iff_windows b hb u).mp hu N) p hp
  rw [map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hu' (norm_nonneg _)

/-! ## Finite word energies and spectral estimates -/

private noncomputable def clipped (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (π : X → Y) (f : Lp ℂ 2 μ) (b : ℝ) (H : ℕ) : ℝ :=
  (H : ℝ)⁻¹ * ∫ w : Y, wordClippedSum μ S π f H b w ∂(μ.map π)

private def goodProjection (H r : ℕ) (P : Y → Matrix (Fin H) (Fin H) ℂ) :
    Prop :=
  (∀ j m : Fin H, Measurable (fun w : Y => P w j m)) ∧
  ∀ w : Y, (P w).IsHermitian ∧ P w * P w = P w ∧
    (P w).trace.re ≤ (r : ℝ)

private noncomputable def missed (μ : Measure X) (S : X ≃ᵐ X)
    (π : X → Y) (f : Lp ℂ 2 μ) (H : ℕ)
    (P : Y → Matrix (Fin H) (Fin H) ℂ) : ℝ :=
  (H : ℝ)⁻¹ * ∫ x : X,
    ‖orbitWord S f H x -
      WithLp.toLp 2 ((P (π x)).mulVec (orbitWord S f H x).ofLp)‖ ^ 2 ∂μ

private noncomputable def localMass (μ : Measure X) (S : X ≃ᵐ X)
    (f : Lp ℂ 2 μ) (H : ℕ) (E : Set X) : ℝ :=
  (H : ℝ)⁻¹ * ∫ x in E, ∑ j : Fin H, ‖f (S^[j.1] x)‖ ^ 2 ∂μ

omit [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [IsProbabilityMeasure μ] in
private lemma missed_nonneg (f : Lp ℂ 2 μ) (H : ℕ)
    (P : Y → Matrix (Fin H) (Fin H) ℂ) :
    0 ≤ missed μ S π f H P := by
  unfold missed
  exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _)

private noncomputable def coordEnergy {H : ℕ} (z : Fin H → ℂ) : ℝ :=
  ∑ j : Fin H, ‖z j‖ ^ 2

private lemma coordEnergy_nonneg {H : ℕ} (z : Fin H → ℂ) :
    0 ≤ coordEnergy z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [StandardBorelSpace X] [Nonempty X] in
private lemma sum_sq_repr {ν : Measure X} {H : ℕ}
    (v : Fin H → Lp ℂ 2 ν) (F : Fin H → X → ℂ)
    (hv : ∀ i, ⇑(v i) =ᵐ[ν] F i) (c : Fin H → ℂ) :
    ‖∑ i, c i • v i‖ ^ 2 =
      ∫ x, ‖∑ i, c i * F i x‖ ^ 2 ∂ν := by
  have ha : ∀ᵐ x ∂ν, ∀ i, v i x = F i x := ae_all_iff.mpr hv
  rw [lp_sq_identity]
  apply integral_congr_ae
  filter_upwards [lp_sum_ae Finset.univ c v, ha] with x hx hx'
  simp only [hx, hx']

omit [StandardBorelSpace X] [Nonempty X] in
private lemma energy_repr {ν : Measure X} {H : ℕ}
    (v : Fin H → Lp ℂ 2 ν) (F : X → Fin H → ℂ)
    (hv : ∀ i, ⇑(v i) =ᵐ[ν] fun x => F x i) :
    Integrable (fun x => coordEnergy (F x)) ν ∧
    (∫ x, coordEnergy (F x) ∂ν) = ∑ i, ‖v i‖ ^ 2 := by
  have hi : ∀ i, Integrable (fun x => ‖F x i‖ ^ 2) ν := fun i =>
    lp_sq_integrable ((memLp_congr_ae (hv i)).mp (Lp.memLp _))
  unfold coordEnergy
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lp_sq_identity]
  apply integral_congr_ae
  filter_upwards [hv i] with x hx
  rw [hx]

omit [StandardBorelSpace X] [Nonempty X] in
private lemma energy_sub_repr {ν : Measure X} {H : ℕ}
    (v u : Fin H → Lp ℂ 2 ν) (F G : X → Fin H → ℂ)
    (hv : ∀ i, ⇑(v i) =ᵐ[ν] fun x => F x i)
    (hu : ∀ i, ⇑(u i) =ᵐ[ν] fun x => G x i) :
    Integrable (fun x => coordEnergy (F x - G x)) ν ∧
    (∫ x, coordEnergy (F x - G x) ∂ν) = ∑ i, ‖v i - u i‖ ^ 2 := by
  apply energy_repr (fun i => v i - u i) (fun x => F x - G x)
  intro i
  filter_upwards [Lp.coeFn_sub (v i) (u i), hv i, hu i] with x hx hy hz
  rw [hx, Pi.sub_apply, hy, hz]
  rfl

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma orbit_energy (hS : MeasurePreserving S μ μ)
    (f : Lp ℂ 2 μ) (H : ℕ) :
    Integrable (fun x => coordEnergy (fun j : Fin H => f (S^[j.val] x))) μ ∧
    (∫ x, coordEnergy (fun j : Fin H => f (S^[j.val] x)) ∂μ) =
      (H : ℝ) * ‖f‖ ^ 2 := by
  let v : Fin H → Lp ℂ 2 μ := fun j =>
    Lp.compMeasurePreserving _ (hS.iterate j.val) f
  have h := energy_repr v (fun x j => f (S^[j.val] x))
    (fun j => Lp.coeFn_compMeasurePreserving f (hS.iterate j.val))
  refine ⟨h.1, h.2.trans ?_⟩
  simp [v, Lp.norm_compMeasurePreserving, nsmul_eq_mul]

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma orbit_sub_energy (hS : MeasurePreserving S μ μ)
    (f u : Lp ℂ 2 μ) (H : ℕ) :
    Integrable (fun x => coordEnergy
      ((fun j : Fin H => f (S^[j.val] x)) - (fun j => u (S^[j.val] x)))) μ ∧
    (∫ x, coordEnergy
      ((fun j : Fin H => f (S^[j.val] x)) - (fun j => u (S^[j.val] x))) ∂μ) =
      (H : ℝ) * ‖f - u‖ ^ 2 := by
  let v : Fin H → Lp ℂ 2 μ := fun j =>
    Lp.compMeasurePreserving _ (hS.iterate j.val) f
  let z : Fin H → Lp ℂ 2 μ := fun j =>
    Lp.compMeasurePreserving _ (hS.iterate j.val) u
  have h := energy_sub_repr v z
    (fun x j => f (S^[j.val] x)) (fun x j => u (S^[j.val] x))
    (fun j => Lp.coeFn_compMeasurePreserving f (hS.iterate j.val))
    (fun j => Lp.coeFn_compMeasurePreserving u (hS.iterate j.val))
  refine ⟨h.1, h.2.trans ?_⟩
  have he (j : Fin H) : ‖v j - z j‖ = ‖f - u‖ := by
    unfold v z
    rw [← map_sub, Lp.norm_compMeasurePreserving]
  simp [he, nsmul_eq_mul]

private lemma fiber_representatives (hπ : Measurable π) {H : ℕ}
    (F : Fin H → X → ℂ) (hF : ∀ i, MemLp (F i) 2 μ) :
    ∀ᵐ w ∂(μ.map π), ∃ v : Fin H → Lp ℂ 2 (condDistrib id π μ w),
      ∀ i, ⇑(v i) =ᵐ[condDistrib id π μ w] F i := by
  have hi : ∀ᵐ w ∂(μ.map π), ∀ i, MemLp (F i) 2 (condDistrib id π μ w) :=
    ae_all_iff.mpr fun i => fiber_memLp hπ (hF i)
  filter_upwards [hi] with w hw
  exact ⟨fun i => (hw i).toLp (F i), fun i => (hw i).coeFn_toLp⟩

private lemma fiber_gram {H : ℕ} (f : Lp ℂ 2 μ) (w : Y)
    (v : Fin H → Lp ℂ 2 (condDistrib id π μ w))
    (hv : ∀ j, ⇑(v j) =ᵐ[condDistrib id π μ w] fun x => f (S^[j.val] x))
    (i j : Fin H) :
    ⟪v i, v j⟫_ℂ = wordGramMatrix μ S π f H w i j := by
  rw [L2.inner_def]
  change (∫ x, ⟪v i x, v j x⟫_ℂ ∂(condDistrib id π μ w)) =
    ∫ x, starRingEnd ℂ (f (S^[i.val] x)) * f (S^[j.val] x)
      ∂(condDistrib id π μ w)
  apply integral_congr_ae
  filter_upwards [hv i, hv j] with x hx hy
  rw [hx, hy]
  exact mul_comm _ _

private lemma ball_word_test {b : ℝ} {u : Lp ℂ 2 μ}
    (hu : u ∈ condBesselBall μ S π b) (H : ℕ) :
    ∀ᵐ w ∂(μ.map π), ∀ c : Fin H → ℂ,
      (∫ x, ‖∑ j, c j * u (S^[j.val] x)‖ ^ 2 ∂(condDistrib id π μ w)) ≤
        b ^ 2 * ∑ j, ‖c j‖ ^ 2 := by
  classical
  let e : Fin H ↪ ℤ :=
    ⟨fun j => (j.val : ℤ), fun i j h => Fin.ext (Int.ofNat.inj h)⟩
  filter_upwards [hu.2.2] with w hw
  intro c
  let d : ℤ → ℂ := fun n =>
    if h : n.toNat < H then c ⟨n.toNat, h⟩ else 0
  have hd (j : Fin H) : d (e j) = c j := by
    change (if h : ((j.val : ℤ).toNat) < H then c ⟨(j.val : ℤ).toNat, h⟩ else 0) = c j
    simp [j.isLt]
  have he (j : Fin H) : ⇑(zpowMap S (e j)) = S^[j.val] :=
    zpow_nat_fun S j.val
  have ht := (hw (Finset.univ.map e) d).2
  simpa only [Finset.sum_map, hd, he] using ht

private lemma sq_re_inner {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (v : V) :
    ‖v‖ ^ 2 = (⟪v, v⟫_ℂ).re := by
  have h := norm_sub_sq (𝕜 := ℂ) v v
  rw [sub_self, norm_zero] at h
  change ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ
  linarith

private lemma mixed_inner {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {H : ℕ} (v : Fin H → V)
    (c d : Fin H → ℂ) :
    ⟪∑ i, c i • v i, ∑ j, d j • v j⟫_ℂ =
      ∑ i, starRingEnd ℂ (c i) * ∑ j, ⟪v i, v j⟫_ℂ * d j := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, mul_comm]

private lemma unitary_parseval {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {H : ℕ}
    (U : Matrix (Fin H) (Fin H) ℂ) (hU : U * U.conjTranspose = 1)
    (v : Fin H → V) :
    (∑ k, ‖∑ i, U i k • v i‖ ^ 2) = ∑ i, ‖v i‖ ^ 2 := by
  have hu (i j : Fin H) :
      (∑ k, starRingEnd ℂ (U i k) * U j k) =
        if j = i then (1 : ℂ) else 0 := by
    calc
      _ = (U * U.conjTranspose) j i := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = _ := by rw [hU, Matrix.one_apply]
  have he :
      (∑ k, ⟪∑ i, U i k • v i, ∑ i, U i k • v i⟫_ℂ) =
        ∑ i, ⟪v i, v i⟫_ℂ := by
    simp_rw [mixed_inner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, (∑ k, starRingEnd ℂ (U i k) * U j k) * ⟪v i, v j⟫_ℂ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      _ = _ := by simp [hu, ite_mul]
  have hr := congrArg Complex.re he
  simpa only [Complex.re_sum, ← sq_re_inner] using hr

private lemma unitary_column_sq {H : ℕ}
    (U : Matrix (Fin H) (Fin H) ℂ) (hU : U.conjTranspose * U = 1)
    (k : Fin H) : (∑ i, ‖U i k‖ ^ 2) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  calc
    _ = (U.conjTranspose * U) k k := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((‖U i k‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (U i k) * U i k
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = 1 := by simp [hU]

private lemma eigen_column_sq {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {H : ℕ}
    {G : Matrix (Fin H) (Fin H) ℂ} (hG : G.IsHermitian)
    (v : Fin H → V) (hv : ∀ i j, ⟪v i, v j⟫_ℂ = G i j)
    (k : Fin H) :
    ‖∑ i, hG.eigenvectorUnitary.val i k • v i‖ ^ 2 = hG.eigenvalues k := by
  let U := hG.eigenvectorUnitary.val
  let c : Fin H → ℂ := fun i => U i k
  have hc : c = ⇑(hG.eigenvectorBasis k) := by
    funext i
    rfl
  have he : G.mulVec c = (hG.eigenvalues k : ℂ) • c := by
    rw [hc, hG.mulVec_eigenvectorBasis,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have hu : U.conjTranspose * U = 1 := hG.eigenvectorUnitary.property.1
  have hn : (∑ i, starRingEnd ℂ (c i) * c i) = 1 := by
    change (U.conjTranspose * U) k k = 1
    simp [hu]
  have hm : ⟪∑ i, c i • v i, ∑ i, c i • v i⟫_ℂ =
      (hG.eigenvalues k : ℂ) := by
    rw [mixed_inner]
    simp_rw [hv]
    change (∑ i, starRingEnd ℂ (c i) * G.mulVec c i) = _
    rw [he]
    calc
      _ = (hG.eigenvalues k : ℂ) * ∑ i, starRingEnd ℂ (c i) * c i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := by rw [hn, mul_one]
  change ‖∑ i, c i • v i‖ ^ 2 = _
  rw [sq_re_inner, hm, Complex.ofReal_re]

private lemma gram_clipped_le {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {H : ℕ}
    {G : Matrix (Fin H) (Fin H) ℂ} (hG : G.IsHermitian)
    (v u : Fin H → V) (hv : ∀ i j, ⟪v i, v j⟫_ℂ = G i j)
    (b : ℝ) (hb : 0 ≤ b)
    (hu : ∀ c : Fin H → ℂ, ‖∑ i, c i • u i‖ ^ 2 ≤ b ^ 2 * ∑ i, ‖c i‖ ^ 2) :
    (∑ k, (max 0 (Real.sqrt (max 0 (hG.eigenvalues k)) - b)) ^ 2) ≤
      ∑ i, ‖v i - u i‖ ^ 2 := by
  let U := hG.eigenvectorUnitary.val
  have hr : U * U.conjTranspose = 1 := hG.eigenvectorUnitary.property.2
  have hl : U.conjTranspose * U = 1 := hG.eigenvectorUnitary.property.1
  rw [← unitary_parseval U hr (fun i => v i - u i)]
  refine Finset.sum_le_sum fun k _ => ?_
  let a := ∑ i, U i k • v i
  let d := ∑ i, U i k • u i
  have ha : ‖a‖ ^ 2 = hG.eigenvalues k := eigen_column_sq hG v hv k
  have hd : ‖d‖ ≤ b := by
    have h := hu (fun i => U i k)
    rw [unitary_column_sq U hl k, mul_one] at h
    exact (sq_le_sq₀ (norm_nonneg d) hb).mp h
  have hs : Real.sqrt (max 0 (hG.eigenvalues k)) = ‖a‖ := by
    rw [← ha, max_eq_right (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have he : (∑ i, U i k • (v i - u i)) = a - d := by
    simp only [smul_sub, Finset.sum_sub_distrib, a, d]
  rw [hs, he]
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le (norm_nonneg _)
  have ht := norm_add_le (a - d) d
  rw [sub_add_cancel] at ht
  linarith

/-- The fiberwise best approximation inequality, integrated over the base. -/
private lemma clipped_le_dist_sq
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b)
    (H : ℕ) (hH : 0 < H) (u : Lp ℂ 2 μ)
    (hu : u ∈ condBesselBall μ S π b) :
    clipped μ S π f b H ≤ ‖f - u‖ ^ 2 := by
  let F : X → Fin H → ℂ := fun x i => f (S^[i.val] x)
  let G : X → Fin H → ℂ := fun x i => u (S^[i.val] x)
  let D : X → ℝ := fun x => coordEnergy (F x - G x)
  have hD : Integrable D μ := (orbit_sub_energy hS f u H).1
  have htotal : (∫ x, D x ∂μ) = (H : ℝ) * ‖f - u‖ ^ 2 :=
    (orbit_sub_energy hS f u H).2
  have hf : ∀ i : Fin H, MemLp (fun x => F x i) 2 μ :=
    fun i => (Lp.memLp f).comp_measurePreserving (hS.iterate i.val)
  have hg : ∀ i : Fin H, MemLp (fun x => G x i) 2 μ :=
    fun i => (Lp.memLp u).comp_measurePreserving (hS.iterate i.val)
  have hle : ∀ᵐ w ∂(μ.map π), wordClippedSum μ S π f H b w ≤
      ∫ x, D x ∂(condDistrib id π μ w) := by
    filter_upwards [fiber_representatives hπ _ hf, fiber_representatives hπ _ hg,
      ball_word_test hu H] with w hw hz ht
    obtain ⟨v, hv⟩ := hw
    obtain ⟨z, hz'⟩ := hz
    have hc : ∀ c : Fin H → ℂ,
        ‖∑ i, c i • z i‖ ^ 2 ≤ b ^ 2 * ∑ i, ‖c i‖ ^ 2 := by
      intro c
      rw [sum_sq_repr z (fun i x => G x i) hz' c]
      exact ht c
    have he : (∫ x, D x ∂(condDistrib id π μ w)) =
        ∑ i, ‖v i - z i‖ ^ 2 :=
      (energy_sub_repr v z F G hv hz').2
    rw [he]
    exact gram_clipped_le (wordGramMatrix_isHermitian μ S π f H w)
      v z (fiber_gram f w v hv) b hb hc
  unfold clipped
  by_cases hi : Integrable (wordClippedSum μ S π f H b) (μ.map π)
  · calc
      _ ≤ (H : ℝ)⁻¹ * ∫ w, ∫ x, D x ∂(condDistrib id π μ w) ∂(μ.map π) :=
        mul_le_mul_of_nonneg_left
          (integral_mono_ae hi (fiber_integral hπ hD).1 hle) (by positivity)
      _ = ‖f - u‖ ^ 2 := by
        rw [fiber_integral_total hπ hD, htotal,
          inv_mul_cancel_left₀ (by positivity : (H : ℝ) ≠ 0)]
  · rw [integral_undef hi, mul_zero]
    exact sq_nonneg _

private noncomputable def slideCoeff (s : Finset ℤ) (d : ℤ → ℂ)
    (m : ℤ) {H : ℕ} (j : Fin H) : ℂ :=
  if (j.val : ℤ) - m ∈ s then d ((j.val : ℤ) - m) else 0

private lemma slideCoeff_sq (s : Finset ℤ) (d : ℤ → ℂ)
    (m : ℤ) (H : ℕ) :
    (∑ j : Fin H, ‖slideCoeff s d m j‖ ^ 2) ≤ ∑ n ∈ s, ‖d n‖ ^ 2 := by
  classical
  calc
    _ = ∑ j : Fin H, ∑ n ∈ s,
        if (j.val : ℤ) - m = n then ‖d n‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : (j.val : ℤ) - m ∈ s <;> simp [slideCoeff, h]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases h : ∃ j : Fin H, (j.val : ℤ) - m = n
      · obtain ⟨j, hj⟩ := h
        rw [Finset.sum_eq_single j]
        · simp [hj]
        · intro i _ hij
          have : (i.val : ℤ) - m ≠ n := fun hi => hij (Fin.ext (by omega))
          simp [this]
        · simp
      · rw [Finset.sum_eq_zero]
        · exact sq_nonneg _
        · intro j _
          have : (j.val : ℤ) - m ≠ n := fun hj => h ⟨j, hj⟩
          simp [this]

private lemma slide_sum {V : Type} [AddCommMonoid V] [Module ℂ V]
    (H N : ℕ) (s : Finset ℤ) (hs : ∀ n ∈ s, n.natAbs ≤ N)
    (d : ℤ → ℂ) (a : ℤ → Fin H → V) :
    (∑ n ∈ s, ∑ j : Fin H, d n • a n j) =
      ∑ m ∈ Finset.Ico (-(N : ℤ)) ((H : ℤ) + N),
        ∑ j : Fin H, slideCoeff s d m j • a ((j.val : ℤ) - m) j := by
  classical
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ n ∈ s, ∑ m ∈ Finset.Ico (-(N : ℤ)) ((H : ℤ) + N),
        if (j.val : ℤ) - m = n then d n • a n j else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_eq_single ((j.val : ℤ) - n)]
      · simp
      · intro m _ hm
        have : (j.val : ℤ) - m ≠ n := by omega
        simp [this]
      · intro hm
        have h1 := hs n hn
        have h2 := j.isLt
        exact (hm (Finset.mem_Ico.mpr (by constructor <;> omega))).elim
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : (j.val : ℤ) - m ∈ s <;> simp [slideCoeff, h]

private lemma average_sq_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : ℕ) (hH : 0 < H) (f : V) (v : Fin H → V) (a : ℝ)
    (ha : (∑ j : Fin H, ‖f - v j‖ ^ 2) ≤ (H : ℝ) * a) :
    ‖f - (H : ℝ)⁻¹ • ∑ j : Fin H, v j‖ ^ 2 ≤ a := by
  have hH' : (H : ℝ) ≠ 0 := by positivity
  have he : f - (H : ℝ)⁻¹ • ∑ j : Fin H, v j =
      (H : ℝ)⁻¹ • ∑ j : Fin H, (f - v j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
      inv_mul_cancel₀ hH', one_smul]
  have hcs : (∑ j : Fin H, ‖f - v j‖) ^ 2 ≤
      (H : ℝ) * ∑ j : Fin H, ‖f - v j‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset (Fin H)) (fun _ => (1 : ℝ)) (fun j => ‖f - v j‖)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow]
  calc
    _ ≤ ((H : ℝ)⁻¹) ^ 2 * (∑ j : Fin H, ‖f - v j‖) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (sq_nonneg _)
    _ ≤ ((H : ℝ)⁻¹) ^ 2 * ((H : ℝ) * ((H : ℝ) * a)) :=
      mul_le_mul_of_nonneg_left
        (hcs.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))) (sq_nonneg _)
    _ = a := by field_simp

private lemma hermitian_cfc_apply {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (φ : ℝ → ℝ) :
    hG.cfc φ = hG.eigenvectorUnitary.val *
      Matrix.diagonal (fun ℓ => (φ (hG.eigenvalues ℓ) : ℂ)) *
      hG.eigenvectorUnitary.val.conjTranspose := by
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def,
    Matrix.star_eq_conjTranspose]

private lemma hermitian_cfc_isHermitian {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (φ : ℝ → ℝ) :
    (hG.cfc φ).IsHermitian := by
  rw [Matrix.IsHermitian, hermitian_cfc_apply, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 1
  ext i j
  simp

private lemma hermitian_cfc_mul {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (φ ψ : ℝ → ℝ) :
    hG.cfc φ * hG.cfc ψ = hG.cfc (fun x => φ x * ψ x) := by
  rw [hermitian_cfc_apply, hermitian_cfc_apply, hermitian_cfc_apply]
  have hl : hG.eigenvectorUnitary.val.conjTranspose * hG.eigenvectorUnitary.val = 1 :=
    hG.eigenvectorUnitary.property.1
  calc
    _ = hG.eigenvectorUnitary.val *
        (Matrix.diagonal (fun ℓ => (φ (hG.eigenvalues ℓ) : ℂ)) *
          ((hG.eigenvectorUnitary.val.conjTranspose * hG.eigenvectorUnitary.val) *
            Matrix.diagonal (fun ℓ => (ψ (hG.eigenvalues ℓ) : ℂ)))) *
        hG.eigenvectorUnitary.val.conjTranspose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hl, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      simp [Complex.ofReal_mul]

private lemma hermitian_cfc_sub {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (φ ψ : ℝ → ℝ) :
    hG.cfc φ - hG.cfc ψ = hG.cfc (fun x => φ x - ψ x) := by
  rw [hermitian_cfc_apply, hermitian_cfc_apply, hermitian_cfc_apply,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h, Complex.ofReal_sub]

private lemma hermitian_cfc_add {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (φ ψ : ℝ → ℝ) :
    hG.cfc φ + hG.cfc ψ = hG.cfc (fun x => φ x + ψ x) := by
  rw [hermitian_cfc_apply, hermitian_cfc_apply, hermitian_cfc_apply,
    ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h, Complex.ofReal_add]

private lemma hermitian_cfc_zero {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) :
    hG.cfc (fun _ => 0) = 0 := by
  rw [hermitian_cfc_apply]
  have hz : Matrix.diagonal (fun _ : Fin H => (0 : ℂ)) = 0 := Matrix.diagonal_zero
  simp [hz]

private lemma hermitian_cfc_one {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) :
    hG.cfc (fun _ => 1) = 1 := by
  rw [hermitian_cfc_apply]
  have h1 : Matrix.diagonal (fun _ : Fin H => ((1 : ℝ) : ℂ)) = 1 := by
    simp
  rw [h1, Matrix.mul_one]
  exact hG.eigenvectorUnitary.property.2

private lemma hermitian_cfc_smul {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (c : ℝ) (φ : ℝ → ℝ) :
    (c : ℂ) • hG.cfc φ = hG.cfc (fun x => c * φ x) := by
  rw [hermitian_cfc_apply, hermitian_cfc_apply, ← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases h : i = j <;> simp [h, Complex.ofReal_mul]

private lemma hermitian_cfc_id {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) :
    hG.cfc id = G := by
  conv_rhs => rw [hG.spectral_theorem]
  rw [hermitian_cfc_apply]
  rfl

private lemma hermitian_cfc_pow {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (k : ℕ) :
    hG.cfc (fun x => x ^ k) = G ^ k := by
  induction k with
  | zero =>
    simpa [pow_zero] using hermitian_cfc_one hG
  | succ k ih =>
    have hfun : (fun x : ℝ => x ^ (k + 1)) = (fun x : ℝ => x ^ k * id x) := by
      ext x
      simp [pow_succ]
    rw [hfun, ← hermitian_cfc_mul, ih, hermitian_cfc_id, pow_succ]

private lemma hermitian_cfc_sum {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) {ι : Type} (s : Finset ι) (φ : ι → ℝ → ℝ) :
    (∑ k ∈ s, hG.cfc (φ k)) = hG.cfc (fun x => ∑ k ∈ s, φ k x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hermitian_cfc_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, hermitian_cfc_add]
    congr 1
    ext x
    rw [Finset.sum_insert ha]

private lemma hermitian_cfc_poly {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (p : Polynomial ℝ) :
    hG.cfc (fun x => p.eval x) =
      ∑ k ∈ p.support, ((p.coeff k : ℝ) : ℂ) • G ^ k := by
  have heval : (fun x : ℝ => p.eval x) =
      (fun x : ℝ => ∑ k ∈ p.support, p.coeff k * x ^ k) := by
    ext x
    rw [Polynomial.eval_eq_sum]
    rfl
  rw [heval, ← hermitian_cfc_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hermitian_cfc_smul, hermitian_cfc_pow]

private lemma hermitian_cfc_trace {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (φ : ℝ → ℝ) :
    (hG.cfc φ).trace = ∑ ℓ : Fin H, (φ (hG.eigenvalues ℓ) : ℂ) := by
  have hl : hG.eigenvectorUnitary.val.conjTranspose * hG.eigenvectorUnitary.val = 1 :=
    hG.eigenvectorUnitary.property.1
  rw [hermitian_cfc_apply, Matrix.trace_mul_cycle, hl, Matrix.one_mul, Matrix.trace_diagonal]

private lemma hermitian_cfc_frobenius {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (φ : ℝ → ℝ) :
    (∑ i : Fin H, ∑ j : Fin H, ‖hG.cfc φ i j‖ ^ 2) =
      ∑ ℓ : Fin H, (φ (hG.eigenvalues ℓ)) ^ 2 := by
  let M := hG.cfc φ
  have hM : M.IsHermitian := hermitian_cfc_isHermitian hG φ
  have hc : ((∑ i : Fin H, ∑ j : Fin H, ‖M i j‖ ^ 2 : ℝ) : ℂ) =
      (M * M.conjTranspose).trace := by
    rw [Complex.ofReal_sum]
    change (∑ i : Fin H, ((∑ j : Fin H, ‖M i j‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i : Fin H, (M * M.conjTranspose) i i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((‖M i j‖ ^ 2 : ℝ) : ℂ) = M i j * starRingEnd ℂ (M i j)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have htr : (M * M.conjTranspose).trace =
      ∑ ℓ : Fin H, ((φ (hG.eigenvalues ℓ) ^ 2 : ℝ) : ℂ) := by
    rw [show M.conjTranspose = M from hM, hermitian_cfc_mul, hermitian_cfc_trace]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp [sq]
  have hre := congrArg Complex.re (hc.trans htr)
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  exact hre.trans (Finset.sum_congr rfl fun ℓ _ => Complex.ofReal_re _)

private lemma hermitian_cfc_entry_sq_le {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (φ : ℝ → ℝ) (i j : Fin H) :
    ‖hG.cfc φ i j‖ ^ 2 ≤ ∑ ℓ : Fin H, (φ (hG.eigenvalues ℓ)) ^ 2 := by
  have hbound : ∀ (a : Fin H → Fin H → ℝ), (∀ x y, 0 ≤ a x y) →
      a i j ≤ ∑ x : Fin H, ∑ y : Fin H, a x y := by
    intro a ha
    have h1 : a i j ≤ ∑ y : Fin H, a i y :=
      Finset.single_le_sum (fun y _ => ha i y) (Finset.mem_univ j)
    have h2 : (∑ y : Fin H, a i y) ≤ ∑ x : Fin H, ∑ y : Fin H, a x y :=
      Finset.single_le_sum (f := fun x => ∑ y : Fin H, a x y)
        (fun x _ => Finset.sum_nonneg fun y _ => ha x y) (Finset.mem_univ i)
    exact h1.trans h2
  exact (hbound (fun x y => ‖hG.cfc φ x y‖ ^ 2) (fun _ _ => sq_nonneg _)).trans_eq
    (hermitian_cfc_frobenius hG φ)

private lemma hermitian_eigenvalues_sq_le {H : ℕ} {G : Matrix (Fin H) (Fin H) ℂ}
    (hG : G.IsHermitian) (ℓ : Fin H) :
    (hG.eigenvalues ℓ) ^ 2 ≤ ∑ i : Fin H, ∑ j : Fin H, ‖G i j‖ ^ 2 := by
  have hf := hermitian_cfc_frobenius hG id
  have h1 : ∀ i j : Fin H, hG.cfc id i j = G i j :=
    fun i j => congrFun (congrFun (hermitian_cfc_id hG) i) j
  simp_rw [h1] at hf
  exact (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ ℓ)).trans_eq hf.symm

private lemma measurable_matrix_pow {Ω : Type} [MeasurableSpace Ω] {H : ℕ}
    (G : Ω → Matrix (Fin H) (Fin H) ℂ)
    (hGm : ∀ i j, Measurable (fun w => G w i j)) (k : ℕ) :
    ∀ i j, Measurable (fun w => (G w ^ k) i j) := by
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero]
    exact measurable_const
  | succ k ih =>
    intro i j
    have heq : (fun w => (G w ^ (k + 1)) i j) =
        (fun w => ∑ m : Fin H, (G w ^ k) i m * G w m j) := by
      ext w
      rw [pow_succ, Matrix.mul_apply]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun m _ =>
      (ih i m).mul (hGm m j)

private lemma measurable_hermitian_cfc {Ω : Type} [MeasurableSpace Ω] {H : ℕ}
    (G : Ω → Matrix (Fin H) (Fin H) ℂ)
    (hGm : ∀ i j, Measurable (fun w => G w i j))
    (hG : ∀ w, (G w).IsHermitian)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∀ i j, Measurable (fun w => (hG w).cfc φ i j) := by
  have hex : ∀ n : ℕ, ∃ p : Polynomial ℝ,
      ∀ x ∈ Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1),
        |p.eval x - φ x| < 1 / ((n : ℝ) + 1) := fun n =>
    exists_polynomial_near_of_continuousOn (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      φ hφ.continuousOn (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp using hex
  intro i j
  refine measurable_of_tendsto_metrizable
    (f := fun n w => (hG w).cfc (fun x => (p n).eval x) i j)
    (fun n => ?_) (tendsto_pi_nhds.mpr fun w => ?_)
  · have heq : (fun w => (hG w).cfc (fun x => (p n).eval x) i j) =
        (fun w => ∑ k ∈ (p n).support,
          (((p n).coeff k : ℝ) : ℂ) * (G w ^ k) i j) := by
      ext w
      rw [hermitian_cfc_poly (hG w) (p n), Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Matrix.smul_apply]
    rw [heq]
    exact Finset.measurable_sum _ fun k _ =>
      measurable_const.mul (measurable_matrix_pow G hGm k i j)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let R : ℝ := ∑ a : Fin H, ∑ c : Fin H, ‖G w a c‖ ^ 2
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (R + 1)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Real.sqrt (H : ℝ) / ε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : R + 1 < (n : ℝ) + 1 := by
      have : (N₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left _ _) hn)
      linarith
    have hdiff : dist ((hG w).cfc (fun x => (p n).eval x) i j)
        ((hG w).cfc φ i j) ^ 2 ≤ (H : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2 := by
      rw [dist_eq_norm]
      change ‖((hG w).cfc (fun x => (p n).eval x) - (hG w).cfc φ) i j‖ ^ 2 ≤ _
      rw [hermitian_cfc_sub]
      refine (hermitian_cfc_entry_sq_le (hG w) _ i j).trans ?_
      calc
        ∑ ℓ : Fin H, ((p n).eval ((hG w).eigenvalues ℓ) -
            φ ((hG w).eigenvalues ℓ)) ^ 2
          ≤ ∑ _ℓ : Fin H, (1 / ((n : ℝ) + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            have hsq : ((hG w).eigenvalues ℓ) ^ 2 ≤ R :=
              hermitian_eigenvalues_sq_le (hG w) ℓ
            have habs : |(hG w).eigenvalues ℓ| ≤ R + 1 := by
              have h1 : |(hG w).eigenvalues ℓ| ^ 2 ≤ R := by
                simpa [sq_abs] using hsq
              nlinarith [sq_nonneg (|(hG w).eigenvalues ℓ| - 1)]
            have hmem : (hG w).eigenvalues ℓ ∈
                Set.Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
              rw [Set.mem_Icc]
              have := abs_le.mp habs
              constructor <;> linarith
            have hlt := hp n ((hG w).eigenvalues ℓ) hmem
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
        _ = (H : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2 := by
            simp [nsmul_eq_mul]
    have hdist : dist ((hG w).cfc (fun x => (p n).eval x) i j)
        ((hG w).cfc φ i j) ≤ Real.sqrt (H : ℝ) / ((n : ℝ) + 1) := by
      have hnonneg : 0 ≤ Real.sqrt (H : ℝ) / ((n : ℝ) + 1) := by positivity
      rw [← sq_le_sq₀ dist_nonneg hnonneg, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg H)]
      simpa [div_eq_mul_inv, one_div] using hdiff
    have hn2 : Real.sqrt (H : ℝ) / ((n : ℝ) + 1) < ε := by
      have : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      have hlt : Real.sqrt (H : ℝ) / ε < (n : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        (by
          have := (div_lt_iff₀ hε).mp hlt
          linarith)
    exact lt_of_le_of_lt hdist hn2

private lemma measurable_wordGramMatrix (f : Lp ℂ 2 μ) (H : ℕ) :
    ∀ i j : Fin H, Measurable (fun w => wordGramMatrix μ S π f H w i j) := by
  intro i j
  have hfi : StronglyMeasurable (fun x => starRingEnd ℂ (f (S^[i.1] x))) :=
    (Continuous.comp_stronglyMeasurable Complex.conjCLE.continuous
      ((Lp.stronglyMeasurable f).comp_measurable (S.measurable.iterate i.1)))
  have hfj : StronglyMeasurable (fun x => f (S^[j.1] x)) :=
    (Lp.stronglyMeasurable f).comp_measurable (S.measurable.iterate j.1)
  exact (StronglyMeasurable.integral_kernel (κ := condDistrib id π μ)
    (hfi.mul hfj)).measurable

private lemma conj_mulVec_dot {H : ℕ} (A : Matrix (Fin H) (Fin H) ℂ)
    (x y : Fin H → ℂ) :
    (∑ m : Fin H, starRingEnd ℂ (A.mulVec x m) * y m) =
      ∑ i : Fin H, starRingEnd ℂ (x i) * (A.conjTranspose.mulVec y i) := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
  change starRingEnd ℂ (A m i) * starRingEnd ℂ (x i) * y m =
    starRingEnd ℂ (x i) * (starRingEnd ℂ (A m i) * y m)
  ring

private lemma gram_cfc_col_sum {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {H : ℕ}
    {G : Matrix (Fin H) (Fin H) ℂ} (hG : G.IsHermitian)
    (v : Fin H → V) (hv : ∀ i j, ⟪v i, v j⟫_ℂ = G i j) (φ : ℝ → ℝ) :
    (∑ j : Fin H, ‖∑ m : Fin H, hG.cfc φ m j • v m‖ ^ 2) =
      ∑ ℓ : Fin H, (φ (hG.eigenvalues ℓ)) ^ 2 * hG.eigenvalues ℓ := by
  let M := hG.cfc φ
  have hM : M.IsHermitian := hermitian_cfc_isHermitian hG φ
  have hterm (j : Fin H) :
      ⟪∑ m : Fin H, M m j • v m, ∑ n : Fin H, M n j • v n⟫_ℂ =
        (M * G * M) j j := by
    rw [mixed_inner]
    simp_rw [hv]
    calc
      _ = ∑ m : Fin H, M.conjTranspose j m * (G * M) m j := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Matrix.mul_apply]
        rfl
      _ = (M.conjTranspose * (G * M)) j j := Matrix.mul_apply.symm
      _ = (M * G * M) j j := by
        rw [show M.conjTranspose = M from hM, Matrix.mul_assoc]
  have hsum : (∑ j : Fin H, ⟪∑ m : Fin H, M m j • v m, ∑ n : Fin H, M n j • v n⟫_ℂ) =
      ∑ ℓ : Fin H, ((φ (hG.eigenvalues ℓ) ^ 2 * hG.eigenvalues ℓ : ℝ) : ℂ) := by
    simp_rw [hterm]
    change (M * G * M).trace = _
    have hMGM : M * G * M = hG.cfc (fun x => φ x ^ 2 * x) := by
      calc
        M * G * M = hG.cfc φ * hG.cfc id * hG.cfc φ := by rw [hermitian_cfc_id]
        _ = hG.cfc (fun x => φ x * id x * φ x) := by rw [hermitian_cfc_mul, hermitian_cfc_mul]
        _ = hG.cfc (fun x => φ x ^ 2 * x) := by
          congr 1; ext x; simp only [id]; ring
    rw [hMGM, hermitian_cfc_trace]
  have hre := congrArg Complex.re hsum
  rw [Complex.re_sum, Complex.re_sum] at hre
  simpa only [← sq_re_inner, Complex.ofReal_re] using hre

private lemma gram_cfc_quad_le {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {H : ℕ}
    {G : Matrix (Fin H) (Fin H) ℂ} (hG : G.IsHermitian)
    (v : Fin H → V) (hv : ∀ i j, ⟪v i, v j⟫_ℂ = G i j)
    (φ : ℝ → ℝ) (b : ℝ)
    (hφ : ∀ ℓ : Fin H, (φ (hG.eigenvalues ℓ)) ^ 2 * hG.eigenvalues ℓ ≤ b ^ 2)
    (c : Fin H → ℂ) :
    ‖∑ m : Fin H, ((hG.cfc φ).mulVec c m) • v m‖ ^ 2 ≤
      b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2 := by
  let M := hG.cfc φ
  have hM : M.IsHermitian := hermitian_cfc_isHermitian hG φ
  let U := hG.eigenvectorUnitary.val
  let y : Fin H → ℂ := U.conjTranspose.mulVec c
  have hU_r : U * U.conjTranspose = 1 := hG.eigenvectorUnitary.property.2
  have hy_norm : (∑ ℓ : Fin H, ‖y ℓ‖ ^ 2) = ∑ j : Fin H, ‖c j‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    have h1 : (∑ ℓ : Fin H, ((‖y ℓ‖ ^ 2 : ℝ) : ℂ)) =
        ∑ ℓ : Fin H, starRingEnd ℂ (y ℓ) * y ℓ := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (∑ j : Fin H, ((‖c j‖ ^ 2 : ℝ) : ℂ)) =
        ∑ j : Fin H, starRingEnd ℂ (c j) * c j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2]
    calc
      ∑ ℓ : Fin H, starRingEnd ℂ (y ℓ) * y ℓ
        = ∑ i : Fin H, starRingEnd ℂ (c i) * (U.conjTranspose.conjTranspose.mulVec y i) :=
          conj_mulVec_dot U.conjTranspose c y
      _ = ∑ i : Fin H, starRingEnd ℂ (c i) * ((U * U.conjTranspose).mulVec c i) := by
          simp only [Matrix.conjTranspose_conjTranspose, y, Matrix.mulVec_mulVec]
      _ = ∑ i : Fin H, starRingEnd ℂ (c i) * c i := by rw [hU_r, Matrix.one_mulVec]
  have hMGM : M * G * M = hG.cfc (fun x => φ x ^ 2 * x) := by
    calc
      M * G * M = hG.cfc φ * hG.cfc id * hG.cfc φ := by rw [hermitian_cfc_id]
      _ = hG.cfc (fun x => φ x * id x * φ x) := by rw [hermitian_cfc_mul, hermitian_cfc_mul]
      _ = hG.cfc (fun x => φ x ^ 2 * x) := by
        congr 1; ext x; simp only [id]; ring
  have hinner : ⟪∑ m : Fin H, (M.mulVec c m) • v m,
      ∑ n : Fin H, (M.mulVec c n) • v n⟫_ℂ =
      ∑ ℓ : Fin H, ((φ (hG.eigenvalues ℓ) ^ 2 * hG.eigenvalues ℓ : ℝ) : ℂ) *
        ((‖y ℓ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mixed_inner]
    simp_rw [hv]
    have h1 : (∑ m : Fin H, starRingEnd ℂ (M.mulVec c m) *
        ∑ n : Fin H, G m n * M.mulVec c n) =
        ∑ i : Fin H, starRingEnd ℂ (c i) * ((M * G * M).mulVec c i) := by
      calc
        _ = ∑ m : Fin H, starRingEnd ℂ (M.mulVec c m) * ((G * M).mulVec c m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Matrix.mulVec_mulVec]
          rfl
        _ = ∑ i : Fin H, starRingEnd ℂ (c i) *
            (M.conjTranspose.mulVec ((G * M).mulVec c) i) :=
          conj_mulVec_dot M c ((G * M).mulVec c)
        _ = _ := by
          simp only [Matrix.mulVec_mulVec, show M.conjTranspose = M from hM, Matrix.mul_assoc]
    rw [h1, hMGM, hermitian_cfc_apply]
    have h2 : ∀ i : Fin H,
        ((U * Matrix.diagonal (fun ℓ => ((φ (hG.eigenvalues ℓ) ^ 2 *
            hG.eigenvalues ℓ : ℝ) : ℂ)) * U.conjTranspose).mulVec c i) =
        ∑ ℓ : Fin H, U i ℓ *
          (((φ (hG.eigenvalues ℓ) ^ 2 * hG.eigenvalues ℓ : ℝ) : ℂ) * y ℓ) := by
      intro i
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change (∑ ℓ : Fin H, U i ℓ * ((Matrix.diagonal (fun ℓ => ((φ (hG.eigenvalues ℓ) ^ 2 *
          hG.eigenvalues ℓ : ℝ) : ℂ))).mulVec y ℓ)) = _
      simp_rw [Matrix.mulVec_diagonal]
    change (∑ i : Fin H, starRingEnd ℂ (c i) *
      ((U * Matrix.diagonal (fun ℓ => ((φ (hG.eigenvalues ℓ) ^ 2 *
          hG.eigenvalues ℓ : ℝ) : ℂ)) * U.conjTranspose).mulVec c i)) = _
    simp_rw [h2, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hyl : starRingEnd ℂ (y ℓ) = ∑ i : Fin H, starRingEnd ℂ (c i) * U i ℓ := by
      simp only [y, Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change starRingEnd ℂ (starRingEnd ℂ (U i ℓ)) * starRingEnd ℂ (c i) = _
      rw [RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    calc
      _ = ((φ (hG.eigenvalues ℓ) ^ 2 * hG.eigenvalues ℓ : ℝ) : ℂ) *
          ((∑ i : Fin H, starRingEnd ℂ (c i) * U i ℓ) * y ℓ) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      _ = _ := by
        rw [← hyl, mul_comm (starRingEnd ℂ (y ℓ)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
  rw [sq_re_inner, hinner, Complex.re_sum]
  calc
    ∑ ℓ : Fin H, (((φ (hG.eigenvalues ℓ) ^ 2 * hG.eigenvalues ℓ : ℝ) : ℂ) *
        ((‖y ℓ‖ ^ 2 : ℝ) : ℂ)).re
      = ∑ ℓ : Fin H, (φ (hG.eigenvalues ℓ) ^ 2 * hG.eigenvalues ℓ) * ‖y ℓ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
    _ ≤ ∑ ℓ : Fin H, b ^ 2 * ‖y ℓ‖ ^ 2 :=
        Finset.sum_le_sum fun ℓ _ =>
          mul_le_mul_of_nonneg_right (hφ ℓ) (sq_nonneg _)
    _ = b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2 := by
        rw [← Finset.mul_sum, hy_norm]

private lemma wordClippedSum_integrable
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b) (H : ℕ) :
    Integrable (wordClippedSum μ S π f H b) (μ.map π) := by
  let ψ : ℝ → ℝ := fun x => (max 0 (Real.sqrt (max 0 x) - b)) ^ 2
  have hψ : Continuous ψ := by
    unfold ψ
    fun_prop
  have hm : Measurable (wordClippedSum μ S π f H b) := by
    have heq : wordClippedSum μ S π f H b =
        fun w => ((wordGramMatrix_isHermitian μ S π f H w).cfc ψ).trace.re := by
      ext w
      unfold wordClippedSum
      rw [hermitian_cfc_trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      simp only [ψ, Complex.ofReal_re]
    rw [heq]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      Complex.continuous_re.measurable.comp
        (measurable_hermitian_cfc (wordGramMatrix μ S π f H)
          (measurable_wordGramMatrix f H)
          (wordGramMatrix_isHermitian μ S π f H) ψ hψ i i)
  let F : X → Fin H → ℂ := fun x j => f (S^[j.1] x)
  have hf : ∀ i : Fin H, MemLp (fun x => F x i) 2 μ :=
    fun i => (Lp.memLp f).comp_measurePreserving (hS.iterate i.val)
  have hdom : Integrable (fun w => ∫ x, coordEnergy (F x) ∂(condDistrib id π μ w))
      (μ.map π) := (fiber_integral hπ (orbit_energy hS f H).1).1
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [fiber_representatives hπ (fun i x => F x i) hf] with w hw
  obtain ⟨v, hv⟩ := hw
  have hnonneg : 0 ≤ wordClippedSum μ S π f H b w :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have he : (∫ x, coordEnergy (F x) ∂(condDistrib id π μ w)) =
      ∑ ℓ : Fin H, (wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ := by
    have h1 := (energy_repr v F hv).2
    rw [h1]
    have h2 := gram_cfc_col_sum (wordGramMatrix_isHermitian μ S π f H w) v
      (fiber_gram f w v hv) (fun _ => 1)
    simp only [hermitian_cfc_one, one_pow, one_mul] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm
      simp [hm]
    · simp
  rw [he]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hlam : 0 ≤ (wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ := by
    rw [← eigen_column_sq (wordGramMatrix_isHermitian μ S π f H w) v
      (fiber_gram f w v hv) ℓ]
    exact sq_nonneg _
  rw [max_eq_right hlam]
  have hle : max 0 (Real.sqrt ((wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ) - b) ≤
      Real.sqrt ((wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ) :=
    max_le (Real.sqrt_nonneg _) (by linarith)
  calc
    (max 0 (Real.sqrt ((wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ) - b)) ^ 2
      ≤ (Real.sqrt ((wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ)) ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) hle 2
    _ = _ := Real.sq_sqrt hlam

private lemma clipped_columns
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b) (H : ℕ) (hH : 0 < H) :
    ∃ g : Fin H → Lp ℂ 2 μ,
      (∑ j : Fin H, ∫ x, ‖f (S^[j.1] x) - g j x‖ ^ 2 ∂μ) ≤
        (H : ℝ) * clipped μ S π f b H ∧
      ∀ (c : Fin H → ℂ) (E : Set Y), MeasurableSet E →
        (∫ x in π ⁻¹' E, ‖∑ j : Fin H, c j * g j x‖ ^ 2 ∂μ) ≤
          (b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2) * (μ (π ⁻¹' E)).toReal := by
  let F : X → Fin H → ℂ := fun x j => f (S^[j.1] x)
  have hf : ∀ i : Fin H, MemLp (fun x => F x i) 2 μ :=
    fun i => (Lp.memLp f).comp_measurePreserving (hS.iterate i.val)
  have hH' : (H : ℝ) ≠ 0 := by positivity
  rcases hb.eq_or_lt with rfl | hbpos
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · have h1 : (∑ j : Fin H, ∫ x, ‖f (S^[j.1] x) - (0 : Lp ℂ 2 μ) x‖ ^ 2 ∂μ) =
          (H : ℝ) * ‖f‖ ^ 2 := by
        calc
          _ = ∑ j : Fin H, ∫ x, ‖F x j‖ ^ 2 ∂μ := by
            refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
            filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
            simp [F]
          _ = ∫ x, coordEnergy (F x) ∂μ :=
            (integral_finsetSum Finset.univ fun j _ => lp_sq_integrable (hf j)).symm
          _ = (H : ℝ) * ‖f‖ ^ 2 := (orbit_energy hS f H).2
      have h2 : (∫ w, wordClippedSum μ S π f H 0 w ∂(μ.map π)) =
          (H : ℝ) * ‖f‖ ^ 2 := by
        rw [← (orbit_energy hS f H).2, ← fiber_integral_total hπ (orbit_energy hS f H).1]
        apply integral_congr_ae
        filter_upwards [fiber_representatives hπ (fun i x => F x i) hf] with w hw
        obtain ⟨v, hv⟩ := hw
        have he : (∫ x, coordEnergy (F x) ∂(condDistrib id π μ w)) =
            ∑ ℓ : Fin H, (wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ := by
          rw [(energy_repr v F hv).2]
          have hcol := gram_cfc_col_sum (wordGramMatrix_isHermitian μ S π f H w) v
            (fiber_gram f w v hv) (fun _ => 1)
          simp only [hermitian_cfc_one, one_pow, one_mul] at hcol
          rw [← hcol]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro m _ hm
            simp [hm]
          · simp
        rw [he]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hlam : 0 ≤ (wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ := by
          rw [← eigen_column_sq (wordGramMatrix_isHermitian μ S π f H w) v
            (fiber_gram f w v hv) ℓ]
          exact sq_nonneg _
        rw [sub_zero, max_eq_right hlam, max_eq_right (Real.sqrt_nonneg _),
          Real.sq_sqrt hlam]
      rw [h1, clipped, ← mul_assoc, mul_inv_cancel₀ hH', one_mul, h2]
    · intro c E _
      have hz : (∫ x in π ⁻¹' E, ‖∑ j : Fin H, c j * (0 : Lp ℂ 2 μ) x‖ ^ 2 ∂μ) = 0 := by
        calc
          _ = ∫ _x in π ⁻¹' E, (0 : ℝ) ∂μ := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 μ)] with x hx
            simp
          _ = 0 := integral_zero _ _
      rw [hz]
      positivity
  · let φ : ℝ → ℝ := fun x => b / max b (Real.sqrt (max 0 x))
    have hφ_cont : Continuous φ := by
      unfold φ
      refine continuous_const.div (continuous_const.max (Real.continuous_sqrt.comp
        (continuous_const.max continuous_id))) ?_
      intro x
      exact (lt_of_lt_of_le hbpos (le_max_left _ _)).ne'
    have hφ_nonneg (x : ℝ) : 0 ≤ φ x := by
      unfold φ
      exact div_nonneg hbpos.le (le_trans hbpos.le (le_max_left _ _))
    have hφ_le_one (x : ℝ) : φ x ≤ 1 := by
      unfold φ
      exact (div_le_one (lt_of_lt_of_le hbpos (le_max_left _ _))).mpr (le_max_left _ _)
    have hφ_err (x : ℝ) (hx : 0 ≤ x) :
        (1 - φ x) ^ 2 * x = (max 0 (Real.sqrt (max 0 x) - b)) ^ 2 := by
      rw [max_eq_right hx]
      set s := Real.sqrt x
      have hs : 0 ≤ s := Real.sqrt_nonneg x
      have hsq : s ^ 2 = x := Real.sq_sqrt hx
      by_cases hsb : s ≤ b
      · have hmax : max b s = b := max_eq_left hsb
        have hφx : φ x = 1 := by
          simp [φ, max_eq_right hx, s, hmax, div_self hbpos.ne']
        rw [hφx, sub_self, zero_pow two_ne_zero, zero_mul,
          max_eq_left (sub_nonpos.mpr hsb), zero_pow two_ne_zero]
      · push Not at hsb
        have hmax : max b s = s := max_eq_right hsb.le
        have hφx : φ x = b / s := by
          simp [φ, max_eq_right hx, s, hmax]
        have hspos : 0 < s := lt_trans hbpos hsb
        rw [hφx, max_eq_right (sub_nonneg.mpr hsb.le), ← hsq]
        field_simp [hspos.ne']
    have hφ_bessel (x : ℝ) (hx : 0 ≤ x) : (φ x) ^ 2 * x ≤ b ^ 2 := by
      set s := Real.sqrt x
      have hsq : s ^ 2 = x := Real.sq_sqrt hx
      by_cases hsb : s ≤ b
      · have hmax : max b s = b := max_eq_left hsb
        have hφx : φ x = 1 := by
          simp [φ, max_eq_right hx, s, hmax, div_self hbpos.ne']
        rw [hφx, one_pow, one_mul, ← hsq]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsb 2
      · push Not at hsb
        have hmax : max b s = s := max_eq_right hsb.le
        have hφx : φ x = b / s := by
          simp [φ, max_eq_right hx, s, hmax]
        have hspos : 0 < s := lt_trans hbpos hsb
        rw [hφx, ← hsq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hspos.ne')]
    let M : Y → Matrix (Fin H) (Fin H) ℂ :=
      fun w => (wordGramMatrix_isHermitian μ S π f H w).cfc φ
    have hMm : ∀ i j, Measurable (fun w => M w i j) :=
      measurable_hermitian_cfc (wordGramMatrix μ S π f H)
        (measurable_wordGramMatrix f H)
        (wordGramMatrix_isHermitian μ S π f H) φ hφ_cont
    have hMbd (w : Y) (m j : Fin H) : ‖M w m j‖ ≤ Real.sqrt (H : ℝ) := by
      have hsq := hermitian_cfc_entry_sq_le
        (wordGramMatrix_isHermitian μ S π f H w) φ m j
      have hle : (∑ ℓ : Fin H, (φ ((wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ)) ^ 2) ≤
          (H : ℝ) := by
        calc
          _ ≤ ∑ _ℓ : Fin H, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ => by
            nlinarith [hφ_nonneg ((wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ),
              hφ_le_one ((wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ)]
          _ = (H : ℝ) := by simp
      rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hsq.trans hle
    let Graw : Fin H → X → ℂ := fun j x => ∑ m : Fin H, M (π x) m j * F x m
    have hterm_mem (j m : Fin H) : MemLp (fun x => M (π x) m j * F x m) 2 μ := by
      have hsm : AEStronglyMeasurable (fun x => M (π x) m j * F x m) μ :=
        (((hMm m j).comp hπ).aestronglyMeasurable).mul (hf m).aestronglyMeasurable
      refine ((hf m).norm.const_mul (Real.sqrt (H : ℝ))).mono' hsm ?_
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hMbd (π x) m j) (norm_nonneg _)
    have hGmem (j : Fin H) : MemLp (Graw j) 2 μ := by
      have hsum : ∀ s : Finset (Fin H),
          MemLp (fun x => ∑ m ∈ s, M (π x) m j * F x m) 2 μ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp
        | insert a s ha ih =>
          have heq : (fun x => ∑ m ∈ insert a s, M (π x) m j * F x m) =
              (fun x => M (π x) a j * F x a + ∑ m ∈ s, M (π x) m j * F x m) := by
            ext x; exact Finset.sum_insert ha
          rw [heq]
          exact (hterm_mem j a).add ih
      exact hsum Finset.univ
    let g : Fin H → Lp ℂ 2 μ := fun j => (hGmem j).toLp (Graw j)
    have hg_ae (j : Fin H) : ⇑(g j) =ᵐ[μ] Graw j := (hGmem j).coeFn_toLp
    refine ⟨g, ?_, ?_⟩
    · let D : Y × X → ℝ := fun p =>
        ∑ j : Fin H, ‖F p.2 j - ∑ m : Fin H, M p.1 m j * F p.2 m‖ ^ 2
      let J : X → Y × X := fun x => (π x, id x)
      have hJ : Measurable J := by unfold J; fun_prop
      have hFm : ∀ i, Measurable (fun x => F x i) :=
        fun i => (Lp.stronglyMeasurable f).measurable.comp (S.measurable.iterate i.val)
      have hDm : Measurable D := by
        unfold D
        exact Finset.measurable_sum Finset.univ fun j _ =>
          ((hFm j).comp measurable_snd |>.sub
            (Finset.measurable_sum Finset.univ fun m _ =>
              ((hMm m j).comp measurable_fst).mul ((hFm m).comp measurable_snd))).norm.pow_const 2
      have hD_int_x : Integrable (fun x => D (J x)) μ :=
        integrable_finsetSum Finset.univ fun j _ =>
          lp_sq_integrable ((hf j).sub (hGmem j))
      have hDi : Integrable D (μ.map J) :=
        (integrable_map_measure hDm.aestronglyMeasurable hJ.aemeasurable).mpr hD_int_x
      have hstep1 : (∑ j : Fin H, ∫ x, ‖f (S^[j.1] x) - g j x‖ ^ 2 ∂μ) =
          ∫ x, D (J x) ∂μ := by
        calc
          _ = ∑ j : Fin H, ∫ x, ‖F x j - Graw j x‖ ^ 2 ∂μ := by
            refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
            filter_upwards [hg_ae j] with x hx
            rw [hx]
          _ = ∫ x, ∑ j : Fin H, ‖F x j - Graw j x‖ ^ 2 ∂μ :=
            (integral_finsetSum Finset.univ fun j _ =>
              lp_sq_integrable ((hf j).sub (hGmem j))).symm
          _ = ∫ x, D (J x) ∂μ := rfl
      have hstep2 : (∫ x, D (J x) ∂μ) =
          ∫ w, ∫ x, D (w, x) ∂(condDistrib id π μ w) ∂(μ.map π) := by
        rw [← integral_map hJ.aemeasurable hDm.aestronglyMeasurable]
        exact joint_integral hπ D hDi
      have hstep3 : (∫ w, ∫ x, D (w, x) ∂(condDistrib id π μ w) ∂(μ.map π)) =
          ∫ w, wordClippedSum μ S π f H b w ∂(μ.map π) := by
        apply integral_congr_ae
        filter_upwards [fiber_representatives hπ (fun i x => F x i) hf] with w hw
        obtain ⟨v, hv⟩ := hw
        have hG := wordGramMatrix_isHermitian μ S π f H w
        let A := hG.cfc (fun x => 1 - φ x)
        have hA : A = 1 - M w := by
          unfold A M
          rw [← hermitian_cfc_one hG, hermitian_cfc_sub]
        have hsub (j : Fin H) (x : X) :
            F x j - ∑ m : Fin H, M w m j * F x m =
            ∑ m : Fin H, A m j * F x m := by
          rw [hA]
          simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro m _ hm
            simp [hm]
          · simp
        have hint (j : Fin H) :
            Integrable (fun x => ‖F x j - ∑ m : Fin H, M w m j * F x m‖ ^ 2)
              (condDistrib id π μ w) := by
          simp_rw [hsub j]
          have hmem : MemLp (fun x => ∑ m : Fin H, A m j * F x m) 2
              (condDistrib id π μ w) :=
            (memLp_congr_ae (by
              filter_upwards [lp_sum_ae Finset.univ (fun m => A m j) v,
                ae_all_iff.mpr hv] with x hx hy
              rw [hx]
              exact Finset.sum_congr rfl fun m _ => by rw [hy m])).mp (Lp.memLp _)
          exact lp_sq_integrable hmem
        change (∫ x, ∑ j : Fin H, ‖F x j - ∑ m : Fin H, M w m j * F x m‖ ^ 2
            ∂(condDistrib id π μ w)) = _
        rw [integral_finsetSum Finset.univ fun j _ => hint j]
        calc
          _ = ∑ j : Fin H, ‖∑ m : Fin H, A m j • v m‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp_rw [hsub j]
            exact (sum_sq_repr v (fun m x => F x m) hv (fun m => A m j)).symm
          _ = ∑ ℓ : Fin H, (1 - φ (hG.eigenvalues ℓ)) ^ 2 * hG.eigenvalues ℓ :=
            gram_cfc_col_sum hG v (fiber_gram f w v hv) (fun x => 1 - φ x)
          _ = wordClippedSum μ S π f H b w := by
            unfold wordClippedSum
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            have hlam : 0 ≤ hG.eigenvalues ℓ := by
              rw [← eigen_column_sq hG v (fiber_gram f w v hv) ℓ]
              exact sq_nonneg _
            exact hφ_err (hG.eigenvalues ℓ) hlam
      rw [hstep1, hstep2, hstep3, clipped, ← mul_assoc, mul_inv_cancel₀ hH', one_mul]
    · intro c E hE
      let D : Y × X → ℝ :=
        (Prod.fst ⁻¹' E).indicator fun p =>
          ‖∑ j : Fin H, c j * ∑ m : Fin H, M p.1 m j * F p.2 m‖ ^ 2
      let J : X → Y × X := fun x => (π x, id x)
      have hJ : Measurable J := by unfold J; fun_prop
      have hFm : ∀ i, Measurable (fun x => F x i) :=
        fun i => (Lp.stronglyMeasurable f).measurable.comp (S.measurable.iterate i.val)
      have hDm : Measurable D := by
        unfold D
        exact Measurable.indicator
          ((Finset.measurable_sum Finset.univ fun j _ =>
            measurable_const.mul (Finset.measurable_sum Finset.univ fun m _ =>
              ((hMm m j).comp measurable_fst).mul ((hFm m).comp measurable_snd))).norm.pow_const 2)
          (measurable_fst hE)
      have hsum_mem : MemLp (fun x => ∑ j : Fin H, c j * Graw j x) 2 μ := by
        have hsum : ∀ s : Finset (Fin H),
            MemLp (fun x => ∑ j ∈ s, c j * Graw j x) 2 μ := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            simp
          | insert a s ha ih =>
            have heq : (fun x => ∑ j ∈ insert a s, c j * Graw j x) =
                (fun x => c a * Graw a x + ∑ j ∈ s, c j * Graw j x) := by
              ext x; exact Finset.sum_insert ha
            rw [heq]
            exact ((hGmem a).const_mul (c a)).add ih
        exact hsum Finset.univ
      have hD_int_x : Integrable (fun x => D (J x)) μ :=
        (lp_sq_integrable hsum_mem).indicator (hπ hE)
      have hDi : Integrable D (μ.map J) :=
        (integrable_map_measure hDm.aestronglyMeasurable hJ.aemeasurable).mpr hD_int_x
      have hid : AEMeasurable (id : X → X) μ := measurable_id.aemeasurable
      have hbase : Integrable (fun w => ∫ x, D (w, x) ∂(condDistrib id π μ w)) (μ.map π) :=
        hDi.integral_condDistrib_map hπ.aemeasurable hid
      have hstep1 : (∫ x in π ⁻¹' E, ‖∑ j : Fin H, c j * g j x‖ ^ 2 ∂μ) =
          ∫ x, D (J x) ∂μ := by
        rw [← integral_indicator (hπ hE)]
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hg_ae] with x hx
        by_cases hxe : x ∈ π ⁻¹' E
        · have hmem : J x ∈ Prod.fst ⁻¹' E := hxe
          rw [Set.indicator_of_mem hxe]
          change _ = ((Prod.fst ⁻¹' E).indicator
            (fun p : Y × X => ‖∑ j : Fin H, c j * ∑ m : Fin H, M p.1 m j * F p.2 m‖ ^ 2)) (J x)
          rw [Set.indicator_of_mem hmem]
          apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hx j]
          rfl
        · have hnot : J x ∉ Prod.fst ⁻¹' E := hxe
          rw [Set.indicator_of_notMem hxe]
          change 0 = ((Prod.fst ⁻¹' E).indicator
            (fun p : Y × X => ‖∑ j : Fin H, c j * ∑ m : Fin H, M p.1 m j * F p.2 m‖ ^ 2)) (J x)
          rw [Set.indicator_of_notMem hnot]
      have hle : ∀ᵐ w ∂(μ.map π),
          (∫ x, D (w, x) ∂(condDistrib id π μ w)) ≤
            E.indicator (fun _ => b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2) w := by
        filter_upwards [fiber_representatives hπ (fun i x => F x i) hf] with w hw
        by_cases hwe : w ∈ E
        · obtain ⟨v, hv⟩ := hw
          have hG := wordGramMatrix_isHermitian μ S π f H w
          rw [Set.indicator_of_mem hwe]
          have hDw (x : X) : D (w, x) =
              ‖∑ m : Fin H, ((M w).mulVec c m) * F x m‖ ^ 2 := by
            have hmem : (w, x) ∈ Prod.fst ⁻¹' E := hwe
            change ((Prod.fst ⁻¹' E).indicator
              (fun p : Y × X => ‖∑ j : Fin H, c j * ∑ m : Fin H, M p.1 m j * F p.2 m‖ ^ 2)) (w, x) = _
            rw [Set.indicator_of_mem hmem]
            apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
            simp only [Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ =>
              Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hDw]
          rw [← sum_sq_repr v (fun m x => F x m) hv ((M w).mulVec c)]
          refine gram_cfc_quad_le hG v (fiber_gram f w v hv) φ b (fun ℓ => ?_) c
          have hlam : 0 ≤ hG.eigenvalues ℓ := by
            rw [← eigen_column_sq hG v (fiber_gram f w v hv) ℓ]
            exact sq_nonneg _
          exact hφ_bessel (hG.eigenvalues ℓ) hlam
        · rw [Set.indicator_of_notMem hwe]
          have hDw (x : X) : D (w, x) = 0 := by
            have hnot : (w, x) ∉ Prod.fst ⁻¹' E := hwe
            change ((Prod.fst ⁻¹' E).indicator
              (fun p : Y × X => ‖∑ j : Fin H, c j * ∑ m : Fin H, M p.1 m j * F p.2 m‖ ^ 2)) (w, x) = 0
            rw [Set.indicator_of_notMem hnot]
          simp_rw [hDw]
          rw [integral_zero]
      calc
        (∫ x in π ⁻¹' E, ‖∑ j : Fin H, c j * g j x‖ ^ 2 ∂μ)
          = ∫ x, D (J x) ∂μ := hstep1
        _ = ∫ p, D p ∂(μ.map J) :=
            (integral_map hJ.aemeasurable hDm.aestronglyMeasurable).symm
        _ = ∫ w, ∫ x, D (w, x) ∂(condDistrib id π μ w) ∂(μ.map π) :=
            joint_integral hπ D hDi
        _ ≤ ∫ w, E.indicator (fun _ => b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2) w ∂(μ.map π) :=
            integral_mono_ae hbase ((integrable_const _).indicator hE) hle
        _ = (b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2) * ((μ.map π) E).toReal := by
            rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
            rfl
        _ = (b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2) * (μ (π ⁻¹' E)).toReal := by
            rw [Measure.map_apply hπ hE]

private lemma shifted_columns
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (hsemi : ∀ x : X, π (S x) = T (π x))
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b)
    (H : ℕ) (hH : 0 < H) :
    ∃ v : Fin H → Lp ℂ 2 μ,
      (∑ j : Fin H, ‖f - v j‖ ^ 2) ≤ (H : ℝ) * clipped μ S π f b H ∧
      ∀ (E : Set Y), MeasurableSet E →
        ∀ U : ℤ → (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
          cutShifts μ S (π ⁻¹' E) U →
          ∀ (m : ℤ) (c : Fin H → ℂ),
            ‖∑ j : Fin H, c j • U ((j.val : ℤ) - m) (v j)‖ ≤
              b * Real.sqrt ((∑ j : Fin H, ‖c j‖ ^ 2) *
                (μ (π ⁻¹' E)).toReal) := by
  classical
  obtain ⟨g, hg, hbound⟩ := clipped_columns hS hπ f b hb H hH
  let v : Fin H → Lp ℂ 2 μ := fun j =>
    Lp.compMeasurePreserving (zpowMap S (-(j.val : ℤ)))
      (zpow_preserving hS _) (g j)
  have hv (j : Fin H) (n : ℤ) :
      ∀ᵐ x ∂μ, v j (zpowMap S n x) =
        g j (zpowMap S (n - (j.val : ℤ)) x) := by
    have ha : ⇑(v j) =ᵐ[μ] fun x => g j (zpowMap S (-(j.val : ℤ)) x) :=
      Lp.coeFn_compMeasurePreserving (g j) (zpow_preserving hS _)
    filter_upwards [(zpow_preserving hS n).quasiMeasurePreserving.ae ha]
      with x hx
    change v j (zpowMap S n x) =
      g j (zpowMap S (-(j.val : ℤ)) (zpowMap S n x)) at hx
    rw [hx, zpow_comp_apply, show -(j.val : ℤ) + n = n - j.val by omega]
  refine ⟨v, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hg
    refine Finset.sum_congr rfl fun j _ => ?_
    have hz := zpow_preserving hS (j.val : ℤ)
    rw [← Lp.norm_compMeasurePreserving (f - v j) hz, lp_sq_identity]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_compMeasurePreserving (f - v j) hz,
      hz.quasiMeasurePreserving.ae (Lp.coeFn_sub f (v j)), hv j j.val]
      with x h1 h2 h3
    change (Lp.compMeasurePreserving _ hz (f - v j)) x =
      (f - v j) (zpowMap S (j.val : ℤ) x) at h1
    change (f - v j) (zpowMap S (j.val : ℤ) x) =
      f (zpowMap S (j.val : ℤ) x) - v j (zpowMap S (j.val : ℤ) x) at h2
    rw [h1, h2, h3, sub_self, zpow_nat_fun S j.val]
    have hzero : ⇑(zpowMap S 0) = id := by
      simpa using zpow_nat_fun S 0
    rw [hzero]
    rfl
  · intro E hE U hU m c
    let Z := zpowMap S (-m)
    let R := zpowMap T (-m)
    let E' := R.symm ⁻¹' E
    have hE' : MeasurableSet E' := R.symm.measurable hE
    have hZ : MeasurePreserving Z μ μ := zpow_preserving hS _
    have he (x : X) : Z x ∈ π ⁻¹' E' ↔ x ∈ π ⁻¹' E := by
      change R.symm (π (Z x)) ∈ E ↔ π x ∈ E
      have hsem : π (Z x) = R (π x) := zpow_semiconj hsemi _ _
      rw [hsem, R.symm_apply_apply]
    have hmass : μ (π ⁻¹' E') = μ (π ⁻¹' E) := by
      calc
        _ = (μ.map Z) (π ⁻¹' E') := by rw [hZ.map_eq]
        _ = μ (Z ⁻¹' (π ⁻¹' E')) :=
          Measure.map_apply hZ.measurable (hπ hE')
        _ = _ := by rw [show Z ⁻¹' (π ⁻¹' E') = π ⁻¹' E from Set.ext he]
    let F : X → ℂ := fun x => ∑ j : Fin H, c j * g j x
    have hF : MemLp F 2 μ :=
      (memLp_congr_ae (lp_sum_ae Finset.univ c g)).mp (Lp.memLp _)
    let G : X → ℝ := (π ⁻¹' E').indicator (fun x => ‖F x‖ ^ 2)
    have hG : Integrable G μ := (lp_sq_integrable hF).indicator (hπ hE')
    have heq : (∫ x, G (Z x) ∂μ) = ∫ x, G x ∂μ := by
      calc
        _ = ∫ x, G x ∂(μ.map Z) := by
          symm
          apply integral_map hZ.measurable.aemeasurable
          rw [hZ.map_eq]
          exact hG.aestronglyMeasurable
        _ = _ := by rw [hZ.map_eq]
    have hcol : ∀ᵐ x ∂μ, ∀ j : Fin H,
        U ((j.val : ℤ) - m) (v j) x =
          (π ⁻¹' E).indicator (fun y => g j (Z y)) x := by
      apply ae_all_iff.mpr
      intro j
      filter_upwards [hU ((j.val : ℤ) - m) (v j), hv j ((j.val : ℤ) - m)]
        with x h1 h2
      rw [show (j.val : ℤ) - m - j.val = -m by omega] at h2
      rw [h1]
      by_cases hx : x ∈ π ⁻¹' E
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        exact h2
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (Real.sqrt_nonneg _)),
      mul_pow, Real.sq_sqrt (by positivity), lp_sq_identity]
    calc
      _ = ∫ x, G (Z x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [lp_sum_ae Finset.univ c
          (fun j => U ((j.val : ℤ) - m) (v j)), hcol] with x hx hy
        rw [hx]
        by_cases ha : x ∈ π ⁻¹' E
        · have ha' := (he x).mpr ha
          simp [hy, ha, G, ha', F]
        · have ha' : Z x ∉ π ⁻¹' E' := fun h => ha ((he x).mp h)
          simp [hy, ha, G, ha']
      _ = ∫ x, G x ∂μ := heq
      _ = ∫ x in π ⁻¹' E', ‖F x‖ ^ 2 ∂μ := integral_indicator (hπ hE')
      _ ≤ (b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2) * (μ (π ⁻¹' E')).toReal :=
        hbound c E' hE'
      _ = _ := by rw [hmass, mul_assoc]

/-- Shifted averages of the spectrally clipped columns. The factor
`1 + 2N/H` counts the possible shifts for a test supported in `[-N,N]`. -/
private lemma clipped_average
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (hsemi : ∀ x : X, π (S x) = T (π x))
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b)
    (H : ℕ) (hH : 0 < H) :
    ∃ u : Lp ℂ 2 μ, ‖f - u‖ ^ 2 ≤ clipped μ S π f b H ∧
      ∀ N : ℕ, u ∈ window μ S π ((1 + 2 * (N : ℝ) / H) * b) N := by
  classical
  obtain ⟨v, hv, hcol⟩ := shifted_columns hS hπ hsemi f b hb H hH
  let u : Lp ℂ 2 μ := (H : ℝ)⁻¹ • ∑ j : Fin H, v j
  refine ⟨u, average_sq_le H hH f v _ hv, ?_⟩
  intro N
  apply (window_cut_iff hS hπ N _ (by positivity) u).mpr
  intro s hs d E hE U hU
  let I := Finset.Ico (-(N : ℤ)) ((H : ℤ) + N)
  let B := Real.sqrt ((∑ n ∈ s, ‖d n‖ ^ 2) * (μ (π ⁻¹' E)).toReal)
  let a : ℤ → Fin H → Lp ℂ 2 μ := fun n j => U n (v j)
  let W : ℤ → Lp ℂ 2 μ := fun m =>
    ∑ j : Fin H, slideCoeff s d m j • a ((j.val : ℤ) - m) j
  have hw : ∀ m, ‖W m‖ ≤ b * B := by
    intro m
    refine (hcol E hE U hU m (slideCoeff s d m)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hb
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (slideCoeff_sq s d m H) ENNReal.toReal_nonneg)
  have he : (∑ n ∈ s, d n • U n u) = (H : ℝ)⁻¹ • ∑ m ∈ I, W m := by
    calc
      _ = (H : ℝ)⁻¹ • ∑ n ∈ s, ∑ j : Fin H, d n • a n j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hu : U n u = (H : ℝ)⁻¹ • ∑ j : Fin H, U n (v j) := by
          let L := (U n).restrictScalars ℝ
          change L ((H : ℝ)⁻¹ • ∑ j : Fin H, v j) = _
          rw [map_smul, map_sum]
          rfl
        rw [hu, smul_comm, ← Finset.smul_sum]
      _ = _ := congrArg (fun z : Lp ℂ 2 μ => (H : ℝ)⁻¹ • z)
        (slide_sum H N s hs d a)
  have hcard : I.card = H + 2 * N := by
    unfold I
    rw [Int.card_Ico]
    omega
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (H : ℝ)⁻¹ * ∑ m ∈ I, ‖W m‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (H : ℝ)⁻¹ * ∑ _m ∈ I, b * B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hw m)
        (by positivity)
    _ = (1 + 2 * (N : ℝ) / H) * b * B := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast
      have hH' : (H : ℝ) ≠ 0 := by positivity
      field_simp

private lemma coordEnergy_eq_norm {H : ℕ} (z : Fin H → ℂ) :
    ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin H))‖ ^ 2 = coordEnergy z := by
  rw [sq_re_inner, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => (sq_re_inner (z i)).symm

private lemma matrix_adjoint_sum {H : ℕ}
    (M : Matrix (Fin H) (Fin H) ℂ) (hM : M.IsHermitian)
    (a d : Fin H → ℂ) :
    (∑ i, ⟪M.mulVec a i, d i⟫_ℂ) = ∑ i, ⟪a i, M.mulVec d i⟫_ℂ := by
  have hm (i j : Fin H) : starRingEnd ℂ (M i j) = M j i := by
    change M.conjTranspose j i = M j i
    rw [show M.conjTranspose = M from hM]
  change (∑ i, d i * starRingEnd ℂ (M.mulVec a i)) =
    ∑ i, M.mulVec d i * starRingEnd ℂ (a i)
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hm]
  ring

private lemma projection_split {H : ℕ}
    (M : Matrix (Fin H) (Fin H) ℂ) (hM : M.IsHermitian)
    (hid : M * M = M) (z : Fin H → ℂ) :
    coordEnergy (M.mulVec z) + coordEnergy (z - M.mulVec z) = coordEnergy z := by
  let w := M.mulVec z
  have hw : M.mulVec w = w := by
    unfold w
    rw [Matrix.mulVec_mulVec, hid]
  have he : (∑ i, ⟪w i, z i⟫_ℂ) = ∑ i, ⟪w i, w i⟫_ℂ := by
    calc
      _ = ∑ i, ⟪M.mulVec w i, z i⟫_ℂ := by rw [hw]
      _ = _ := matrix_adjoint_sum M hM w z
  have hr : (∑ i, (⟪w i, z i⟫_ℂ).re) = ∑ i, ‖w i‖ ^ 2 := by
    simpa only [Complex.re_sum, ← sq_re_inner] using congrArg Complex.re he
  change coordEnergy w + coordEnergy (z - w) = coordEnergy z
  unfold coordEnergy
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i, (‖z i‖ ^ 2 + 2 * (‖w i‖ ^ 2 - (⟪w i, z i⟫_ℂ).re)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.sub_apply, norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
      change ‖w i‖ ^ 2 + (‖w i‖ ^ 2 - 2 * RCLike.re ⟪w i, z i⟫_ℂ +
        ‖z i‖ ^ 2) = ‖z i‖ ^ 2 + 2 * (‖w i‖ ^ 2 - RCLike.re ⟪w i, z i⟫_ℂ)
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        hr, sub_self, mul_zero, add_zero]

private lemma projection_contract {H : ℕ}
    (M : Matrix (Fin H) (Fin H) ℂ) (hM : M.IsHermitian)
    (hid : M * M = M) (z : Fin H → ℂ) :
    coordEnergy (M.mulVec z) ≤ coordEnergy z := by
  have h := projection_split M hM hid z
  linarith [coordEnergy_nonneg (z - M.mulVec z)]

private lemma projection_trace {H : ℕ}
    (M : Matrix (Fin H) (Fin H) ℂ) (hM : M.IsHermitian)
    (hid : M * M = M) :
    (∑ i, ∑ j, ‖M i j‖ ^ 2) = M.trace.re := by
  have he (i : Fin H) : (∑ j, ‖M i j‖ ^ 2) = (M i i).re := by
    have hc : ((∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) = M i i := by
      rw [Complex.ofReal_sum]
      calc
        _ = (M * M.conjTranspose) i i := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          change ((‖M i j‖ ^ 2 : ℝ) : ℂ) =
            M i j * starRingEnd ℂ (M i j)
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = _ := by rw [show M.conjTranspose = M from hM, hid]
    exact congrArg Complex.re hc
  simp only [he, Matrix.trace, Matrix.diag_apply, Complex.re_sum]

private lemma projection_young {H : ℕ}
    (M : Matrix (Fin H) (Fin H) ℂ) (hM : M.IsHermitian)
    (hid : M * M = M) (z y : Fin H → ℂ) (δ : ℝ) (hδ : 0 < δ) :
    coordEnergy z ≤ coordEnergy (z - M.mulVec z) +
      ((1 + δ) * coordEnergy (z - y) + (1 + 1 / δ) * coordEnergy (M.mulVec y)) := by
  have hy (a d : ℝ) :
      (a + d) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + 1 / δ) * d ^ 2 := by
    field_simp
    nlinarith [sq_nonneg (δ * a - d)]
  have hproj : coordEnergy (M.mulVec z) ≤
      (1 + δ) * coordEnergy (M.mulVec (z - y)) +
        (1 + 1 / δ) * coordEnergy (M.mulVec y) := by
    unfold coordEnergy
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have he : M.mulVec z i = M.mulVec (z - y) i + M.mulVec y i := by
      rw [Matrix.mulVec_sub, Pi.sub_apply, sub_add_cancel]
    rw [he]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (hy _ _)
  have hle := mul_le_mul_of_nonneg_left (projection_contract M hM hid (z - y))
    (show 0 ≤ 1 + δ by positivity)
  linarith [projection_split M hM hid z]

private lemma columns_fiber_bound (hπ : Measurable π)
    {H : ℕ} (g : Fin H → Lp ℂ 2 μ) (b : ℝ)
    (hg : ∀ (c : Fin H → ℂ) (E : Set Y), MeasurableSet E →
      (∫ x in π ⁻¹' E, ‖∑ j : Fin H, c j * g j x‖ ^ 2 ∂μ) ≤
        (b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2) * (μ (π ⁻¹' E)).toReal) :
    ∀ᵐ w ∂(μ.map π), ∀ c : Fin H → ℂ,
      Integrable (fun x => ‖∑ j, c j * g j x‖ ^ 2) (condDistrib id π μ w) ∧
      (∫ x, ‖∑ j, c j * g j x‖ ^ 2 ∂(condDistrib id π μ w)) ≤
        b ^ 2 * ∑ j, ‖c j‖ ^ 2 := by
  classical
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense (Fin H → ℂ)
  let _ : Countable D := hD.to_subtype
  have ht : ∀ c : Fin H → ℂ, ∀ᵐ w ∂(μ.map π),
      (∫ x, ‖∑ j, c j * g j x‖ ^ 2 ∂(condDistrib id π μ w)) ≤
        b ^ 2 * ∑ j, ‖c j‖ ^ 2 := by
    intro c
    have hm := (memLp_congr_ae (lp_sum_ae Finset.univ c g)).mp (Lp.memLp _)
    have ha := (integrated_fiber_test hπ _ hm _).mpr (hg c)
    filter_upwards [ha] with w hw
    exact hw.2
  have hD' : ∀ᵐ w ∂(μ.map π), ∀ c : D,
      (∫ x, ‖∑ j, c.val j * g j x‖ ^ 2 ∂(condDistrib id π μ w)) ≤
        b ^ 2 * ∑ j, ‖c.val j‖ ^ 2 := ae_all_iff.mpr fun c => ht c
  have hr := fiber_representatives hπ (fun j x => g j x) (fun j => Lp.memLp (g j))
  filter_upwards [hD', hr] with w hw hv
  obtain ⟨v, hv⟩ := hv
  let C : Set (Fin H → ℂ) :=
    {c | ‖∑ j, c j • v j‖ ^ 2 ≤ b ^ 2 * ∑ j, ‖c j‖ ^ 2}
  have hc : IsClosed C := by
    unfold C
    apply isClosed_le <;> fun_prop
  have he (c : Fin H → ℂ) :
      ‖∑ j, c j • v j‖ ^ 2 =
        ∫ x, ‖∑ j, c j * g j x‖ ^ 2 ∂(condDistrib id π μ w) :=
    sum_sq_repr v (fun j x => g j x) hv c
  have hsub : D ⊆ C := by
    intro c hmem
    change ‖∑ j, c j • v j‖ ^ 2 ≤ _
    rw [he c]
    exact hw ⟨c, hmem⟩
  intro c
  constructor
  · have ha : ∀ᵐ x ∂(condDistrib id π μ w), ∀ i, v i x = g i x :=
      ae_all_iff.mpr hv
    have hs : ⇑(∑ j, c j • v j) =ᵐ[condDistrib id π μ w]
        fun x => ∑ j, c j * g j x := by
      filter_upwards [lp_sum_ae Finset.univ c v, ha] with x hx hy
      simp only [hx, hy]
    exact lp_sq_integrable ((memLp_congr_ae hs).mp (Lp.memLp _))
  · rw [← he c]
    exact closure_minimal hsub hc (hd c)

private lemma measurable_projected_energy {Ω : Type} [MeasurableSpace Ω]
    {H : ℕ} (M : Ω → Matrix (Fin H) (Fin H) ℂ)
    (z : Ω → Fin H → ℂ)
    (hM : ∀ i j, Measurable (fun x => M x i j))
    (hz : ∀ i, Measurable (fun x => z x i)) :
    Measurable (fun x => coordEnergy ((M x).mulVec (z x))) := by
  simp only [coordEnergy, Matrix.mulVec, dotProduct]
  fun_prop

omit [StandardBorelSpace X] [Nonempty X] [IsProbabilityMeasure μ] in
private lemma projected_energy_integrable (hπ : Measurable π)
    {H r : ℕ} (P : Y → Matrix (Fin H) (Fin H) ℂ)
    (hP : goodProjection H r P) (z : X → Fin H → ℂ)
    (hz : ∀ i, Measurable (fun x => z x i))
    (hi : Integrable (fun x => coordEnergy (z x)) μ) :
    Integrable (fun x => coordEnergy ((P (π x)).mulVec (z x))) μ := by
  have hm := measurable_projected_energy (fun x => P (π x)) z
    (fun i j => (hP.1 i j).comp hπ) hz
  refine hi.mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (coordEnergy_nonneg _)]
  exact projection_contract _ (hP.2 (π x)).1 (hP.2 (π x)).2.1 _

private lemma projected_columns_bound (hπ : Measurable π)
    {H r : ℕ} (P : Y → Matrix (Fin H) (Fin H) ℂ)
    (hP : goodProjection H r P) (g : Fin H → Lp ℂ 2 μ) (b : ℝ)
    (hg : ∀ (c : Fin H → ℂ) (E : Set Y), MeasurableSet E →
      (∫ x in π ⁻¹' E, ‖∑ j : Fin H, c j * g j x‖ ^ 2 ∂μ) ≤
        (b ^ 2 * ∑ j : Fin H, ‖c j‖ ^ 2) * (μ (π ⁻¹' E)).toReal) :
    (∫ x, coordEnergy ((P (π x)).mulVec (fun j => g j x)) ∂μ) ≤
      b ^ 2 * (r : ℝ) := by
  let G : X → Fin H → ℂ := fun x j => g j x
  let D : Y × X → ℝ := fun p => coordEnergy ((P p.1).mulVec (G p.2))
  let J : X → Y × X := fun x => (π x, id x)
  have hJ : Measurable J := by unfold J; fun_prop
  have hm : ∀ i, Measurable (fun x => G x i) :=
    fun i => (Lp.stronglyMeasurable (g i)).measurable
  have hD : Measurable D :=
    measurable_projected_energy (fun p : Y × X => P p.1) (fun p => G p.2)
      (fun i j => (hP.1 i j).comp measurable_fst)
      (fun i => (hm i).comp measurable_snd)
  have hi : Integrable (fun x => coordEnergy (G x)) μ :=
    (energy_repr g G (fun _ => EventuallyEq.rfl)).1
  have hdi : Integrable D (μ.map J) :=
    (integrable_map_measure hD.aestronglyMeasurable hJ.aemeasurable).mpr
      (projected_energy_integrable hπ P hP G hm hi)
  have hid : AEMeasurable (id : X → X) μ := measurable_id.aemeasurable
  have hbase : Integrable
      (fun w => ∫ x, D (w, x) ∂(condDistrib id π μ w)) (μ.map π) :=
    hdi.integral_condDistrib_map hπ.aemeasurable hid
  have hle : ∀ᵐ w ∂(μ.map π),
      (∫ x, D (w, x) ∂(condDistrib id π μ w)) ≤ b ^ 2 * (r : ℝ) := by
    filter_upwards [columns_fiber_bound hπ g b hg] with w hw
    change (∫ x, ∑ i, ‖∑ j, P w i j * g j x‖ ^ 2 ∂(condDistrib id π μ w)) ≤ _
    rw [integral_finsetSum _ fun i _ => (hw (P w i)).1]
    calc
      _ ≤ ∑ i, b ^ 2 * ∑ j, ‖P w i j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => (hw (P w i)).2
      _ = b ^ 2 * (P w).trace.re := by
        rw [← Finset.mul_sum, projection_trace _ (hP.2 w).1 (hP.2 w).2.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hP.2 w).2.2 (sq_nonneg _)
  have hprob : IsProbabilityMeasure (μ.map π) :=
    ⟨by rw [Measure.map_apply hπ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  calc
    _ = ∫ p, D p ∂(μ.map J) :=
      (integral_map hJ.aemeasurable hD.aestronglyMeasurable).symm
    _ = ∫ w, ∫ x, D (w, x) ∂(condDistrib id π μ w) ∂(μ.map π) :=
      joint_integral hπ D hdi
    _ ≤ ∫ _w, b ^ 2 * (r : ℝ) ∂(μ.map π) :=
      integral_mono_ae hbase (integrable_const _) hle
    _ = _ := by simp

/-- An arbitrary rank bounded projection captures at most the clipped energy
plus the contribution of the part with singular values bounded by `b`. -/
private lemma projection_energy_bound
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b)
    (H r : ℕ) (hH : 0 < H)
    (P : Y → Matrix (Fin H) (Fin H) ℂ) (hP : goodProjection H r P)
    (δ : ℝ) (hδ : 0 < δ) :
    ‖f‖ ^ 2 ≤ missed μ S π f H P +
      ((1 + δ) * clipped μ S π f b H +
        (1 + 1 / δ) * b ^ 2 * ((r : ℝ) / H)) := by
  obtain ⟨g, hg, hg'⟩ := clipped_columns hS hπ f b hb H hH
  let F : X → Fin H → ℂ := fun x j => f (S^[j.val] x)
  let G : X → Fin H → ℂ := fun x j => g j x
  let A : X → ℝ := fun x => coordEnergy (F x)
  let B : X → ℝ := fun x => coordEnergy (F x - (P (π x)).mulVec (F x))
  let C : X → ℝ := fun x => coordEnergy (F x - G x)
  let D : X → ℝ := fun x => coordEnergy ((P (π x)).mulVec (G x))
  have hFm : ∀ i, Measurable (fun x => F x i) :=
    fun i => (Lp.stronglyMeasurable f).measurable.comp (S.measurable.iterate i.val)
  have hGm : ∀ i, Measurable (fun x => G x i) :=
    fun i => (Lp.stronglyMeasurable (g i)).measurable
  have hA : Integrable A μ := (orbit_energy hS f H).1
  have hG : Integrable (fun x => coordEnergy (G x)) μ :=
    (energy_repr g G (fun _ => EventuallyEq.rfl)).1
  have hB : Integrable B μ := by
    refine (hA.sub (projected_energy_integrable hπ P hP F hFm hA)).congr ?_
    filter_upwards with x
    change coordEnergy (F x) - coordEnergy ((P (π x)).mulVec (F x)) =
      coordEnergy (F x - (P (π x)).mulVec (F x))
    linarith [projection_split _ (hP.2 (π x)).1 (hP.2 (π x)).2.1 (F x)]
  have hCj : ∀ i : Fin H, Integrable (fun x => ‖F x i - G x i‖ ^ 2) μ :=
    fun i => lp_sq_integrable
      (((Lp.memLp f).comp_measurePreserving (hS.iterate i.val)).sub (Lp.memLp (g i)))
  have hC : Integrable C μ := by
    exact integrable_finsetSum Finset.univ fun i _ => hCj i
  have hD : Integrable D μ := projected_energy_integrable hπ P hP G hGm hG
  have hc : (∫ x, C x ∂μ) ≤ (H : ℝ) * clipped μ S π f b H := by
    change (∫ x, ∑ i, ‖F x i - G x i‖ ^ 2 ∂μ) ≤ _
    rw [integral_finsetSum _ fun i _ => hCj i]
    exact hg
  have hd : (∫ x, D x ∂μ) ≤ b ^ 2 * (r : ℝ) :=
    projected_columns_bound hπ P hP g b hg'
  have htot : (∫ x, A x ∂μ) = (H : ℝ) * ‖f‖ ^ 2 := (orbit_energy hS f H).2
  have hmiss : missed μ S π f H P = (H : ℝ)⁻¹ * ∫ x, B x ∂μ := by
    unfold missed
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact coordEnergy_eq_norm (F x - (P (π x)).mulVec (F x))
  have hmain : (H : ℝ) * ‖f‖ ^ 2 ≤ (∫ x, B x ∂μ) +
      ((1 + δ) * ((H : ℝ) * clipped μ S π f b H) +
        (1 + 1 / δ) * (b ^ 2 * (r : ℝ))) := by
    rw [← htot]
    calc
      _ ≤ ∫ x, B x + ((1 + δ) * C x + (1 + 1 / δ) * D x) ∂μ := by
        refine integral_mono hA
          (hB.add ((hC.const_mul _).add (hD.const_mul _))) ?_
        intro x
        exact projection_young _ (hP.2 (π x)).1 (hP.2 (π x)).2.1
          (F x) (G x) δ hδ
      _ = (∫ x, B x ∂μ) + ((1 + δ) * (∫ x, C x ∂μ) +
          (1 + 1 / δ) * (∫ x, D x ∂μ)) := by
        have hC' : Integrable (fun x => (1 + δ) * C x) μ := hC.const_mul (1 + δ)
        have hD' : Integrable (fun x => (1 + 1 / δ) * D x) μ := hD.const_mul (1 + 1 / δ)
        have hCD' : Integrable (fun x => (1 + δ) * C x + (1 + 1 / δ) * D x) μ := hC'.add hD'
        rw [integral_add hB hCD', integral_add hC' hD',
          integral_const_mul, integral_const_mul]
      _ ≤ _ := by
        exact add_le_add le_rfl (add_le_add
          (mul_le_mul_of_nonneg_left hc (by positivity))
          (mul_le_mul_of_nonneg_left hd (by positivity)))
  rw [hmiss]
  have hH' : (H : ℝ) ≠ 0 := by positivity
  calc
    _ = (H : ℝ)⁻¹ * ((H : ℝ) * ‖f‖ ^ 2) :=
      (inv_mul_cancel_left₀ hH' _).symm
    _ ≤ (H : ℝ)⁻¹ * ((∫ x, B x ∂μ) +
        ((1 + δ) * ((H : ℝ) * clipped μ S π f b H) +
          (1 + 1 / δ) * (b ^ 2 * (r : ℝ)))) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by
      field_simp

/-- Threshold spectral projection, set to zero on the exceptional fibers
where its rank is too large. -/
private lemma spectral_cut
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 < b) (H : ℕ) :
    ∃ (r : ℕ) (P : Y → Matrix (Fin H) (Fin H) ℂ) (E : Set X),
      goodProjection H r P ∧
      (r : ℝ) / H ≤ 1 / b + 1 / (H : ℝ) ∧
      (μ E).toReal ≤ ‖f‖ ^ 2 * (1 / b) ∧
      (0 < H → missed μ S π f H P ≤
        ‖f‖ ^ 2 - clipped μ S π f b H + localMass μ S f H E) := by
  classical
  let r : ℕ := Nat.ceil ((H : ℝ) / b)
  let ψind : ℝ → ℝ := fun x => if b ^ 2 < x then 1 else 0
  let P0 : Y → Matrix (Fin H) (Fin H) ℂ :=
    fun w => (wordGramMatrix_isHermitian μ S π f H w).cfc ψind
  let Praw : Y → Matrix (Fin H) (Fin H) ℂ := fun w => (P0 w).transpose
  have hP0_meas : ∀ i j, Measurable (fun w => P0 w i j) := by
    let ψn : ℕ → ℝ → ℝ := fun n x => min 1 (max 0 (((n : ℝ) + 1) * (x - b ^ 2)))
    have hψn_cont (n : ℕ) : Continuous (ψn n) := by
      unfold ψn
      fun_prop
    intro i j
    refine measurable_of_tendsto_metrizable
      (f := fun n w => (wordGramMatrix_isHermitian μ S π f H w).cfc (ψn n) i j)
      (fun n => measurable_hermitian_cfc (wordGramMatrix μ S π f H)
        (measurable_wordGramMatrix f H)
        (wordGramMatrix_isHermitian μ S π f H) (ψn n) (hψn_cont n) i j)
      (tendsto_pi_nhds.mpr fun w => ?_)
    have hG := wordGramMatrix_isHermitian μ S π f H w
    have hev : ∀ᶠ n in atTop,
        hG.cfc (ψn n) i j = P0 w i j := by
      have hall : ∀ ℓ : Fin H, ∀ᶠ n in atTop,
          ψn n (hG.eigenvalues ℓ) = ψind (hG.eigenvalues ℓ) := by
        intro ℓ
        by_cases hgt : b ^ 2 < hG.eigenvalues ℓ
        · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (hG.eigenvalues ℓ - b ^ 2))
          filter_upwards [eventually_ge_atTop N] with n hn
          have hpos : 0 < hG.eigenvalues ℓ - b ^ 2 := sub_pos.mpr hgt
          have hge1 : 1 ≤ ((n : ℝ) + 1) * (hG.eigenvalues ℓ - b ^ 2) := by
            have h1 : 1 / (hG.eigenvalues ℓ - b ^ 2) < (n : ℝ) + 1 := by
              have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
              linarith
            exact (le_of_lt ((div_lt_iff₀ hpos).mp h1))
          simp [ψn, ψind, hgt, max_eq_right (le_trans zero_le_one hge1),
            min_eq_left hge1]
        · filter_upwards with n
          have hle0 : ((n : ℝ) + 1) * (hG.eigenvalues ℓ - b ^ 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_gt hgt))
          simp [ψn, ψind, hgt, max_eq_left hle0]
      filter_upwards [Filter.eventually_all.mpr hall] with n hn
      change hG.cfc (ψn n) i j = hG.cfc ψind i j
      rw [hermitian_cfc_apply, hermitian_cfc_apply]
      have hdiag : Matrix.diagonal (fun ℓ => (ψn n (hG.eigenvalues ℓ) : ℂ)) =
          Matrix.diagonal (fun ℓ => (ψind (hG.eigenvalues ℓ) : ℂ)) := by
        congr 1
        ext ℓ
        rw [hn ℓ]
      rw [hdiag]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
  have hPraw_meas : ∀ i j, Measurable (fun w => Praw w i j) :=
    fun i j => hP0_meas j i
  have htr_meas : Measurable (fun w => (Praw w).trace.re) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.measurable_sum Finset.univ fun i _ =>
      Complex.continuous_re.measurable.comp (hPraw_meas i i)
  let EY : Set Y := {w : Y | (r : ℝ) < (Praw w).trace.re}
  have hEY : MeasurableSet EY := measurableSet_lt measurable_const htr_meas
  let P : Y → Matrix (Fin H) (Fin H) ℂ := fun w => if w ∈ EY then 0 else Praw w
  let E : Set X := π ⁻¹' EY
  have hgood : goodProjection H r P := by
    refine ⟨fun i j => ?_, fun w => ?_⟩
    · have heq : (fun w => P w i j) = fun w => if w ∈ EY then (0 : ℂ) else Praw w i j := by
        ext w
        by_cases hw : w ∈ EY <;> simp [P, hw]
      rw [heq]
      exact Measurable.ite hEY measurable_const (hPraw_meas i j)
    · by_cases hw : w ∈ EY
      · simp [P, hw, Matrix.IsHermitian]
      · simp only [P, hw, ↓reduceIte]
        have hG := wordGramMatrix_isHermitian μ S π f H w
        have hP0_herm : (P0 w).IsHermitian := hermitian_cfc_isHermitian hG ψind
        have hP0_idem : P0 w * P0 w = P0 w := by
          change hG.cfc ψind * hG.cfc ψind = hG.cfc ψind
          rw [hermitian_cfc_mul]
          congr 1
          ext x
          by_cases hx : b ^ 2 < x <;> simp [ψind, hx]
        refine ⟨?_, ?_, le_of_not_gt hw⟩
        · change (P0 w).transpose.conjTranspose = (P0 w).transpose
          ext i j
          change starRingEnd ℂ (P0 w i j) = P0 w j i
          change (P0 w).conjTranspose j i = P0 w j i
          rw [show (P0 w).conjTranspose = P0 w from hP0_herm]
        · change (P0 w).transpose * (P0 w).transpose = (P0 w).transpose
          rw [← Matrix.transpose_mul, hP0_idem]
  have hr_bound : (r : ℝ) / H ≤ 1 / b + 1 / (H : ℝ) := by
    rcases Nat.eq_zero_or_pos H with rfl | hHpos
    · simp only [Nat.cast_zero, div_zero, add_zero]
      positivity
    · have hlt : (r : ℝ) < (H : ℝ) / b + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hHpos' : (0 : ℝ) < H := Nat.cast_pos.mpr hHpos
      rw [div_le_iff₀ hHpos']
      calc
        (r : ℝ) ≤ (H : ℝ) / b + 1 := hlt.le
        _ = (1 / b + 1 / (H : ℝ)) * (H : ℝ) := by field_simp [hb.ne', hHpos'.ne']
  let F : X → Fin H → ℂ := fun x j => f (S^[j.1] x)
  have hf : ∀ i : Fin H, MemLp (fun x => F x i) 2 μ :=
    fun i => (Lp.memLp f).comp_measurePreserving (hS.iterate i.val)
  have htr_eq (w : Y) : (Praw w).trace.re =
      ∑ ℓ : Fin H, ψind ((wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ) := by
    change (P0 w).transpose.trace.re = _
    rw [Matrix.trace_transpose]
    change ((wordGramMatrix_isHermitian μ S π f H w).cfc ψind).trace.re = _
    rw [hermitian_cfc_trace, Complex.re_sum]
    simp
  have htr_nonneg (w : Y) : 0 ≤ (Praw w).trace.re := by
    rw [htr_eq]
    refine Finset.sum_nonneg fun ℓ _ => ?_
    by_cases hx : b ^ 2 < (wordGramMatrix_isHermitian μ S π f H w).eigenvalues ℓ <;>
      simp [ψind, hx]
  have htr_le_ae : ∀ᵐ w ∂(μ.map π),
      (Praw w).trace.re ≤
        (∫ x, coordEnergy (F x) ∂(condDistrib id π μ w)) / b ^ 2 := by
    filter_upwards [fiber_representatives hπ (fun i x => F x i) hf] with w hw
    obtain ⟨v, hv⟩ := hw
    have hG := wordGramMatrix_isHermitian μ S π f H w
    have he : (∫ x, coordEnergy (F x) ∂(condDistrib id π μ w)) =
        ∑ ℓ : Fin H, hG.eigenvalues ℓ := by
      rw [(energy_repr v F hv).2]
      have hcol := gram_cfc_col_sum hG v (fiber_gram f w v hv) (fun _ => 1)
      simp only [hermitian_cfc_one, one_pow, one_mul] at hcol
      rw [← hcol]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm
        simp [hm]
      · simp
    rw [htr_eq, he, Finset.sum_div]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hlam : 0 ≤ hG.eigenvalues ℓ := by
      rw [← eigen_column_sq hG v (fiber_gram f w v hv) ℓ]
      exact sq_nonneg _
    by_cases hgt : b ^ 2 < hG.eigenvalues ℓ
    · simp only [ψind, hgt, ↓reduceIte]
      exact (one_le_div (pow_pos hb 2)).mpr hgt.le
    · simp only [ψind, hgt, ↓reduceIte]
      exact div_nonneg hlam (sq_nonneg b)
  have hE_bound : (μ E).toReal ≤ ‖f‖ ^ 2 * (1 / b) := by
    rcases Nat.eq_zero_or_pos H with rfl | hHpos
    · have hEY_empty : EY = ∅ := by
        ext w
        simp [EY]
      have hE_empty : E = ∅ := by simp [E, hEY_empty]
      rw [hE_empty, measure_empty, ENNReal.toReal_zero]
      positivity
    · have hHpos' : (0 : ℝ) < H := Nat.cast_pos.mpr hHpos
      have hr_ge : (H : ℝ) / b ≤ (r : ℝ) := Nat.le_ceil _
      have hr_pos : (0 : ℝ) < r := lt_of_lt_of_le (div_pos hHpos' hb) hr_ge
      have hdom_int : Integrable
          (fun w => (∫ x, coordEnergy (F x) ∂(condDistrib id π μ w)) / b ^ 2)
          (μ.map π) := (fiber_integral hπ (orbit_energy hS f H).1).1.div_const (b ^ 2)
      have htr_int : Integrable (fun w => (Praw w).trace.re) (μ.map π) := by
        refine hdom_int.mono' htr_meas.aestronglyMeasurable ?_
        filter_upwards [htr_le_ae] with w hw
        rw [Real.norm_eq_abs, abs_of_nonneg (htr_nonneg w)]
        exact hw
      have hmarkov : (r : ℝ) * (μ E).toReal ≤ ((H : ℝ) * ‖f‖ ^ 2) / b ^ 2 := by
        have h1 : (r : ℝ) * (μ E).toReal = ∫ _w in EY, (r : ℝ) ∂(μ.map π) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def,
            Measure.map_apply hπ hEY]
        rw [h1]
        calc
          (∫ _w in EY, (r : ℝ) ∂(μ.map π))
            ≤ ∫ w in EY, (Praw w).trace.re ∂(μ.map π) := by
              refine integral_mono_ae (integrable_const _).integrableOn htr_int.integrableOn ?_
              filter_upwards [ae_restrict_mem hEY] with w hw
              exact hw.le
          _ ≤ ∫ w, (Praw w).trace.re ∂(μ.map π) :=
              setIntegral_le_integral htr_int (Eventually.of_forall htr_nonneg)
          _ ≤ ∫ w, (∫ x, coordEnergy (F x) ∂(condDistrib id π μ w)) / b ^ 2 ∂(μ.map π) :=
              integral_mono_ae htr_int hdom_int htr_le_ae
          _ = ((H : ℝ) * ‖f‖ ^ 2) / b ^ 2 := by
              rw [integral_div, fiber_integral_total hπ (orbit_energy hS f H).1,
                (orbit_energy hS f H).2]
      have hstep : (μ E).toReal ≤ ((H : ℝ) * ‖f‖ ^ 2) / ((r : ℝ) * b ^ 2) := by
        rw [le_div_iff₀ (mul_pos hr_pos (pow_pos hb 2))]
        have := (le_div_iff₀ (pow_pos hb 2)).mp hmarkov
        linarith
      refine hstep.trans ?_
      have hratio : (H : ℝ) / ((r : ℝ) * b ^ 2) ≤ 1 / b := by
        rw [div_le_div_iff₀ (mul_pos hr_pos (pow_pos hb 2)) hb]
        have := (div_le_iff₀ hb).mp hr_ge
        nlinarith [sq_nonneg b]
      calc
        ((H : ℝ) * ‖f‖ ^ 2) / ((r : ℝ) * b ^ 2)
          = ‖f‖ ^ 2 * ((H : ℝ) / ((r : ℝ) * b ^ 2)) := by ring
        _ ≤ ‖f‖ ^ 2 * (1 / b) := mul_le_mul_of_nonneg_left hratio (sq_nonneg _)
  refine ⟨r, P, E, hgood, hr_bound, hE_bound, ?_⟩
  intro hHpos
  have hHpos' : (0 : ℝ) < H := Nat.cast_pos.mpr hHpos
  let B : Y × X → ℝ := fun p => coordEnergy (F p.2 - (P p.1).mulVec (F p.2))
  let J : X → Y × X := fun x => (π x, id x)
  have hJ : Measurable J := by unfold J; fun_prop
  have hFm : ∀ i, Measurable (fun x => F x i) :=
    fun i => (Lp.stronglyMeasurable f).measurable.comp (S.measurable.iterate i.val)
  have hBm : Measurable B := by
    have heq : B = fun p => coordEnergy (((1 : Matrix (Fin H) (Fin H) ℂ) - P p.1).mulVec (F p.2)) := by
      ext p
      simp only [B, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [heq]
    exact measurable_projected_energy (fun p : Y × X => 1 - P p.1) (fun p => F p.2)
      (fun i j => measurable_const.sub ((hgood.1 i j).comp measurable_fst))
      (fun i => (hFm i).comp measurable_snd)
  have hB_int_x : Integrable (fun x => B (J x)) μ := by
    have hA := (orbit_energy hS f H).1
    refine (hA.sub (projected_energy_integrable hπ P hgood F hFm hA)).congr ?_
    filter_upwards with x
    change coordEnergy (F x) - coordEnergy ((P (π x)).mulVec (F x)) =
      coordEnergy (F x - (P (π x)).mulVec (F x))
    linarith [projection_split _ (hgood.2 (π x)).1 (hgood.2 (π x)).2.1 (F x)]
  have hBi : Integrable B (μ.map J) :=
    (integrable_map_measure hBm.aestronglyMeasurable hJ.aemeasurable).mpr hB_int_x
  have hid : AEMeasurable (id : X → X) μ := measurable_id.aemeasurable
  have hBbase : Integrable (fun w => ∫ x, B (w, x) ∂(condDistrib id π μ w)) (μ.map π) :=
    hBi.integral_condDistrib_map hπ.aemeasurable hid
  let En : Y → ℝ := fun w => ∫ x, coordEnergy (F x) ∂(condDistrib id π μ w)
  have hEn_int : Integrable En (μ.map π) := (fiber_integral hπ (orbit_energy hS f H).1).1
  have hclip_int : Integrable (wordClippedSum μ S π f H b) (μ.map π) :=
    wordClippedSum_integrable hS hπ f b hb.le H
  have hle_ae : ∀ᵐ w ∂(μ.map π),
      (∫ x, B (w, x) ∂(condDistrib id π μ w)) ≤
        En w - wordClippedSum μ S π f H b w + EY.indicator En w := by
    filter_upwards [fiber_representatives hπ (fun i x => F x i) hf] with w hw
    obtain ⟨v, hv⟩ := hw
    have hG := wordGramMatrix_isHermitian μ S π f H w
    have hEn_eq : En w = ∑ ℓ : Fin H, hG.eigenvalues ℓ := by
      unfold En
      rw [(energy_repr v F hv).2]
      have hcol := gram_cfc_col_sum hG v (fiber_gram f w v hv) (fun _ => 1)
      simp only [hermitian_cfc_one, one_pow, one_mul] at hcol
      rw [← hcol]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm
        simp [hm]
      · simp
    by_cases hwe : w ∈ EY
    · have hB_eq : (∫ x, B (w, x) ∂(condDistrib id π μ w)) = En w := by
        simp [B, P, hwe, En]
      rw [hB_eq, Set.indicator_of_mem hwe]
      have hclip_le : wordClippedSum μ S π f H b w ≤ En w := by
        rw [hEn_eq]
        unfold wordClippedSum
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have hlam : 0 ≤ hG.eigenvalues ℓ := by
          rw [← eigen_column_sq hG v (fiber_gram f w v hv) ℓ]
          exact sq_nonneg _
        rw [max_eq_right hlam]
        have h1 : max 0 (Real.sqrt (hG.eigenvalues ℓ) - b) ≤ Real.sqrt (hG.eigenvalues ℓ) :=
          max_le (Real.sqrt_nonneg _) (by linarith)
        calc
          _ ≤ (Real.sqrt (hG.eigenvalues ℓ)) ^ 2 :=
            pow_le_pow_left₀ (le_max_left _ _) h1 2
          _ = hG.eigenvalues ℓ := Real.sq_sqrt hlam
      linarith
    · rw [Set.indicator_of_notMem hwe, add_zero]
      let Q0 := hG.cfc (fun x => 1 - ψind x)
      have hQ_eq : (1 : Matrix (Fin H) (Fin H) ℂ) - P w = Q0.transpose := by
        simp only [P, hwe, ↓reduceIte, Praw, Q0]
        have h1t : (1 : Matrix (Fin H) (Fin H) ℂ) = (hG.cfc (fun _ => 1)).transpose := by
          rw [hermitian_cfc_one hG, Matrix.transpose_one]
        rw [h1t, ← Matrix.transpose_sub]
        change (hG.cfc (fun _ => 1) - hG.cfc ψind).transpose = _
        rw [hermitian_cfc_sub]
      have hB_eq : (∫ x, B (w, x) ∂(condDistrib id π μ w)) =
          ∑ ℓ : Fin H, (1 - ψind (hG.eigenvalues ℓ)) ^ 2 * hG.eigenvalues ℓ := by
        have hsub (x : X) : B (w, x) =
            ∑ i : Fin H, ‖∑ j : Fin H, Q0 j i * F x j‖ ^ 2 := by
          change coordEnergy (F x - (P w).mulVec (F x)) = _
          have hmv : F x - (P w).mulVec (F x) = (1 - P w).mulVec (F x) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]
          rw [hmv, hQ_eq]
          unfold coordEnergy
          refine Finset.sum_congr rfl fun i _ => ?_
          change ‖∑ j : Fin H, Q0.transpose i j * F x j‖ ^ 2 = _
          rfl
        simp_rw [hsub]
        have hint (i : Fin H) :
            Integrable (fun x => ‖∑ j : Fin H, Q0 j i * F x j‖ ^ 2)
              (condDistrib id π μ w) := by
          have hmem : MemLp (fun x => ∑ j : Fin H, Q0 j i * F x j) 2
              (condDistrib id π μ w) :=
            (memLp_congr_ae (by
              filter_upwards [lp_sum_ae Finset.univ (fun j => Q0 j i) v,
                ae_all_iff.mpr hv] with x hx hy
              rw [hx]
              exact Finset.sum_congr rfl fun j _ => by rw [hy j])).mp (Lp.memLp _)
          exact lp_sq_integrable hmem
        rw [integral_finsetSum Finset.univ fun i _ => hint i]
        calc
          _ = ∑ i : Fin H, ‖∑ j : Fin H, Q0 j i • v j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (sum_sq_repr v (fun j x => F x j) hv (fun j => Q0 j i)).symm
          _ = _ := gram_cfc_col_sum hG v (fiber_gram f w v hv) (fun x => 1 - ψind x)
      rw [hB_eq, hEn_eq]
      unfold wordClippedSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      have hlam : 0 ≤ hG.eigenvalues ℓ := by
        rw [← eigen_column_sq hG v (fiber_gram f w v hv) ℓ]
        exact sq_nonneg _
      rw [max_eq_right hlam]
      by_cases hgt : b ^ 2 < hG.eigenvalues ℓ
      · simp only [ψind, hgt, ↓reduceIte, sub_self, zero_pow two_ne_zero, zero_mul]
        have h1 : max 0 (Real.sqrt (hG.eigenvalues ℓ) - b) ≤ Real.sqrt (hG.eigenvalues ℓ) :=
          max_le (Real.sqrt_nonneg _) (by linarith)
        have h2 : (max 0 (Real.sqrt (hG.eigenvalues ℓ) - b)) ^ 2 ≤ hG.eigenvalues ℓ := by
          calc
            _ ≤ (Real.sqrt (hG.eigenvalues ℓ)) ^ 2 :=
              pow_le_pow_left₀ (le_max_left _ _) h1 2
            _ = hG.eigenvalues ℓ := Real.sq_sqrt hlam
        linarith
      · simp only [ψind, hgt, ↓reduceIte, sub_zero, one_pow, one_mul]
        have hle : Real.sqrt (hG.eigenvalues ℓ) ≤ b := by
          rw [Real.sqrt_le_iff]
          exact ⟨hb.le, le_of_not_gt hgt⟩
        rw [max_eq_left (sub_nonpos.mpr hle), zero_pow two_ne_zero, sub_zero]
  have hmiss_eq : missed μ S π f H P =
      (H : ℝ)⁻¹ * ∫ w, ∫ x, B (w, x) ∂(condDistrib id π μ w) ∂(μ.map π) := by
    unfold missed
    congr 1
    calc
      (∫ x, ‖orbitWord S f H x -
          WithLp.toLp 2 ((P (π x)).mulVec (orbitWord S f H x).ofLp)‖ ^ 2 ∂μ)
        = ∫ x, B (J x) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          exact coordEnergy_eq_norm (F x - (P (π x)).mulVec (F x))
      _ = ∫ p, B p ∂(μ.map J) :=
          (integral_map hJ.aemeasurable hBm.aestronglyMeasurable).symm
      _ = _ := joint_integral hπ B hBi
  rw [hmiss_eq]
  have hmain : (∫ w, ∫ x, B (w, x) ∂(condDistrib id π μ w) ∂(μ.map π)) ≤
      (H : ℝ) * ‖f‖ ^ 2 - (∫ w, wordClippedSum μ S π f H b w ∂(μ.map π)) +
        (∫ x in E, ∑ j : Fin H, ‖f (S^[j.1] x)‖ ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ w, (En w - wordClippedSum μ S π f H b w + EY.indicator En w) ∂(μ.map π) :=
        integral_mono_ae hBbase ((hEn_int.sub hclip_int).add (hEn_int.indicator hEY)) hle_ae
      _ = (∫ w, En w ∂(μ.map π)) - (∫ w, wordClippedSum μ S π f H b w ∂(μ.map π)) +
          (∫ w, EY.indicator En w ∂(μ.map π)) := by
        have hsub_int : Integrable (fun w => En w - wordClippedSum μ S π f H b w) (μ.map π) :=
          hEn_int.sub hclip_int
        rw [integral_add hsub_int (hEn_int.indicator hEY),
          integral_sub hEn_int hclip_int]
      _ = _ := by
        have h1 : (∫ w, En w ∂(μ.map π)) = (H : ℝ) * ‖f‖ ^ 2 := by
          rw [fiber_integral_total hπ (orbit_energy hS f H).1, (orbit_energy hS f H).2]
        have h2 : (∫ w, EY.indicator En w ∂(μ.map π)) =
            ∫ x in E, ∑ j : Fin H, ‖f (S^[j.1] x)‖ ^ 2 ∂μ := by
          rw [integral_indicator hEY]
          exact (fiber_integral hπ (orbit_energy hS f H).1).2 EY hEY
        rw [h1, h2]
  calc
    (H : ℝ)⁻¹ * (∫ w, ∫ x, B (w, x) ∂(condDistrib id π μ w) ∂(μ.map π))
      ≤ (H : ℝ)⁻¹ * ((H : ℝ) * ‖f‖ ^ 2 -
          (∫ w, wordClippedSum μ S π f H b w ∂(μ.map π)) +
          (∫ x in E, ∑ j : Fin H, ‖f (S^[j.1] x)‖ ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = ‖f‖ ^ 2 - clipped μ S π f b H + localMass μ S f H E := by
        unfold clipped localMass
        have hHne : (H : ℝ) ≠ 0 := hHpos'.ne'
        field_simp [hHne]

/-! ## From finite windows to the exact distance -/

private lemma convex_norm_sq_bound
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖t • x + (1 - t) • y‖ ^ 2 ≤ t * ‖x‖ ^ 2 + (1 - t) * ‖y‖ ^ 2 := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have h := norm_add_le (t • x) ((1 - t) • y)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ht, abs_of_nonneg hs] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  refine hsq.trans ?_
  have haux := mul_nonneg (mul_nonneg ht hs) (sq_nonneg (‖x‖ - ‖y‖))
  nlinarith

private lemma window_recovery
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (hsemi : ∀ x : X, π (S x) = T (π x))
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b)
    (H : ℕ) (hH : 0 < H) (N : ℕ) :
    ∃ v ∈ window μ S π b N,
      ‖f - v‖ ^ 2 ≤ clipped μ S π f b H +
        (2 * (N : ℝ) * ‖f‖ ^ 2) / H := by
  obtain ⟨u, hu, hw⟩ := clipped_average hS hπ hsemi f b hb H hH
  let k : ℝ := 2 * (N : ℝ) / H
  let t : ℝ := (1 + k)⁻¹
  have hk : 0 ≤ k := by unfold k; positivity
  have hk' : 0 < 1 + k := by positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have htk : t * (1 + k) = 1 := inv_mul_cancel₀ hk'.ne'
  have ht' : t ≤ 1 := by nlinarith [mul_nonneg ht hk]
  have htk' : 1 - t ≤ k := by
    nlinarith [mul_le_mul_of_nonneg_right ht' hk]
  refine ⟨t • u, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := window_operators hS hπ N
    apply (hA b hb _).mpr
    intro p hp
    have hub := (hA ((1 + k) * b) (mul_nonneg hk'.le hb) u).mp (hw N) p hp
    let L := p.1.restrictScalars ℝ
    change ‖L (t • u)‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    change t * ‖p.1 u‖ ≤ _
    calc
      _ ≤ t * ((1 + k) * b * |p.2|) :=
        mul_le_mul_of_nonneg_left hub ht
      _ = t * (1 + k) * (b * |p.2|) := by ring
      _ = b * |p.2| := by rw [htk, one_mul]
  · have he : f - t • u = t • (f - u) + (1 - t) • f := by
      module
    rw [he]
    calc
      _ ≤ t * ‖f - u‖ ^ 2 + (1 - t) * ‖f‖ ^ 2 :=
        convex_norm_sq_bound _ _ t ht ht'
      _ ≤ ‖f - u‖ ^ 2 + k * ‖f‖ ^ 2 := by
        exact add_le_add
          (mul_le_of_le_one_left (sq_nonneg _) ht')
          (mul_le_mul_of_nonneg_right htk' (sq_nonneg _))
      _ ≤ clipped μ S π f b H + k * ‖f‖ ^ 2 :=
        add_le_add_left hu _
      _ = _ := by unfold k; ring

private lemma clipped_upper
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b)
    (H : ℕ) (hH : 0 < H) :
    clipped μ S π f b H ≤ (Metric.infDist f (condBesselBall μ S π b)) ^ 2 := by
  have hne : (condBesselBall μ S π b).Nonempty :=
    ⟨0, zero_mem_ball hS hπ b hb⟩
  have hle : Real.sqrt (clipped μ S π f b H) ≤
      Metric.infDist f (condBesselBall μ S π b) := by
    refine (Metric.le_infDist hne).mpr ?_
    intro u hu
    rw [dist_eq_norm]
    exact Real.sqrt_le_iff.mpr
      ⟨norm_nonneg _, clipped_le_dist_sq hS hπ f b hb H hH u hu⟩
  exact (Real.sqrt_le_iff.mp hle).2

private lemma clipped_limit
    (hS : MeasurePreserving S μ μ) (hπ : Measurable π)
    (hsemi : ∀ x : X, π (S x) = T (π x))
    (f : Lp ℂ 2 μ) (b : ℝ) (hb : 0 ≤ b) :
    Tendsto (clipped μ S π f b) atTop
      (𝓝 ((Metric.infDist f (condBesselBall μ S π b)) ^ 2)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨r, har, hr⟩ := exists_between ha
    by_contra hn
    have hhit : ∀ N, ∃ v ∈ window μ S π b N, ‖f - v‖ ^ 2 ≤ r := by
      intro N
      have herr : Tendsto (fun H : ℕ => (2 * (N : ℝ) * ‖f‖ ^ 2) / H)
          atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
          (tendsto_const_nhds (x := 2 * (N : ℝ) * ‖f‖ ^ 2)).mul
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop (R := ℝ)))
      by_contra hno
      apply hn
      filter_upwards [eventually_gt_atTop 0,
        herr.eventually (gt_mem_nhds (sub_pos.mpr har))] with H hH he
      obtain ⟨v, hv, hd⟩ := window_recovery hS hπ hsemi f b hb H hH N
      by_contra hle
      exact hno ⟨v, hv, by linarith [le_of_not_gt hle]⟩
    obtain ⟨v, hv, hd⟩ := nested_convex_hit (window μ S π b)
      (window_closed hS hπ b hb) (window_convex hS hπ b hb)
      (window_antitone μ S π b) f r hhit
    have hmem := (ball_iff_windows b hb v).mpr hv
    have hdist : Metric.infDist f (condBesselBall μ S π b) ≤ dist f v := by
      apply Metric.infDist_le_dist_of_mem
      exact hmem
    rw [dist_eq_norm] at hdist
    have hs := pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
    exact (not_le_of_gt hr) (hs.trans hd)
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with H hH
    exact lt_of_le_of_lt (clipped_upper hS hπ f b hb H hH) ha

/-! ## Uniform integrability of the normalized word energies -/

private noncomputable def excess (f : Lp ℂ 2 μ) (K : ℝ) (x : X) : ℝ :=
  max (‖f x‖ ^ 2 - K) 0

omit [StandardBorelSpace X] [Nonempty X] in
private lemma excess_integrable (f : Lp ℂ 2 μ) (K : ℝ) :
    Integrable (excess f K) μ := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    lp_sq_integrable (Lp.memLp f)
  have hj := hi.sub (integrable_const K)
  refine ((hj.norm.add hj).const_mul (1 / 2 : ℝ)).congr ?_
  filter_upwards with x
  change (1 / 2 : ℝ) * (‖‖f x‖ ^ 2 - K‖ + (‖f x‖ ^ 2 - K)) =
    max (‖f x‖ ^ 2 - K) 0
  rw [Real.norm_eq_abs]
  rcases le_total (‖f x‖ ^ 2 - K) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]
    ring
  · rw [abs_of_nonneg h, max_eq_left h]
    ring

omit [StandardBorelSpace X] [Nonempty X] in
private lemma excess_limit (f : Lp ℂ 2 μ) :
    Tendsto (fun n : ℕ => ∫ x, excess f n x ∂μ) atTop (𝓝 0) := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) μ :=
    lp_sq_integrable (Lp.memLp f)
  have h : Tendsto (fun n : ℕ => ∫ x, excess f n x ∂μ) atTop
      (𝓝 (∫ _x : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖f x‖ ^ 2) (fun n => (excess_integrable f n).aestronglyMeasurable)
      hi ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ excess f n x from le_max_right _ _)]
      exact max_le (sub_le_self _ (Nat.cast_nonneg _)) (sq_nonneg _)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (‖f x‖ ^ 2))] with n hn
      exact (max_eq_right (sub_nonpos.mpr hn)).symm
  simpa using h

omit [StandardBorelSpace X] [Nonempty X] in
private lemma localMass_le (hS : MeasurePreserving S μ μ)
    (f : Lp ℂ 2 μ) (H : ℕ) (hH : 0 < H)
    (E : Set X) (K : ℝ) :
    localMass μ S f H E ≤
      (μ E).toReal * K + ∫ x, excess f K x ∂μ := by
  have hi' : ∀ j : Fin H, Integrable (fun x => ‖f (S^[j.1] x)‖ ^ 2) μ :=
    fun j => lp_sq_integrable
      ((Lp.memLp f).comp_measurePreserving (hS.iterate j.1))
  have hj : ∀ j : Fin H, (∫ x in E, ‖f (S^[j.1] x)‖ ^ 2 ∂μ) ≤
      (μ E).toReal * K + ∫ x, excess f K x ∂μ := by
    intro j
    have hm := hS.iterate j.1
    have ht : Integrable (fun x => excess f K (S^[j.1] x)) μ :=
      memLp_one_iff_integrable.mp
        ((memLp_one_iff_integrable.mpr (excess_integrable f K)).comp_measurePreserving hm)
    have he : (∫ x, excess f K (S^[j.1] x) ∂μ) =
        ∫ x, excess f K x ∂μ := by
      calc
        _ = ∫ x, excess f K x ∂(μ.map (S^[j.1])) := by
          symm
          apply integral_map hm.measurable.aemeasurable
          rw [hm.map_eq]
          exact (excess_integrable f K).aestronglyMeasurable
        _ = _ := by rw [hm.map_eq]
    calc
      _ ≤ ∫ x in E, K + excess f K (S^[j.1] x) ∂μ := by
        apply integral_mono (hi' j).integrableOn
          ((integrable_const K).add ht).integrableOn
        intro x
        change ‖f (S^[j.1] x)‖ ^ 2 ≤ K + max (‖f (S^[j.1] x)‖ ^ 2 - K) 0
        linarith [le_max_left (‖f (S^[j.1] x)‖ ^ 2 - K) (0 : ℝ)]
      _ = (μ E).toReal * K + ∫ x in E, excess f K (S^[j.1] x) ∂μ := by
        rw [integral_add (integrable_const K) ht.integrableOn,
          setIntegral_const, smul_eq_mul]
        rfl
      _ ≤ (μ E).toReal * K + ∫ x, excess f K (S^[j.1] x) ∂μ := by
        apply add_le_add_right
        exact setIntegral_le_integral ht
          (Eventually.of_forall fun x => le_max_right _ _)
      _ = _ := by rw [he]
  unfold localMass
  rw [integral_finsetSum _ fun j _ => (hi' j).integrableOn]
  calc
    _ ≤ (H : ℝ)⁻¹ * ∑ _j : Fin H,
        ((μ E).toReal * K + ∫ x, excess f K x ∂μ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum fun j _ => hj j
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by positivity : (H : ℝ) ≠ 0)]

omit [StandardBorelSpace X] [Nonempty X] in
private lemma localMass_limit (hS : MeasurePreserving S μ μ)
    (f : Lp ℂ 2 μ) (E : ℕ → Set X)
    (hE : Tendsto (fun H => (μ (E H)).toReal) atTop (𝓝 0)) :
    Tendsto (fun H => localMass μ S f H (E H)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards with H
    apply lt_of_lt_of_le ha
    unfold localMass
    exact mul_nonneg (by positivity)
      (integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _)
  · intro a ha
    obtain ⟨n, hn⟩ := ((excess_limit f).eventually
      (gt_mem_nhds (half_pos ha))).exists
    have ht : Tendsto (fun H => (μ (E H)).toReal * (n : ℝ))
        atTop (𝓝 0) := by
      simpa using hE.mul_const (n : ℝ)
    filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds (half_pos ha))]
      with H hH hsmall
    have hle := localMass_le hS f H hH (E H) n
    linarith

/-! ## Orthogonality and distances to all Bessel balls -/

private lemma orth_dist (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) (f : Lp ℂ 2 μ)
    (hf : f ∈ besselOrthSubspace μ S π) (b : ℝ) (hb : 0 ≤ b) :
    Metric.infDist f (condBesselBall μ S π b) = ‖f‖ := by
  have hz := zero_mem_ball hS hπ b hb
  apply le_antisymm
  · have h : Metric.infDist f (condBesselBall μ S π b) ≤ dist f 0 := by
      apply Metric.infDist_le_dist_of_mem
      exact hz
    simpa using h
  · refine (Metric.le_infDist ⟨0, hz⟩).mpr ?_
    intro u hu
    have hall : u ∈ condBesselAllSet μ S π :=
      Set.mem_iUnion.mpr ⟨b, hu⟩
    have hspan : u ∈ Submodule.span ℂ (condBesselAllSet μ S π) :=
      Submodule.subset_span hall
    have hB : u ∈ besselSubspace μ S π :=
      (Submodule.span ℂ (condBesselAllSet μ S π)).le_topologicalClosure hspan
    change ∀ v ∈ besselSubspace μ S π, ⟪v, f⟫_ℂ = 0 at hf
    have hi := norm_sub_sq (𝕜 := ℂ) u f
    rw [hf u hB] at hi
    simp only [map_zero, mul_zero, sub_zero] at hi
    rw [dist_eq_norm, norm_sub_rev]
    nlinarith [norm_nonneg f, norm_nonneg (u - f), sq_nonneg ‖u‖]

private lemma inner_zero_of_minimal
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f u : E) (h : ∀ c : ℂ, ‖f‖ ^ 2 ≤ ‖f - c • u‖ ^ 2) :
    ⟪u, f⟫_ℂ = 0 := by
  by_cases hu : u = 0
  · simp [hu]
  let a : ℝ := ‖u‖ ^ 2
  let z : ℂ := ⟪u, f⟫_ℂ
  let c : ℂ := z / (a : ℂ)
  have ha : 0 < a := pow_pos (norm_pos_iff.mpr hu) 2
  have hi : ⟪c • u, f⟫_ℂ = ((‖z‖ ^ 2 / a : ℝ) : ℂ) := by
    rw [inner_smul_left]
    change starRingEnd ℂ (z / (a : ℂ)) * z = _
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      mul_comm _ z, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
  have hn : ‖c • u‖ ^ 2 = ‖z‖ ^ 2 / a := by
    rw [norm_smul, mul_pow]
    change ‖z / (a : ℂ)‖ ^ 2 * a = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    field_simp
  have hh := h c
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), hi, hn] at hh
  have hre : RCLike.re (((‖z‖ ^ 2 / a : ℝ) : ℂ)) = ‖z‖ ^ 2 / a := by
    rfl
  rw [hre] at hh
  by_contra hz
  have hz' : 0 < ‖z‖ ^ 2 / a := div_pos (pow_pos (norm_pos_iff.mpr hz) 2) ha
  linarith

private lemma orth_of_dist_sq (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) (f : Lp ℂ 2 μ)
    (hd : ∀ b : ℝ, 0 ≤ b →
      ‖f‖ ^ 2 ≤ (Metric.infDist f (condBesselBall μ S π b)) ^ 2) :
    f ∈ besselOrthSubspace μ S π := by
  have hgen : ∀ u ∈ condBesselAllSet μ S π, ⟪u, f⟫_ℂ = 0 := by
    intro u hu
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hu
    apply inner_zero_of_minimal
    intro c
    have hmem := smul_mem_ball hS hπ hb c
    have hle : Metric.infDist f (condBesselBall μ S π (‖c‖ * b)) ≤ dist f (c • u) := by
      apply Metric.infDist_le_dist_of_mem
      exact hmem
    rw [dist_eq_norm] at hle
    exact (hd _ (mul_nonneg (norm_nonneg c) hb.1)).trans
      (pow_le_pow_left₀ Metric.infDist_nonneg hle 2)
  let Z : Set (Lp ℂ 2 μ) := {u | ⟪u, f⟫_ℂ = 0}
  have hclosed : IsClosed Z := by
    exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hspan : (↑(Submodule.span ℂ (condBesselAllSet μ S π)) :
      Set (Lp ℂ 2 μ)) ⊆ Z := by
    intro u hu
    change u ∈ Submodule.span ℂ (condBesselAllSet μ S π) at hu
    change ⟪u, f⟫_ℂ = 0
    induction hu using Submodule.span_induction with
    | mem x hx => exact hgen x hx
    | zero => simp
    | add x y hx hy ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
    | smul a x hx ih => rw [inner_smul_left, ih, mul_zero]
  change ∀ u ∈ besselSubspace μ S π, ⟪u, f⟫_ℂ = 0
  intro u hu
  exact closure_minimal hspan hclosed hu

/-! ## Characterization by sublinear word approximation -/

private lemma orth_of_approx (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) (f : Lp ℂ 2 μ)
    (hlim : ∀ b : ℝ, 0 ≤ b → Tendsto (clipped μ S π f b) atTop
      (𝓝 ((Metric.infDist f (condBesselBall μ S π b)) ^ 2)))
    (hf : HasSublinearWordApprox μ S π f) :
    f ∈ besselOrthSubspace μ S π := by
  obtain ⟨r, P, hr, hm, hp, he⟩ := hf
  have he' : Tendsto (fun H => missed μ S π f H (P H)) atTop (𝓝 0) := he
  apply orth_of_dist_sq hS hπ f
  intro b hb
  let D := (Metric.infDist f (condBesselBall μ S π b)) ^ 2
  have hδ : ∀ δ : ℝ, 0 < δ → ‖f‖ ^ 2 ≤ (1 + δ) * D := by
    intro δ hδ
    have hc : Tendsto (fun H => (1 + δ) * clipped μ S π f b H) atTop
        (𝓝 ((1 + δ) * D)) := (hlim b hb).const_mul _
    have hr' : Tendsto (fun H => (1 + 1 / δ) * b ^ 2 * ((r H : ℝ) / H))
        atTop (𝓝 0) := by
      simpa using hr.const_mul ((1 + 1 / δ) * b ^ 2)
    have ht : Tendsto (fun H => missed μ S π f H (P H) +
        ((1 + δ) * clipped μ S π f b H +
          (1 + 1 / δ) * b ^ 2 * ((r H : ℝ) / H))) atTop
        (𝓝 ((1 + δ) * D)) := by
      simpa only [zero_add, add_zero] using he'.add (hc.add hr')
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with H hH
    exact projection_energy_bound hS hπ f b hb H (r H) hH
      (P H) ⟨hm H, hp H⟩ δ hδ
  have ht : Tendsto (fun n => (1 + step n) * D) atTop (𝓝 D) := by
    simpa using (step_lim.const_add 1).mul_const D
  exact ge_of_tendsto ht (Eventually.of_forall fun n => hδ _ (step_pos n))

private lemma approx_of_orth (hS : MeasurePreserving S μ μ)
    (hπ : Measurable π) (f : Lp ℂ 2 μ)
    (hlim : ∀ b : ℝ, 0 ≤ b → Tendsto (clipped μ S π f b) atTop
      (𝓝 ((Metric.infDist f (condBesselBall μ S π b)) ^ 2)))
    (hf : f ∈ besselOrthSubspace μ S π) :
    HasSublinearWordApprox μ S π f := by
  have ha : ∀ n : ℕ, Tendsto (clipped μ S π f ((n : ℝ) + 1))
      atTop (𝓝 (‖f‖ ^ 2)) := by
    intro n
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    have h := hlim _ hn
    rw [orth_dist hS hπ f hf _ hn] at h
    exact h
  obtain ⟨k, hk, hclip⟩ := slow_diagonal
    (fun n : ℕ => clipped μ S π f ((n : ℝ) + 1)) (‖f‖ ^ 2) ha
  let b : ℕ → ℝ := fun H => (k H : ℝ) + 1
  have hb : ∀ H, 0 < b H := fun H => by unfold b; positivity
  have hbinv : Tendsto (fun H => 1 / b H) atTop (𝓝 0) := step_lim.comp hk
  choose r P E hP hr hE hmiss using
    fun H => spectral_cut hS hπ f (b H) (hb H) H
  have hr' : Tendsto (fun H => (r H : ℝ) / H) atTop (𝓝 0) := by
    have hu : Tendsto (fun H : ℕ => 1 / b H + 1 / (H : ℝ))
        atTop (𝓝 0) := by
      simpa using hbinv.add tendsto_one_div_atTop_nhds_zero_nat
    exact squeeze_zero (fun H => by positivity) hr hu
  have hE' : Tendsto (fun H => (μ (E H)).toReal) atTop (𝓝 0) := by
    have hu : Tendsto (fun H => ‖f‖ ^ 2 * (1 / b H)) atTop (𝓝 0) := by
      simpa using hbinv.const_mul (‖f‖ ^ 2)
    exact squeeze_zero (fun H => ENNReal.toReal_nonneg) hE hu
  have hm := localMass_limit hS f E hE'
  have hc : Tendsto (fun H => ‖f‖ ^ 2 - clipped μ S π f (b H) H)
      atTop (𝓝 0) := by
    rw [← sub_self (‖f‖ ^ 2)]
    exact (tendsto_const_nhds (x := ‖f‖ ^ 2)).sub hclip
  have hu : Tendsto (fun H => ‖f‖ ^ 2 - clipped μ S π f (b H) H +
      localMass μ S f H (E H)) atTop (𝓝 0) := by
    simpa only [add_zero] using hc.add hm
  have he : Tendsto (fun H => missed μ S π f H (P H)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hu
    · exact Eventually.of_forall fun H => missed_nonneg f H (P H)
    · filter_upwards [eventually_gt_atTop 0] with H hH
      exact hmiss H hH
  exact ⟨r, P, hr', fun H => (hP H).1, fun H => (hP H).2, he⟩

end

/-- **Proposition 3 (`prop:word-distance`, §3)**:
For any invertible probability-preserving system `(X, μ, S)` with standard Borel factor
`(Y, π, T)` and any `f ∈ L²(μ)`:
1. For every `b ≥ 0`, the squared `L²`-distance from `f` to the conditional Bessel ball `K_b`
   equals `lim_{H → ∞} H⁻¹ ∫ ∑_{ℓ=1}^H (s_ℓ(w) - b)_+^2 d(μ.map π)(w)`.
2. `f ∈ D = Bᗮ` if and only if `HasSublinearWordApprox μ S π f`. -/
theorem proposition_3_word_distance
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (T : Y ≃ᵐ Y) (hπ : Measurable π) (hsemi : ∀ x : X, π (S x) = T (π x))
    (f : Lp ℂ 2 μ) :
    (∀ b : ℝ, 0 ≤ b →
      Tendsto (fun H : ℕ => (H : ℝ)⁻¹ * ∫ w : Y, wordClippedSum μ S π f H b w ∂(μ.map π))
        atTop (𝓝 ((Metric.infDist f (condBesselBall μ S π b)) ^ 2))) ∧
    (f ∈ besselOrthSubspace μ S π ↔ HasSublinearWordApprox μ S π f) := by
  have hlim := clipped_limit hS hπ hsemi f
  exact ⟨hlim, approx_of_orth hS hπ f hlim, orth_of_approx hS hπ f hlim⟩

end SpectralErgodicAverages
