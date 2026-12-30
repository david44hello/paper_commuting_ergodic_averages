-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import GaussianCocycles.Defs
public import GaussianCocycles.Infra.Birkhoff
public import GaussianCocycles.Infra.Complexify
public import GaussianCocycles.Infra.ErgodicTools
public import GaussianCocycles.Infra.Gaussian
public import GaussianCocycles.Proofs.Lemma2Spectral
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proof of Lemma 2 (`lem:gaussian-pairs`)

Combines the fiberwise ratio identification (`ratio_cov_eq_inner`), the spectral decomposition
and discrete-tail decay (`Proofs.Lemma2Spectral`), and the relative-square continuous-part
argument (`continuous_part_cesaro_ae_zero`) to prove Lemma 2 (`lemma_2_gaussian_pairs_proof`).
-/

@[expose] public section

namespace GaussianCocycles

open MeasureTheory Filter Topology Complex

section Lemma2Helpers

variable {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
  {ν : Measure Z} [IsProbabilityMeasure ν]
  {R : Z ≃ᵐ Z} {hR : MeasurePreserving R ν ν}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {GF : IsonormalGaussianField H Ω ρ} {k : ℕ}

/-- The fiberwise orthogonal ratio operator `V_{i,j}(y) = U_j(R^{-1} y)^{-1} ∘ U_i(R^{-1} y)`
corresponding to pullback by the fiber ratio `D = T_i T_j^{-1}` at base point `y`. -/
noncomputable def ratioOrtho
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) (i j : Fin k) (y : Z) :
    H ≃ₗᵢ[ℝ] H :=
  (F.U i (R.symm y)).trans (F.U j (R.symm y)).symm

/-- The `n`-step fiber pullback vector `u_{i,n}(z)` satisfying
`W(v)(T_i^n(z, ω)) = W(u_{i,n}(z))(ω)` `ρ`-a.e. -/
noncomputable def cocycleVec
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) (i : Fin k) (v : H) : ℕ → Z → H
  | 0, _ => v
  | n + 1, z => F.U i z (cocycleVec F i v n (R z))

lemma cocycleVec_norm (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i : Fin k) (v : H) (n : ℕ) (z : Z) :
    ‖cocycleVec F i v n z‖ = ‖v‖ := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [cocycleVec, LinearIsometryEquiv.norm_map, ih]

lemma cocycleVec_pullback_W (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i : Fin k) (v : H) (n : ℕ) (z : Z) :
    (fun ω : Ω => GF.W v (((F.T i)^[n] (z, ω)).2)) =ᵐ[ρ]
      (fun ω : Ω => GF.W (cocycleVec F i v n z) ω) := by
  induction n generalizing z with
  | zero =>
    exact Filter.Eventually.of_forall fun _ => rfl
  | succ n ih =>
    have hstep : ∀ ω : Ω, ((F.T i)^[n + 1] (z, ω)).2 =
        ((F.T i)^[n] (R z, F.τ i z ω)).2 := fun ω => by
      rw [Function.iterate_succ_apply]
      rfl
    have h1 : (fun ω : Ω => GF.W v (((F.T i)^[n] (R z, F.τ i z ω)).2)) =ᵐ[ρ]
        (fun ω : Ω => GF.W (cocycleVec F i v n (R z)) (F.τ i z ω)) :=
      (F.mp_τ i z).quasiMeasurePreserving.ae_eq_comp (ih (R z))
    have h2 := F.pullback_W i z (cocycleVec F i v n (R z))
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [hstep ω, hω1, hω2]
    rfl

/-- Applying a strongly measurable family of orthogonal operators to a strongly measurable
vector-valued function yields a strongly measurable function. -/
lemma stronglyMeasurable_apply_ortho
    {Z : Type*} [MeasurableSpace Z]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : Z → (H ≃ₗᵢ[ℝ] H))
    (hU : ∀ v : H, StronglyMeasurable (fun z => U z v))
    {g : Z → H} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun z => U z (g z)) := by
  classical
  have happrox : ∀ m : ℕ, StronglyMeasurable (fun z => U z (hg.approx m z)) := by
    intro m
    have heq : (fun z => U z (hg.approx m z)) =
        fun z => ∑ v ∈ (hg.approx m).range,
          Set.indicator ((hg.approx m) ⁻¹' {v}) (fun z => U z v) z := by
      funext z
      rw [Finset.sum_eq_single (hg.approx m z)]
      · rw [Set.indicator_of_mem (Set.mem_preimage.2 rfl)]
      · intro v _ hne
        rw [Set.indicator_of_notMem (by simp [Ne.symm hne])]
      · intro hnot
        exact absurd (SimpleFunc.mem_range_self (hg.approx m) z) hnot
    rw [heq]
    exact Finset.stronglyMeasurable_fun_sum _ fun v _ =>
      (hU v).indicator ((hg.approx m).measurableSet_fiber v)
  refine stronglyMeasurable_of_tendsto atTop happrox (tendsto_pi_nhds.2 fun z => ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim := Metric.tendsto_nhds.1 (hg.tendsto_approx z) ε hε
  filter_upwards [hlim] with m hm
  simpa only [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] using hm

/-- In a separable real Hilbert space, if `z ↦ U z v` is strongly measurable for every `v`, then
`z ↦ (U z).symm v` is also strongly measurable for every `v`. -/
lemma stronglyMeasurable_symm_ortho
    {Z : Type*} [MeasurableSpace Z]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (U : Z → (H ≃ₗᵢ[ℝ] H))
    (hU : ∀ v : H, StronglyMeasurable (fun z => U z v)) (v : H) :
    StronglyMeasurable (fun z => (U z).symm v) := by
  classical
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ H
  have hw_count : Countable w := by
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set w)
        (fun x : w => Metric.ball (x : H) (1 / 2)) := by
      intro x _ y _ hxy
      rw [Function.onFun, Set.disjoint_left]
      intro u hux huy
      have hdist_sq : dist (x : H) (y : H) ^ 2 = 2 := by
        rw [dist_eq_norm, norm_sub_sq_real]
        have hx1 : ‖(x : H)‖ = 1 := by simpa [hb] using b.orthonormal.1 x
        have hy1 : ‖(y : H)‖ = 1 := by simpa [hb] using b.orthonormal.1 y
        have hxy0 : inner ℝ (x : H) (y : H) = 0 := by simpa [hb] using b.orthonormal.2 hxy
        rw [hx1, hy1, hxy0]
        norm_num
      have htri : dist (x : H) (y : H) < 1 := by
        calc dist (x : H) (y : H) ≤ dist (x : H) u + dist u (y : H) := dist_triangle _ _ _
          _ = dist u (x : H) + dist u (y : H) := by rw [dist_comm]
          _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.1 hux) (Metric.mem_ball.1 huy)
          _ = 1 := by norm_num
      nlinarith [dist_nonneg (x := (x : H)) (y := (y : H))]
    have hct := hdisj.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.nonempty_ball.2 (by norm_num))
    exact Set.countable_univ_iff.1 hct
  rcases isEmpty_or_nonempty w with hEmpty | hNonempty
  · have hzero : (fun z => (U z).symm v) = fun _ => (0 : H) := by
      funext z
      have hsum := b.hasSum_repr ((U z).symm v)
      have h0 : HasSum (fun x : w => b.repr ((U z).symm v) x • b x) 0 := by
        simp
      exact hsum.unique h0
    rw [hzero]
    exact stronglyMeasurable_const
  · obtain ⟨e, he⟩ := exists_surjective_nat w
    let S : ℕ → Finset w := fun N => (Finset.range N).image e
    have hterm : ∀ x : w, StronglyMeasurable (fun z => inner ℝ (U z (b x)) v • b x) := by
      intro x
      have hcont : Continuous (fun u : H => inner ℝ u v • b x) :=
        (Continuous.inner continuous_id continuous_const).smul continuous_const
      exact hcont.comp_stronglyMeasurable (hU (b x))
    have hpart : ∀ N : ℕ, StronglyMeasurable (fun z => ∑ x ∈ S N, inner ℝ (U z (b x)) v • b x) :=
      fun N => Finset.stronglyMeasurable_fun_sum _ fun x _ => hterm x
    refine stronglyMeasurable_of_tendsto atTop hpart (tendsto_pi_nhds.2 fun z => ?_)
    have hsum : HasSum (fun x : w => inner ℝ (U z (b x)) v • b x) ((U z).symm v) := by
      convert b.hasSum_repr ((U z).symm v) using 1
      funext x
      congr 1
      rw [b.repr_apply_apply, ← (U z).inner_map_map (b x) ((U z).symm v),
        LinearIsometryEquiv.apply_symm_apply]
    have htend_fin : Tendsto S atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro s
      have hmem : ∀ x ∈ s, ∃ n : ℕ, e n = x := fun x _ => he x
      choose f hf using hmem
      refine ⟨(s.attach.sup fun x => f x.1 x.2) + 1, fun N hN x hx => ?_⟩
      refine Finset.mem_image.2 ⟨f x hx, Finset.mem_range.2 ?_, hf x hx⟩
      have hle : f x hx ≤ s.attach.sup (fun y => f y.1 y.2) :=
        Finset.le_sup (f := fun y : {y // y ∈ s} => f y.1 y.2) (Finset.mem_attach s ⟨x, hx⟩)
      omega
    exact hsum.comp htend_fin

lemma cocycleVec_stronglyMeasurable (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i : Fin k) (v : H) (n : ℕ) :
    StronglyMeasurable (cocycleVec F i v n) := by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    exact stronglyMeasurable_apply_ortho (F.U i) (F.measurable_U i) (ih.comp_measurable R.measurable)

/-- The `n`-step fiber orthogonal cocycle operator
`U_i(z) ∘ U_i(R z) ∘ ... ∘ U_i(R^{n-1} z) : H ≃ₗᵢ[ℝ] H`. -/
noncomputable def cocycleMap
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k) (i : Fin k) : ℕ → Z → (H ≃ₗᵢ[ℝ] H)
  | 0, _ => LinearIsometryEquiv.refl ℝ H
  | n + 1, z => (cocycleMap F i n (R z)).trans (F.U i z)

lemma cocycleMap_apply (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i : Fin k) (v : H) (n : ℕ) (z : Z) :
    cocycleMap F i n z v = cocycleVec F i v n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [cocycleMap, cocycleVec, LinearIsometryEquiv.trans_apply, ih]

/-- Commutativity of the Gaussian skew products implies operator commutation
`U_i(z) ∘ U_j(R z) = U_j(z) ∘ U_i(R z)`. -/
lemma cocycle_U_comm (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (z : Z) (v : H) :
    F.U i z (F.U j (R z) v) = F.U j z (F.U i (R z) v) := by
  have h1 : (fun ω : Ω => GF.W v (F.τ j (R z) (F.τ i z ω))) =ᵐ[ρ]
      (fun ω : Ω => GF.W (F.U i z (F.U j (R z) v)) ω) := by
    have ha := (F.mp_τ i z).quasiMeasurePreserving.ae_eq_comp (F.pullback_W j (R z) v)
    have hb := F.pullback_W i z (F.U j (R z) v)
    filter_upwards [ha, hb] with ω hωa hωb
    exact hωa.trans hωb
  have h2 : (fun ω : Ω => GF.W v (F.τ i (R z) (F.τ j z ω))) =ᵐ[ρ]
      (fun ω : Ω => GF.W (F.U j z (F.U i (R z) v)) ω) := by
    have ha := (F.mp_τ j z).quasiMeasurePreserving.ae_eq_comp (F.pullback_W i (R z) v)
    have hb := F.pullback_W j z (F.U i (R z) v)
    filter_upwards [ha, hb] with ω hωa hωb
    exact hωa.trans hωb
  have heq : (fun ω : Ω => GF.W (F.U i z (F.U j (R z) v)) ω) =ᵐ[ρ]
      (fun ω : Ω => GF.W (F.U j z (F.U i (R z) v)) ω) := by
    filter_upwards [h1, h2] with ω hω1 hω2
    rw [← hω1, ← hω2, F.comm j i z ω]
  set u := F.U i z (F.U j (R z) v)
  set w := F.U j z (F.U i (R z) v)
  have hdiff : (fun ω : Ω => GF.W (u - w) ω * GF.W (u - w) ω) =ᵐ[ρ] (fun _ => (0 : ℝ)) := by
    filter_upwards [heq] with ω hω
    have hsub : GF.W (u - w) ω = GF.W u ω - GF.W w ω := by
      have h1 := GF.map_add u (-w) ω
      have h2 := GF.map_smul (-1 : ℝ) w ω
      rw [sub_eq_add_neg, h1, show -w = (-1 : ℝ) • w by simp, h2]
      ring
    rw [hsub, hω, sub_self, mul_zero]
  have hnorm : ‖u - w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← GF.cov_eq (u - w) (u - w),
      integral_congr_ae hdiff, integral_zero]
  have h0 : ‖u - w‖ = 0 := sq_eq_zero_iff.1 hnorm
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

lemma ratioOrtho_comm_U (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (z : Z) (v : H) :
    ratioOrtho F i j (R z) (F.U j (R z) v) = F.U j (R z) (ratioOrtho F i j (R (R z)) v) := by
  simp only [ratioOrtho, LinearIsometryEquiv.trans_apply, R.symm_apply_apply]
  apply (F.U j z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, cocycle_U_comm F i j z v,
    LinearIsometryEquiv.apply_symm_apply]

lemma ratioOrtho_comm_cocycleMap (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (n : ℕ) (z : Z) (v : H) :
    ratioOrtho F i j (R z) (cocycleMap F j n (R z) v) =
      cocycleMap F j n (R z) (ratioOrtho F i j (R^[n + 1] z) v) := by
  induction n generalizing z with
  | zero =>
    simp [cocycleMap]
  | succ n ih =>
    simp only [cocycleMap, LinearIsometryEquiv.trans_apply]
    rw [ratioOrtho_comm_U F i j z, ih (R z)]
    congr 2

lemma cocycleVec_eq_cocycleMap_ratioPow (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (v : H) (n : ℕ) (z : Z) :
    cocycleVec F i v n z =
      cocycleMap F j n z ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) v) := by
  induction n generalizing z with
  | zero =>
    simp [cocycleVec, cocycleMap]
  | succ n ih =>
    simp only [cocycleVec, cocycleMap, LinearIsometryEquiv.trans_apply]
    rw [ih (R z)]
    have hiter : R^[n] (R z) = R^[n + 1] z := (Function.iterate_succ_apply R n z).symm
    rw [hiter]
    have hUi : ∀ w : H, F.U i z w = F.U j z (ratioOrtho F i j (R z) w) := by
      intro w
      simp only [ratioOrtho, LinearIsometryEquiv.trans_apply, R.symm_apply_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hUi, ratioOrtho_comm_cocycleMap F i j n z]
    congr 2
    have hpow : (ratioOrtho F i j (R^[n + 1] z) ^ ((n + 1 : ℕ) : ℤ)) v =
        ratioOrtho F i j (R^[n + 1] z) ((ratioOrtho F i j (R^[n + 1] z) ^ (n : ℤ)) v) := by
      have : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by push_cast; ring
      rw [this, zpow_add, zpow_one]
      rfl
    exact hpow.symm

/-- Step 1 of Lemma 2: the pair covariance `c_n(z)` equals the Hilbert-space matrix coefficient
`⟪(V(R^n z))^n v_i, v_j⟫` of the fiberwise ratio operator `V(y) = ratioOrtho F i j y`. -/
theorem ratio_cov_eq_inner (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (v_i v_j : H) (n : ℕ) (z : Z) :
    (∫ ω : Ω, GF.W v_i (((F.T i)^[n] (z, ω)).2) *
      GF.W v_j (((F.T j)^[n] (z, ω)).2) ∂ρ) =
      inner ℝ ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) v_i) v_j := by
  have hprod : (fun ω : Ω => GF.W v_i (((F.T i)^[n] (z, ω)).2) *
      GF.W v_j (((F.T j)^[n] (z, ω)).2)) =ᵐ[ρ]
      (fun ω : Ω => GF.W (cocycleVec F i v_i n z) ω * GF.W (cocycleVec F j v_j n z) ω) := by
    filter_upwards [cocycleVec_pullback_W F i v_i n z, cocycleVec_pullback_W F j v_j n z]
      with ω h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hprod, GF.cov_eq,
    cocycleVec_eq_cocycleMap_ratioPow F i j v_i n z,
    ← cocycleMap_apply F j v_j n z,
    LinearIsometryEquiv.inner_map_map]

/-- Given a bounded strongly measurable map `u : Z → H`, there exists a jointly measurable
realization `W_u : Z × Ω → ℝ` such that for `ν`-a.e. `z`, `W_u (z, ·) =ᵐ[ρ] GF.W (u z)`. -/
lemma exists_measurable_W_comp
    (GF : IsonormalGaussianField H Ω ρ)
    {u : Z → H} (hu : StronglyMeasurable u) {C : ℝ} (hu_bdd : ∀ z : Z, ‖u z‖ ≤ C) :
    ∃ W_u : Z × Ω → ℝ, Measurable W_u ∧
      ∀ᵐ z ∂ν, (fun ω : Ω => W_u (z, ω)) =ᵐ[ρ] (fun ω : Ω => GF.W (u z) ω) := by
  classical
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  let Rbound : ℝ := 2 * max C 0 + 1
  let clip : H → H := fun x => if ‖x‖ ≤ Rbound then x else 0
  let s : ℕ → SimpleFunc Z H := fun m => (hu.approx m).map clip
  have hs_norm : ∀ (m : ℕ) (z : Z), ‖s m z‖ ≤ Rbound := by
    intro m z
    change ‖clip (hu.approx m z)‖ ≤ Rbound
    dsimp only [clip]
    split_ifs with h
    · exact h
    · rw [norm_zero]; dsimp only [Rbound]; linarith
  have hs_lim : ∀ z : Z, Tendsto (fun m : ℕ => s m z) atTop (𝓝 (u z)) := by
    intro z
    have hlt : ‖u z‖ < Rbound := by
      have h1 : ‖u z‖ ≤ max C 0 := (hu_bdd z).trans (le_max_left C 0)
      dsimp only [Rbound]; linarith
    have hev : ∀ᶠ m : ℕ in atTop, ‖hu.approx m z‖ < Rbound :=
      ((continuous_norm.tendsto (u z)).comp (hu.tendsto_approx z)).eventually (gt_mem_nhds hlt)
    refine (hu.tendsto_approx z).congr' ?_
    filter_upwards [hev] with m hm
    change hu.approx m z = clip (hu.approx m z)
    dsimp only [clip]
    exact (ite_eq_left hm.le).symm
  let g : ℕ → Z × Ω → ℝ := fun m p => GF.W (s m p.1) p.2
  have hg_meas : ∀ m : ℕ, Measurable (g m) := by
    intro m
    have heq : g m = fun p : Z × Ω =>
        ∑ w ∈ (s m).range, Set.indicator (Prod.fst ⁻¹' ((s m) ⁻¹' {w}))
          (fun p' : Z × Ω => GF.W w p'.2) p := by
      funext p
      dsimp only [g]
      rw [Finset.sum_eq_single (s m p.1)]
      · rw [Set.indicator_of_mem rfl]
      · intro w _ hne; rw [Set.indicator_of_notMem (by simp [Ne.symm hne])]
      · intro hnot; exact absurd (SimpleFunc.mem_range_self (s m) p.1) hnot
    rw [heq]
    refine Finset.measurable_sum _ fun w _ => ?_
    exact ((GF.measurable_W w).comp measurable_snd).indicator
      (measurable_fst ((s m).measurableSet_fiber w))
  have hdiff_bdd : ∀ (m : ℕ) (z : Z), ‖s m z - u z‖ ^ 2 ≤ (2 * Rbound) ^ 2 := by
    intro m z
    have h1 : ‖s m z‖ ≤ Rbound := hs_norm m z
    have h2 : ‖u z‖ ≤ Rbound := by
      have := (hu_bdd z).trans (le_max_left C 0)
      dsimp only [Rbound]; linarith
    have h3 : ‖s m z - u z‖ ≤ 2 * Rbound := by
      calc ‖s m z - u z‖ ≤ ‖s m z‖ + ‖u z‖ := norm_sub_le _ _
        _ ≤ 2 * Rbound := by linarith
    nlinarith [norm_nonneg (s m z - u z)]
  have hL2_zero : Tendsto (fun m : ℕ => ∫ z : Z, ‖s m z - u z‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := ν) (F := fun m z => ‖s m z - u z‖ ^ 2) (f := fun _ => (0 : ℝ))
      (bound := fun _ => (2 * Rbound) ^ 2)
      (fun m => (((s m).stronglyMeasurable.sub hu).norm.pow 2).aestronglyMeasurable)
      (integrable_const _)
      (fun m => Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hdiff_bdd m z)
      (Filter.Eventually.of_forall fun z => by
        have hlim : Tendsto (fun m => s m z - u z) atTop (𝓝 (0 : H)) := by
          simpa using (hs_lim z).sub (tendsto_const_nhds (x := u z))
        have h2 : Tendsto (fun m => ‖s m z - u z‖ ^ 2) atTop (𝓝 (‖(0 : H)‖ ^ 2)) :=
          ((continuous_pow 2).continuousAt.tendsto.comp ((continuous_norm.tendsto 0).comp hlim))
        simpa using h2)
    simpa using hdct
  have hex_sub : ∀ r : ℕ, ∃ m : ℕ, ∫ z : Z, ‖s m z - u z‖ ^ 2 ∂ν < (2 : ℝ)⁻¹ ^ r := fun r =>
    (hL2_zero.eventually (gt_mem_nhds (by positivity))).exists
  choose sub hsub using hex_sub
  have htsum_z_lt : ∫⁻ z : Z, ∑' r : ℕ, ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2) ∂ν < ⊤ := by
    have hm_r : ∀ r : ℕ, Measurable (fun z : Z => ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2)) :=
      fun r => ENNReal.continuous_ofReal.measurable.comp
        (((s (sub r)).stronglyMeasurable.sub hu).norm.pow 2).measurable
    rw [lintegral_tsum fun r => (hm_r r).aemeasurable]
    have hterm_le : ∀ r : ℕ,
        ∫⁻ z : Z, ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2) ∂ν ≤ (2 : ENNReal)⁻¹ ^ r := by
      intro r
      have hint : Integrable (fun z : Z => ‖s (sub r) z - u z‖ ^ 2) ν := by
        refine Integrable.mono' (integrable_const ((2 * Rbound) ^ 2))
          ((((s (sub r)).stronglyMeasurable.sub hu).norm.pow 2).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdiff_bdd (sub r) z)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      have hcast : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ r) = (2 : ENNReal)⁻¹ ^ r := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
        norm_num
      rw [← hcast]
      exact ENNReal.ofReal_le_ofReal (hsub r).le
    calc ∑' r : ℕ, ∫⁻ z : Z, ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2) ∂ν
        ≤ ∑' r : ℕ, (2 : ENNReal)⁻¹ ^ r := tsum_le_tsum hterm_le
      _ < ⊤ := by
          rw [ENNReal.tsum_geometric]
          exact ENNReal.inv_lt_top.2 (by norm_num)
  have htsum_z_meas : Measurable (fun z : Z => ∑' r : ℕ, ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2)) := by
    have heq : (fun z : Z => ∑' r : ℕ, ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2)) =
        fun z => ⨆ N : ℕ, ∑ r ∈ Finset.range N, ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2) := by
      funext z; exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun r _ =>
      ENNReal.continuous_ofReal.measurable.comp
        (((s (sub r)).stronglyMeasurable.sub hu).norm.pow 2).measurable
  have hz_fin : ∀ᵐ z ∂ν, ∑' r : ℕ, ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2) < ⊤ :=
    ae_lt_top htsum_z_meas htsum_z_lt.ne
  let W_u : Z × Ω → ℝ := fun p =>
    (Filter.limsup (fun r : ℕ => (g (sub r) p : EReal)) atTop).toReal
  have hWu_meas : Measurable W_u :=
    measurable_ereal_toReal.comp (Measurable.limsup fun r =>
      Measurable.coe_real_ereal (hg_meas (sub r)))
  refine ⟨W_u, hWu_meas, ?_⟩
  filter_upwards [hz_fin] with z hz
  have htsum_ω : ∫⁻ ω : Ω, ∑' r : ℕ, ENNReal.ofReal ((g (sub r) (z, ω) - GF.W (u z) ω) ^ 2) ∂ρ < ⊤ := by
    have hm_r : ∀ r : ℕ, Measurable (fun ω : Ω =>
        ENNReal.ofReal ((g (sub r) (z, ω) - GF.W (u z) ω) ^ 2)) := fun r =>
      ENNReal.continuous_ofReal.measurable.comp
        ((((GF.measurable_W (s (sub r) z)).sub (GF.measurable_W (u z)))).pow_const 2)
    rw [lintegral_tsum fun r => (hm_r r).aemeasurable]
    have heq_r : ∀ r : ℕ,
        ∫⁻ ω : Ω, ENNReal.ofReal ((g (sub r) (z, ω) - GF.W (u z) ω) ^ 2) ∂ρ =
          ENNReal.ofReal (‖s (sub r) z - u z‖ ^ 2) := by
      intro r
      have hsub_W : ∀ ω : Ω, g (sub r) (z, ω) - GF.W (u z) ω = GF.W (s (sub r) z - u z) ω := by
        intro ω
        dsimp only [g]
        rw [sub_eq_add_neg (s (sub r) z), GF.map_add,
          show -u z = (-1 : ℝ) • u z by simp, GF.map_smul]
        ring
      simp_rw [hsub_W]
      have hL2 : MemLp (GF.W (s (sub r) z - u z)) 2 ρ :=
        (gaussian_fourth_moment GF (s (sub r) z - u z)).1.mono_exponent (by norm_num)
      have hint : Integrable (fun ω : Ω => (GF.W (s (sub r) z - u z) ω) ^ 2) ρ := by
        simpa [Real.norm_eq_abs, sq_abs] using hL2.integrable_sq
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      congr 1
      have hsq : (fun ω : Ω => (GF.W (s (sub r) z - u z) ω) ^ 2) =
          fun ω => GF.W (s (sub r) z - u z) ω * GF.W (s (sub r) z - u z) ω := by
        funext ω; ring
      rw [hsq, GF.cov_eq, real_inner_self_eq_norm_sq]
    simp_rw [heq_r]
    exact hz
  have htsum_ω_meas : Measurable (fun ω : Ω =>
      ∑' r : ℕ, ENNReal.ofReal ((g (sub r) (z, ω) - GF.W (u z) ω) ^ 2)) := by
    have heq : (fun ω : Ω => ∑' r : ℕ, ENNReal.ofReal ((g (sub r) (z, ω) - GF.W (u z) ω) ^ 2)) =
        fun ω => ⨆ N : ℕ, ∑ r ∈ Finset.range N,
          ENNReal.ofReal ((g (sub r) (z, ω) - GF.W (u z) ω) ^ 2) := by
      funext ω; exact ENNReal.tsum_eq_iSup_nat
    rw [heq]
    exact Measurable.iSup fun N => Finset.measurable_sum _ fun r _ =>
      ENNReal.continuous_ofReal.measurable.comp
        ((((GF.measurable_W (s (sub r) z)).sub (GF.measurable_W (u z)))).pow_const 2)
  have hω_fin : ∀ᵐ ω ∂ρ, ∑' r : ℕ, ENNReal.ofReal ((g (sub r) (z, ω) - GF.W (u z) ω) ^ 2) < ⊤ :=
    ae_lt_top htsum_ω_meas htsum_ω.ne
  filter_upwards [hω_fin] with ω hω
  have h0 : Tendsto (fun r : ℕ => ENNReal.ofReal ((g (sub r) (z, ω) - GF.W (u z) ω) ^ 2)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hsq0 : Tendsto (fun r : ℕ => (g (sub r) (z, ω) - GF.W (u z) ω) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
    refine this.congr fun r => ?_
    simp [ENNReal.toReal_ofReal (sq_nonneg _)]
  have habs0 : Tendsto (fun r : ℕ => |g (sub r) (z, ω) - GF.W (u z) ω|) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at h1
    exact h1.congr fun r => Real.sqrt_sq_eq_abs _
  have hlim : Tendsto (fun r : ℕ => g (sub r) (z, ω)) atTop (𝓝 (GF.W (u z) ω)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (by simpa [Real.norm_eq_abs] using habs0)
  have hlimE : Tendsto (fun r : ℕ => (g (sub r) (z, ω) : EReal)) atTop (𝓝 ((GF.W (u z) ω : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hlim
  dsimp only [W_u]
  rw [hlimE.limsup_eq, EReal.toReal_coe]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
/-- Elementary Gram-matrix / Cauchy-Schwarz bound: for any orthogonal operator `V` on a real
Hilbert space `H`, any `u, w ∈ H`, and `N ≥ 1`, the Cesàro average of `⟪V^n u, w⟫^2` is
controlled by the Wiener Cesàro average of `⟪V^d u, u⟫^2`. -/
lemma cesaro_sq_inner_le_wiener
    {V : H ≃ₗᵢ[ℝ] H} (u w : H) {N : ℕ} (hN : 1 ≤ N) :
    (((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (inner ℝ ((V ^ (n : ℤ)) u) w) ^ 2) ^ 2 ≤
      ‖w‖ ^ 4 * (2 * (((N : ℝ)⁻¹) * ∑ d ∈ Finset.range N,
        (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2)) := by
  set a : ℕ → ℝ := fun n => inner ℝ ((V ^ (n : ℤ)) u) w
  set S : ℝ := ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (a n) ^ 2
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hS_nonneg : 0 ≤ S := mul_nonneg (inv_nonneg.2 hNpos.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set x : H := ∑ n ∈ Finset.Icc 1 N, (a n) • ((V ^ (n : ℤ)) u)
  have hS_eq : S = (N : ℝ)⁻¹ * inner ℝ x w := by
    dsimp only [S, x]
    rw [sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [real_inner_smul_left]
    ring
  have hS_sq_le : S ^ 2 ≤ (N : ℝ)⁻¹ ^ 2 * ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [hS_eq, mul_pow]
    have hcs : |inner ℝ x w| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
    have hcs2 : (inner ℝ x w) ^ 2 ≤ ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
      have h1 := abs_le.1 hcs
      nlinarith [norm_nonneg x, norm_nonneg w]
    calc (N : ℝ)⁻¹ ^ 2 * (inner ℝ x w) ^ 2
        ≤ (N : ℝ)⁻¹ ^ 2 * (‖x‖ ^ 2 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = (N : ℝ)⁻¹ ^ 2 * ‖x‖ ^ 2 * ‖w‖ ^ 2 := by ring
  -- Expand `‖x‖^2` and apply Cauchy-Schwarz on `Icc 1 N ×ˢ Icc 1 N`.
  have hx_sq : ‖x‖ ^ 2 = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      (a m * a n) * inner ℝ ((V ^ (m : ℤ)) u) ((V ^ (n : ℤ)) u) := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [x]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hinner_diff : ∀ m n : ℕ,
      (inner ℝ ((V ^ (m : ℤ)) u) ((V ^ (n : ℤ)) u)) ^ 2 =
        (inner ℝ ((V ^ ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℤ))) u) u) ^ 2 := by
    intro m n
    have h1 : inner ℝ ((V ^ (m : ℤ)) u) ((V ^ (n : ℤ)) u) =
        inner ℝ ((V ^ ((m : ℤ) - (n : ℤ))) u) u := by
      have hmap := (V ^ (-(n : ℤ))).inner_map_map ((V ^ (m : ℤ)) u) ((V ^ (n : ℤ)) u)
      have hl : (V ^ (-(n : ℤ))) ((V ^ (m : ℤ)) u) = (V ^ ((m : ℤ) - (n : ℤ))) u := by
        change ((V ^ (-(n : ℤ))) * (V ^ (m : ℤ))) u = _
        rw [← zpow_add, neg_add_eq_sub]
      have hr : (V ^ (-(n : ℤ))) ((V ^ (n : ℤ)) u) = u := by
        change ((V ^ (-(n : ℤ))) * (V ^ (n : ℤ))) u = _
        rw [← zpow_add, neg_add_cancel, zpow_zero]
        rfl
      rw [hl, hr] at hmap
      exact hmap.symm
    rw [h1]
    rcases le_or_gt (n : ℤ) (m : ℤ) with hnm | hmn
    · have hnat : ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℤ)) = (m : ℤ) - (n : ℤ) :=
        Int.natAbs_of_nonneg (sub_nonneg.2 hnm)
      rw [hnat]
    · have hnat : ((Int.natAbs ((m : ℤ) - (n : ℤ)) : ℤ)) = (n : ℤ) - (m : ℤ) := by
        rw [← Int.natAbs_neg, neg_sub]
        exact Int.natAbs_of_nonneg (sub_nonneg.2 hmn.le)
      rw [hnat]
      have hsym : inner ℝ ((V ^ ((m : ℤ) - (n : ℤ))) u) u =
          inner ℝ ((V ^ ((n : ℤ) - (m : ℤ))) u) u := by
        have hmap := (V ^ ((n : ℤ) - (m : ℤ))).inner_map_map ((V ^ ((m : ℤ) - (n : ℤ))) u) u
        have hl : (V ^ ((n : ℤ) - (m : ℤ))) ((V ^ ((m : ℤ) - (n : ℤ))) u) = u := by
          change ((V ^ ((n : ℤ) - (m : ℤ))) * (V ^ ((m : ℤ) - (n : ℤ)))) u = _
          rw [← zpow_add, show ((n : ℤ) - (m : ℤ)) + ((m : ℤ) - (n : ℤ)) = 0 by ring, zpow_zero]
          rfl
        rw [hl, real_inner_comm] at hmap
        exact hmap.symm
      rw [hsym]
  have hx_fourth : (‖x‖ ^ 2) ^ 2 ≤
      (∑ m ∈ Finset.Icc 1 N, (a m) ^ 2) ^ 2 *
        (2 * (N : ℝ) * ∑ d ∈ Finset.range N, (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2) := by
    rw [hx_sq, ← Finset.sum_product']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)
      (fun p : ℕ × ℕ => a p.1 * a p.2)
      (fun p : ℕ × ℕ => inner ℝ ((V ^ (p.1 : ℤ)) u) ((V ^ (p.2 : ℤ)) u))
    have hsum1 : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (a p.1 * a p.2) ^ 2 =
        (∑ m ∈ Finset.Icc 1 N, (a m) ^ 2) ^ 2 := by
      rw [Finset.sum_product, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hsum2 : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        (inner ℝ ((V ^ (p.1 : ℤ)) u) ((V ^ (p.2 : ℤ)) u)) ^ 2 ≤
        2 * (N : ℝ) * ∑ d ∈ Finset.range N, (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2 := by
      set c : ℕ → ℝ := fun d => (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2
      have hrew : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          (inner ℝ ((V ^ (p.1 : ℤ)) u) ((V ^ (p.2 : ℤ)) u)) ^ 2 =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, c (Int.natAbs ((m : ℤ) - (n : ℤ))) := by
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => hinner_diff m n
      rw [hrew]
      have hrow : ∀ m ∈ Finset.Icc 1 N,
          ∑ n ∈ Finset.Icc 1 N, c (Int.natAbs ((m : ℤ) - (n : ℤ))) ≤
            2 * ∑ d ∈ Finset.range N, c d := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hsplit : ∑ n ∈ Finset.Icc 1 N, c (Int.natAbs ((m : ℤ) - (n : ℤ))) =
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ m), c (m - n)) +
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n ≤ m), c (n - m)) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n ≤ m)]
          congr 1
          · refine Finset.sum_congr rfl fun n hn => ?_
            have hle : n ≤ m := (Finset.mem_filter.1 hn).2
            congr 1; omega
          · refine Finset.sum_congr rfl fun n hn => ?_
            have hgt : m < n := Nat.lt_of_not_ge (Finset.mem_filter.1 hn).2
            congr 1; omega
        have hpart1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≤ m), c (m - n) ≤
            ∑ d ∈ Finset.range N, c d := by
          have hinj : Set.InjOn (fun n : ℕ => m - n)
              ((Finset.Icc 1 N).filter (fun n => n ≤ m) : Set ℕ) := by
            intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
            dsimp only at heq
            omega
          have hsub : ((Finset.Icc 1 N).filter (fun n => n ≤ m)).image (fun n => m - n) ⊆
              Finset.range N := by
            intro d hd
            rcases Finset.mem_image.1 hd with ⟨n, hn, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn
            exact Finset.mem_range.2 (by omega)
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        have hpart2 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n ≤ m), c (n - m) ≤
            ∑ d ∈ Finset.range N, c d := by
          have hinj : Set.InjOn (fun n : ℕ => n - m)
              ((Finset.Icc 1 N).filter (fun n => ¬ n ≤ m) : Set ℕ) := by
            intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
            dsimp only at heq
            omega
          have hsub : ((Finset.Icc 1 N).filter (fun n => ¬ n ≤ m)).image (fun n => n - m) ⊆
              Finset.range N := by
            intro d hd
            rcases Finset.mem_image.1 hd with ⟨n, hn, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn
            exact Finset.mem_range.2 (by omega)
          rw [← Finset.sum_image hinj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
        linarith
      calc ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, c (Int.natAbs ((m : ℤ) - (n : ℤ)))
          ≤ ∑ _m ∈ Finset.Icc 1 N, (2 * ∑ d ∈ Finset.range N, c d) :=
            Finset.sum_le_sum hrow
        _ = 2 * (N : ℝ) * ∑ d ∈ Finset.range N, c d := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
    calc (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
            (a p.1 * a p.2) * inner ℝ ((V ^ (p.1 : ℤ)) u) ((V ^ (p.2 : ℤ)) u)) ^ 2
        ≤ (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (a p.1 * a p.2) ^ 2) *
            (∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
              (inner ℝ ((V ^ (p.1 : ℤ)) u) ((V ^ (p.2 : ℤ)) u)) ^ 2) := hcs
      _ ≤ (∑ m ∈ Finset.Icc 1 N, (a m) ^ 2) ^ 2 *
            (2 * (N : ℝ) * ∑ d ∈ Finset.range N, (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2) := by
          rw [hsum1]
          exact mul_le_mul_of_nonneg_left hsum2 (sq_nonneg _)
  have hS4 : S ^ 4 ≤ S ^ 2 * (‖w‖ ^ 4 * (2 * (((N : ℝ)⁻¹) *
      ∑ d ∈ Finset.range N, (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2))) := by
    have h1 : (S ^ 2) ^ 2 ≤ ((N : ℝ)⁻¹ ^ 2 * ‖x‖ ^ 2 * ‖w‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg S) hS_sq_le 2
    have h2 : ((N : ℝ)⁻¹ ^ 2 * ‖x‖ ^ 2 * ‖w‖ ^ 2) ^ 2 =
        (N : ℝ)⁻¹ ^ 4 * (‖x‖ ^ 2) ^ 2 * ‖w‖ ^ 4 := by ring
    have h3 : (N : ℝ)⁻¹ ^ 4 * (‖x‖ ^ 2) ^ 2 * ‖w‖ ^ 4 ≤
        (N : ℝ)⁻¹ ^ 4 * ((∑ m ∈ Finset.Icc 1 N, (a m) ^ 2) ^ 2 *
          (2 * (N : ℝ) * ∑ d ∈ Finset.range N, (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2)) * ‖w‖ ^ 4 := by
      gcongr
    have h4 : (N : ℝ)⁻¹ ^ 4 * ((∑ m ∈ Finset.Icc 1 N, (a m) ^ 2) ^ 2 *
          (2 * (N : ℝ) * ∑ d ∈ Finset.range N, (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2)) * ‖w‖ ^ 4 =
        S ^ 2 * (‖w‖ ^ 4 * (2 * (((N : ℝ)⁻¹) *
          ∑ d ∈ Finset.range N, (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2))) := by
      dsimp only [S]
      field_simp [hNpos.ne']
    linarith [show S ^ 4 = (S ^ 2) ^ 2 by ring]
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · rw [← hS0, zero_pow (by norm_num)]
    exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  · have hS2pos : 0 < S ^ 2 := sq_pos_of_pos hSpos
    have : S ^ 2 * S ^ 2 ≤ S ^ 2 * (‖w‖ ^ 4 * (2 * (((N : ℝ)⁻¹) *
        ∑ d ∈ Finset.range N, (inner ℝ ((V ^ (d : ℤ)) u) u) ^ 2))) := by
      linarith [show S ^ 4 = S ^ 2 * S ^ 2 by ring]
    exact le_of_mul_le_mul_left this hS2pos

private lemma integrable_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (φ : ℕ → α → ℝ) (hφ : ∀ n ∈ s, Integrable (φ n) μ) :
    Integrable (fun x => ∑ n ∈ s, φ n x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun n hn => hφ n (Finset.mem_insert_of_mem hn))

private lemma integral_finset_sum_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ℕ) (φ : ℕ → α → ℝ) (hφ : ∀ n ∈ s, Integrable (φ n) μ) :
    (∫ x : α, ∑ n ∈ s, φ n x ∂μ) = ∑ n ∈ s, ∫ x : α, φ n x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hφs : Integrable (fun x => ∑ n ∈ s, φ n x) μ :=
      integrable_finset_sum_real s φ fun n hn => hφ n (Finset.mem_insert_of_mem hn)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hφ a (Finset.mem_insert_self a s)) hφs,
      ih fun n hn => hφ n (Finset.mem_insert_of_mem hn)]

/-- Step 4 of Lemma 2: for the real continuous component `f_cont : Z → H` (bounded by `‖v_i‖`
and satisfying Wiener's lemma on every fiber `y`), the Cesàro-L¹ averages of
`d_n(z) = ⟪(ratioOrtho F i j (R^n z))^n (f_cont (R^n z)), v_j⟫` tend to `0` for `ν`-a.e. `z`. -/
theorem continuous_part_cesaro_ae_zero
    (hGXZ : GXZTheorem1_1)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (v_i v_j : H)
    (f_cont : Z → H)
    (hfc_meas : StronglyMeasurable f_cont)
    (hfc_bound : ∀ y : Z, ‖f_cont y‖ ≤ ‖v_i‖)
    (hfc_wiener : ∀ y : Z, Tendsto (fun N : ℕ =>
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.range N,
        (inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) (f_cont y)) ^ 2) atTop (𝓝 0)) :
    ∀ᵐ z ∂ν, Tendsto (fun N : ℕ =>
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        |inner ℝ ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))) v_j|)
      atTop (𝓝 0) := by
  -- Construct relative square `Y = Z × (Ω × Ω)` with lifted commuting maps `T̃_i, T̃_j`.
  let Y := Z × (Ω × Ω)
  let μY : Measure Y := ν.prod (ρ.prod ρ)
  let Ti : Y → Y := fun p => (R p.1, (F.τ i p.1 p.2.1, F.τ i p.1 p.2.2))
  let Tj : Y → Y := fun p => (R p.1, (F.τ j p.1 p.2.1, F.τ j p.1 p.2.2))
  have hTi_mp : MeasurePreserving Ti μY μY := by
    refine measurePreserving_skew hR ?_ (fun z => (F.mp_τ i z).prod (F.mp_τ i z))
    exact ((F.measurable_τ i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((F.measurable_τ i).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hTj_mp : MeasurePreserving Tj μY μY := by
    refine measurePreserving_skew hR ?_ (fun z => (F.mp_τ j z).prod (F.mp_τ j z))
    exact ((F.measurable_τ j).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((F.measurable_τ j).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hcomm : ∀ p : Y, Ti (Tj p) = Tj (Ti p) := fun ⟨z, ω₁, ω₂⟩ => by
    dsimp only [Ti, Tj]
    rw [F.comm i j z ω₁, F.comm i j z ω₂]
  have hTi_iter : ∀ (n : ℕ) (z : Z) (ω₁ ω₂ : Ω),
      Ti^[n] (z, ω₁, ω₂) = (R^[n] z, ((F.T i)^[n] (z, ω₁)).2, ((F.T i)^[n] (z, ω₂)).2) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro z ω₁ ω₂
      rw [Function.iterate_succ_apply]
      change Ti^[n] (R z, F.τ i z ω₁, F.τ i z ω₂) = _
      rw [ih]
      ext
      · rw [Function.iterate_succ_apply]
      · rw [Function.iterate_succ_apply]; rfl
      · rw [Function.iterate_succ_apply]; rfl
  have hTj_iter : ∀ (n : ℕ) (z : Z) (ω₁ ω₂ : Ω),
      Tj^[n] (z, ω₁, ω₂) = (R^[n] z, ((F.T j)^[n] (z, ω₁)).2, ((F.T j)^[n] (z, ω₂)).2) := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro z ω₁ ω₂
      rw [Function.iterate_succ_apply]
      change Tj^[n] (R z, F.τ j z ω₁, F.τ j z ω₂) = _
      rw [ih]
      ext
      · rw [Function.iterate_succ_apply]
      · rw [Function.iterate_succ_apply]; rfl
      · rw [Function.iterate_succ_apply]; rfl
  -- Jointly measurable realization `W_fc` of `(z, ω) ↦ GF.W (f_cont z) ω`.
  obtain ⟨W_fc, hWfc_meas, hWfc_ae⟩ := exists_measurable_W_comp (ν := ν) GF hfc_meas hfc_bound
  let F_ten : Y → ℝ := fun p => W_fc (p.1, p.2.1) * W_fc (p.1, p.2.2)
  let J_ten : Y → ℝ := fun p => GF.W v_j p.2.1 * GF.W v_j p.2.2
  have hF_meas : Measurable F_ten :=
    (hWfc_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hWfc_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hJ_meas : Measurable J_ten :=
    ((GF.measurable_W v_j).comp (measurable_fst.comp measurable_snd)).mul
      ((GF.measurable_W v_j).comp (measurable_snd.comp measurable_snd))
  -- Establish `MemLp F_ten 4 μY` and `MemLp J_ten 4 μY`.
  have hF_L4_lint : ∫⁻ p : Y, ENNReal.ofReal ((F_ten p) ^ 4) ∂μY < ⊤ := by
    have hmeas4 : Measurable (fun p : Y => ENNReal.ofReal ((F_ten p) ^ 4)) :=
      ENNReal.continuous_ofReal.measurable.comp (hF_meas.pow_const 4)
    rw [MeasureTheory.lintegral_prod _ hmeas4.aemeasurable]
    have hfiber : ∀ᵐ z ∂ν,
        ∫⁻ ωp : Ω × Ω, ENNReal.ofReal ((F_ten (z, ωp)) ^ 4) ∂(ρ.prod ρ) ≤
          ENNReal.ofReal (9 * ‖v_i‖ ^ 8) := by
      filter_upwards [hWfc_ae] with z hz
      have hprod_ae : (fun ωp : Ω × Ω => ENNReal.ofReal ((F_ten (z, ωp)) ^ 4)) =ᵐ[ρ.prod ρ]
          (fun ωp : Ω × Ω => ENNReal.ofReal ((GF.W (f_cont z) ωp.1 * GF.W (f_cont z) ωp.2) ^ 4)) := by
        have h1 := MeasureTheory.measurePreserving_fst (μ := ρ) (ν := ρ) |>.quasiMeasurePreserving.ae_eq_comp hz
        have h2 := MeasureTheory.measurePreserving_snd (μ := ρ) (ν := ρ) |>.quasiMeasurePreserving.ae_eq_comp hz
        filter_upwards [h1, h2] with ωp hω1 hω2
        dsimp only [Function.comp_apply] at hω1 hω2
        dsimp only [F_ten]
        rw [hω1, hω2]
      rw [lintegral_congr_ae hprod_ae]
      obtain ⟨hL4, hmom⟩ := gaussian_tensor_fourth_moment GF (f_cont z)
      have hint4 : Integrable (fun ωp : Ω × Ω => (GF.W (f_cont z) ωp.1 * GF.W (f_cont z) ωp.2) ^ 4)
          (ρ.prod ρ) := by
        have h := hL4.integrable_norm_pow (by norm_num)
        refine h.congr (Filter.Eventually.of_forall fun ωp => ?_)
        dsimp only
        rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hint4 (Filter.Eventually.of_forall fun _ => by positivity),
        hmom]
      exact ENNReal.ofReal_le_ofReal (by
        have := pow_le_pow_left₀ (norm_nonneg (f_cont z)) (hfc_bound z) 8
        linarith)
    calc ∫⁻ z : Z, ∫⁻ ωp : Ω × Ω, ENNReal.ofReal ((F_ten (z, ωp)) ^ 4) ∂(ρ.prod ρ) ∂ν
        ≤ ∫⁻ _z : Z, ENNReal.ofReal (9 * ‖v_i‖ ^ 8) ∂ν := lintegral_mono_ae hfiber
      _ = ENNReal.ofReal (9 * ‖v_i‖ ^ 8) := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hF_pow4_int : Integrable (fun p : Y => (F_ten p) ^ 4) μY := by
    refine ⟨(hF_meas.pow_const 4).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (∫⁻ p : Y, ‖(F_ten p) ^ 4‖ₑ ∂μY) =
        ∫⁻ p : Y, ENNReal.ofReal ((F_ten p) ^ 4) ∂μY := by
      refine lintegral_congr fun p => ?_
      rw [Real.eNorm_eq_ofReal (by positivity)]
    rw [heq]
    exact hF_L4_lint
  have hF_L4 : MemLp F_ten 4 μY := by
    rw [← integrable_norm_rpow_iff hF_meas.aestronglyMeasurable (by norm_num) (by norm_num)]
    refine hF_pow4_int.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (4 : ENNReal).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hJ_L4 : MemLp J_ten 4 μY :=
    (gaussian_tensor_fourth_moment GF v_j).1.comp_measurePreserving
      (MeasureTheory.measurePreserving_snd (μ := ν) (ν := ρ.prod ρ))
  have hF2_L2 : MemLp (fun p : Y => (F_ten p) ^ 2) 2 μY := by
    rw [← integrable_norm_rpow_iff (hF_meas.pow_const 2).aestronglyMeasurable (by norm_num) (by norm_num)]
    refine hF_pow4_int.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (F_ten p)),
      show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have hJ2_L2 : MemLp (fun p : Y => (J_ten p) ^ 2) 2 μY := by
    rw [← integrable_norm_rpow_iff (hJ_meas.pow_const 2).aestronglyMeasurable (by norm_num) (by norm_num)]
    have hJ4 : Integrable (fun p : Y => ‖J_ten p‖ ^ 4) μY := hJ_L4.integrable_norm_pow (by norm_num)
    refine hJ4.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (J_ten p)),
      show (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]
  -- Apply `hGXZ` with `p = q = 4` and `maximal_ergodic_L2` to `F_ten^2, J_ten^2`.
  have hGXZ_conv := hGXZ Y μY Ti Tj hTi_mp hTj_mp hcomm 4 4 (by norm_num) (by norm_num)
    (by
      rw [show (4 : ENNReal)⁻¹ + (4 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ by
        have h4 : (4 : ENNReal) = 2 * 2 := by norm_num
        rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        rw [← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]]
      exact ENNReal.inv_le_one.2 (by norm_num))
    F_ten J_ten hF_L4 hJ_L4
  obtain ⟨hMF_meas, hMF_L2, hMF_dom⟩ := maximal_ergodic_L2 hTi_mp
    (hF_meas.pow_const 2) (fun _ => sq_nonneg _) hF2_L2
  obtain ⟨hMJ_meas, hMJ_L2, hMJ_dom⟩ := maximal_ergodic_L2 hTj_mp
    (hJ_meas.pow_const 2) (fun _ => sq_nonneg _) hJ2_L2
  let MF : Y → ℝ := fun p =>
    (⨆ N : ℕ, ENNReal.ofReal
      (((N + 1 : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 (N + 1), (F_ten (Ti^[n] p)) ^ 2)).toReal
  let MJ : Y → ℝ := fun p =>
    (⨆ N : ℕ, ENNReal.ofReal
      (((N + 1 : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 (N + 1), (J_ten (Tj^[n] p)) ^ 2)).toReal
  let g_maj : Y → ℝ := fun p => (MF p + MJ p) / 2
  have hg_int : Integrable g_maj μY :=
    ((hMF_L2.integrable one_le_two).add (hMJ_L2.integrable one_le_two)).div_const 2
  let A : ℕ → Y → ℝ := fun N p =>
    ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, F_ten (Ti^[n] p) * J_ten (Tj^[n] p)
  have hA_meas : ∀ N : ℕ, Measurable (A N) := fun N =>
    measurable_const.mul (Finset.measurable_sum _ fun n _ =>
      (hF_meas.comp (hTi_mp.measurable.iterate n)).mul (hJ_meas.comp (hTj_mp.measurable.iterate n)))
  have hA_dom : ∀ᵐ p ∂μY, ∀ N : ℕ, |A N p| ≤ g_maj p := by
    filter_upwards [hMF_dom, hMJ_dom] with p hMp hJp N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp only [A, Nat.cast_zero, inv_zero, zero_mul, abs_zero, g_maj]
      have h1 : 0 ≤ MF p := ENNReal.toReal_nonneg
      have h2 : 0 ≤ MJ p := ENNReal.toReal_nonneg
      linarith
    · dsimp only [A, g_maj]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
      have h1 : |∑ n ∈ Finset.Icc 1 N, F_ten (Ti^[n] p) * J_ten (Tj^[n] p)| ≤
          ∑ n ∈ Finset.Icc 1 N, ((F_ten (Ti^[n] p)) ^ 2 + (J_ten (Tj^[n] p)) ^ 2) / 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        have hsq1 : 0 ≤ (F_ten (Ti^[n] p) - J_ten (Tj^[n] p)) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ (F_ten (Ti^[n] p) + J_ten (Tj^[n] p)) ^ 2 := sq_nonneg _
        rw [abs_le]
        constructor <;> nlinarith
      have h2 : ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
            ((F_ten (Ti^[n] p)) ^ 2 + (J_ten (Tj^[n] p)) ^ 2) / 2 =
          (((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (F_ten (Ti^[n] p)) ^ 2 +
            ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (J_ten (Tj^[n] p)) ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]; ring
      have h3 := hMp N hN
      have h4 := hJp N hN
      have h5 : ((N : ℝ)⁻¹) * |∑ n ∈ Finset.Icc 1 N, F_ten (Ti^[n] p) * J_ten (Tj^[n] p)| ≤
          ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
            ((F_ten (Ti^[n] p)) ^ 2 + (J_ten (Tj^[n] p)) ^ 2) / 2 :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (Nat.cast_nonneg N))
      linarith
  let L : Y → ℝ := fun p => limUnder atTop (fun N => A N p)
  have hA_lim : ∀ᵐ p ∂μY, Tendsto (fun N : ℕ => A N p) atTop (𝓝 (L p)) := by
    filter_upwards [hGXZ_conv] with p ⟨l, hl⟩
    change Tendsto (fun N : ℕ => A N p) atTop (𝓝 l) at hl
    dsimp only [L]
    rw [hl.limUnder_eq]
    exact hl
  -- Step A: For `ν`-a.e. `z`, `B_N(z) = ∫ ωp, A N (z, ωp) ∂(ρ×ρ)` equals `(1/N) ∑ (d_n(z))^2`
  -- AND converges as `N → ∞` to `L_base(z) = ∫ ωp, L (z, ωp) ∂(ρ×ρ)`.
  let d : ℕ → Z → ℝ := fun n z =>
    inner ℝ ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))) v_j
  have hτi_mp_all : ∀ (n : ℕ) (z : Z), MeasurePreserving (fun ω : Ω => ((F.T i)^[n] (z, ω)).2) ρ ρ := by
    intro n
    induction n with
    | zero => intro _; exact MeasurePreserving.id ρ
    | succ m ih =>
      intro z
      have hstep : (fun ω : Ω => ((F.T i)^[m + 1] (z, ω)).2) =
          (fun ω : Ω => ((F.T i)^[m] (R z, ω)).2) ∘ (F.τ i z) := by
        funext ω; rw [Function.iterate_succ_apply]; rfl
      rw [hstep]
      exact (ih (R z)).comp (F.mp_τ i z)
  have hfiber_ident : ∀ᵐ z ∂ν, ∀ n : ℕ,
      (∫ ωp : Ω × Ω, F_ten (Ti^[n] (z, ωp)) * J_ten (Tj^[n] (z, ωp)) ∂(ρ.prod ρ)) =
        (d n z) ^ 2 := by
    have hWfc_all : ∀ᵐ z ∂ν, ∀ n : ℕ,
        (fun ω : Ω => W_fc (R^[n] z, ω)) =ᵐ[ρ] (fun ω : Ω => GF.W (f_cont (R^[n] z)) ω) :=
      ae_all_iff.2 fun n => (hR.iterate n).quasiMeasurePreserving.ae hWfc_ae
    filter_upwards [hWfc_all] with z hz n
    let h : Ω → ℝ := fun ω =>
      W_fc (R^[n] z, ((F.T i)^[n] (z, ω)).2) * GF.W v_j (((F.T j)^[n] (z, ω)).2)
    have hfac : (fun ωp : Ω × Ω => F_ten (Ti^[n] (z, ωp)) * J_ten (Tj^[n] (z, ωp))) =
        fun ωp : Ω × Ω => h ωp.1 * h ωp.2 := by
      funext ⟨ω₁, ω₂⟩
      dsimp only [F_ten, J_ten, h]
      rw [hTi_iter, hTj_iter]
      ring
    rw [hfac, MeasureTheory.integral_prod_mul, ← sq]
    congr 1
    have h1 : (fun ω : Ω => W_fc (R^[n] z, ((F.T i)^[n] (z, ω)).2)) =ᵐ[ρ]
        (fun ω : Ω => GF.W (f_cont (R^[n] z)) (((F.T i)^[n] (z, ω)).2)) :=
      (hτi_mp_all n z).quasiMeasurePreserving.ae_eq_comp (hz n)
    have h2 := cocycleVec_pullback_W F i (f_cont (R^[n] z)) n z
    have h3 := cocycleVec_pullback_W F j v_j n z
    have hprod_ae : h =ᵐ[ρ] (fun ω : Ω =>
        GF.W (cocycleVec F i (f_cont (R^[n] z)) n z) ω * GF.W (cocycleVec F j v_j n z) ω) := by
      filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
      dsimp only [h]
      rw [hω1, hω2, hω3]
    rw [integral_congr_ae hprod_ae, GF.cov_eq,
      cocycleVec_eq_cocycleMap_ratioPow F i j (f_cont (R^[n] z)) n z,
      ← cocycleMap_apply F j v_j n z,
      LinearIsometryEquiv.inner_map_map]
  have hfiber_avg : ∀ᵐ z ∂ν, ∀ N : ℕ,
      (∫ ωp : Ω × Ω, A N (z, ωp) ∂(ρ.prod ρ)) =
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (d n z) ^ 2 := by
    have hint_n : ∀ n : ℕ, Integrable (fun p : Y => F_ten (Ti^[n] p) * J_ten (Tj^[n] p)) μY := fun n =>
      ((hF_L4.mono_exponent (p := 2) (by norm_num)).comp_measurePreserving (hTi_mp.iterate n)).integrable_mul
        ((hJ_L4.mono_exponent (p := 2) (by norm_num)).comp_measurePreserving (hTj_mp.iterate n))
    have hint_fiber : ∀ᵐ z ∂ν, ∀ n : ℕ,
        Integrable (fun ωp : Ω × Ω => F_ten (Ti^[n] (z, ωp)) * J_ten (Tj^[n] (z, ωp))) (ρ.prod ρ) :=
      ae_all_iff.2 fun n => (hint_n n).prod_right_ae
    filter_upwards [hfiber_ident, hint_fiber] with z hz hint N
    dsimp only [A]
    rw [integral_const_mul, integral_finset_sum_real _ _ fun n _ => hint n]
    congr 1
    exact Finset.sum_congr rfl fun n _ => hz n
  -- Step B: Fiberwise DCT gives `B_N(z) → L_base(z)` for `ν`-a.e. `z`, with `L_base(z) ≥ 0`.
  let L_base : Z → ℝ := fun z => ∫ ωp : Ω × Ω, L (z, ωp) ∂(ρ.prod ρ)
  have hB_conv : ∀ᵐ z ∂ν,
      Tendsto (fun N : ℕ => ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (d n z) ^ 2)
        atTop (𝓝 (L_base z)) := by
    have hdom_z := Measure.ae_ae_of_ae_prod hA_dom
    have hlim_z := Measure.ae_ae_of_ae_prod hA_lim
    have hg_z := hg_int.prod_right_ae
    filter_upwards [hfiber_avg, hdom_z, hlim_z, hg_z] with z hz_avg hz_dom hz_lim hz_g
    have hdct := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := ρ.prod ρ) (F := fun N ωp => A N (z, ωp)) (f := fun ωp => L (z, ωp))
      (bound := fun ωp => g_maj (z, ωp))
      (fun N => ((hA_meas N).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      hz_g
      (fun N => by
        filter_upwards [hz_dom] with ωp hωp
        simpa [Real.norm_eq_abs] using hωp N)
      hz_lim
    exact hdct.congr fun N => hz_avg N
  -- Step C: Global DCT + `cesaro_sq_inner_le_wiener` gives `∫ z, L_base z ∂ν = 0`.
  have hglobal_dct : Tendsto (fun N : ℕ => ∫ p : Y, A N p ∂μY) atTop (𝓝 (∫ p : Y, L p ∂μY)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := μY) (F := A) (f := L) (bound := g_maj)
      (fun N => (hA_meas N).aestronglyMeasurable)
      hg_int
      (fun N => by
        filter_upwards [hA_dom] with p hp
        simpa [Real.norm_eq_abs] using hp N)
      hA_lim
  have hL_int : Integrable L μY := by
    refine Integrable.mono' hg_int
      (aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hA_meas N).aestronglyMeasurable) hA_lim) ?_
    filter_upwards [hA_dom, hA_lim] with p hp hlim
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (continuous_abs.tendsto _ |>.comp hlim)
      (Filter.Eventually.of_forall fun N => hp N)
  have hint_L_eq : ∫ p : Y, L p ∂μY = ∫ z : Z, L_base z ∂ν :=
    MeasureTheory.integral_prod L hL_int
  -- Express `∫ p, A N p ∂μY` via `R^[n]` invariance as `∫ y, S_N(y) ∂ν`, which tends to `0`.
  have hV_meas : ∀ v : H, StronglyMeasurable (fun z => ratioOrtho F i j z v) := fun v => by
    change StronglyMeasurable (fun z => (F.U j (R.symm z)).symm (F.U i (R.symm z) v))
    refine stronglyMeasurable_apply_ortho (fun z => (F.U j (R.symm z)).symm) ?_
      ((F.measurable_U i v).comp_measurable R.symm.measurable)
    intro w
    exact (stronglyMeasurable_symm_ortho (F.U j) (F.measurable_U j) w).comp_measurable
      R.symm.measurable
  have hVpow_meas : ∀ n : ℕ,
      StronglyMeasurable (fun y : Z => (ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) := by
    intro n
    induction n with
    | zero => simpa using hfc_meas
    | succ m ih =>
      have heq : (fun y : Z => (ratioOrtho F i j y ^ ((m + 1 : ℕ) : ℤ)) (f_cont y)) =
          fun y : Z => ratioOrtho F i j y ((ratioOrtho F i j y ^ (m : ℤ)) (f_cont y)) := by
        funext y
        rw [show ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) by push_cast; ring, zpow_add, zpow_one]
        rfl
      rw [heq]
      exact stronglyMeasurable_apply_ortho (ratioOrtho F i j) hV_meas ih
  let S_y : ℕ → Z → ℝ := fun N y =>
    ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
      (inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j) ^ 2
  have hS_y_meas : ∀ N : ℕ, Measurable (S_y N) := fun N =>
    measurable_const.mul (Finset.measurable_sum _ fun n _ =>
      (((Continuous.inner continuous_id continuous_const).comp_stronglyMeasurable
        (hVpow_meas n)).measurable).pow_const 2)
  have hS_y_bdd : ∀ (N : ℕ) (y : Z), |S_y N y| ≤ (‖v_i‖ * ‖v_j‖) ^ 2 := by
    intro N y
    have hnonneg : 0 ≤ S_y N y :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [abs_of_nonneg hnonneg]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [S_y]; positivity
    · dsimp only [S_y]
      calc ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
              (inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j) ^ 2
          ≤ ((N : ℝ)⁻¹) * ∑ _n ∈ Finset.Icc 1 N, (‖v_i‖ * ‖v_j‖) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) (by positivity)
            have h1 : |inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j| ≤
                ‖v_i‖ * ‖v_j‖ := by
              calc |inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j|
                  ≤ ‖(ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)‖ * ‖v_j‖ :=
                    abs_real_inner_le_norm _ _
                _ = ‖f_cont y‖ * ‖v_j‖ := by rw [LinearIsometryEquiv.norm_map]
                _ ≤ ‖v_i‖ * ‖v_j‖ := mul_le_mul_of_nonneg_right (hfc_bound y) (norm_nonneg _)
            nlinarith [abs_le.1 h1, norm_nonneg v_i, norm_nonneg v_j]
        _ = (‖v_i‖ * ‖v_j‖) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
              ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
  have hS_y_zero : ∀ y : Z, Tendsto (fun N : ℕ => S_y N y) atTop (𝓝 0) := by
    intro y
    have hsq_zero : Tendsto (fun N : ℕ => (S_y N y) ^ 2) atTop (𝓝 0) := by
      have hrhs : Tendsto (fun N : ℕ =>
          ‖v_j‖ ^ 4 * (2 * (((N : ℝ)⁻¹) * ∑ d ∈ Finset.range N,
            (inner ℝ ((ratioOrtho F i j y ^ (d : ℤ)) (f_cont y)) (f_cont y)) ^ 2)))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := ‖v_j‖ ^ 4)).mul
          ((tendsto_const_nhds (x := (2 : ℝ))).mul (hfc_wiener y))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
        (Filter.Eventually.of_forall fun N => sq_nonneg _) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      exact cesaro_sq_inner_le_wiener (f_cont y) v_j hN
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun N => ?_
    have hnonneg : 0 ≤ S_y N y :=
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact Real.sqrt_sq hnonneg
  have hint_Sy_zero : Tendsto (fun N : ℕ => ∫ y : Z, S_y N y ∂ν) atTop (𝓝 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := ν) (F := S_y) (f := fun _ => (0 : ℝ))
      (bound := fun _ => (‖v_i‖ * ‖v_j‖) ^ 2)
      (fun N => (hS_y_meas N).aestronglyMeasurable)
      (integrable_const _)
      (fun N => Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hS_y_bdd N y)
      (Filter.Eventually.of_forall hS_y_zero)
  have hint_A_eq_Sy : ∀ N : ℕ, (∫ p : Y, A N p ∂μY) = ∫ y : Z, S_y N y ∂ν := by
    intro N
    have hA_int : Integrable (A N) μY := by
      refine Integrable.mono' hg_int (hA_meas N).aestronglyMeasurable ?_
      filter_upwards [hA_dom] with p hp
      rw [Real.norm_eq_abs]; exact hp N
    rw [MeasureTheory.integral_prod (A N) hA_int]
    rw [integral_congr_ae (by
      filter_upwards [hfiber_avg] with z hz
      exact hz N)]
    have hd_int : ∀ n : ℕ, Integrable (fun z : Z => (d n z) ^ 2) ν := fun n => by
      have hmeas_n : Measurable (fun z : Z => (d n z) ^ 2) :=
        ((((Continuous.inner continuous_id continuous_const).comp_stronglyMeasurable
          (hVpow_meas n)).measurable).pow_const 2).comp (R.measurable.iterate n)
      refine Integrable.mono' (integrable_const ((‖v_i‖ * ‖v_j‖) ^ 2)) hmeas_n.aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |d n z| ≤ ‖v_i‖ * ‖v_j‖ := by
        calc |inner ℝ ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))) v_j|
            ≤ ‖(ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))‖ * ‖v_j‖ :=
              abs_real_inner_le_norm _ _
          _ = ‖f_cont (R^[n] z)‖ * ‖v_j‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ ‖v_i‖ * ‖v_j‖ := mul_le_mul_of_nonneg_right (hfc_bound _) (norm_nonneg _)
      nlinarith [abs_le.1 h1, norm_nonneg v_i, norm_nonneg v_j]
    have hsy_int : ∀ n : ℕ,
        Integrable (fun y : Z => (inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j) ^ 2) ν := fun n => by
      have hmeas_n : Measurable (fun y : Z => (inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j) ^ 2) :=
        (((Continuous.inner continuous_id continuous_const).comp_stronglyMeasurable
          (hVpow_meas n)).measurable).pow_const 2
      refine Integrable.mono' (integrable_const ((‖v_i‖ * ‖v_j‖) ^ 2)) hmeas_n.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j| ≤ ‖v_i‖ * ‖v_j‖ := by
        calc |inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j|
            ≤ ‖(ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)‖ * ‖v_j‖ := abs_real_inner_le_norm _ _
          _ = ‖f_cont y‖ * ‖v_j‖ := by rw [LinearIsometryEquiv.norm_map]
          _ ≤ ‖v_i‖ * ‖v_j‖ := mul_le_mul_of_nonneg_right (hfc_bound y) (norm_nonneg _)
      nlinarith [abs_le.1 h1, norm_nonneg v_i, norm_nonneg v_j]
    dsimp only [S_y]
    rw [integral_const_mul, integral_const_mul,
      integral_finset_sum_real _ _ fun n _ => hd_int n,
      integral_finset_sum_real _ _ fun n _ => hsy_int n]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    let g_n : Z → ℝ := fun y => (inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j) ^ 2
    have hmap : ν.map (R^[n]) = ν := (hR.iterate n).map_eq
    have hg_aem : AEStronglyMeasurable g_n (ν.map (R^[n])) := by
      rw [hmap]; exact (hsy_int n).aestronglyMeasurable
    have hcomp := MeasureTheory.integral_map ((R.measurable.iterate n).aemeasurable) hg_aem
    rw [hmap] at hcomp
    exact hcomp.symm
  have hint_Lbase_zero : ∫ z : Z, L_base z ∂ν = 0 := by
    rw [← hint_L_eq]
    exact tendsto_nhds_unique hglobal_dct (hint_Sy_zero.congr fun N => (hint_A_eq_Sy N).symm)
  have hLbase_nonneg : ∀ᵐ z ∂ν, 0 ≤ L_base z := by
    filter_upwards [hB_conv] with z hz
    exact ge_of_tendsto hz (Filter.Eventually.of_forall fun N =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hLbase_int : Integrable L_base ν := hL_int.integral_prod_left
  have hLbase_zero : L_base =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hLbase_nonneg hLbase_int).1 hint_Lbase_zero
  -- Step D: Deduce Cesàro-L¹ convergence to `0` by Cauchy-Schwarz on `Finset.Icc 1 N`.
  filter_upwards [hB_conv, hLbase_zero] with z hz hLz
  rw [hLz, Pi.zero_apply] at hz
  have hsq_zero : Tendsto (fun N : ℕ =>
      (((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, |d n z|) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (Filter.Eventually.of_forall fun N => sq_nonneg _)
      (Filter.Eventually.of_forall fun N => ?_)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hcs : (∑ n ∈ Finset.Icc 1 N, |d n z|) ^ 2 ≤
          (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (d n z) ^ 2 := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
          (fun _ => (1 : ℝ)) (fun n => |d n z|)
        simpa [Nat.card_Icc, Nat.add_sub_cancel, sq_abs] using h
      rw [mul_pow]
      have : (N : ℝ)⁻¹ ^ 2 * (∑ n ∈ Finset.Icc 1 N, |d n z|) ^ 2 ≤
          (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (d n z) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      calc (N : ℝ)⁻¹ ^ 2 * (∑ n ∈ Finset.Icc 1 N, |d n z|) ^ 2
          ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, (d n z) ^ 2) := this
        _ = ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, (d n z) ^ 2 := by field_simp [hNpos.ne']
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun N => ?_
  have hnonneg : 0 ≤ ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, |d n z| :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  exact Real.sqrt_sq hnonneg

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
lemma liftIso_zpow_eigenvector
    {V : H ≃ₗᵢ[ℝ] H} {u : Complexify H} {α : CircleT}
    (hu : Complexify.liftIso V u = eCircle α • u) (n : ℕ) :
    (Complexify.liftIso V ^ (n : ℤ)) u = eCircle ((n : ℤ) • α) • u := by
  induction n with
  | zero =>
    simp [eCircle]
  | succ n ih =>
    have hpow : (Complexify.liftIso V ^ ((n + 1 : ℕ) : ℤ)) u =
        Complexify.liftIso V ((Complexify.liftIso V ^ (n : ℤ)) u) := by
      have : ((n + 1 : ℕ) : ℤ) = 1 + (n : ℤ) := by push_cast; ring
      rw [this, zpow_add, zpow_one]
      rfl
    rw [hpow, ih, map_smul, hu, smul_smul]
    congr 1
    have he : eCircle (((n + 1 : ℕ) : ℤ) • α) = eCircle ((n : ℤ) • α) * eCircle α := by
      simp only [eCircle, AddCircle.fourier_apply]
      have : (1 : ℤ) • (((n + 1 : ℕ) : ℤ) • α) = (1 : ℤ) • ((n : ℤ) • α) + (1 : ℤ) • α := by
        simp only [one_zsmul]
        rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring, add_zsmul, one_zsmul]
      rw [this, AddCircle.toCircle_add]
      push_cast
      rfl
    rw [he]

lemma norm_eCircle (t : CircleT) : ‖eCircle t‖ = 1 := by
  rw [eCircle, AddCircle.fourier_apply]
  exact Circle.norm_coe _

/-- Assembly of Lemma 2 (`lem:gaussian-pairs`) from Steps 1–4. -/
theorem lemma_2_gaussian_pairs_proof
    (hGXZ : GXZTheorem1_1)
    (F : GaussianCocycleFamily Z ν R hR H Ω ρ GF k)
    (i j : Fin k) (_hij : i ≠ j) (v_i v_j : H) :
    ∃ (b : ℕ → Z → ℂ) (α : ℕ → Z → CircleT),
      (∀ a : ℕ, Measurable (b a)) ∧
      (∀ a : ℕ, Measurable (α a)) ∧
      (∀ (m : ℕ) (y : Z), ∑ a ∈ Finset.range m, ‖b a y‖ ≤ ‖v_i‖ * ‖v_j‖) ∧
      ∀ᵐ z ∂ν,
        Tendsto
          (fun m : ℕ =>
            Filter.limsup
              (fun N : ℕ =>
                ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
                  ‖((∫ ω, GF.W v_i (((F.T i)^[n] (z, ω)).2) *
                          GF.W v_j (((F.T j)^[n] (z, ω)).2) ∂ρ : ℝ) : ℂ) -
                    ∑ a ∈ Finset.range m,
                      b a (R^[n] z) * eCircle ((n : ℤ) • α a (R^[n] z))‖)
              atTop)
          atTop (𝓝 0) := by
  have hV_meas : ∀ v : H, StronglyMeasurable (fun z => ratioOrtho F i j z v) := fun v => by
    change StronglyMeasurable (fun z => (F.U j (R.symm z)).symm (F.U i (R.symm z) v))
    refine stronglyMeasurable_apply_ortho (fun z => (F.U j (R.symm z)).symm) ?_
      ((F.measurable_U i v).comp_measurable R.symm.measurable)
    intro w
    exact (stronglyMeasurable_symm_ortho (F.U j) (F.measurable_U j) w).comp_measurable
      R.symm.measurable
  have hV_symm_meas : ∀ v : H, StronglyMeasurable (fun z => (ratioOrtho F i j z).symm v) := fun v => by
    change StronglyMeasurable (fun z => (F.U i (R.symm z)).symm (F.U j (R.symm z) v))
    refine stronglyMeasurable_apply_ortho (fun z => (F.U i (R.symm z)).symm) ?_
      ((F.measurable_U j v).comp_measurable R.symm.measurable)
    intro w
    exact (stronglyMeasurable_symm_ortho (F.U i) (F.measurable_U i) w).comp_measurable
      R.symm.measurable
  obtain ⟨α, f_atom, f_cont, hα_meas, hf_meas, hfc_meas, hfc_bound, hf_eig, hf_orth, hf_orth_c,
    hf_sum, hfc_wiener⟩ :=
    measurable_spectral_atoms_decomp (ratioOrtho F i j) hV_meas hV_symm_meas v_i
  have hf_norm : ∀ (m : ℕ) (y : Z), ∑ a ∈ Finset.range m, ‖f_atom a y‖ ^ 2 ≤ ‖v_i‖ ^ 2 := by
    intro m y
    set S : Complexify H := ∑ a ∈ Finset.range m, f_atom a y
    have hS_norm : ‖S‖ ^ 2 = ∑ a ∈ Finset.range m, ‖f_atom a y‖ ^ 2 := by
      dsimp only [S]
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq (𝕜 := ℂ)]
        have horth_k : inner ℂ (∑ a ∈ Finset.range k, f_atom a y) (f_atom k y) = 0 := by
          rw [sum_inner]
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [Finset.mem_range] at ha
          exact hf_orth a k y (by omega)
        rw [horth_k, map_zero, ih]
        ring
    have hS_orth_rem : inner ℂ S (Complexify.ofReal v_i - S) = 0 := by
      have hrem_sum : HasSum (fun a : ℕ => f_atom (m + a) y)
          (Complexify.ofReal v_i - Complexify.ofReal (f_cont y) - S) := by
        have h := (hasSum_nat_add_iff' m).2 (hf_sum y)
        simpa only [S, add_comm] using h
      have hinner_tail : HasSum (fun a : ℕ => inner ℂ S (f_atom (m + a) y))
          (inner ℂ S (Complexify.ofReal v_i - Complexify.ofReal (f_cont y) - S)) :=
        hrem_sum.mapL (innerSL ℂ S)
      have hzero_term : (fun a : ℕ => inner ℂ S (f_atom (m + a) y)) = fun _ => (0 : ℂ) := by
        funext a
        rw [sum_inner]
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [Finset.mem_range] at hb
        exact hf_orth b (m + a) y (by omega)
      have htail0 : inner ℂ S (Complexify.ofReal v_i - Complexify.ofReal (f_cont y) - S) = 0 := by
        rw [hzero_term] at hinner_tail
        exact hinner_tail.unique hasSum_zero
      have hc0 : inner ℂ S (Complexify.ofReal (f_cont y)) = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun b _ => hf_orth_c b y
      have hsplit : Complexify.ofReal v_i - S =
          (Complexify.ofReal v_i - Complexify.ofReal (f_cont y) - S) +
            Complexify.ofReal (f_cont y) := by abel
      rw [hsplit, inner_add_right, htail0, hc0, add_zero]
    have hpyth : ‖S + (Complexify.ofReal v_i - S)‖ ^ 2 =
        ‖S‖ ^ 2 + ‖Complexify.ofReal v_i - S‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), hS_orth_rem, map_zero]
      ring
    rw [add_sub_cancel, LinearIsometry.norm_map] at hpyth
    rw [← hS_norm]
    nlinarith [sq_nonneg ‖Complexify.ofReal v_i - S‖]
  obtain ⟨hb_meas, hb_bound, hb_summable, htail_ae⟩ :=
    discrete_tail_cesaro_ae_zero hR v_i v_j f_atom hf_meas hf_orth hf_norm
  set b : ℕ → Z → ℂ := fun a y => inner ℂ (Complexify.ofReal v_j) (f_atom a y)
  have hcont_ae := continuous_part_cesaro_ae_zero hGXZ F i j v_i v_j f_cont
    hfc_meas hfc_bound hfc_wiener
  refine ⟨b, α, hb_meas, hα_meas, hb_bound, ?_⟩
  have hptw : ∀ (m n : ℕ) (z : Z),
      ‖((∫ ω, GF.W v_i (((F.T i)^[n] (z, ω)).2) *
              GF.W v_j (((F.T j)^[n] (z, ω)).2) ∂ρ : ℝ) : ℂ) -
        ∑ a ∈ Finset.range m,
          b a (R^[n] z) * eCircle ((n : ℤ) • α a (R^[n] z))‖ ≤
        |inner ℝ ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))) v_j| +
          ∑' a : ℕ, ‖b (m + a) (R^[n] z)‖ := by
    intro m n z
    rw [ratio_cov_eq_inner F i j v_i v_j n z]
    set y := R^[n] z
    set U : Complexify H ≃ₗᵢ[ℂ] Complexify H := Complexify.liftIso (ratioOrtho F i j y) ^ (n : ℤ)
    let L : Complexify H →L[ℂ] ℂ :=
      (innerSL ℂ (Complexify.ofReal v_j)).comp U.toLinearIsometry.toContinuousLinearMap
    have hL_ofReal : ∀ w : H,
        L (Complexify.ofReal w) = ((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) w) v_j : ℝ) : ℂ) := by
      intro w
      change inner ℂ (Complexify.ofReal v_j) (U (Complexify.ofReal w)) = _
      rw [show U (Complexify.ofReal w) = Complexify.ofReal ((ratioOrtho F i j y ^ (n : ℤ)) w) from
        Complexify.liftIso_zpow_ofReal (ratioOrtho F i j y) (n : ℤ) w]
      rw [Complexify.inner_ofReal, real_inner_comm]
    have hL_atom : ∀ a : ℕ, L (f_atom a y) = b a y * eCircle ((n : ℤ) • α a y) := by
      intro a
      change inner ℂ (Complexify.ofReal v_j) (U (f_atom a y)) = _
      rw [show U (f_atom a y) = eCircle ((n : ℤ) • α a y) • f_atom a y from
        liftIso_zpow_eigenvector (hf_eig a y) n]
      rw [inner_smul_right, mul_comm]
    have hsumL : HasSum (fun a : ℕ => b a y * eCircle ((n : ℤ) • α a y))
        (((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) v_i) v_j : ℝ) : ℂ) -
          ((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j : ℝ) : ℂ)) := by
      have h := (hf_sum y).mapL L
      simp only [hL_atom, map_sub, hL_ofReal] at h
      exact h
    have htail_sum : HasSum (fun a : ℕ => b (m + a) y * eCircle ((n : ℤ) • α (m + a) y))
        ((((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) v_i) v_j : ℝ) : ℂ) -
          ((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j : ℝ) : ℂ)) -
          ∑ a ∈ Finset.range m, b a y * eCircle ((n : ℤ) • α a y)) := by
      simpa only [add_comm] using (hasSum_nat_add_iff' m).2 hsumL
    have heq_diff :
        ((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) v_i) v_j : ℝ) : ℂ) -
          ∑ a ∈ Finset.range m, b a y * eCircle ((n : ℤ) • α a y) =
        ((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j : ℝ) : ℂ) +
          ∑' a : ℕ, b (m + a) y * eCircle ((n : ℤ) • α (m + a) y) := by
      rw [htail_sum.tsum_eq]
      ring
    rw [heq_diff]
    calc ‖((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j : ℝ) : ℂ) +
            ∑' a : ℕ, b (m + a) y * eCircle ((n : ℤ) • α (m + a) y)‖
        ≤ ‖((inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j : ℝ) : ℂ)‖ +
            ‖∑' a : ℕ, b (m + a) y * eCircle ((n : ℤ) • α (m + a) y)‖ := norm_add_le _ _
      _ = |inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j| +
            ‖∑' a : ℕ, b (m + a) y * eCircle ((n : ℤ) • α (m + a) y)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j| +
            ∑' a : ℕ, ‖b (m + a) y * eCircle ((n : ℤ) • α (m + a) y)‖ := by
          gcongr
          refine norm_tsum_le_tsum_norm ?_
          have hsh : Summable (fun a : ℕ => ‖b (m + a) y‖) := by
            simpa only [add_comm] using (summable_nat_add_iff m).2 (hb_summable y)
          refine hsh.congr fun a => ?_
          rw [norm_mul, norm_eCircle, mul_one]
      _ = |inner ℝ ((ratioOrtho F i j y ^ (n : ℤ)) (f_cont y)) v_j| +
            ∑' a : ℕ, ‖b (m + a) y‖ := by
          congr 1
          refine tsum_congr fun a => ?_
          rw [norm_mul, norm_eCircle, mul_one]
  filter_upwards [hcont_ae, htail_ae] with z hz_cont hz_tail
  have hle_m : ∀ m : ℕ,
      Filter.limsup (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          ‖((∫ ω, GF.W v_i (((F.T i)^[n] (z, ω)).2) *
                  GF.W v_j (((F.T j)^[n] (z, ω)).2) ∂ρ : ℝ) : ℂ) -
            ∑ a ∈ Finset.range m,
              b a (R^[n] z) * eCircle ((n : ℤ) • α a (R^[n] z))‖) atTop ≤
      Filter.limsup (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          ∑' a : ℕ, ‖b (m + a) (R^[n] z)‖) atTop := by
    intro m
    set fN : ℕ → ℝ := fun N =>
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        ‖((∫ ω, GF.W v_i (((F.T i)^[n] (z, ω)).2) *
                GF.W v_j (((F.T j)^[n] (z, ω)).2) ∂ρ : ℝ) : ℂ) -
          ∑ a ∈ Finset.range m,
            b a (R^[n] z) * eCircle ((n : ℤ) • α a (R^[n] z))‖
    set cN : ℕ → ℝ := fun N =>
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        |inner ℝ ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))) v_j|
    set tN : ℕ → ℝ := fun N =>
      ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        ∑' a : ℕ, ‖b (m + a) (R^[n] z)‖
    have hpt : ∀ N : ℕ, fN N ≤ cN N + tN N := by
      intro N
      dsimp only [fN, cN, tN]
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Finset.sum_le_sum fun n _ => hptw m n z
    have htsum_bdd : ∀ y : Z, ∑' a : ℕ, ‖b (m + a) y‖ ≤ ‖v_i‖ * ‖v_j‖ := fun y => by
      have hsum_full : ∑' a : ℕ, ‖b a y‖ ≤ ‖v_i‖ * ‖v_j‖ :=
        Real.tsum_le_of_sum_range_le (fun a => norm_nonneg _) (fun M => hb_bound M y)
      have hsplit : ∑ a ∈ Finset.range m, ‖b a y‖ + ∑' a : ℕ, ‖b (m + a) y‖ = ∑' a : ℕ, ‖b a y‖ := by
        simpa only [add_comm] using (hb_summable y).sum_add_tsum_nat_add m
      have hnonneg : 0 ≤ ∑ a ∈ Finset.range m, ‖b a y‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have ht_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop tN := by
      refine ⟨‖v_i‖ * ‖v_j‖, Filter.eventually_map.2 (Filter.Eventually.of_forall fun N => ?_)⟩
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [tN]; positivity
      · dsimp only [tN]
        calc ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, ∑' a : ℕ, ‖b (m + a) (R^[n] z)‖
            ≤ ((N : ℝ)⁻¹) * ∑ _n ∈ Finset.Icc 1 N, (‖v_i‖ * ‖v_j‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact Finset.sum_le_sum fun n _ => htsum_bdd (R^[n] z)
          _ = ‖v_i‖ * ‖v_j‖ := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
    have hf_nonneg : ∀ N : ℕ, 0 ≤ fN N := fun N =>
      mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hf_cobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop fN :=
      ⟨0, fun a ha => by
        obtain ⟨N, hN⟩ := (Filter.eventually_map.1 ha).exists
        exact (hf_nonneg N).trans hN⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hc_ev : ∀ᶠ N : ℕ in atTop, cN N < ε / 2 := by
      have h := hz_cont.eventually (gt_mem_nhds (half_pos hε))
      exact h
    have ht_ev : ∀ᶠ N : ℕ in atTop, tN N < Filter.limsup tN atTop + ε / 2 :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos hε)) ht_bdd
    refine Filter.limsup_le_of_le hf_cobdd ?_
    filter_upwards [hc_ev, ht_ev] with N hNc hNt
    linarith [hpt N]
  have hge_m : ∀ m : ℕ,
      (0 : ℝ) ≤ Filter.limsup (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          ‖((∫ ω, GF.W v_i (((F.T i)^[n] (z, ω)).2) *
                  GF.W v_j (((F.T j)^[n] (z, ω)).2) ∂ρ : ℝ) : ℂ) -
            ∑ a ∈ Finset.range m,
              b a (R^[n] z) * eCircle ((n : ℤ) • α a (R^[n] z))‖) atTop := by
    intro m
    refine Filter.le_limsup_of_le ?_ ?_
    · refine ⟨2 * ‖v_i‖ * ‖v_j‖, Filter.eventually_map.2 (Filter.Eventually.of_forall fun N => ?_)⟩
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp; positivity
      · calc ((N : ℝ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
              ‖((∫ ω, GF.W v_i (((F.T i)^[n] (z, ω)).2) *
                      GF.W v_j (((F.T j)^[n] (z, ω)).2) ∂ρ : ℝ) : ℂ) -
                ∑ a ∈ Finset.range m,
                  b a (R^[n] z) * eCircle ((n : ℤ) • α a (R^[n] z))‖
            ≤ ((N : ℝ)⁻¹) * ∑ _n ∈ Finset.Icc 1 N, (2 * ‖v_i‖ * ‖v_j‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_sum fun n _ => ?_
              have h1 := hptw m n z
              have h2 : |inner ℝ ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))) v_j| ≤
                  ‖v_i‖ * ‖v_j‖ := by
                calc |inner ℝ ((ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))) v_j|
                    ≤ ‖(ratioOrtho F i j (R^[n] z) ^ (n : ℤ)) (f_cont (R^[n] z))‖ * ‖v_j‖ :=
                      abs_real_inner_le_norm _ _
                  _ = ‖f_cont (R^[n] z)‖ * ‖v_j‖ := by rw [LinearIsometryEquiv.norm_map]
                  _ ≤ ‖v_i‖ * ‖v_j‖ := mul_le_mul_of_nonneg_right (hfc_bound _) (norm_nonneg _)
              have h3 : ∑' a : ℕ, ‖b (m + a) (R^[n] z)‖ ≤ ‖v_i‖ * ‖v_j‖ := by
                have hsum_full : ∑' a : ℕ, ‖b a (R^[n] z)‖ ≤ ‖v_i‖ * ‖v_j‖ :=
                  Real.tsum_le_of_sum_range_le (fun a => norm_nonneg _) (fun M => hb_bound M _)
                have hsplit : ∑ a ∈ Finset.range m, ‖b a (R^[n] z)‖ +
                    ∑' a : ℕ, ‖b (m + a) (R^[n] z)‖ = ∑' a : ℕ, ‖b a (R^[n] z)‖ := by
                  simpa only [add_comm] using (hb_summable (R^[n] z)).sum_add_tsum_nat_add m
                have hnonneg : 0 ≤ ∑ a ∈ Finset.range m, ‖b a (R^[n] z)‖ :=
                  Finset.sum_nonneg fun _ _ => norm_nonneg _
                linarith
              linarith
          _ = 2 * ‖v_i‖ * ‖v_j‖ := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
    · intro c hc
      obtain ⟨N, hN⟩ := hc.exists
      exact (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans hN
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz_tail hge_m hle_m

end Lemma2Helpers

end GaussianCocycles
