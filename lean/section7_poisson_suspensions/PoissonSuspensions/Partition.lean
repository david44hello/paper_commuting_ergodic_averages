-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import PoissonSuspensions.Defs
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Regions on which one ratio has no invariant vector

Lemma 3 of the paper. The projection on the vectors of `L²` that are invariant under a measure
preserving map `D` is the limit of the ergodic averages, so it preserves positivity and commutes with
every operator that commutes with `f ↦ f ∘ D`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PoissonSuspensions

variable {W : Type*} [MeasurableSpace W]


/-! ### Commuting maps modulo null sets -/

section Maps

variable {μ : Measure W}

theorem ae_comp_of_measurePreserving {S : W → W} (hS : MeasurePreserving S μ μ) {p : W → Prop}
    (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, p (S x) :=
  hS.quasiMeasurePreserving.ae h

/-- A measurable inverse modulo null sets of a measure-preserving map preserves the measure. -/
theorem measurePreserving_of_ae_inverse {S Q : W → W} (hS : MeasurePreserving S μ μ)
    (hQ : Measurable Q) (h : ∀ᵐ p ∂μ, Q (S p) = p) : MeasurePreserving Q μ μ := by
  refine ⟨hQ, ?_⟩
  calc μ.map Q = (μ.map S).map Q := by rw [hS.map_eq]
    _ = μ.map (Q ∘ S) := Measure.map_map hQ hS.measurable
    _ = μ.map id := Measure.map_congr h
    _ = μ := Measure.map_id

private lemma ae_comm_comp {S T T' : W → W} (hT' : MeasurePreserving T' μ μ)
    (h : ∀ᵐ p ∂μ, S (T p) = T (S p)) (h' : ∀ᵐ p ∂μ, S (T' p) = T' (S p)) :
    ∀ᵐ p ∂μ, S ((T ∘ T') p) = (T ∘ T') (S p) := by
  filter_upwards [ae_comp_of_measurePreserving hT' h, h'] with p hp hp'
  simp only [Function.comp_apply]
  rw [hp, hp']

private lemma ae_comm_symm {S T : W → W} (h : ∀ᵐ p ∂μ, S (T p) = T (S p)) :
    ∀ᵐ p ∂μ, T (S p) = S (T p) :=
  h.mono fun _ hp => hp.symm

/-- A map that commutes with `S'` commutes with the inverse `Q` of `S'`. -/
private lemma ae_comm_inverse {S S' Q : W → W} (hS : MeasurePreserving S μ μ)
    (hQ : MeasurePreserving Q μ μ) (h1 : ∀ᵐ p ∂μ, Q (S' p) = p) (h2 : ∀ᵐ p ∂μ, S' (Q p) = p)
    (h : ∀ᵐ p ∂μ, S (S' p) = S' (S p)) : ∀ᵐ p ∂μ, S (Q p) = Q (S p) := by
  filter_upwards [ae_comp_of_measurePreserving (hS.comp hQ) h1,
    ae_comp_of_measurePreserving hQ h, h2] with p hp1 hp2 hp3
  simp only [Function.comp_apply] at hp1
  rw [← hp1, ← hp2, hp3]

/-- `f` is invariant under `S Q`, where `Q` is the inverse of `S'`, if and only if
`f ∘ S = f ∘ S'`. -/
theorem comp_ratio_ae_eq_iff {S S' Q : W → W} (hS' : MeasurePreserving S' μ μ)
    (hQ : MeasurePreserving Q μ μ) (h1 : ∀ᵐ p ∂μ, Q (S' p) = p) (h2 : ∀ᵐ p ∂μ, S' (Q p) = p)
    {F : Type*} (f : W → F) :
    (∀ᵐ p ∂μ, f (S (Q p)) = f p) ↔ ∀ᵐ p ∂μ, f (S p) = f (S' p) := by
  constructor
  · intro h
    filter_upwards [ae_comp_of_measurePreserving hS' h, h1] with p hp hp1
    rw [← hp, hp1]
  · intro h
    filter_upwards [ae_comp_of_measurePreserving hQ h, h2] with p hp hp2
    rw [hp, hp2]

end Maps

/-! ### The projection on the invariant vectors -/

section Projection

variable {μ : Measure W}

/-- The operator `f ↦ f ∘ S` on the real space `L²`. -/
noncomputable def koopman {S : W → W} (hS : MeasurePreserving S μ μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ S hS).toContinuousLinearMap

theorem coeFn_koopman {S : W → W} (hS : MeasurePreserving S μ μ) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, koopman hS f x = f (S x) :=
  Lp.coeFn_compMeasurePreserving f hS

theorem koopman_eq_self_iff {S : W → W} (hS : MeasurePreserving S μ μ) (f : Lp ℝ 2 μ) :
    koopman hS f = f ↔ ∀ᵐ x ∂μ, f (S x) = f x := by
  constructor
  · intro h
    filter_upwards [coeFn_koopman hS f] with x hx
    rw [← hx, h]
  · intro h
    refine Lp.ext ?_
    filter_upwards [coeFn_koopman hS f, h] with x hx hx'
    rw [hx, hx']

private lemma koopman_comm {S T : W → W} (hS : MeasurePreserving S μ μ)
    (hT : MeasurePreserving T μ μ) (h : ∀ᵐ p ∂μ, S (T p) = T (S p)) (f : Lp ℝ 2 μ) :
    koopman hS (koopman hT f) = koopman hT (koopman hS f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_koopman hS (koopman hT f), coeFn_koopman hT (koopman hS f),
    ae_comp_of_measurePreserving hS (coeFn_koopman hT f),
    ae_comp_of_measurePreserving hT (coeFn_koopman hS f), h] with p h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

/-- The orthogonal projection on the vectors of `L²` that are invariant under `D`. -/
noncomputable def fixedProj {D : W → W} (hD : MeasurePreserving D μ μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ((koopman hD).eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)).starProjection

theorem tendsto_fixedProj {D : W → W} (hD : MeasurePreserving D μ μ) (f : Lp ℝ 2 μ) :
    Tendsto (fun N => birkhoffAverage ℝ (koopman hD) _root_.id N f) atTop
      (𝓝 (fixedProj hD f)) :=
  (koopman hD).tendsto_birkhoffAverage_orthogonalProjection
    (LinearIsometry.norm_toContinuousLinearMap_le _) f

theorem koopman_fixedProj {D : W → W} (hD : MeasurePreserving D μ μ) (f : Lp ℝ 2 μ) :
    koopman hD (fixedProj hD f) = fixedProj hD f :=
  Submodule.starProjection_apply_mem ((koopman hD).eqLocus (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) f

private lemma fixedProj_eq_self {D : W → W} (hD : MeasurePreserving D μ μ) {f : Lp ℝ 2 μ}
    (h : koopman hD f = f) : fixedProj hD f = f :=
  Submodule.starProjection_eq_self_iff.2 h

private lemma fixedProj_comm {D : W → W} (hD : MeasurePreserving D μ μ)
    (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (h : ∀ f, A (koopman hD f) = koopman hD (A f)) (f : Lp ℝ 2 μ) :
    A (fixedProj hD f) = fixedProj hD (A f) := by
  have hiter : ∀ n : ℕ, A ((koopman hD)^[n] f) = (koopman hD)^[n] (A f) := fun n =>
    (Function.Semiconj.iterate_right (f := A) (ga := koopman hD) (gb := koopman hD) h n) f
  refine tendsto_nhds_unique ((A.continuous.tendsto _).comp (tendsto_fixedProj hD f))
    ((tendsto_fixedProj hD (A f)).congr fun N => ?_)
  simp [birkhoffAverage, birkhoffSum, hiter, map_sum]

private lemma fixedProj_nonneg {D : W → W} (hD : MeasurePreserving D μ μ) {f : Lp ℝ 2 μ}
    (hf : 0 ≤ f) : 0 ≤ fixedProj hD f := by
  have hstep : ∀ g : Lp ℝ 2 μ, 0 ≤ g → 0 ≤ koopman hD g := by
    intro g hg
    rw [← Lp.coeFn_nonneg] at hg ⊢
    filter_upwards [coeFn_koopman hD g, ae_comp_of_measurePreserving hD hg] with x hx hx'
    rw [hx]
    exact hx'
  have hiter : ∀ n : ℕ, 0 ≤ (koopman hD)^[n] f := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  refine ge_of_tendsto' (tendsto_fixedProj hD f) fun N => ?_
  have hsum : 0 ≤ birkhoffSum (koopman hD) _root_.id N f := Finset.sum_nonneg fun n _ => hiter n
  rw [← Lp.coeFn_nonneg] at hsum ⊢
  filter_upwards [hsum, Lp.coeFn_smul ((N : ℝ)⁻¹) (birkhoffSum (koopman hD) _root_.id N f)]
    with x h1 h2
  rw [birkhoffAverage, h2]
  exact mul_nonneg (by positivity) h1

/-- Where the projection of `b ≥ 0` vanishes and `b` does not, every projection vanishes. -/
private lemma ae_zero_or_zero {D : W → W} (hD : MeasurePreserving D μ μ) {b c : Lp ℝ 2 μ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∀ᵐ x ∂μ, fixedProj hD b x = 0 → b x = 0 ∨ fixedProj hD c x = 0 := by
  set N : Set W := {x | fixedProj hD b x = 0} with hN
  have hNm : MeasurableSet N :=
    (Lp.stronglyMeasurable (fixedProj hD b)).measurable (measurableSet_singleton 0)
  have hmem : MemLp (N.indicator (fixedProj hD c)) 2 μ := (Lp.memLp _).indicator hNm.nullMeasurableSet
  set v : Lp ℝ 2 μ := hmem.toLp _ with hv
  have hvx : ∀ᵐ x ∂μ, v x = N.indicator (fixedProj hD c) x := hmem.coeFn_toLp
  have hfix : ∀ f : Lp ℝ 2 μ, ∀ᵐ x ∂μ, fixedProj hD f (D x) = fixedProj hD f x := fun f =>
    (koopman_eq_self_iff hD _).1 (koopman_fixedProj hD f)
  have hinv : koopman hD v = v := by
    rw [koopman_eq_self_iff]
    filter_upwards [hvx, ae_comp_of_measurePreserving hD hvx, hfix b, hfix c] with x h1 h2 h3 h4
    rw [h1, h2]
    by_cases hx : x ∈ N
    · have hx' : D x ∈ N := by
        change fixedProj hD b (D x) = 0
        rw [h3]
        exact hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', h4]
    · have hx' : D x ∉ N := by
        change ¬ fixedProj hD b (D x) = 0
        rw [h3]
        exact hx
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
  have hzero : ⟪b, v⟫ = 0 := by
    calc ⟪b, v⟫ = ⟪b, fixedProj hD v⟫ := by rw [fixedProj_eq_self hD hinv]
      _ = ⟪fixedProj hD b, v⟫ := (Submodule.inner_starProjection_left_eq_right _ b v).symm
      _ = 0 := by
        rw [L2.inner_def]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hvx] with x hx
        rw [hx]
        by_cases hxN : x ∈ N
        · have hx0 : fixedProj hD b x = 0 := hxN
          simp [hx0]
        · simp [Set.indicator_of_notMem hxN]
  have hb' : ∀ᵐ x ∂μ, 0 ≤ b x := (Lp.coeFn_nonneg b).2 hb
  have hc' : ∀ᵐ x ∂μ, 0 ≤ fixedProj hD c x := (Lp.coeFn_nonneg _).2 (fixedProj_nonneg hD hc)
  have hint : (fun x => ⟪b x, v x⟫) =ᵐ[μ] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ (L2.integrable_inner b v)).1 ?_
    · filter_upwards [hvx, hb', hc'] with x h1 h2 h3
      rw [h1]
      simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial]
      refine mul_nonneg ?_ h2
      by_cases hx : x ∈ N
      · rw [Set.indicator_of_mem hx]
        exact h3
      · rw [Set.indicator_of_notMem hx]
    · rw [← L2.inner_def]
      exact hzero
  filter_upwards [hint, hvx] with x h1 h2 hx
  have hxN : x ∈ N := hx
  rw [h2, Set.indicator_of_mem hxN] at h1
  simp only [Pi.zero_apply, RCLike.inner_apply, conj_trivial] at h1
  exact (mul_eq_zero.1 h1).symm

/-- There is a strictly positive function in `L²`. -/
private lemma exists_pos_memLp (μ : Measure W) [SigmaFinite μ] :
    ∃ a : Lp ℝ 2 μ, ∀ᵐ x ∂μ, 0 < a x := by
  obtain ⟨g, hpos, hg, hlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hmeas : Measurable fun x => Real.sqrt (g x : ℝ) := hg.coe_nnreal_real.sqrt
  have hmem : MemLp (fun x => Real.sqrt (g x : ℝ)) 2 μ := by
    rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
    simp only [Real.sq_sqrt (NNReal.coe_nonneg _)]
    refine ⟨hg.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => NNReal.coe_nonneg _)]
    simp only [ENNReal.ofReal_coe_nnreal]
    exact hlt.trans ENNReal.one_lt_top
  refine ⟨hmem.toLp _, ?_⟩
  filter_upwards [hmem.coeFn_toLp] with x hx
  rw [hx]
  exact Real.sqrt_pos.2 (NNReal.coe_pos.2 (hpos x))

end Projection

theorem NoInvariantVector.mono {μ : Measure W} {S S' : W → W} {L L' : Set W}
    (h : NoInvariantVector μ S S' L') (hL : ∀ᵐ x ∂μ, x ∈ L → x ∈ L') :
    NoInvariantVector μ S S' L := by
  intro f hf h0 hinv
  refine h f hf ?_ hinv
  filter_upwards [h0, hL] with x hx hx' hxL
  exact hx fun hmem => hxL (hx' hmem)

/-- **Lemma 3.** Let `S_0, …, S_{k-1}` be commuting invertible measure-preserving maps of a
σ-finite space and `I` a nonempty set of indices such that no set of positive finite measure is
invariant under all the ratios `S_i S_j⁻¹`, `i, j ∈ I`. Then there is a finite partition into
regions invariant under every `S_l`, such that on each region one ratio with indices in `I` has no
nonzero invariant `L²` vector. -/
theorem exists_invariant_partition {k : ℕ} {μ : Measure W} [SigmaFinite μ] {S : Fin k → W → W}
    (hS : ∀ i, MeasurePreserving (S i) μ μ)
    (hinv : ∀ i, ∃ S' : W → W, Measurable S' ∧ (∀ᵐ p ∂μ, S' (S i p) = p) ∧
      (∀ᵐ p ∂μ, S i (S' p) = p))
    (hcomm : ∀ i j, ∀ᵐ p ∂μ, S i (S j p) = S j (S i p))
    {I : Finset (Fin k)} (hne : I.Nonempty) (hI : NoCommonFiniteInvariantSet μ S I) :
    ∃ (m : ℕ) (L : Fin m → Set W) (i j : Fin m → Fin k),
      (∀ l, MeasurableSet (L l)) ∧ Pairwise (Function.onFun Disjoint L) ∧
      (⋃ l, L l) = Set.univ ∧ (∀ l a, S a ⁻¹' L l =ᵐ[μ] L l) ∧
      ∀ l, i l ∈ I ∧ j l ∈ I ∧ NoInvariantVector μ (S (i l)) (S (j l)) (L l) := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨Q, hQm, hQ1, hQ2⟩ := hinv i₀
  have hQ : MeasurePreserving Q μ μ := measurePreserving_of_ae_inverse (hS i₀) hQm hQ1
  obtain ⟨a, ha⟩ := exists_pos_memLp μ
  have ha0 : 0 ≤ a := (Lp.coeFn_nonneg a).1 (ha.mono fun x hx => hx.le)
  -- the ratios `D i = S i Q` commute with each other and with all the maps
  have hD : ∀ i, MeasurePreserving (S i ∘ Q) μ μ := fun i => (hS i).comp hQ
  have hSQ : ∀ i, ∀ᵐ p ∂μ, S i (Q p) = Q (S i p) := fun i =>
    ae_comm_inverse (hS i) hQ hQ1 hQ2 (hcomm i i₀)
  have hSD : ∀ b i, ∀ᵐ p ∂μ, S b ((S i ∘ Q) p) = (S i ∘ Q) (S b p) := fun b i =>
    ae_comm_comp hQ (hcomm b i) (hSQ b)
  have hQD : ∀ i, ∀ᵐ p ∂μ, Q ((S i ∘ Q) p) = (S i ∘ Q) (Q p) := fun i =>
    ae_comm_comp hQ (ae_comm_symm (hSQ i)) (Eventually.of_forall fun _ => rfl)
  have hDD : ∀ i j, ∀ᵐ p ∂μ, (S i ∘ Q) ((S j ∘ Q) p) = (S j ∘ Q) ((S i ∘ Q) p) := fun i j =>
    ae_comm_comp hQ (ae_comm_symm (hSD j i)) (ae_comm_symm (hQD i))
  -- the projections commute with each other and with all the maps
  have hPV : ∀ b i f, koopman (hS b) (fixedProj (hD i) f) = fixedProj (hD i) (koopman (hS b) f) :=
    fun b i => fixedProj_comm (hD i) _ (koopman_comm (hS b) (hD i) (hSD b i))
  have hPD : ∀ i j f, fixedProj (hD i) (koopman (hD j) f) = koopman (hD j) (fixedProj (hD i) f) :=
    fun i j f => (fixedProj_comm (hD i) _ (koopman_comm (hD j) (hD i) (hDD j i)) f).symm
  have hPP : ∀ i j f, fixedProj (hD i) (fixedProj (hD j) f) = fixedProj (hD j) (fixedProj (hD i) f) :=
    fun i j => fixedProj_comm (hD j) _ (hPD i j)
  -- the zero sets of the projections of `a`
  set G : Fin k → Set W := fun l => {x | l ∈ I ∧ fixedProj (hD l) a x = 0} with hG
  have hGm : ∀ l, MeasurableSet (G l) := fun l =>
    (MeasurableSet.const (l ∈ I)).inter
      ((Lp.stronglyMeasurable (fixedProj (hD l) a)).measurable (measurableSet_singleton 0))
  have hGinv : ∀ b, ∀ᵐ x ∂μ, ∀ l, S b x ∈ G l ↔ x ∈ G l := by
    intro b
    rw [ae_all_iff]
    intro l
    have hVa : ∀ᵐ x ∂μ, 0 < koopman (hS b) a x := by
      filter_upwards [coeFn_koopman (hS b) a, ae_comp_of_measurePreserving (hS b) ha] with x h1 h2
      rwa [h1]
    have hVa0 : 0 ≤ koopman (hS b) a := (Lp.coeFn_nonneg _).1 (hVa.mono fun x hx => hx.le)
    have hval := coeFn_koopman (hS b) (fixedProj (hD l) a)
    rw [hPV] at hval
    filter_upwards [hval, ae_zero_or_zero (hD l) ha0 hVa0, ae_zero_or_zero (hD l) hVa0 ha0, ha, hVa]
      with x h1 h2 h3 h4 h5
    refine and_congr_right fun _ => ?_
    rw [← h1]
    exact ⟨fun h => (h3 h).resolve_left h5.ne', fun h => (h2 h).resolve_left h4.ne'⟩
  have hGno : ∀ l ∈ I, NoInvariantVector μ (S l) (S i₀) (G l) := by
    intro l _ f hf h0 hfinv
    set v : Lp ℝ 2 μ := hf.norm.toLp _ with hv
    have hvx : ∀ᵐ x ∂μ, v x = ‖f x‖ := hf.norm.coeFn_toLp
    have hv0 : 0 ≤ v := (Lp.coeFn_nonneg v).1 (hvx.mono fun x hx => by rw [hx]; exact norm_nonneg _)
    have hfix : koopman (hD l) v = v := by
      rw [koopman_eq_self_iff]
      have hratio := (comp_ratio_ae_eq_iff (S := S l) (hS i₀) hQ hQ1 hQ2 f).2 hfinv
      filter_upwards [hvx, ae_comp_of_measurePreserving (hD l) hvx, hratio] with x h1 h2 h3
      rw [h1, h2, Function.comp_apply, h3]
    filter_upwards [ae_zero_or_zero (hD l) ha0 hv0, h0, ha, hvx] with x h1 h2 h3 h4
    by_cases hx : x ∈ G l
    · have h5 := (h1 hx.2).resolve_left h3.ne'
      rw [fixedProj_eq_self (hD l) hfix, h4] at h5
      exact norm_eq_zero.1 h5
    · exact h2 hx
  -- almost every point lies in one of the zero sets
  have hchain : ∀ J : Finset (Fin k), J ⊆ I → ∃ b : Lp ℝ 2 μ, 0 ≤ b ∧
      (∀ᵐ x ∂μ, b x = 0 → ∃ l, x ∈ G l) ∧ ∀ i ∈ J, fixedProj (hD i) b = b := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨a, ha0, ha.mono fun x hx h => absurd h hx.ne', by simp⟩
    | insert j J _ ih =>
      intro hJ
      obtain ⟨b, hb0, hbx, hbJ⟩ := ih fun i hi => hJ (Finset.mem_insert_of_mem hi)
      refine ⟨fixedProj (hD j) b, fixedProj_nonneg (hD j) hb0, ?_, fun i hi => ?_⟩
      · filter_upwards [hbx, ae_zero_or_zero (hD j) hb0 ha0] with x h1 h2 h3
        rcases h2 h3 with h | h
        · exact h1 h
        · exact ⟨j, hJ (Finset.mem_insert_self _ _), h⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact fixedProj_eq_self _ (koopman_fixedProj _ _)
        · rw [hPP, hbJ i hi]
  have hcover : ∀ᵐ x ∂μ, ∃ l, x ∈ G l := by
    obtain ⟨b, hb0, hbx, hbI⟩ := hchain I subset_rfl
    have hbS : ∀ i ∈ I, ∀ᵐ x ∂μ, b (S i x) = b (S i₀ x) := fun i hi =>
      (comp_ratio_ae_eq_iff (S := S i) (hS i₀) hQ hQ1 hQ2 b).1
        ((koopman_eq_self_iff (hD i) b).1 (by rw [← hbI i hi]; exact koopman_fixedProj _ _))
    have hnull : ∀ n : ℕ, μ {x | (1 : ℝ) / (n + 1) ≤ b x} = 0 := by
      intro n
      have hpos : (0 : ℝ) < 1 / (n + 1) := by positivity
      refine hI _ (measurableSet_le measurable_const (Lp.stronglyMeasurable b).measurable) ?_ ?_
      · intro i hi j hj
        filter_upwards [hbS i hi, hbS j hj] with x h1 h2
        change (1 : ℝ) / (n + 1) ≤ b (S i x) ↔ (1 : ℝ) / (n + 1) ≤ b (S j x)
        rw [h1, h2]
      · refine ne_top_of_le_ne_top ((Lp.memLp b).meas_ge_lt_top' (ε := ENNReal.ofReal (1 / (n + 1)))
          two_ne_zero ENNReal.ofNat_ne_top (ENNReal.ofReal_pos.2 hpos).ne').ne (measure_mono ?_)
        intro x hx
        change ENNReal.ofReal (1 / (n + 1)) ≤ ‖b x‖ₑ
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_trans hx (Real.le_norm_self _))
    have hsmall : ∀ᵐ x ∂μ, ∀ n : ℕ, ¬ (1 : ℝ) / (n + 1) ≤ b x :=
      ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hnull n)
    filter_upwards [hsmall, hbx, (Lp.coeFn_nonneg b).2 hb0] with x h1 h2 h3
    refine h2 (le_antisymm ?_ h3)
    by_contra hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (not_le.1 hx)
    exact h1 n hn.le
  -- the partition
  set L : Fin k → Set W := fun l => {x | (x ∈ G l ∧ ∀ l' < l, x ∉ G l') ∨
    (l = i₀ ∧ ∀ l', x ∉ G l')} with hL
  refine ⟨k, L, fun l => if l ∈ I then l else i₀, fun _ => i₀, fun l => ?_, ?_, ?_, fun l b => ?_,
    fun l => ⟨?_, hi₀, ?_⟩⟩
  · have hnot : ∀ l', MeasurableSet {x | x ∉ G l'} := fun l' => (hGm l').compl
    change MeasurableSet ((G l ∩ {x | ∀ l' < l, x ∉ G l'}) ∪
      ({_x | l = i₀} ∩ {x | ∀ l', x ∉ G l'}))
    refine ((hGm l).inter ?_).union ((MeasurableSet.const (l = i₀)).inter ?_)
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun l' => MeasurableSet.iInter fun _ => hnot l'
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun l' => hnot l'
  · intro l l' hne
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hx' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rcases lt_or_gt_of_ne hne with h | h
      · exact h4 l h h1
      · exact h2 l' h h3
    · exact h4 l h1
    · exact h2 l' h3
    · exact hne (h1.trans h3.symm)
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
    by_cases hx : ∃ l, x ∈ G l
    · obtain ⟨l, hl, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin k)) {l | x ∈ G l} hx
      exact ⟨l, Or.inl ⟨hl, fun l' hl' hmem => hmin l' hmem hl'⟩⟩
    · exact ⟨i₀, Or.inr ⟨rfl, not_exists.1 hx⟩⟩
  · filter_upwards [hGinv b] with x hx
    change ((S b x ∈ G l ∧ ∀ l' < l, S b x ∉ G l') ∨ (l = i₀ ∧ ∀ l', S b x ∉ G l')) ↔
      ((x ∈ G l ∧ ∀ l' < l, x ∉ G l') ∨ (l = i₀ ∧ ∀ l', x ∉ G l'))
    simp only [hx]
  · dsimp only
    split_ifs with h
    · exact h
    · exact hi₀
  · have hsub : ∀ᵐ x ∂μ, x ∈ L l → x ∈ G l := by
      filter_upwards [hcover] with x ⟨l', hl'⟩ hx
      rcases hx with h | h
      · exact h.1
      · exact absurd hl' (h.2 l')
    by_cases h : l ∈ I
    · simp only [h, ite_true]
      exact (hGno l h).mono hsub
    · intro f _ h0 _
      filter_upwards [h0, hsub] with x h1 h2
      exact h1 fun hx => h (h2 hx).1

end PoissonSuspensions
