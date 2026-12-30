-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.Nat.Log

/-!
# Challenge Statements for Pointwise Multiple Ergodic Averages of Commuting Affine Cocycles

Standalone challenge file (Mathlib-only imports) for the four compared main results:
* Theorem 1 (`thm_1_movingpoly_jump_bound`, `thm_1_movingpoly_ae_converges`)
* Theorem 3 (`thm_3_fullabelian_of_Q`, `thm_3_fullabelian`)

Seven additional paper declarations — Corollary 4 (`cor_4_forward`, `cor_4_converse`,
`cor_4_equivalence`) and Lemmas 2, 5, and 6 (`lem_2_grouping`, `lem_5_scalarperiod_bound`,
`lem_5_scalarperiod_mean`, `lem_6_recurrence`) — are also proved and audited in
`AbelianAffine/Paper/Statements.lean` and `PrintAxioms.lean`, and are intentionally kept out of
the Comparator comparison surface because Corollary 4's reductions collapse to `True ↔ True` as
standalone statements once Theorems 1 and 3 hold, while Lemmas 2, 5, and 6 are supporting lemmas.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace AbelianAffine

/-! ### Core definitions (identical to `AbelianAffine/Defs.lean`) -/

/-- Circle exponential $e(t) = \exp(2\pi i t)$. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- Evaluation of a real polynomial of degree at most `d` (allowing constant term) at integer `n`. -/
def evalPoly {d : ℕ} (α : Fin (d + 1) → ℝ) (n : ℤ) : ℝ :=
  ∑ j : Fin (d + 1), α j * (n : ℝ) ^ (j : ℕ)

/-- Evaluation of a degree-`m` moving polynomial phase $\sum_{j=1}^m n^j \theta_j$ (no constant term). -/
def evalMovingPhase {m : ℕ} (θ : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin m, (n : ℝ) ^ (j.1 + 1) * θ j

/-- One-map ergodic average with a moving-endpoint polynomial phase of degree at most `d`:
$A_N(z) = \frac{1}{N} \sum_{n=1}^N a(R^n z)\, e(P_{R^n z}(n))$. -/
noncomputable def movingPolyAvg {Z : Type*} (R : Z → Z) {d : ℕ}
    (α : Fin (d + 1) → Z → ℝ) (a : Z → ℂ) (N : ℕ) (z : Z) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
    a (R^[n] z) * ePhase (evalPoly (fun j => α j (R^[n] z)) (n : ℤ))

/-- Predicate asserting the existence of `m` ordered disjoint increments of magnitude `> lam`
for a sequence `seq : ℕ → ℂ`, where increments use integer lengths `1 ≤ N_i < N'_i` and
the next increment may start at `N'_i` (`N'_i ≤ N_j` for `i < j`). -/
def HasJumps (seq : ℕ → ℂ) (lam : ℝ) (m : ℕ) : Prop :=
  ∃ (N N' : Fin m → ℕ),
    (∀ i, 1 ≤ N i ∧ N i < N' i) ∧
    (∀ i j : Fin m, i < j → N' i ≤ N j) ∧
    (∀ i, lam < ‖seq (N' i) - seq (N i)‖)

/-- The supremum $J_\lambda(\mathrm{seq}) \in \mathbb{N} \cup \{\infty\}$ of the number of
ordered disjoint increments of magnitude greater than `lam`. -/
noncomputable def jumpCount (seq : ℕ → ℂ) (lam : ℝ) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : HasJumps seq lam r), (r : ℕ∞)

/-- Classical character separation property for a topological abelian group: every nonzero
element is detected by a continuous character into the circle. For compact Hausdorff abelian
groups this is a standard consequence of Peter–Weyl / Pontryagin duality (T. Tao, *Hilbert's
Fifth Problem and Related Topics*, AMS GSM 153, 2014, Theorem 1.4.12 p. 84 and Exercises
1.4.22–1.4.23(i) p. 87; L. Pontryagin, *The Theory of Topological Commutative Groups*,
Ann. of Math. 35 (1934), 361–388, DOI 10.2307/1968438), supplied here as an explicit typed
hypothesis because it is not yet proved in Mathlib `v4.37.1`. -/
def CharacterSeparation (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Prop :=
  ∀ g : G, g ≠ 0 → ∃ χ : PontryaginDual (Multiplicative G), χ (Multiplicative.ofAdd g) ≠ 1

/-- An affine skew product $S(z, x) = (R z, a(z) + A(z) x)$ over an invertible base map `R`
with measurable translation `a(z)` and a family of continuous group automorphisms `A(z)` with
jointly measurable forward and inverse fiber actions (`measurable_aut_apply`,
`measurable_aut_symm_apply`). -/
structure AffineSkewProduct {Z : Type*} [MeasurableSpace Z] (R : Z ≃ᵐ Z)
    (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] where
  trans : Z → G
  aut : Z → (G ≃ₜ+ G)
  measurable_trans : Measurable trans
  measurable_aut_apply : Measurable (fun p : Z × G => aut p.1 p.2)
  measurable_aut_symm_apply : Measurable (fun p : Z × G => (aut p.1).symm p.2)

/-- Underlying transformation $S(z, x) = (R z, a(z) + A(z) x)$ of an `AffineSkewProduct`. -/
def AffineSkewProduct.toFun {Z : Type*} [MeasurableSpace Z] {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (S : AffineSkewProduct R G) : Z × G → Z × G :=
  fun p => (R p.1, S.trans p.1 + S.aut p.1 p.2)

/-- Almost-everywhere commutativity of two affine skew products on `(Z × G, ν × mG)`. -/
def CommuteAE {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) {R : Z ≃ᵐ Z}
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] (mG : Measure G)
    (S₁ S₂ : AffineSkewProduct R G) : Prop :=
  ∀ᵐ p ∂(ν.prod mG), S₁.toFun (S₂.toFun p) = S₂.toFun (S₁.toFun p)

/-- Multiple ergodic average with an extra moving polynomial phase of degree `m`:
$\frac{1}{N} \sum_{n=1}^N e(\sum_{j=1}^m n^j \theta_j(R^n z)) \prod_{i=1}^k f_i(S_i^n(z, x))$. -/
noncomputable def multipleErgodicAvg {Z G : Type*} (R : Z → Z) {k m : ℕ}
    (S : Fin k → Z × G → Z × G) (f : Fin k → Z × G → ℂ) (θ : Fin m → Z → ℝ)
    (N : ℕ) (p : Z × G) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
    ePhase (evalMovingPhase (fun j => θ j (R^[n] p.1)) n) *
      ∏ i : Fin k, f i ((S i)^[n] p)

/-- Assertion $Q(d)$ from Section 3: pointwise a.e. convergence of scalar degree-$d$ moving
polynomial phase averages on every invertible standard probability system. -/
def ScalarConvergenceProp (d : ℕ) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (_ : MeasurePreserving R ν ν)
    (a : Z → ℂ) (_ : Measurable a) (_ : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M)
    (θ : Fin d → Z → ℝ) (_ : ∀ j, Measurable (θ j)),
    ∀ᵐ z ∂ν, ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        a (R^[n] z) * ePhase (evalMovingPhase (fun j => θ j (R^[n] z)) n))
      Filter.atTop (𝓝 L)

/-! ### Four compared main statements -/

/-- Theorem 1 (quantitative jump bound): for every degree `d : ℕ`, there exist `C > 0` and `c > 0`
depending only on `d` such that for every probability-preserving system `(Z, ν, R)`, measurable
coefficients `α : Fin (d + 1) → Z → ℝ`, measurable `a : Z → ℂ` with `‖a z‖ ≤ 1`, `0 < lam < 1`,
and integer `m ≥ 1`, `(ν {z | m ≤ jumpCount (movingPolyAvg R α a · z) lam}).toReal ≤ C * lam ^ (-C) * m ^ (-c)`. -/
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
  sorry

/-- Theorem 1 (a.e. convergence): for every probability-preserving system `(Z, ν, R)`, degree
`d : ℕ`, measurable coefficients `α : Fin (d + 1) → Z → ℝ`, and bounded measurable `a : Z → ℂ`,
the averages `movingPolyAvg R α a N z` converge as `N → ∞` for `ν`-almost every `z`. -/
theorem thm_1_movingpoly_ae_converges {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z → Z) (hR : MeasurePreserving R ν ν)
    (d : ℕ) (α : Fin (d + 1) → Z → ℝ) (hα : ∀ j, Measurable (α j))
    (a : Z → ℂ) (ha_m : Measurable a) (ha_b : ∃ M : ℝ, ∀ z, ‖a z‖ ≤ M) :
    ∀ᵐ z ∂ν, ∃ L : ℂ, Filter.Tendsto (fun N => movingPolyAvg R α a N z) Filter.atTop (𝓝 L) := by
  sorry

/-- Theorem 3 (conditional on `Q(max 1 (max (k - 1) m))`): for every invertible standard
probability-preserving base `(Z, ν, R)`, compact metrizable abelian group `G` with Borel Haar
probability measure `mG` satisfying `CharacterSeparation G`, `k ≥ 1`, `m : ℕ`,
`hQ : ScalarConvergenceProp (max 1 (max (k - 1) m))`, `k` pairwise a.e.-commuting affine skew
products `S`, bounded measurable `f : Fin k → Z × G → ℂ`, and measurable `θ : Fin m → Z → ℝ`,
`multipleErgodicAvg R (fun i => (S i).toFun) f θ N p` converges `(ν × mG)`-a.e. -/
theorem thm_3_fullabelian_of_Q
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
    (hQ : ScalarConvergenceProp (max 1 (max (k - 1) m)))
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
  sorry

/-- Theorem 3 (with `Q` discharged by Theorem 1): for every invertible standard
probability-preserving base `(Z, ν, R)`, compact metrizable abelian group `G` with Borel Haar
probability measure `mG` satisfying `CharacterSeparation G`, `k ≥ 1`, `m : ℕ`, `k` pairwise
a.e.-commuting affine skew products `S`, bounded measurable `f : Fin k → Z × G → ℂ`, and
measurable `θ : Fin m → Z → ℝ`, `multipleErgodicAvg R (fun i => (S i).toFun) f θ N p`
converges `(ν × mG)`-a.e. -/
theorem thm_3_fullabelian
    {Z : Type} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (hR : MeasurePreserving R ν ν)
    {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (hSep : CharacterSeparation G)
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ)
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
  sorry

end AbelianAffine
