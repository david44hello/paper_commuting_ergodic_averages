-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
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
# Core Definitions for Moving Polynomial Phases and Commuting Abelian Affine Cocycles

This module defines the mathematical objects appearing in the main theorems, corollaries,
and lemmas of the paper:

* `ePhase`, `evalPoly`, `evalMovingPhase`: circle exponential $e(t) = \exp(2\pi i t)$ and
  polynomial phase evaluation.
* `movingPolyAvg`, `HasJumps`, `jumpCount`: one-map moving polynomial phase ergodic averages
  and quantitative jump counting function $J_\lambda$.
* `dyadicCell`, `intervalAvg`, `forwardAvg`, `leastPow2Ge8`, `IsCovered`,
  `DyadicGroupingSystem`: finite dyadic-tree grouping setup for Lemma 2.
* `shiftSeq`, `diffAut`, `recurrenceOp`, `VanishesOnAP`: commuting automorphism difference
  operators for Lemma 6.
* `CharacterSeparation`, `AffineSkewProduct`, `CommuteAE`, `multipleErgodicAvg`,
  `ScalarConvergenceProp`, `UnweightedAbelianProp`: commuting affine skew products on compact
  metrizable abelian groups and the equivalence statements of Theorem 3 and Corollary 4.
* Concrete compiled non-vacuous witnesses at the bottom of the file verifying joint consistency
  of all hypotheses on nontrivial examples.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace AbelianAffine

/-! ### 1. Exponential phase and polynomial evaluation -/

/-- Circle exponential $e(t) = \exp(2\pi i t)$. -/
noncomputable def ePhase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

lemma ePhase_zero : ePhase 0 = 1 := by
  simp [ePhase]

lemma ePhase_add (s t : ℝ) : ePhase (s + t) = ePhase s * ePhase t := by
  simp only [ePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma ePhase_sub (s t : ℝ) : ePhase (s - t) = ePhase s / ePhase t := by
  simp only [ePhase, Complex.ofReal_sub, mul_sub, Complex.exp_sub]

lemma ePhase_neg (t : ℝ) : ePhase (-t) = (ePhase t)⁻¹ := by
  simp only [ePhase, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma ePhase_int (k : ℤ) : ePhase (k : ℝ) = 1 := by
  simp only [ePhase]
  have h : (2 : ℂ) * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma ePhase_add_int (t : ℝ) (k : ℤ) : ePhase (t + (k : ℝ)) = ePhase t := by
  rw [ePhase_add, ePhase_int, mul_one]

lemma norm_ePhase (t : ℝ) : ‖ePhase t‖ = 1 := by
  simp only [ePhase]
  have h : (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma measurable_ePhase : Measurable ePhase := by
  unfold ePhase
  fun_prop

/-- Evaluation of a real polynomial of degree at most `d` (allowing constant term) at integer `n`. -/
def evalPoly {d : ℕ} (α : Fin (d + 1) → ℝ) (n : ℤ) : ℝ :=
  ∑ j : Fin (d + 1), α j * (n : ℝ) ^ (j : ℕ)

/-- Evaluation of a degree-`m` moving polynomial phase $\sum_{j=1}^m n^j \theta_j$ (no constant term). -/
def evalMovingPhase {m : ℕ} (θ : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ j : Fin m, (n : ℝ) ^ (j.1 + 1) * θ j

/-! ### 2. Moving polynomial phase averages and jump counts (Theorem 1) -/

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

lemma hasJumps_zero (seq : ℕ → ℂ) (lam : ℝ) : HasJumps seq lam 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

lemma hasJumps_mono {seq : ℕ → ℂ} {lam : ℝ} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (hJ : HasJumps seq lam m₂) : HasJumps seq lam m₁ := by
  rcases hJ with ⟨N, N', h1, h2, h3⟩
  refine ⟨fun i => N (Fin.castLE h i), fun i => N' (Fin.castLE h i), ?_, ?_, ?_⟩
  · intro i; exact h1 (Fin.castLE h i)
  · intro i j hij; exact h2 _ _ hij
  · intro i; exact h3 (Fin.castLE h i)

lemma coe_le_jumpCount_iff {seq : ℕ → ℂ} {lam : ℝ} {m : ℕ} :
    (m : ℕ∞) ≤ jumpCount seq lam ↔ HasJumps seq lam m := by
  constructor
  · intro hm
    by_contra hnot
    have hle : jumpCount seq lam ≤ ((m - 1 : ℕ) : ℕ∞) := by
      unfold jumpCount
      refine iSup₂_le fun r hr => ?_
      have hrm : r < m := by
        by_contra hge
        exact hnot (hasJumps_mono (Nat.le_of_not_lt hge) hr)
      exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hrm)
    cases m with
    | zero => exact hnot (hasJumps_zero seq lam)
    | succ k =>
      have : ((k + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hm.trans hle
      exact absurd (Nat.cast_le.mp this) (Nat.not_succ_le_self k)
  · intro hJ
    unfold jumpCount
    exact le_iSup₂_of_le m hJ le_rfl

/-! ### 3. Dyadic tree grouping setup (Lemma 2) -/

/-- Dyadic cell at depth `k ≤ M` and index `q < 2^k` in `[0, 2^M - 1]`. -/
def dyadicCell (M k q : ℕ) : Finset ℕ :=
  Finset.Ico (q * 2 ^ (M - k)) ((q + 1) * 2 ^ (M - k))

/-- Average over a finite set `B` of sites with weights `b` and functions `φ v u x`. -/
noncomputable def intervalAvg {X : Type*} (b : ℕ → ℝ) (φ : ℕ → ℕ → X → ℂ)
    (B : Finset ℕ) (u : ℕ) (x : X) : ℂ :=
  ((B.card : ℂ)⁻¹) * ∑ v ∈ B, (b v : ℂ) * φ v u x

/-- Forward average $S_{[u+1, u+N]}(u, x)$ of length `N` from origin `u`. -/
noncomputable def forwardAvg {X : Type*} (b : ℕ → ℝ) (φ : ℕ → ℕ → X → ℂ)
    (u N : ℕ) (x : X) : ℂ :=
  intervalAvg b φ (Finset.Icc (u + 1) (u + N)) u x

/-- Least power of two at least `8 * N`. -/
def leastPow2Ge8 (N : ℕ) : ℕ :=
  2 ^ (Nat.clog 2 (8 * N))

/-- Coverage predicate for forward length `N` at origin `u` in `[0, 2^M - 1]`:
$L(N) \le 2^M$ and $[u+1, u+N]$ is contained in the dyadic cell through $u$ of length $L(N)$. -/
def IsCovered (M u N : ℕ) : Prop :=
  1 ≤ N ∧ leastPow2Ge8 N ≤ 2 ^ M ∧
  Finset.Icc (u + 1) (u + N) ⊆ dyadicCell M (M - Nat.clog 2 (8 * N)) (u / leastPow2Ge8 N)

/-- A valid ordered list of at most `m` disjoint jumps of magnitude `> lam` for `seq`. -/
structure JumpList (seq : ℕ → ℂ) (lam : ℝ) (m : ℕ) where
  len : ℕ
  len_le : len ≤ m
  N : Fin len → ℕ
  N' : Fin len → ℕ
  bounds : ∀ i, 1 ≤ N i ∧ N i < N' i
  ordered : ∀ i j : Fin len, i < j → N' i ≤ N j
  large : ∀ i, lam < ‖seq (N' i) - seq (N i)‖

/-- Number of jumps in a `JumpList` whose endpoints `N i` and `N' i` are both covered at `u`. -/
noncomputable def coveredJumpCount {seq : ℕ → ℂ} {lam : ℝ} {m : ℕ}
    (M u : ℕ) (L : JumpList seq lam m) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin L.len => IsCovered M u (L.N i) ∧ IsCovered M u (L.N' i))).card

/-- Hypotheses of Lemma 2 (`lem:grouping`) for a finite dyadic tree on `[0, 2^M - 1]`
with an auxiliary probability space `(X, μX)` and parameters `C > 0, a > 0`. -/
structure DyadicGroupingSystem (M : ℕ) {X : Type*} [MeasurableSpace X]
    (μX : Measure X) [IsProbabilityMeasure μX]
    (b : ℕ → ℝ) (φ : ℕ → ℕ → X → ℂ) (C a : ℝ) where
  hC : 0 < C
  ha : 0 < a
  hb_nonneg : ∀ v, 0 ≤ b v
  hb_le_one : ∀ v, b v ≤ 1
  hφ_meas : ∀ v u, Measurable (φ v u)
  hφ_bound : ∀ v u x, ‖φ v u x‖ ≤ 1
  /-- Birth depth of site `v` at dyadic cutoff `δ_r = 2^{-(r+1)}` (`≤ M` if assigned, `M+1` if unassigned). -/
  birthLevel : ℕ → ℕ → ℕ
  /-- Permanent group label of site `v` at cutoff index `r`. -/
  label : ℕ → ℕ → ℕ
  /-- Representative function `ψ_p(u, x)` for group `p` at cutoff index `r`. -/
  rep : ℕ → ℕ → ℕ → X → ℂ
  hrep_meas : ∀ r p u, Measurable (rep r p u)
  hrep_bound : ∀ r p u x, ‖rep r p u x‖ ≤ 1
  /-- Every group `p` has a unique birth depth and birth cell shared by all sites carrying label `p`. -/
  birth_node_unique : ∀ r v w, v < 2 ^ M → w < 2 ^ M →
    birthLevel r v ≤ M → birthLevel r w ≤ M → label r v = label r w →
    birthLevel r v = birthLevel r w ∧
    v / 2 ^ (M - birthLevel r v) = w / 2 ^ (M - birthLevel r w)
  /-- Each born group has total weight at least `δ_r * |I_p|` in its birth cell `I_p`. -/
  birth_weight : ∀ r v, v < 2 ^ M → birthLevel r v ≤ M →
    ((2 : ℝ)⁻¹ ^ (r + 1)) * (2 ^ (M - birthLevel r v) : ℝ) ≤
      ∑ w ∈ (dyadicCell M (birthLevel r v) (v / 2 ^ (M - birthLevel r v))).filter
        (fun w => birthLevel r w = birthLevel r v ∧ label r w = label r v), b w
  /-- Each group representative approximates its members within `δ_r^a` on the birth cell for all `x`. -/
  approx_on_birth : ∀ r v, v < 2 ^ M → birthLevel r v ≤ M →
    ∀ u ∈ dyadicCell M (birthLevel r v) (v / 2 ^ (M - birthLevel r v)), ∀ x : X,
      ‖φ v u x - rep r (label r v) u x‖ ≤ ((2 : ℝ)⁻¹ ^ (r + 1)) ^ a
  /-- Residual mean-square bound `(R)` on every dyadic node `I` and every subset `B ⊆ I`. -/
  residual_bound : ∀ r k q, k ≤ M → q < 2 ^ k →
    ∀ B ⊆ dyadicCell M k q,
      (((dyadicCell M k q).card : ℝ)⁻¹) *
        ∑ u ∈ dyadicCell M k q,
          ∫ x, ‖(((dyadicCell M k q).card : ℂ)⁻¹) *
            ∑ v ∈ B.filter (fun v => k < birthLevel r v), (b v : ℂ) * φ v u x‖ ^ 2 ∂μX
      ≤ C * ((2 : ℝ)⁻¹ ^ (r + 1)) ^ a
  /-- Every positive-weight site is assigned at the root for sufficiently small cutoffs. -/
  root_exhaust : ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ v < 2 ^ M, 0 < b v → birthLevel r v = 0

/-! ### 4. Commuting automorphism recurrences (Lemma 6) -/

/-- Unit shift $(Tf)(t) = f(t+1)$ on two-sided sequences. -/
def shiftSeq {M : Type*} (f : ℤ → M) : ℤ → M :=
  fun t => f (t + 1)

/-- Single difference operator $(T - A)f(t) = f(t+1) - A(f(t))$. -/
def diffAut {M : Type*} [AddCommGroup M] (A : M ≃+ M) (f : ℤ → M) : ℤ → M :=
  fun t => f (t + 1) - A (f t)

/-- Product recurrence operator $\prod_{i=1}^k (T - A_i) f$. -/
def recurrenceOp {M : Type*} [AddCommGroup M] : {k : ℕ} → (Fin k → M ≃+ M) → (ℤ → M) → (ℤ → M)
  | 0, _, f => f
  | _ + 1, A, f => diffAut (A 0) (recurrenceOp (fun i => A i.succ) f)

/-- A two-sided sequence vanishes on a full two-sided arithmetic progression $t_0 + h\mathbb{Z}$ ($h \ge 1$). -/
def VanishesOnAP {M : Type*} [Zero M] (f : ℤ → M) : Prop :=
  ∃ (t₀ : ℤ) (h : ℕ), 0 < h ∧ ∀ m : ℤ, f (t₀ + m * (h : ℤ)) = 0

/-! ### 5. Commuting affine skew products on compact abelian groups (Theorem 3 & Corollary 4) -/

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

/-- Unweighted `k`-map convergence assertion over all invertible standard probability bases and
compact metrizable abelian groups with Haar probability measure. -/
def UnweightedAbelianProp (k : ℕ) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (R : Z ≃ᵐ Z) (_ : MeasurePreserving R ν ν)
    (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (mG : Measure G) [Measure.IsAddHaarMeasure mG] [IsProbabilityMeasure mG]
    (_ : CharacterSeparation G)
    (S : Fin k → AffineSkewProduct R G)
    (_ : ∀ i j, CommuteAE ν mG (S i) (S j))
    (f : Fin k → Z × G → ℂ)
    (_ : ∀ i, Measurable (f i))
    (_ : ∀ i, ∃ M : ℝ, ∀ p, ‖f i p‖ ≤ M),
    ∀ᵐ p ∂(ν.prod mG), ∃ L : ℂ, Filter.Tendsto
      (fun N : ℕ => multipleErgodicAvg R (fun i => (S i).toFun) f Fin.elim0 N p)
      Filter.atTop (𝓝 L)

/-! ### 6. Concrete Non-Vacuous Witnesses (sanity checks) -/

/-- Non-vacuous witness that `CharacterSeparation (AddCircle (1 : ℝ))` holds on the circle
(with a nontrivial element `(1/2 : ℝ)` separated from `0`). -/
theorem witness_characterSeparation_addCircle :
    CharacterSeparation (AddCircle (1 : ℝ)) ∧
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  constructor
  · intro g hg
    let χ : PontryaginDual (Multiplicative (AddCircle (1 : ℝ))) :=
      { toFun := fun x => AddCircle.toCircle (Multiplicative.toAdd x)
        map_one' := by simp
        map_mul' := fun x y => by simp [AddCircle.toCircle_add]
        continuous_toFun := AddCircle.continuous_toCircle }
    refine ⟨χ, ?_⟩
    intro h1
    have h2 : AddCircle.toCircle g = AddCircle.toCircle (0 : AddCircle (1 : ℝ)) := by
      rw [AddCircle.toCircle_zero]
      exact h1
    exact hg (AddCircle.injective_toCircle one_ne_zero h2)
  · intro h0
    rw [AddCircle.coe_eq_zero_iff] at h0
    rcases h0 with ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have h2n : (2 : ℝ) * (n : ℝ) = 1 := by linarith
    have h2n_int : (2 : ℤ) * n = 1 := by exact_mod_cast h2n
    omega

/-- Non-vacuous witness of a nontrivial `AffineSkewProduct` on the circle `AddCircle (1 : ℝ)`
over the identity base map (rotation by `1/2`, which does not fix `0`). -/
noncomputable def witness_affineSkew_rotation :
    AffineSkewProduct (MeasurableEquiv.refl Unit) (AddCircle (1 : ℝ)) where
  trans := fun _ => ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  aut := fun _ => ContinuousAddEquiv.refl (AddCircle (1 : ℝ))
  measurable_trans := measurable_const
  measurable_aut_apply := measurable_snd
  measurable_aut_symm_apply := measurable_snd

lemma witness_affineSkew_nontrivial :
    witness_affineSkew_rotation.toFun ((), (0 : AddCircle (1 : ℝ))) ≠ ((), 0) := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [AffineSkewProduct.toFun, witness_affineSkew_rotation, ContinuousAddEquiv.refl_apply,
    add_zero] at h2
  exact witness_characterSeparation_addCircle.2 h2

/-- Non-vacuous witness of `DyadicGroupingSystem` on `[0, 1]` (`M = 1`) with `b = 1`, `φ = 1`. -/
noncomputable def witness_dyadicGrouping :
    DyadicGroupingSystem 1 (Measure.dirac ()) (fun _ => 1) (fun _ _ _ => (1 : ℂ)) 1 1 where
  hC := one_pos
  ha := one_pos
  hb_nonneg := fun _ => zero_le_one
  hb_le_one := fun _ => le_rfl
  hφ_meas := fun _ _ => measurable_const
  hφ_bound := fun _ _ _ => by simp
  birthLevel := fun _ _ => 0
  label := fun _ _ => 0
  rep := fun _ _ _ _ => 1
  hrep_meas := fun _ _ _ => measurable_const
  hrep_bound := fun _ _ _ _ => by simp
  birth_node_unique := fun _ _ _ hv hw _ _ _ => by
    refine ⟨rfl, ?_⟩
    simp only [Nat.sub_zero]
    rw [Nat.div_eq_of_lt hv, Nat.div_eq_of_lt hw]
  birth_weight := fun r v hv _ => by
    have hdiv : v / 2 = 0 := by omega
    have hcell : dyadicCell 1 0 (v / 2 ^ (1 - 0)) = Finset.Ico 0 2 := by
      simp [dyadicCell, hdiv]
    rw [hcell]
    have hfilt : (Finset.Ico 0 2).filter (fun w => (0 : ℕ) = 0 ∧ (0 : ℕ) = 0) = Finset.Ico 0 2 := by
      ext w; simp
    rw [hfilt]
    simp only [Nat.sub_zero, pow_one, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
      Nat.cast_ofNat]
    have hpow : ((2 : ℝ)⁻¹) ^ (r + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  approx_on_birth := fun r _ _ _ _ _ _ => by
    simp only [sub_self, norm_zero, Real.rpow_one]
    positivity
  residual_bound := fun r k q _ _ B _ => by
    have hempty : B.filter (fun _ => k < 0) = ∅ := by
      ext v; simp
    simp only [hempty, Finset.sum_empty, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, integral_zero, Finset.sum_const_zero, mul_zero, one_mul,
      Real.rpow_one]
    positivity
  root_exhaust := ⟨0, fun _ _ _ _ _ => rfl⟩

/-- Non-vacuous witness that `recurrenceOp` annihilates the nontrivial alternating sequence
`f t = (-1)^t` for `A 0 = -id` (while `f 0 ≠ 0`). -/
lemma witness_recurrenceOp_nontrivial :
    let A : Fin 1 → ℤ ≃+ ℤ := fun _ => AddEquiv.neg ℤ
    let f : ℤ → ℤ := fun t => if Even t then 1 else -1
    recurrenceOp A f = 0 ∧ f 0 ≠ 0 := by
  constructor
  · funext t
    simp only [recurrenceOp, diffAut, Pi.zero_apply, AddEquiv.neg_apply]
    by_cases h : Even t
    · have h1 : ¬ Even (t + 1) := by
        rcases h with ⟨k, rfl⟩
        intro ⟨m, hm⟩; omega
      simp [h, h1]
    · have h1 : Even (t + 1) := by
        rw [Int.not_even_iff_odd] at h
        rcases h with ⟨k, rfl⟩
        exact ⟨k + 1, by ring⟩
      simp [h, h1]
  · simp

end AbelianAffine
