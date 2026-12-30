-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SpectralErgodicAverages.Defs
public import SpectralErgodicAverages.Proofs.Sec2_Selection
public import SpectralErgodicAverages.Proofs.Sec3_WordDistance
public import SpectralErgodicAverages.Proofs.Sec4_Transfer
public import SpectralErgodicAverages.Proofs.Sec5_PathCoupling
public import SpectralErgodicAverages.Proofs.Sec5_MainAndSingular
public import SpectralErgodicAverages.Proofs.Sec6_RelativeEntropy

@[expose] public section

/-!
# Main theorem statements

All 7 numbered results of *A spectral criterion for pointwise convergence of commuting ergodic
averages* (version 1):
- Theorem 1 (`thm:singular`, §1): `main_theorem_1_singular`
- Theorem 2 (`thm:main`, §§1, 5): `main_theorem_2_bessel_orth`
- Proposition 3 (`prop:word-distance`, §3): `main_proposition_3_word_distance`
- Lemma 4 (`lem:wordtransfer`, §4): `main_lemma_4_word_transfer`
- Proposition 5 (`prop:wordtransfer`, §4): `main_proposition_5_word_transfer`
- Lemma 6 (`lem:path`, §5): `main_lemma_6_path_coupling`
- Theorem 7 (`thm:entropy`, §6): `main_theorem_7_relative_entropy`
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

namespace SpectralErgodicAverages.Statements

/-- **Theorem 1 (`thm:singular`, §1)** (version 1):
For `k ≥ 3` commuting invertible probability-preserving transformations `S_1, ..., S_k` on a
standard probability space `(X, μ)`, given `P(k - 1)` (`hPk`, Guo–Xiao–Zhang Theorem 1.1 at
`k = 3`, a standing assumption for `k ≥ 4`), a common-factor realization `Z` with `R` periodic
a.e. (`hper`), any family of directional factors `W` satisfying `DirectionalFactorInputs` (`hW`:
`I_{ij} ⊆ W_i`, relative weak mixing of `S_i` over `W_i`, factor convergence, norm-zero for
centered inputs, and selected-joining extraction), and `GHWXZSpectralLemmaInput` (`hGHWXZ`), if
at least one bounded measurable `f_{i₀}` has spectral measure for `S_{i₀}` singular with respect
to Haar measure on the circle, then `A_N(f)` converges a.e. -/
theorem main_theorem_1_singular
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (Z : CommonFactorRealization sys)
    (hper : IsPeriodicAE (μ.map Z.proj) Z.R)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (hGHWXZ : GHWXZSpectralLemmaInput)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (i₀ : Fin k)
    (hsing : HasSingularSpectralMeasure μ (sys.S i₀) ((hf i₀).memLp_two.toLp (f i₀))) :
    ConvergesAE sys f :=
  theorem_1_singular_spectrum hk sys hPk Z hper W hW hGHWXZ f hf i₀ hsing

/-- **Theorem 2 (`thm:main`, §§1, 5)** (version 1):
For `k ≥ 3` commuting invertible probability-preserving transformations on `(X, μ)`, given
`P(k - 1)` (`hPk`), a common-factor realization `Z` with `R` periodic a.e. (`hper`), any family
of directional factors `W` satisfying `DirectionalFactorInputs` (`hW`, including relative weak
mixing of `S_i` over `W_i`), and `GHWXZSpectralLemmaInput` (`hGHWXZ`), if
`f_{i₀} - E_μ[f_{i₀} | W_{i₀}] ⊥ H_{i₀}` for some coordinate `i₀`, then `A_N(f)` converges a.e. -/
theorem main_theorem_2_bessel_orth
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (Z : CommonFactorRealization sys)
    (hper : IsPeriodicAE (μ.map Z.proj) Z.R)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (hGHWXZ : GHWXZSpectralLemmaInput)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (i₀ : Fin k)
    (horth : ∀ u ∈ boundedBesselSubspace μ (sys.S i₀) (W i₀).proj,
      inner ℂ ((hf i₀).centeredToLp (W i₀).sigmaAlgebra) u = 0) :
    ConvergesAE sys f :=
  theorem_2_main_bessel_orth hk sys hPk Z hper W hW hGHWXZ f hf i₀ horth

/-- **Proposition 3 (`prop:word-distance`, §3)** (version 1):
For any invertible probability-preserving transformation `S` (`hS`) on a standard probability
space `(X, μ)`, any standard Borel equivariant factor `(Y, π, T)` (`hπ`, `hsemi`), and any
`f ∈ L²(μ)`, the clipped singular-value average converges to `dist_2(f, K_b)^2` for every
`b ≥ 0`, and `f ∈ D = Bᗮ` if and only if `HasSublinearWordApprox μ S π f`. Proved unconditionally. -/
theorem main_proposition_3_word_distance
    {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    (π : X → Y) (T : Y ≃ᵐ Y) (hπ : Measurable π) (hsemi : ∀ x : X, π (S x) = T (π x))
    (f : Lp ℂ 2 μ) :
    (∀ b : ℝ, 0 ≤ b →
      Tendsto (fun H : ℕ => (H : ℝ)⁻¹ * ∫ w : Y, wordClippedSum μ S π f H b w ∂(μ.map π))
        atTop (𝓝 ((Metric.infDist f (condBesselBall μ S π b)) ^ 2))) ∧
    (f ∈ besselOrthSubspace μ S π ↔ HasSublinearWordApprox μ S π f) :=
  proposition_3_word_distance μ S hS π T hπ hsemi f

/-- **Lemma 4 (`lem:wordtransfer`, §4)** (version 1):
For any `k ≥ 3` (`hk`), commuting system `sys` on standard probability space `(X, μ)`, family of
directional factors `W`, selected joining `lam : SelectedJoining sys W`, distinct indices `i ≠ j`
(`hij`), and bounded measurable functions `a` (`ha`) with `‖a ℓ x‖ ≤ 1` for `ℓ ≠ i, j` (`ha1`):
the coordinate transfer operator `transferOp` maps `K_b(i) → K_b(j)`, `D_i → D_j`, preserves
centering, and sends fiber-`L²`-unit vectors to modulus-`≤ 1` vectors. Proved unconditionally. -/
theorem main_lemma_4_word_transfer
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (i j : Fin k) (hij : i ≠ j)
    (a : Fin k → X → ℂ) (ha : ∀ ℓ : Fin k, IsBoundedMeasurable (a ℓ))
    (ha1 : ∀ ℓ : Fin k, ℓ ≠ i → ℓ ≠ j → ∀ x : X, ‖a ℓ x‖ ≤ 1) :
    (∀ (b : ℝ) (u : Lp ℂ 2 μ), u ∈ condBesselBall μ (sys.S i) (W i).proj b →
      ∃ v : Lp ℂ 2 μ, (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u ∧
        v ∈ condBesselBall μ (sys.S j) (W j).proj b) ∧
    (∀ u : Lp ℂ 2 μ, u ∈ besselOrthSubspace μ (sys.S i) (W i).proj →
      ∃ v : Lp ℂ 2 μ, (v : X → ℂ) =ᵐ[μ] transferOp lam i j a u ∧
        v ∈ besselOrthSubspace μ (sys.S j) (W j).proj) ∧
    (∀ u : Lp ℂ 2 μ, μ[(u : X → ℂ) | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0 →
      μ[transferOp lam i j a u | (W j).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
    (∀ u : Lp ℂ 2 μ,
      (∀ᵐ w ∂(W i).baseLaw, (∫ x : X, ‖u x‖ ^ 2 ∂((W i).fiberLaw w)) ≤ 1) →
      ∀ᵐ x ∂μ, ‖transferOp lam i j a u x‖ ≤ 1) :=
  lemma_4_word_transfer hk sys W lam i j hij a ha ha1

/-- **Proposition 5 (`prop:wordtransfer`, §4)** (version 1):
For any `k ≥ 3` (`hk`), commuting system `sys` on standard probability space `(X, μ)`, family of
directional factors `W`, selected joining `lam : SelectedJoining sys W`, and bounded measurable
centered tuple `f` (`hf`, `hcent`) with nonzero product integral under `lam` (`hnz`): yields a
centered modulus-`≤ 1` witness lying simultaneously in `K_1` or simultaneously in `D_i` (with
class determined by any single coordinate in `B_{i₀}` or `D_{i₀}`). Proved unconditionally. -/
theorem main_proposition_5_word_transfer
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (hcent : ∀ i : Fin k, μ[f i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0)
    (hnz : (∫ y : Fin k → X, ∏ i : Fin k, f i (y i) ∂lam.law) ≠ 0) :
    (∃ (g : Fin k → X → ℂ) (hg : ∀ i : Fin k, IsBoundedMeasurable (g i)),
      (∀ i x, ‖g i x‖ ≤ 1) ∧
      (∀ i, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
      (∫ y : Fin k → X, ∏ i : Fin k, g i (y i) ∂lam.law) ≠ 0 ∧
      ((∀ i, (hg i).memLp_two.toLp (g i) ∈ condBesselBall μ (sys.S i) (W i).proj 1) ∨
       (∀ i, (hg i).memLp_two.toLp (g i) ∈ besselOrthSubspace μ (sys.S i) (W i).proj))) ∧
    (∀ i₀ : Fin k, (hf i₀).memLp_two.toLp (f i₀) ∈ besselSubspace μ (sys.S i₀) (W i₀).proj →
      ∃ (g : Fin k → X → ℂ) (hg : ∀ i : Fin k, IsBoundedMeasurable (g i)),
        (∀ i x, ‖g i x‖ ≤ 1) ∧
        (∀ i, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
        (∫ y : Fin k → X, ∏ i : Fin k, g i (y i) ∂lam.law) ≠ 0 ∧
        ∀ i, (hg i).memLp_two.toLp (g i) ∈ condBesselBall μ (sys.S i) (W i).proj 1) ∧
    (∀ i₀ : Fin k, (hf i₀).memLp_two.toLp (f i₀) ∈ besselOrthSubspace μ (sys.S i₀) (W i₀).proj →
      ∃ (g : Fin k → X → ℂ) (hg : ∀ i : Fin k, IsBoundedMeasurable (g i)),
        (∀ i x, ‖g i x‖ ≤ 1) ∧
        (∀ i, μ[g i | (W i).sigmaAlgebra.ms] =ᵐ[μ] 0) ∧
        (∫ y : Fin k → X, ∏ i : Fin k, g i (y i) ∂lam.law) ≠ 0 ∧
        ∀ i, (hg i).memLp_two.toLp (g i) ∈ besselOrthSubspace μ (sys.S i) (W i).proj) :=
  proposition_5_word_transfer hk sys W lam f hf hcent hnz

/-- **Lemma 6 (`lem:path`, §5)** (version 1):
Coupling `k - 1` copies of a selected joining `lam` satisfying the pair-marginal formula (2)
(`hpair : lam.HasPairMarginals`, derived in §2 and proved in `Sec2_Selection.lean`) along an
arbitrary permutation `c : Fin k ≃ Fin k` of the `k` colors to obtain endpoints `(A, B)` with
`law(A, B) = μ ⊗_Z μ`, prescribed fiber marginals given a two-sided invariant `σ`-algebra `mC`,
and a bounded `mC ⊔ σ(B)`-measurable test `L` with `E[f_{c_0}(A) L] ≠ 0`. -/
theorem main_lemma_6_path_coupling
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [mX : MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (lam : SelectedJoining sys W)
    (hpair : lam.HasPairMarginals)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i))
    (hnz : (∫ y : Fin k → X, ∏ i : Fin k, f i (y i) ∂lam.law) ≠ 0)
    (c : Fin k ≃ Fin k) :
    let c0 : Fin k := c ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk⟩
    let clast : Fin k :=
      c ⟨k - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hk) Nat.one_pos⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (_ : Nonempty Ω)
      (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
      (U : Ω ≃ᵐ Ω) (A B : Ω → X) (mC : SubSigmaAlgebra Ω) (L : Ω → ℂ),
      MeasurePreserving U ν ν ∧
      Measurable A ∧ Measurable B ∧
      (∀ ω : Ω, A (U ω) = sys.S c0 (A ω)) ∧
      (∀ ω : Ω, B (U ω) = sys.S clast (B ω)) ∧
      ν.map A = μ ∧ ν.map B = μ ∧
      (∀ s : Set Ω, MeasurableSet[mC.ms] s →
        MeasurableSet[mC.ms] (U ⁻¹' s) ∧ MeasurableSet[mC.ms] (U.symm ⁻¹' s)) ∧
      MeasurableSpace.comap ((W c0).proj ∘ A) (W c0).instMS ≤ mC.ms ∧
      MeasurableSpace.comap ((W clast).proj ∘ B) (W clast).instMS ≤ mC.ms ∧
      IsRelIndepSquare (ν.map (fun ω => (A ω, B ω))) μ (commonFactor sys) ∧
      (∀ (h : X → ℂ) (g : Ω → ℂ), IsBoundedMeasurable h →
        Measurable[mC.ms] g → (∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) →
        (∫ ω, h (A ω) * g ω ∂ν) =
          ∫ ω, (∫ x, h x ∂((W c0).fiberLaw ((W c0).proj (A ω)))) * g ω ∂ν) ∧
      (∀ (h : X → ℂ) (g : Ω → ℂ), IsBoundedMeasurable h →
        Measurable[mC.ms] g → (∃ C : ℝ, ∀ ω, ‖g ω‖ ≤ C) →
        (∫ ω, h (B ω) * g ω ∂ν) =
          ∫ ω, (∫ x, h x ∂((W clast).fiberLaw ((W clast).proj (B ω)))) * g ω ∂ν) ∧
      Measurable[mC.ms ⊔ MeasurableSpace.comap B mX] L ∧
      (∃ C : ℝ, ∀ ω : Ω, ‖L ω‖ ≤ C) ∧
      (∫ ω : Ω, f c0 (A ω) * L ω ∂ν) ≠ 0 :=
  lemma_6_path_coupling hk sys W lam hpair f hf hnz c

/-- **Theorem 7 (`thm:entropy`, §6)** (version 1):
For `k ≥ 3` commuting invertible probability-preserving transformations on `(X, μ)`, given
`P(k - 1)` (`hPk`), any family of directional factors `W` satisfying `DirectionalFactorInputs`
(`hW`, including relative weak mixing of `S_i` over `W_i`), and any family of sub-`σ`-algebras
`pinsker` satisfying `RelativePinskerInputs` (`hPinsker`: `W_i ⊆ Π_i`, two-sided `S_i`-invariance,
zero conditional Shannon word-entropy rate, and `L²`-density of bounded martingale differences via
Paik–Shmalo Lemma 22 and §9 idempotence), with `p_i = E_μ[f_i | pinsker i]` and `d_i = f_i - p_i`:
`A_N(f) - A_N(p) - A_N(d) → 0` a.e., every mixed term vanishes separately, and if `Π_i = W_i` a.e.
and `f_j = p_j` a.e. for some `j ≠ i`, then `A_N(f)` converges a.e. (no periodicity assumption). -/
theorem main_theorem_7_relative_entropy
    {k : ℕ} (hk : 3 ≤ k) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (sys : CommutingSystem k X μ)
    (hPk : UniversalPointwiseConvergence (k - 1))
    (W : ∀ i : Fin k, DirectionalFactor sys i)
    (hW : DirectionalFactorInputs sys W)
    (pinsker : Fin k → SubSigmaAlgebra X)
    (hPinsker : RelativePinskerInputs sys W pinsker)
    (f : Fin k → X → ℂ) (hf : ∀ i : Fin k, IsBoundedMeasurable (f i)) :
    let p : Fin k → X → ℂ := fun i => μ[f i | (pinsker i).ms]
    let d : Fin k → X → ℂ := fun i x => f i x - p i x
    (∀ᵐ x ∂μ, Tendsto
      (fun N : ℕ => ergodicAverage sys f N x - ergodicAverage sys p N x - ergodicAverage sys d N x)
      atTop (𝓝 0)) ∧
    (∀ (mask : Fin k → Bool), (∃ i : Fin k, mask i = true) → (∃ j : Fin k, mask j = false) →
      let g : Fin k → X → ℂ := fun i => if mask i then p i else d i
      ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => ergodicAverage sys g N x) atTop (𝓝 0)) ∧
    ((∃ (i j : Fin k), i ≠ j ∧
      (pinsker i).AEEq μ (W i).sigmaAlgebra ∧
      f j =ᵐ[μ] p j) → ConvergesAE sys f) :=
  theorem_7_relative_entropy hk sys hPk W hW pinsker hPinsker f hf

end SpectralErgodicAverages.Statements
