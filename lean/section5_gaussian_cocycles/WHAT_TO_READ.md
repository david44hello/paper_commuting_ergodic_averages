# Guide to the Lean 4 Formalization

This guide describes the Lean 4 (`v4.37.1`) formalization of *Pointwise multiple ergodic averages for commuting Gaussian cocycles* (version 1).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope and axioms

All eight formalized results (Lemma 2 and Theorem 1 across its standalone Gaussian part, all five companion affine product cases, and the torus group automorphism specialization) are proved using only Lean's three standard axioms, with zero custom Lean axioms. Every cited external result appears strictly as an explicit typed `Prop` hypothesis:

1. **Lemma 2** (`GaussianCocycles.lemma_2_gaussian_pairs`, hypothesis `GXZTheorem1_1`): for distinct indices `i ≠ j` of a commuting base-dependent Gaussian cocycle family over an invertible standard probability base `(Z, ν, R)`, produces measurable `b_a : Z → ℂ` and `α_a : Z → ℝ/ℤ` with `∑_{a < m} ‖b_a(y)‖ ≤ ‖v_i‖ * ‖v_j‖` whose finite moving-phase sums approximate the pair covariances `c_n(z)` in `L¹`-Cesàro mean for `ν`-a.e. `z`.
2. **Theorem 1, Part 1** (`GaussianCocycles.theorem_1_gaussian`, hypothesis `GXZTheorem1_1`): pointwise convergence of weighted multiple ergodic averages for any finite (`k ≥ 1`) commuting measurable base-dependent Gaussian cocycle family on `Z × Ω` with no spectral condition.
3. **Theorem 1, Part 2** (`theorem_1_product_affine_thm1`, `theorem_1_product_affine_cor5`, `theorem_1_product_affine_thm6`, `theorem_1_product_affine_thm7`, `theorem_1_product_affine_cor8`, and `theorem_1_product_torus_aut`, hypotheses `GXZTheorem1_1` plus the corresponding companion `Affine` statement): pointwise convergence of weighted multiple ergodic averages for relatively independent products `(z, x, ω) ↦ (R z, L_i(z)(x), τ_{i,z}(ω))` with compact metrizable affine cocycles (and all commuting measurable group automorphism cocycles on any `d`-torus `(ℝ/ℤ)^d`).

No proof step of this paper is assumed as a hypothesis.

## Conventions and modeling notes

- **Pointwise linearity and commutativity:** `IsonormalGaussianField` records pointwise `ℝ`-linearity of `v ↦ W(v)(ω)` and `GaussianCocycleFamily.comm` records pointwise commutativity `τ_i(R z)(τ_j(z)(ω)) = τ_j(R z)(τ_i(z)(ω))`, while the pullback identity `W(v)(τ_i(z)(ω)) = W(U_i(z) v)(ω)` holds `ρ`-almost everywhere for each `z`.
- **Common positive power in `IsAffineThm7`:** In companion `Affine` Theorem 7, replacing every commuting affine map `S_i` by a common positive power `S_i^b` (`b ≥ 1`) yields fiber ratios `(S_i^b (S_1^b)^{-1})_z = (S_i S_1^{-1})_z^b` by commutativity of `S_i` and `S_1`, which is encoded directly via `equivZPow (D i) (b * t)`.
- **Non-vacuous witness (`GaussianCocycles/Examples.lean`):** Exhibits a compiled non-trivial base-dependent commuting Gaussian cocycle family (`stdRealGaussianField` on `(ℝ, gaussianReal 0 1)` with a base-dependent sign-flip cocycle `boolSignFlipCocycle` over `Bool` swap, proved non-trivial in `boolSignFlipCocycle_nontrivial`).
- **Standalone Gaussian case (`theorem_1_gaussian`):** While the paper remarks that the standalone Gaussian case follows by taking a trivial affine fiber, `theorem_1_gaussian` depends only on `GXZTheorem1_1` (the weighted single-base convergence on the enlarged base is proved directly from `GXZTheorem1_1` via the single-map `k = 1` / moving-phase infrastructure).

## Module map

### Core interface and standalone comparison
- `GaussianCocycles/Defs.lean`: all paper definitions and the six typed `Prop` hypotheses (`GXZTheorem1_1` and the five companion `Affine` statements), importing only targeted Mathlib modules.
- `RegistryChallenge.lean`: standalone Mathlib-only comparison specification duplicating `Defs.lean` and the eight theorem statements with open proof bodies.
- `GaussianCocycles/Paper/Statements.lean`: public statement exports (`public import GaussianCocycles.Defs`, private imports of `Proofs.Lemma2` and `Proofs.Theorem1`).
- `RegistrySolution.lean`: public entry point for Comparator (`public import GaussianCocycles.Paper.Statements`).
- `comparator.json`: Comparator configuration targeting all eight declarations.
- `PrintAxioms.lean`: checks types and prints axiom dependencies for all eight declarations.
- `GaussianCocycles/Examples.lean`: compiled non-vacuous base-dependent witness.

### Proof and infrastructure modules (`GaussianCocycles/`)
- `GaussianCocycles/Infra/Birkhoff.lean`: Birkhoff's pointwise ergodic theorem (`BoxLike.birkhoff_ae`), adapted under Apache-2.0 from `lean-fractal-geometry`.
- `GaussianCocycles/Infra/Spectral.lean` and `GaussianCocycles/Infra/SpectralExists.lean`: unitary spectral measures and Wiener's lemma (`CSZPort.hasSpectralMeasure_specMeasure`, `tendsto_cesaro_sq_norm_sigmaHat`, `tendsto_norm_birkhoff_sq`), adapted under Apache-2.0 from `CantorSzemeredi` with focused Mathlib imports.
- `GaussianCocycles/Infra/Complexify.lean`: complexification `Complexify H` of a separable real Hilbert space `H` with unitary lifts `liftIso`.
- `GaussianCocycles/Infra/Gaussian.lean`: Gaussian fourth moments, fiberwise Gaussian regression (`gaussian_regression_fiber`, Eq. 1), equality-in-law transfer (`gaussian_W_star_transfer`), and `L¹` density of Gaussian exponential product tests (`gaussian_exp_dense_L1_product`).
- `GaussianCocycles/Infra/ErgodicTools.lean`: skew-product measure preservation (`measurePreserving_skew`), Cesàro bounds, conditional dominated convergence, one-slot `L¹` approximation (`weightedAvg_one_slot_L1_approx`), and preservation of all five `Affine` hypotheses under base enlargement.
- `GaussianCocycles/Infra/MovingPhase.lean`: moving-phase Cesàro approximation algebra (linearity, products, exponential Taylor approximation, complex GXZ corollary, and weighted convergence transfer).
- `GaussianCocycles/Proofs/Lemma2Spectral.lean`: measurable spectral atom enumeration (`measurable_spectral_atoms_decomp`) and Birkhoff discrete-tail control (`discrete_tail_cesaro_ae_zero`).
- `GaussianCocycles/Proofs/Lemma2.lean`: fiberwise ratio covariance identification (`ratio_cov_eq_inner`), relative-square continuous-part elimination (`continuous_part_cesaro_ae_zero`), and proof of Lemma 2 (`lemma_2_gaussian_pairs_proof`).
- `GaussianCocycles/Proofs/Theorem1.lean`: base enlargement `Z' = Z × (Fin k → Ω)`, exponential-test proof (`theorem_1_product_exp_tests`), `L¹` density extension (`theorem_1_product_of_lifted_convergence`), and deductions of all seven Theorem 1 statements.

## Checks

The verification suite checks:
- **Lean 4 kernel (`v4.37.1`):** full build of `GaussianCocycles` and `RegistrySolution`, plus `PrintAxioms.lean` confirming only Lean's three standard axioms on all eight statements.
- **Comparator:** checks that all eight proved declarations in `RegistrySolution` match the separate Mathlib-only declarations in `RegistryChallenge` with only standard axioms permitted.
- **Independent checker:** checked with `nanoda` (both standalone `nanoda 0.4.32` and the Lean `v4.37.1` toolchain-bundled `nanoda` binary).
