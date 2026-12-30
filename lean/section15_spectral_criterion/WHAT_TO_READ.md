# What to Read

This guide describes the Lean 4 formalization of *A spectral criterion for pointwise convergence of commuting ergodic averages* (version 1).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File Overview

- `SpectralErgodicAverages/Defs.lean`: Core definitions built directly on Mathlib (`StandardBorelSpace`, `Measure`, `MeasurableEquiv`, `condDistrib`, `condExp`, `Lp`, `Matrix.IsHermitian.eigenvalues`, `AddCircle`, `Real.negMulLog`), together with the explicit typed `Prop` structures encoding external cited results (`UniversalPointwiseConvergence`, `DirectionalFactorInputs`, `GHWXZSpectralLemmaInput`, `RelativePinskerInputs`) and `SelectedJoining` (including `SelectedJoining.HasPairMarginals`).
- `SpectralErgodicAverages/Statements.lean`: All seven numbered statements of the paper (`main_theorem_1_singular`, `main_theorem_2_bessel_orth`, `main_proposition_3_word_distance`, `main_lemma_4_word_transfer`, `main_proposition_5_word_transfer`, `main_lemma_6_path_coupling`, `main_theorem_7_relative_entropy`).
- `SpectralErgodicAverages/Examples.lean`: Concrete non-vacuous witnesses:
  - The Section 1 three-torus commuting system (`threeTorusSystem`) and 1D irrational circle rotation aperiodicity (`irrational_circle_rotation_aperiodic`); the `I_{ij}` / `Z` separation claims are not proved.
  - A nontrivial period-2 commuting system on `ZMod 2` (`zmod2System`) simultaneously witnessing `CommonFactorRealization` (`IsPeriodicAE`), `HasSingularSpectralMeasure` (explicit Dirac measure `δ_{1/2}` mutually singular with Haar measure), `DirectionalFactorInputs`, and `RelativePinskerInputs`.
- `SpectralErgodicAverages/Proofs/Sec2_Selection.lean`: Section 2 pair-marginal formula (2) (`HasPairMarginals`), failure-to-selected-joining extraction (`exists_selected_joining_of_not_convergesAE`), and zero-limit criterion.
- `SpectralErgodicAverages/Proofs/Sec3_WordDistance.lean`: Unconditional proof of Proposition 3 via clipped singular values of finite orbit-word Gram matrices and sublinear subspace approximation.
- `SpectralErgodicAverages/Proofs/Sec4_Transfer.lean`: Unconditional proofs of Lemma 4 (coordinate transfer operator on `SelectedJoining`) and Proposition 5 (simultaneous single-class witness).
- `SpectralErgodicAverages/Proofs/Sec5_PathCoupling.lean`: Proof of Lemma 6 (path coupling of `k - 1` copies of a selected joining satisfying `HasPairMarginals` along an arbitrary permutation of the `k` colors).
- `SpectralErgodicAverages/Proofs/Sec5_MainAndSingular.lean`: Proofs of Theorem 2 (directional-factor Bessel orthogonality criterion via orbit-label disintegration over `Z`, Proposition 3, Lemma 4, Lemma 6, and `GHWXZSpectralLemmaInput`) and Theorem 1 (deduced from Theorem 2 via `B_i ⊆ L²_ac`).
- `SpectralErgodicAverages/Proofs/Sec6_PinskerClosing.lean`: Section 6 closing inclusion `besselOrth_subset_pinsker` (`D_i ⊆ L²(Π_i)`) and `boundedMartingaleDiff_mem_condBesselBall`.
- `SpectralErgodicAverages/Proofs/Sec6_RelativeEntropy.lean`: Proof of Theorem 7 (relative Pinsker projection and mixed-term vanishing via multiplicative likelihood tilting and the Gibbs inequality on conditional Shannon entropy, with no periodicity assumption).
- `RegistryChallenge.lean` / `RegistrySolution.lean` / `comparator.json`: Self-contained challenge declarations, solution module, and Comparator configuration for all seven numbered results.
- `PrintAxioms.lean`: Prints the type and axiom dependencies of all seven numbered results.
- `CLAIM_MAP.tsv`: Tab-separated mapping from paper labels to Lean declarations.
- `scripts/check.sh`: Reproducible verification script (`lake build`, `PrintAxioms.lean`, and source checks for `sorry`, `admit`, `native_decide`, and custom `axiom` declarations).

## External Inputs vs. Proved Steps

- **Proved from Lean's standard axioms alone:** Proposition 3 (full statement), Lemma 4 (for any `SelectedJoining`), Proposition 5 (for any `SelectedJoining`), Lemma 6 (for any `SelectedJoining` satisfying `HasPairMarginals`), the Section 2 selection and pair-marginal formula (`HasPairMarginals`, discharged internally in Theorems 1 and 2), the orbit-label disintegration and singular-spectrum deduction of Theorems 1 and 2, the Section 6 closing inclusion `D_i ⊆ L²(Π_i)`, and the multiplicative-likelihood / Gibbs-inequality decoupling of Theorem 7.
- **Explicit typed `Prop` hypotheses:** `UniversalPointwiseConvergence (k - 1)`, `DirectionalFactorInputs` (including relative weak mixing of `S_i` over `W_i` from Paik–Shmalo proof of Theorem 36), `GHWXZSpectralLemmaInput` (Theorems 1 and 2 only), and `RelativePinskerInputs` (`W_i ⊆ Π_i`, two-sided `S_i`-invariance, zero conditional word-entropy rate, and `L²`-density of bounded martingale differences from Paik–Shmalo Lemma 22 and §9 idempotence; Theorem 7 only). No custom `axiom` declarations exist anywhere in the repository.

## Independent Checkers

In addition to Lean 4's own kernel (`lake build`), this formalization is checked with:
- `lake comparator` (verifying that the proved theorems match the stated declarations in both standard and paranoid modes), and
- `nanoda` (an independent Lean 4 kernel implementation verifying the compiled environment).
