<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited results from the literature and, for `k ≥ 4`, the paper's standing assumption `P(k - 1)` (listed below; no custom axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof builds from start to finish with zero `sorry` and zero custom axioms | passed |
| nanoda | An independent proof checker verified the compiled environment | passed |
| Comparator | The compared theorems match their stated Lean declarations | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_commuting_ergodic_averages/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: A spectral criterion for pointwise convergence of commuting ergodic averages

Theorem numbers as in version 1 of the paper.

This Lean 4 formalization covers the 7 numbered results of *A spectral criterion for pointwise convergence of commuting ergodic averages* (version 1) with no `sorry` and no custom axioms: Proposition 3 is proved unconditionally, Lemma 4 and Proposition 5 are proved for any joining with the fields of `SelectedJoining`, Lemma 6 is proved for any `SelectedJoining` that also satisfies `HasPairMarginals` (the pair-marginal formula (2) derived in Section 2 and proved in `Sec2_Selection.lean`), and Theorem 1, Theorem 2, and Theorem 7 are proved given the named cited results listed below (together with the paper's inductive assumption `P(k - 1)` for `k ≥ 4`) as explicit typed hypotheses. The compiled proofs are verified by Lean 4's kernel, `lake comparator`, and `nanoda`.

## What is proved

All seven numbered results of *A spectral criterion for pointwise convergence of commuting ergodic averages* are formalized in `SpectralErgodicAverages/Statements.lean` (definitions in `SpectralErgodicAverages/Defs.lean`, proofs in `SpectralErgodicAverages/Proofs/`):

| Paper result | Lean declaration | Status and hypotheses |
| --- | --- | --- |
| Theorem 1 (§1) | `main_theorem_1_singular` | Proved given `P(k - 1)` (Guo–Xiao–Zhang Theorem 1.1 for `k = 3`, a standing assumption for `k ≥ 4`), a common-factor realization `Z` with `R` periodic a.e. (`hper`), any family of directional factors `W_i` satisfying `DirectionalFactorInputs`, and `GHWXZSpectralLemmaInput`. |
| Theorem 2 (§§1, 5) | `main_theorem_2_bessel_orth` | Proved given `P(k - 1)`, a common-factor realization `Z` with `R` periodic a.e. (`hper`), any family `W_i` satisfying `DirectionalFactorInputs`, and `GHWXZSpectralLemmaInput`. |
| Proposition 3 (§3) | `main_proposition_3_word_distance` | Proved unconditionally for any invertible probability-preserving `S` and standard Borel equivariant factor `π`. |
| Lemma 4 (§4) | `main_lemma_4_word_transfer` | Proved unconditionally for any family `W_i` and any joining carrying the fields of `SelectedJoining`. |
| Proposition 5 (§4) | `main_proposition_5_word_transfer` | Proved unconditionally for any family `W_i` and any joining carrying the fields of `SelectedJoining`. |
| Lemma 6 (§5) | `main_lemma_6_path_coupling` | Proved for any family `W_i`, any joining carrying the fields of `SelectedJoining` that also satisfies `HasPairMarginals` (the pair-marginal formula (2) derived in Section 2 and proved in `Sec2_Selection.lean`), and any permutation `c : Fin k ≃ Fin k` of the `k` colors. The invariant `σ`-algebra `mC` satisfies two-sided invariance (`U⁻¹ mC = mC`). |
| Theorem 7 (§6) | `main_theorem_7_relative_entropy` | Proved given `P(k - 1)`, any family `W_i` satisfying `DirectionalFactorInputs`, and any family `Π_i` satisfying `RelativePinskerInputs`, with no periodicity assumption (does not assume `GHWXZSpectralLemmaInput`). |

In addition, `SpectralErgodicAverages/Examples.lean` defines the Section 1 three-torus commuting system (`threeTorusSystem`) and proves 1D irrational circle rotation is aperiodic (`irrational_circle_rotation_aperiodic`), without proving the `I_{ij}` / `Z` separation claims, and provides a nontrivial period-2 witness on `ZMod 2` (`zmod2System`) simultaneously satisfying `CommonFactorRealization` with `IsPeriodicAE`, `HasSingularSpectralMeasure` (with explicit Dirac spectral measure `δ_{1/2}` mutually singular with Haar measure), `DirectionalFactorInputs`, and `RelativePinskerInputs`.

## External inputs and scope boundaries

External cited results are passed strictly as explicit typed `Prop` hypotheses rather than custom axioms:

- `UniversalPointwiseConvergence (k - 1)`: pointwise a.e. convergence at length `k - 1` (Guo–Xiao–Zhang Theorem 1.1 at `k = 3`; an explicit standing assumption of the paper for `k ≥ 4`). Even at `k = 3`, this base case is taken as an explicit hypothesis and not proved in this repository.
- `DirectionalFactorInputs`: properties of the directional factors `W_i` from Host (2009, §2) and Paik–Shmalo (Theorem 28, Lemma 33, §11 norm convergence to zero, and relative weak mixing of `S_i` over `W_i` from the proof of Theorem 36). The paper's specific maximal distal extension `W_i` is not constructed in this repository; Theorems 1, 2, and 7 hold for any family `W_i` satisfying these five properties. The Lemma 33 field is stated without `P(k - 1)`; the paper uses that lemma under its standing assumption `P(k - 1)`. In Lemma 4, Proposition 5, and Lemma 6, the joining properties from Paik–Shmalo Lemma 33 appear as fields of the data structure `SelectedJoining` (whose existence is provided by `DirectionalFactorInputs.ps_lem33_selected_joining`).
- `GHWXZSpectralLemmaInput`: the conditional `L²` spectral lemma of Guo–Hu–Wan–Xiao–Zhang (Lemma 3.2; used in Theorems 1 and 2, not in Theorem 7).
- `RelativePinskerInputs`: properties of the relative Pinsker factors `Π_i` over `W_i`: `Π_i` contains `W_i` (`W_le`), is invariant under `S_i` and its inverse (`S_inv`), has zero conditional Shannon word-entropy rate (Paik–Shmalo §9), and has `L²`-dense bounded martingale differences (obtained in Section 6 from Paik–Shmalo Lemma 22 and §9 idempotence). The paper's largest zero-entropy factor `Π_i` is not constructed in this repository; Theorem 7 holds for any family `Π_i` satisfying these four properties.

Unnumbered remarks not separately exported in `Statements.lean`: the Section 4 first-failure reduction, the inclusion `D_i ⊆ L²(Π_i)` (proved in `Sec6_PinskerClosing.lean` as `besselOrth_subset_pinsker`), and the closing reduction to bounded martingale differences in Section 6 are not separately stated in `Statements.lean`. Formula (2) (`HasPairMarginals`) is proved for selected joinings in `Sec2_Selection.lean` (`exists_selected_joining_of_not_convergesAE`) and discharged internally in Theorems 1 and 2, while `main_lemma_6_path_coupling` takes it as an explicit hypothesis.

## Guide

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a walkthrough of the modules, proof structure, external inputs, and verification commands, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the theorem-by-theorem mapping.

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`) and run:

```bash
bash scripts/check.sh
```

Expected final line: `ALL CHECKS PASSED`.

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.
