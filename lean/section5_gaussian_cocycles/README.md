<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checked the proofs of Theorem 1 (all parts) and Lemma 2. | Passed |
| nanoda | An independent checker accepted the exported proofs. | Passed |
| Comparator | The proved statements match the separate Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_commuting_ergodic_averages/
<!-- LIVE-LINKS-END -->

# Pointwise multiple ergodic averages for commuting Gaussian cocycles

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_commuting_ergodic_averages).

Dave Goel

This folder formalizes Theorem 1 (both the standalone Gaussian cocycle statement and the relatively independent product statement across all five cited cases of the companion affine skew-product manuscript, plus the explicit torus group automorphism specialization) and Lemma 2 in Lean 4 (`v4.37.1`) using Mathlib and two adapted Apache-2.0 foundations (Birkhoff's pointwise ergodic theorem and unitary spectral measures). No custom Lean axioms are declared; every formalized theorem uses only Lean's three standard axioms, taking six cited external inputs as explicit theorem hypotheses (not proved in this repository): Guo–Xiao–Zhang (`arXiv:2610.26388v3`) Theorem 1.1 and the companion *Affine* manuscript Theorems 1, 6, 7 and Corollaries 5, 8.

## Main results

| Result | Lean declaration | Comparator | Cited external inputs | Summary |
| --- | --- | --- | --- | --- |
| Lemma 2 | `GaussianCocycles.lemma_2_gaussian_pairs` | Yes (`RegistryChallenge.lean`) | `GXZTheorem1_1` | For a finite commuting measurable Gaussian cocycle family over an invertible standard probability base `(Z, ν, R)` and distinct indices `i ≠ j`, the pair covariances `c_n(z) = ∫ W(v_i)(T_i^n(z, ω)) W(v_j)(T_j^n(z, ω)) dρ` are approximated in `L¹`-Cesàro mean for `ν`-a.e. `z` by finite moving-phase sums `∑_{a < m} b_a(R^n z) e(n α_a(R^n z))` with measurable `b_a, α_a` and `∑_{a < m} abs(b_a(y)) ≤ ‖v_i‖ * ‖v_j‖`. |
| Theorem 1 (Gaussian cocycles) | `GaussianCocycles.theorem_1_gaussian` | Yes (`RegistryChallenge.lean`) | `GXZTheorem1_1` | For every finite (`k ≥ 1`) commuting measurable base-dependent Gaussian cocycle family on `Z × Ω` (with no spectral condition), every measurable `θ : Z → ℝ/ℤ`, and bounded measurable `f_1, ..., f_k : Z × Ω → ℂ`, the weighted multiple ergodic averages converge `(ν × ρ)`-a.e. |
| Theorem 1 (Product with Affine Theorem 1) | `GaussianCocycles.theorem_1_product_affine_thm1` | Yes (`RegistryChallenge.lean`) | `GXZTheorem1_1`, `AffineThm1Statement` | Relatively independent product of a commuting Gaussian cocycle family with a compact metrizable affine cocycle family satisfying `Affine` Theorem 1. |
| Theorem 1 (Product with Affine Corollary 5) | `GaussianCocycles.theorem_1_product_affine_cor5` | Yes (`RegistryChallenge.lean`) | `GXZTheorem1_1`, `AffineCor5Statement` | Relatively independent product of a commuting Gaussian cocycle family with a commuting fiber skew-product family satisfying `Affine` Corollary 5. |
| Theorem 1 (Product with Affine Theorem 6) | `GaussianCocycles.theorem_1_product_affine_thm6` | Yes (`RegistryChallenge.lean`) | `GXZTheorem1_1`, `AffineThm6Statement` | Relatively independent product of a commuting Gaussian cocycle family with a compact metrizable affine cocycle family satisfying `Affine` Theorem 6. |
| Theorem 1 (Product with Affine Theorem 7) | `GaussianCocycles.theorem_1_product_affine_thm7` | Yes (`RegistryChallenge.lean`) | `GXZTheorem1_1`, `AffineThm7Statement` | Relatively independent product of a commuting Gaussian cocycle family with a compact metrizable abelian affine cocycle family satisfying `Affine` Theorem 7. |
| Theorem 1 (Product with Affine Corollary 8) | `GaussianCocycles.theorem_1_product_affine_cor8` | Yes (`RegistryChallenge.lean`) | `GXZTheorem1_1`, `AffineCor8Statement` | Relatively independent product of a commuting Gaussian cocycle family with a compact metrizable abelian affine cocycle family satisfying `Affine` Corollary 8. |
| Theorem 1 (Product with torus group automorphism cocycles) | `GaussianCocycles.theorem_1_product_torus_aut` | Yes (`RegistryChallenge.lean`) | `GXZTheorem1_1`, `AffineCor8Statement` | Special case of Theorem 1 Part 2 for all commuting measurable group automorphism cocycles on the `d`-torus `(ℝ/ℤ)^d` with normalized Haar measure and no spectral or mixing condition. |

## Cited external hypotheses

All six external inputs are stated as explicit typed `Prop` hypotheses in [GaussianCocycles/Defs.lean](GaussianCocycles/Defs.lean) (and verbatim in [RegistryChallenge.lean](RegistryChallenge.lean)); no custom axioms are introduced:

- `GXZTheorem1_1`: Guo, Xiao, and Zhang, *Pointwise convergence of bilinear ergodic averages* (`arXiv:2610.26388v3`, Theorem 1.1).
- `AffineThm1Statement`, `AffineCor5Statement`, `AffineThm6Statement`, `AffineThm7Statement`, `AffineCor8Statement`: companion manuscript *Pointwise multiple ergodic averages for commuting affine skew products* (Theorems 1, 6, 7 and Corollaries 5, 8).

Every step proved in this paper itself — including the fiberwise ratio identification, measurable spectral atom decomposition, discrete-tail Birkhoff control, relative-square elimination of the continuous covariance component, Gaussian regression identity (Eq. 1), base enlargement, equality-in-law transfer, moving-phase Taylor approximation, density of Gaussian exponential tests, and preservation of all five affine hypotheses under base enlargement — is proved completely inside Lean.

## Documentation

- [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps each numbered paper result to its Lean declaration, comparison status, and external hypotheses.
- [WHAT_TO_READ.md](WHAT_TO_READ.md) describes the module layout, formalization conventions, external inputs, third-party foundations, and verification commands.

## Verification

Prerequisites: `elan` with Lean `v4.37.1` (selected automatically by `lean-toolchain`) and `lake`. From inside this `lean/` directory:

```bash
lake exe cache get
lake build GaussianCocycles RegistrySolution
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

Expected output:

- `lake build GaussianCocycles RegistrySolution` finishes with exit code `0` and zero errors.
- `lake env lean PrintAxioms.lean` prints the types of all eight declarations and confirms that each depends only on Lean's three standard axioms.
- `lake --no-cache comparator` finishes with `Your solution is okay!` and exit code `0`.

## Rights and third-party attribution

Copyright (C) Dave Goel 2026–now. All rights reserved for the new Lean files under `GaussianCocycles/` (except the three adapted third-party files listed below), `GaussianCocycles.lean`, `RegistryChallenge.lean`, `RegistrySolution.lean`, `PrintAxioms.lean`, and documentation. See [../LICENSE](../LICENSE).

Three infrastructure files are adapted from upstream Apache-2.0 repositories (see [../NOTICE](../NOTICE) and [../licenses/Apache-2.0.txt](../licenses/Apache-2.0.txt)):
- `GaussianCocycles/Infra/Birkhoff.lean`: adapted from `https://github.com/sascha2718/lean-fractal-geometry` (commit `2f3f2589cf364811ba240b2195a583cd2228f870`, `BoxLike/Birkhoff.lean`, Copyright 2026 Jayadev S. Athreya and Sascha Troscheit).
- `GaussianCocycles/Infra/Spectral.lean` and `GaussianCocycles/Infra/SpectralExists.lean`: adapted from `https://github.com/lacey-gatech/CantorSzemeredi` (commit `d443965bcfc693d1b5d8bc72696c82e934a7b5ca`, `CantorSzemeredi/Dynamics/Spectral.lean` and `SpectralExists.lean`, Copyright (c) 2026 Alex Burgin, Anastasios Fragkos, Michael T. Lacey, Dario Mena, Maria Carmen Reguera).
