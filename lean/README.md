<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization of version 1 of the paper.** This folder assembles four independently verified Lean 4 subprojects (`section3_abelian_affine/`, `section5_gaussian_cocycles/`, `section7_poisson_suspensions/`, and `section15_spectral_criterion/`) covering **Sections 3, 5, 7, and 15** of version 1 of the paper (25 compared declarations in total: 12 unconditional and 13 conditional on explicit typed hypotheses, plus 7 additional library-audited declarations in Section 3), with no custom axioms and no external computer checks. **Missing results:** **Sections 4, 6, 8–14, and 16 of version 1 of the paper (10 of the 14 mathematical sections) are not formalized in Lean.** Within the four formalized sections, no proof step of those sections is assumed, while cited literature results and cross-section statements (Pontryagin–Tao character separation, Guo–Xiao–Zhang Theorem 1.1, companion affine-cocycle hypotheses in Section 5, `P(r)` / `P(k - 1)` induction hypotheses in Sections 7 and 15, and the directional/Pinsker/spectral inputs in Section 15) are passed as explicit typed hypotheses and are not proved here.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all four subprojects' proofs (v4.37.1). | Passed (all 4 subprojects) |
| nanoda | An independent proof checker verified the exported proofs of all four subprojects. | Passed (all 4 subprojects) |
| Comparator | The proved theorems in each subproject match its independent challenge statements (25 declarations total). | Passed (all 4 subprojects) |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_commuting_ergodic_averages/
<!-- LIVE-LINKS-END -->

# Commuting Multiple Ergodic Averages Converge Almost Everywhere for Compact Affine and Gaussian Cocycles over a Common Invertible Base and for Separate Distal Towers over Such Systems

Theorem numbers as in version 1 of the paper.

Copyright (C) Dave Goel 2026--now. All rights reserved.

Third-party adapted files under `section5_gaussian_cocycles/GaussianCocycles/Infra/`, `section7_poisson_suspensions/StatLean/`, and `section7_poisson_suspensions/TwoCommuting/` retain their own upstream licenses. See [LICENSE](../LICENSE) and [NOTICE](../NOTICE) for authors, sources, and modifications.

The paper's link and release details are on the [front page of this repository](../README.md).

## What Is Formalized and What Is Not

Version 1 of the paper consists of sixteen sections (Introduction, Idea of the proof, and fourteen mathematical sections, Sections 3–16). This folder provides verified Lean 4 proofs for **Sections 3, 5, 7, and 15** via four standalone subprojects, totaling 25 Comparator-compared declarations (12 unconditional, 13 conditional, plus 7 additional library-audited declarations in Section 3; no custom axioms, no computer checks):

- **Formalized — Section 3 (`section3_abelian_affine/`, 4 compared declarations: 2 unconditional, 2 conditional; plus 7 library-audited declarations = 11 audited):** Moving polynomial phases and commuting abelian affine cocycles. Covers Theorem 3.1 (`AbelianAffine.thm_1_movingpoly_jump_bound`, `AbelianAffine.thm_1_movingpoly_ae_converges`, unconditional) and Theorem 3.3 (`AbelianAffine.thm_3_fullabelian`, `AbelianAffine.thm_3_fullabelian_of_Q`, conditional on classical compact abelian character separation `CharacterSeparation G`, Pontryagin 1934 / Tao 2014), plus library-audited Lemma 3.2, Corollary 3.4, Lemma 3.5, and Lemma 3.6.
- **Formalized — Section 5 (`section5_gaussian_cocycles/`, 8 compared declarations: all 8 conditional):** Commuting Gaussian cocycles over a common base. Covers Lemma 5.2 (`GaussianCocycles.lemma_2_gaussian_pairs`), Theorem 5.1 standalone (`GaussianCocycles.theorem_1_gaussian`), and Theorem 5.1 relatively independent products across five affine-cocycle cases plus torus automorphisms (`theorem_1_product_affine_thm1`, `theorem_1_product_affine_cor5`, `theorem_1_product_affine_thm6`, `theorem_1_product_affine_thm7`, `theorem_1_product_affine_cor8`, `theorem_1_product_torus_aut`), taking Guo–Xiao–Zhang (`arXiv:2610.26388v3`) Theorem 1.1 and the companion affine-cocycle theorems as explicit typed hypotheses.
- **Formalized — Section 7 (`section7_poisson_suspensions/`, 6 compared declarations: all 6 unconditional relative to the paper's stated hypotheses):** Commuting Poisson suspensions. Covers Theorem 7.1 (`PoissonSuspensions.theorem_one`), Theorem 7.2 (`PoissonSuspensions.theorem_two`, with the paper's `P(r)` hypothesis), Lemma 7.3 (`PoissonSuspensions.lemma_three`), Lemma 7.4 (`PoissonSuspensions.lemma_four`), and Theorem 7.5 (`PoissonSuspensions.theorem_five`, `PoissonSuspensions.theorem_five_of_pointwiseTheorem`). No cited external theorem is left unproved (the two-commuting pointwise theorem and Poisson process infrastructure are carried in Lean).
- **Formalized — Section 15 (`section15_spectral_criterion/`, 7 compared declarations: 4 unconditional, 3 conditional):** A path-joining spectral criterion over a periodic common factor. Covers Proposition 15.3 (`main_proposition_3_word_distance`), Lemma 15.4 (`main_lemma_4_word_transfer`), Proposition 15.5 (`main_proposition_5_word_transfer`), and Lemma 15.6 (`main_lemma_6_path_coupling`) unconditionally, and Theorems 15.1, 15.2, and 15.7 (`main_theorem_1_singular`, `main_theorem_2_bessel_orth`, `main_theorem_7_relative_entropy`) given explicit typed hypotheses (`P(k - 1)` / Guo–Xiao–Zhang Theorem 1.1 for `k = 3`, `DirectionalFactorInputs`, `GHWXZSpectralLemmaInput`, and `RelativePinskerInputs`).
- **Not formalized in Lean — Sections 4, 6, 8–14, and 16:** Nonabelian affine cocycles and pure-point partners (Section 4), general compact metrizable group affine cocycles (Section 6), separate distal extensions, shared Gaussian fibers, single-entry equivalence, matrix cocycles, joint distal factors, two unrestricted observations, directional box factors, common random displacements (Sections 8–14), and simultaneous extensions with nilsequence weights and changing words (Section 16) are **not formalized in Lean**.

## Statement Map (Version 1 Section Numbering)

| Version 1 section & results | Subdirectory | Compared declarations (`T = U + C`) | Notes |
| --- | --- | --- | --- |
| **Section 3:** Theorem 3.1, Theorem 3.3 (plus library-audited Lemmas 3.2, 3.5, 3.6 & Corollary 3.4) | [`section3_abelian_affine/`](section3_abelian_affine/README.md) | `4 = 2 + 2` (`11 = 7 + 4` total audited) | Theorem 3.1 unconditional; Theorem 3.3 conditional on `CharacterSeparation G`. |
| **Section 5:** Theorem 5.1 (standalone + 6 product cases), Lemma 5.2 | [`section5_gaussian_cocycles/`](section5_gaussian_cocycles/README.md) | `8 = 0 + 8` | Conditional on Guo–Xiao–Zhang Thm 1.1 and companion affine-cocycle statements. |
| **Section 7:** Theorems 7.1, 7.2, 7.5; Lemmas 7.3, 7.4 | [`section7_poisson_suspensions/`](section7_poisson_suspensions/README.md) | `6 = 6 + 0` | Unconditional (Theorem 7.2 and its Theorem 7.5 variant carry the paper's `P(r)` hypothesis). |
| **Section 15:** Theorems 15.1, 15.2, 15.7; Propositions 15.3, 15.5; Lemmas 15.4, 15.6 | [`section15_spectral_criterion/`](section15_spectral_criterion/README.md) | `7 = 4 + 3` | Propositions 15.3, 15.5 & Lemmas 15.4, 15.6 unconditional; Theorems 15.1, 15.2, 15.7 conditional on named spectral/factor inputs and `P(k - 1)`. |

Note on inner subproject labels: inside each subdirectory, the preserved Lean declaration names and inner documentation use standalone section-local numbering (`Theorem 1`..`Theorem 7`, `Lemma 2`..`Lemma 6`, `Corollary 4`), mapped directly to version 1's Sections 3, 5, 7, and 15 in the summary and table above.

## How to Verify Each Subproject

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. Every subproject pins Lean `v4.37.1` and Mathlib via its own `lean-toolchain` and `lake-manifest.json`. From inside any subdirectory `sectionK_.../`:

```sh
bash scripts/check.sh
lake --no-cache comparator
```

Each subproject's challenge file (`Challenge.lean` in Section 3; `RegistryChallenge.lean` in Sections 5, 7, and 15) contains intentional proof placeholders (`sorry`) for the comparison targets only; the proof libraries and solution modules contain none and declare no custom axioms.
