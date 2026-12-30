# Guide to the Lean 4 Formalization (`WHAT_TO_READ.md`)

Theorem numbers as in version 1 of the paper.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope Split (4 Compared vs. 11 Audited Declarations)

- **4 Comparator-compared main statements** (`Challenge.lean` and `comparator.json`):
  - Theorem 1: `thm_1_movingpoly_jump_bound`, `thm_1_movingpoly_ae_converges`
  - Theorem 3: `thm_3_fullabelian_of_Q`, `thm_3_fullabelian`
- **7 additional library-proved and audited declarations** (exported by `AbelianAffine/Paper/Statements.lean` and audited in `PrintAxioms.lean`, intentionally excluded from `Challenge.lean`):
  - Corollary 4: `cor_4_forward`, `cor_4_converse`, `cor_4_equivalence` (direct reductions without Theorem 1; excluded from `Challenge.lean` because as standalone Lean statements they collapse to `True <-> True` once Theorems 1 and 3 hold)
  - Lemma 2: `lem_2_grouping`
  - Lemma 5: `lem_5_scalarperiod_bound`, `lem_5_scalarperiod_mean`
  - Lemma 6: `lem_6_recurrence`

## Reading Order

1. **`Challenge.lean`** (standalone Mathlib-only challenge): Contains the 12 core definitions needed for the 4 compared statements (in identical order to `AbelianAffine/Defs.lean`) and the 4 compared theorem statements with open `sorry` placeholders for Comparator.
2. **`AbelianAffine/Defs.lean`** (full trust surface): All core definitions (`ePhase`, `evalPoly`, `evalMovingPhase`, `movingPolyAvg`, `HasJumps`, `jumpCount`, `dyadicCell`, `intervalAvg`, `forwardAvg`, `leastPow2Ge8`, `IsCovered`, `JumpList`, `coveredJumpCount`, `DyadicGroupingSystem`, `shiftSeq`, `diffAut`, `recurrenceOp`, `VanishesOnAP`, `CharacterSeparation`, `AffineSkewProduct`, `CommuteAE`, `multipleErgodicAvg`, `ScalarConvergenceProp`, `UnweightedAbelianProp`), plus concrete compiled non-vacuous witnesses (`witness_characterSeparation_addCircle`, `witness_affineSkew_rotation`, `witness_affineSkew_nontrivial`, `witness_dyadicGrouping`, `witness_recurrenceOp_nontrivial`).
3. **`AbelianAffine/Paper/Statements.lean`** and **`PrintAxioms.lean`**: Public re-export (3 statements defined here: `thm_3_fullabelian`, `cor_4_forward`, `cor_4_equivalence`; 8 imported from `AbelianAffine/Proofs/`) and axiom audits for all 11 declarations.
4. **Proof modules (`AbelianAffine/Proofs/`)**:
   - `Weyl.lean`: Quantitative Weyl polynomial bound `(W)`, sup-norm correlated-phase covering, Lemma 5 (`lem_5_scalarperiod_bound`, `lem_5_scalarperiod_mean`), and `poly_const_on_ap_periodic`.
   - `DyadicEntropy.lean`: Dyadic-tree permanent grouping entropy estimate `(E)`, exceptional node bound `(F)`, admissible approximation `(G)`, dyadic comparison `(H)`, full-vs-cutoff `(J)`, and Lemma 2 (`lem_2_grouping`).
   - `MovingPoly.lean`: Greedy dyadic ball-covering system, finite-horizon transfer, Theorem 1 (`thm_1_movingpoly_jump_bound`, `thm_1_movingpoly_ae_converges`), and `scalarConvergenceProp_of_thm_1`.
   - `Recurrence.lean`: Divisible-cube propagation, density pigeonholing, and Lemma 6 (`lem_6_recurrence`).
   - `ConverseTorus.lean`: Direct converse reduction of Corollary 4 (`cor_4_converse`) via the two-sided triangular torus shift and finite-difference binomial identity (does not import Theorem 1 or `Weyl`).
   - `CompactAbelianTools.lean`: Haar character orthogonality, countability of `PontryaginDual`, Haar invariance of continuous automorphisms and skew products, Stone–Weierstrass `L^1` character tensor density from `CharacterSeparation G`, Birkhoff `L^1` tail-diameter control, Kac–Kakutani induced first-return map, and profinite `ZHat` Haar measure and `L^2` cylinder approximation.
   - `AffinePaths.lean`: Continuous affine circle characters `AffineChar G`, recurrence groups `R_j(y; b)`, transport `P_{y, h}`, base case `orderKStepOne_zero_of_Q`, step-one reduction, lower-order criterion, transient-piece vanishing via `(I2)` and Lemma 6, and reduction of Theorem 3 to `(I1)`.
   - `RecurrentGraph.lean`: Finite-tree residue splitting, norm formula `‖·‖_*^2` and `(I5)`, coboundary telescoping, parallelogram-law mean ergodic Cauchy convergence along factorial moduli, exact resolving-modulus soft-thresholding stability (choosing the sparsity bound by clipping before precision), factorial-modulus dominated convergence, and union-bound Markov retention producing finite-cell approximation `A` satisfying `(I6)`.
   - `LabelRecovery.lean`: Bounded-step progression refinement upgrading `(I6)` to uniform integer recovery (`uniform_recovery_from_I6`), trimmed Fourier support scores, Lemma 6 residual bound `(R)`, Lemma 2 grouping on `Z × G × Fin l` (fiberwise on `G` per `z` and `r : Fin l`), and the induction step `orderKStepOne_succ`.
   - `FullAbelian.lean`: Assembly of the induction on recurrence order `k <= d + 1` proving `thm_3_fullabelian_of_Q`.

## Assumptions, Modeling Details, and Checks

- **No custom Lean axioms:** Every declaration in `PrintAxioms.lean` relies strictly on Lean's three standard logical axioms.
- **Single classical textbook hypothesis (not proved in this repository):** `Theorem 3` (`thm_3_fullabelian_of_Q`, `thm_3_fullabelian`) and `Corollary 4` (`cor_4_forward`, `cor_4_equivalence`, via `UnweightedAbelianProp`) take `hSep : CharacterSeparation G` (continuous characters separate points of a compact metrizable abelian group `G`; T. Tao, *Hilbert's Fifth Problem and Related Topics*, AMS GSM 153, 2014, ISBN `978-1-4704-1564-8`, Theorem 1.4.12 p. 84 and Exercises 1.4.22–1.4.23(i) p. 87; L. Pontryagin, *The Theory of Topological Commutative Groups*, *Ann. of Math.* 35 (1934), 361–388, DOI `10.2307/1968438`). `Theorem 1`, `Lemma 2`, `Corollary 4 (converse)`, `Lemma 5`, and `Lemma 6` require no external hypotheses.
- **Inverse automorphism measurability:** `AffineSkewProduct` includes `measurable_aut_symm_apply : Measurable (fun p : Z × G => (aut p.1).symm p.2)` alongside `measurable_aut_apply`. On standard Borel spaces this follows from `measurable_aut_apply` by Lusin–Suslin and is stated directly on the structure to avoid re-proving Borel inversion.
- **Alternate proof detail in `RecurrentGraph.lean`:** Rather than taking an explicit profinite-integer (`ZHat`) Hilbert-space projection inside `RecurrentGraph.lean`, the finite-cell approximation `(I6)` is obtained directly via parallelogram-law mean ergodic Cauchy convergence along factorial moduli and resolving-modulus soft-thresholding stability (choosing the sparsity bound by clipping before precision).
- **Verification:** Run `bash scripts/check.sh` and `lake --no-cache comparator --config=comparator.json` with Lean `v4.37.1` and Mathlib `v4.37.1`. Independent proof-term checking was run with both bundled and standalone `nanoda` (`0.4.31` and `0.4.32`) and multi-kernel Comparator (`con-ron` and companion independent kernels).
