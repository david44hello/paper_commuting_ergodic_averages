<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six numbered results of the paper (11 declarations in total; 4 main statements compared by Comparator) are proved using Lean's three standard axioms, with no custom Lean axioms. Theorem 1, Lemma 2, Lemma 5, Lemma 6, and Corollary 4 (converse) require no external hypotheses; Theorem 3 and Corollary 4 (forward and equivalence) are proved given the cited theorem of classical character separation for compact Hausdorff abelian groups (`CharacterSeparation G`; T. Tao, *Hilbert's Fifth Problem and Related Topics*, AMS GSM 153, 2014, Theorem 1.4.12 p. 84 and Exercises 1.4.22–1.4.23(i) p. 87; L. Pontryagin, *Ann. of Math.* 35 (1934), 361–388, DOI `10.2307/1968438`), which is not proved in this repository. The conditional form `thm_3_fullabelian_of_Q` also exposes the explicit premise `ScalarConvergenceProp (max 1 (max (k - 1) m))`.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof in the library and solution has the stated type | passed |
| nanoda | An independent proof checker accepted the exported proofs | passed |
| Comparator | The four compared main theorems match the stated Lean declarations in `Challenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_commuting_ergodic_averages/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Pointwise multiple ergodic averages for all commuting affine cocycles on compact abelian groups

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_commuting_ergodic_averages).

## Coverage Summary

All six numbered results of the paper (11 public declarations in total) are exported by `AbelianAffine/Paper/Statements.lean` (3 declarations defined there and 8 re-exported from `AbelianAffine/Proofs/`) and audited by `PrintAxioms.lean`. The **4 main theorem statements** (Theorem 1 and Theorem 3) are the Comparator-compared targets in `Challenge.lean` and `comparator.json`; the **7 additional paper declarations** (Corollary 4 and Lemmas 2, 5, and 6) are proved and audited in the library without being listed in `Challenge.lean` (Corollary 4's reductions are proved directly without invoking Theorem 1, but as standalone Lean statements in the same file they collapse to `True -> True` / `True <-> True` once Theorems 1 and 3 hold, while Lemmas 2, 5, and 6 are supporting lemmas).

| Lean declaration | Paper place | Comparison scope | External input |
| --- | --- | --- | --- |
| `AbelianAffine.thm_1_movingpoly_jump_bound` | Theorem 1 (quantitative jump bound) | Compared + audited | None (standard axioms only) |
| `AbelianAffine.thm_1_movingpoly_ae_converges` | Theorem 1 (a.e. convergence) | Compared + audited | None (standard axioms only) |
| `AbelianAffine.thm_3_fullabelian_of_Q` | Theorem 3 (conditional on `Q(max(1, k - 1, m))`) | Compared + audited | `CharacterSeparation G` (and explicit premise `Q`) |
| `AbelianAffine.thm_3_fullabelian` | Theorem 3 (main theorem) | Compared + audited | `CharacterSeparation G` |
| `AbelianAffine.lem_2_grouping` | Lemma 2 | Library-audited | None (standard axioms only) |
| `AbelianAffine.cor_4_forward` | Corollary 4 (forward) | Library-audited | `CharacterSeparation G` (inside `UnweightedAbelianProp`) |
| `AbelianAffine.cor_4_converse` | Corollary 4 (converse) | Library-audited | None (standard axioms only) |
| `AbelianAffine.cor_4_equivalence` | Corollary 4 (equivalence) | Library-audited | `CharacterSeparation G` (inside `UnweightedAbelianProp`) |
| `AbelianAffine.lem_5_scalarperiod_bound` | Lemma 5 (period bound) | Library-audited | None (standard axioms only) |
| `AbelianAffine.lem_5_scalarperiod_mean` | Lemma 5 (Cesaro mean) | Library-audited | None (standard axioms only) |
| `AbelianAffine.lem_6_recurrence` | Lemma 6 | Library-audited | None (standard axioms only) |

### Compared Main Results (4 declarations in `Challenge.lean` / `comparator.json`)

- **Theorem 1** (`thm_1_movingpoly_jump_bound`, `thm_1_movingpoly_ae_converges`): Proved from Lean's three standard axioms with no external inputs. Covers arbitrary probability-preserving systems `(Z, nu, R)` (including noninvertible maps), all degrees `d >= 0` (including the constant term), measurable polynomial phase coefficients `alpha : Fin (d + 1) -> Z -> R`, measurable `a : Z -> C` (bounded by `1` for the jump bound, bounded by any `M` for a.e. convergence), `0 < lam < 1`, integer `m >= 1`, ordered disjoint increments of magnitude strictly greater than `lam` where the next may start at the endpoint of the last, and constants `C, c > 0` depending only on `d`.
- **Theorem 3** (`thm_3_fullabelian_of_Q`, `thm_3_fullabelian`): Proved from Lean's three standard axioms given the single classical textbook hypothesis `hSep : CharacterSeparation G` (continuous characters separate points of a compact metrizable abelian group `G`), which is not proved in this repository. Covers any `k >= 1` pairwise a.e.-commuting affine skew products `S(z, x) = (R z, a(z) + A(z) x)` (with measurable translations `a(z)` and continuous group automorphisms `A(z)` having jointly measurable forward and inverse fiber actions) over a common invertible standard probability-preserving base `(Z, nu, R)` and compact metrizable abelian group `G` with Borel Haar probability measure `mG`, bounded measurable observables `f_i : Z x G -> C`, and measurable base-only degree-`m` (`m >= 0`, including unweighted `m = 0`) moving polynomial phase coefficients `theta : Fin m -> Z -> R`, with no ratio restrictions. `thm_3_fullabelian_of_Q` explicitly records sufficiency of `ScalarConvergenceProp (max 1 (max (k - 1) m))`, and `thm_3_fullabelian` discharges that premise using Theorem 1.

### Additional Library-Proved Results (7 audited declarations exported by `Statements.lean` / `PrintAxioms.lean`)

- **Corollary 4** (`cor_4_forward`, `cor_4_converse`, `cor_4_equivalence`): Both reductions between `ScalarConvergenceProp d` (`Q(d)`) and `UnweightedAbelianProp (d + 1)` (which includes `CharacterSeparation G` in its quantification over compact metrizable abelian groups) are proved directly for every `d >= 1` without invoking Theorem 1; `cor_4_converse` uses only Lean's three standard axioms (constructing the triangular torus shift fiber and proving `CharacterSeparation` on it directly), while `cor_4_forward` reduces directly to `thm_3_fullabelian_of_Q`.
- **Lemma 2** (`lem_2_grouping`), **Lemma 5** (`lem_5_scalarperiod_bound`, `lem_5_scalarperiod_mean`), and **Lemma 6** (`lem_6_recurrence`): All proved in the library from Lean's three standard axioms with no external inputs.

## Explicit External Mathematical Inputs

No custom Lean `axiom` declarations are used anywhere in the project. Two classical facts are supplied as explicit typed premises rather than proved in this repository (in `AbelianAffine/Defs.lean` and repeated verbatim in `Challenge.lean`):

- `AbelianAffine.CharacterSeparation G`: for every compact metrizable abelian group `G` and every nonzero `g : G`, there exists a continuous character `chi : PontryaginDual (Multiplicative G)` with `chi (Multiplicative.ofAdd g) != 1` (T. Tao, *Hilbert's Fifth Problem and Related Topics*, AMS Graduate Studies in Mathematics 153, 2014, ISBN `978-1-4704-1564-8`, Theorem 1.4.12 p. 84 and Exercises 1.4.22–1.4.23(i) p. 87; L. Pontryagin, *The Theory of Topological Commutative Groups*, *Ann. of Math.* 35 (1934), 361–388, DOI `10.2307/1968438`; not proved in this repository). A concrete compiled witness (`witness_characterSeparation_addCircle`) verifies this property on the circle `AddCircle 1`, and `ConverseTorus.lean` proves it directly for the two-sided product torus fiber.
- `AffineSkewProduct.measurable_aut_symm_apply`: joint measurability of the inverse fiber action `(z, x) -> (aut z).symm x`, carried as a field of `AffineSkewProduct` alongside `measurable_aut_apply` (on standard Borel spaces this follows from `measurable_aut_apply` by Lusin–Suslin and is supplied directly rather than re-proved here).

All other classical analytical tools used in the proofs (Birkhoff maximal and pointwise ergodic bounds, mean ergodic Cauchy convergence, Haar character orthogonality, countability of the Pontryagin dual, Stone–Weierstrass `L^1` character density from `CharacterSeparation G`, and Kac–Kakutani induced first-return maps) are proved directly in this repository from Mathlib `v4.37.1`.

The [claim map](CLAIM_MAP.tsv) lists all 11 declarations, and the [reading guide](WHAT_TO_READ.md) documents the definitions, proof modules, modeling details, and verification commands.

## How to Verify

Install [elan](https://github.com/leanprover/elan), Git, Bash, and `rg`. From this directory, run:

```bash
bash scripts/check.sh
lake --no-cache comparator --config=comparator.json
```

`scripts/check.sh` scans for forbidden placeholders and custom axioms, verifies module headers and `FROZEN_STATEMENTS_SHA256SUMS`, builds `AbelianAffine`, `Challenge`, and `Solution`, and runs `PrintAxioms.lean`; its final line is `PASS: scripts/check.sh complete`. `lake --no-cache comparator --config=comparator.json` verifies that the four compared declarations in `Challenge.lean` match `Solution.lean` and ends with `Your solution is okay!`. The four open proof placeholders in `Challenge.lean` are intentional comparator targets.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.
