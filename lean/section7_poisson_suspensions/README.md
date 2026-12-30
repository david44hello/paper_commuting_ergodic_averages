<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All numbered results of the paper are proved. Theorem 1, Lemmas 3 and 4, and Theorem 5 under the assumptions of Theorem 1 assume nothing beyond the hypotheses of the paper. Theorem 2 has the property P(r) as a hypothesis, as in the paper, and so has Theorem 5 under the assumptions of Theorem 2. No cited theorem is assumed, and there are no custom axioms.

| Check | What it checks | Result |
| --- | --- | --- |
| Lean 4 | The proofs, in Lean's kernel | Passed |
| nanoda | The same proofs, in an independent checker | Passed |
| Comparator | The six proved statements agree with those in `RegistryChallenge.lean` | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_commuting_ergodic_averages/
<!-- LIVE-LINKS-END -->

# Pointwise multiple ergodic averages on commuting Poisson suspensions

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_commuting_ergodic_averages).

## Results

Let `(Z, ν)` be a probability space, `R` a map of `Z` that preserves `ν`, and `(Y, λ)` a σ-finite measure space. The maps `S_i(z, y) = (Rz, s_{i,z} y)`, `i = 1, …, k`, of `(Z × Y, ν × λ)` commute and are invertible modulo null sets, and their fiber maps are jointly measurable and preserve `λ`. `P_λ` is the law of the Poisson process of intensity `λ`, and `T_i(z, ω) = (Rz, (s_{i,z})_* ω)`.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | `theorem_one` | Let `k ≥ 2`. Suppose that for each set `I` of three indices no set of positive finite measure is invariant modulo null sets under all `S_i S_j⁻¹`, `i, j ∈ I`. Then for bounded measurable `f_i` and measurable `θ : Z → ℝ/ℤ` the averages `(1/N) ∑_{n=1}^N e(nθ(Rⁿz)) ∏_i f_i(T_iⁿ(z, ω))` converge for almost every `(z, ω)`. |
| Theorem 2 | `theorem_two` | The same for sets `I` of `r + 1` indices, `2 ≤ r ≤ k`, if P(r) holds: pointwise convergence of the averages of products of `r` bounded functions along `r` commuting invertible probability-preserving maps of standard spaces. |
| Lemma 3 | `lemma_three` | Under the hypothesis for one nonempty set `I` of indices there is a finite partition of `Z × Y` into regions invariant modulo null sets under every `S_l`, such that on each region one ratio with indices in `I` has no nonzero invariant `L²` vector. |
| Lemma 4 | `lemma_four` | Under the hypothesis for all sets of `r + 1` indices, and for measurable sets `A_i` of finite intensity, for almost every `(z, ω)` the times `n` at which some particle has its `i`-th position in `A_i` for at least `r + 1` indices `i` have density zero. |
| Theorem 5 | `theorem_five`, `theorem_five_of_pointwiseTheorem` | The conclusion holds on `Z × Ω × Ξ` with commuting Gaussian cocycles over the same base in the additional coordinate, without a spectral condition, under the assumptions of Theorem 1, and under those of Theorem 2. |

The Lean statements are in [PoissonSuspensions/Paper/Statements.lean](PoissonSuspensions/Paper/Statements.lean), their definitions in [PoissonSuspensions/Defs.lean](PoissonSuspensions/Defs.lean).

## Assumptions

- The pointwise theorem for two commuting transformations of Guo, Xiao and Zhang, which the paper cites, is not assumed. Its proof is part of this folder, in the library `TwoCommuting` of Joris Roos.
- The regression step of Paik and Shmalo, which the paper cites, is proved here in the form that Theorem 5 needs.
- The spaces need not be standard, and the Hilbert space of the Gaussian field need not be complete or separable. The claim map and the guide describe where the Lean statements differ from the print.

[PoissonSuspensions/Examples.lean](PoissonSuspensions/Examples.lean) shows that all hypotheses of Theorem 1 hold together for three maps of three copies of the integers. There, for every pair of the maps, some measurable set of positive finite measure is invariant under the ratios. The file also shows all hypotheses of Theorem 5 for the same maps with a Gaussian field on the line.

Outside these files: the remarks on the divergence for maps that do not commute, and the last section of the paper on its scope.

See [CLAIM_MAP.tsv](CLAIM_MAP.tsv), the guide [WHAT_TO_READ.md](WHAT_TO_READ.md) and the axiom audit [AUDIT.md](AUDIT.md).

## How to verify

Install [elan](https://github.com/leanprover/elan). Lean 4.37.1 and Mathlib v4.37.1 are pinned here. In this folder run

```sh
bash scripts/check.sh
lake --no-cache comparator
```

The first command builds the library, scans the sources and compares the axioms of all mapped declarations with [AUDIT.md](AUDIT.md). It ends with `PASS Axiom audit`. The second compares the six proved statements with those in [RegistryChallenge.lean](RegistryChallenge.lean), where the proofs are left open on purpose. It ends with `Your solution is okay!`

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).

The folders `StatLean` and `TwoCommuting` are the work of other authors. [NOTICE](../NOTICE) names their sources, their license and our changes.
