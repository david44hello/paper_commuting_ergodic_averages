# Commuting Multiple Ergodic Averages Converge Almost Everywhere for Compact Affine and Gaussian Cocycles over a Common Invertible Base and for Separate Distal Towers over Such Systems

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/FMVBL.QDQMV  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25774883  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25774882

## Abstract

We establish pointwise almost everywhere convergence of linear multiple ergodic averages for broad, interlocking families of commuting measure-preserving transformations of arbitrary finite length on standard probability spaces. First, for every finite commuting family of measurable affine cocycles on an arbitrary compact metrizable group (abelian or nonabelian, connected or disconnected) with Haar probability over a common invertible probability base, together with an independent Gaussian cocycle coordinate given the base and any fixed moving polynomial phase of bounded degree whose measurable coefficients are evaluated at each moving base point, the multiple ergodic averages of fixed bounded measurable functions converge almost surely; we also obtain a quantitative jump bound for scalar moving polynomial phases on general probability spaces, localized variation and pure-point partner criteria for nonabelian fibers, and convergence for commuting Poisson suspensions under a triple-index invariant-set condition. Second, we prove conditional lifting and transfer theorems from a simultaneous factor satisfying unweighted convergence on its recursive canonical diagonal laws: one arbitrary observation may be combined with separate relatively distal towers for the remaining maps, holding simultaneously for all nilsequence weights on one conull set; we extend this framework to conditionally independent samples, shared Gaussian fibers over distinct base maps, a universal single-entry equivalence, matrix cocycles along one ratio under periodic pair-ratio action and exterior entropy, and common random displacements in countable abelian actions. Third, we allow two completely unrestricted bounded observations while each remaining observation may combine a shared compact metrizable affine Haar factor with its own directional box factors before taking its own relatively distal tower, together with joint distal transfer, an unconditional product identity, and a first-failure obstruction. Fourth, we prove a path-joining spectral criterion: at length three (and higher lengths k ≥ 3 assuming shorter convergence), if the common action on the intersection factor is periodic almost everywhere and one bounded observation has singular spectrum for its own map, then convergence holds on every simultaneous standard extension with all remaining k − 1 observations unrestricted upstairs, simultaneously for all nilsequence weights and, on the centered part, for changing words with distal limiting laws.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_commuting_ergodic_averages/tree/main/lean (checked by Lean 4, `lake comparator`, and `nanoda`). Partial formalization of version 1 of the paper: four standalone verified Lean 4 subprojects cover Sections 3, 5, 7, and 15 (25 compared declarations: 12 unconditional and 13 conditional on explicit typed hypotheses, plus 7 additional library-audited declarations in Section 3), with no custom axioms and no external computer checks. Sections 4, 6, 8–14, and 16 of version 1 (10 of the 14 mathematical sections) are not formalized in Lean. See `lean/README.md` for the section-by-section statement map, explicit hypotheses, and verification instructions.

## Contents

- `paper/commuting_ergodic_averages_v1.pdf`: the paper (v1, 170 pages).
- `paper/commuting_ergodic_averages_v1.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization (Sections 3, 5, 7, and 15).
- `LICENSE`, `NOTICE`, and `licenses/`: license and third-party notices for the Lean 4 files and repository documentation.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved; third-party adapted files retain their upstream Apache-2.0 licenses ([licenses/Apache-2.0.txt](licenses/Apache-2.0.txt), [licenses/StatLean-Apache-2.0.txt](licenses/StatLean-Apache-2.0.txt), [licenses/TwoCommuting-Apache-2.0.txt](licenses/TwoCommuting-Apache-2.0.txt)). See [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_commuting_ergodic_averages/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_commuting_ergodic_averages/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 02:35:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982242** (`2026-12-30 02:46:13 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_commuting_ergodic_averages/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_commuting_ergodic_averages/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (148 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 02:43:45 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 02:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
