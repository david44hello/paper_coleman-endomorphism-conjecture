# Weak Bombieri–Lang Implies Coleman's Endomorphism Conjecture in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (First version: December 12, 2026; This version: December 20, 2026; 19 pages, 4 figures; wording update, mathematics and Lean source unchanged from `v2`)  
**Preprint:** [Zenodo (`v3`): 10.5281/zenodo.25455268](https://doi.org/10.5281/zenodo.25455268) | [Zenodo (latest version): 10.5281/zenodo.25142581](https://doi.org/10.5281/zenodo.25142581) | [Hexagon 2612.01578](https://hexagonmath.org/2612.01578)  
**Lean 4 formalization (`v2`/`v3`, unchanged):** https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v2/lean

## Abstract

We prove that the weak Bombieri–Lang conjecture over number fields implies Coleman's endomorphism conjecture in every dimension: for abelian varieties of bounded dimension over number fields of bounded degree, only finitely many isomorphism classes of integral endomorphism rings occur, both over the ground field and over an algebraic closure. The main unconditional input is a two-sided polynomial comparison in fixed dimension between the endomorphism trace discriminant of a principally polarized abelian variety over a subfield of the complex numbers and the number of inequivalent principal polarizations on its cube. The lower bound already holds within the local isometry genus of the product polarization, without mass formulas, and compatible level structures place all resulting classes on a fixed Siegel moduli space over a common extension of bounded degree. These results are verified in Lean.

## Lean 4 Verification Scope

These results are verified in Lean 4 given the stated hypotheses described next, checked with `lake comparator` using `nanoda 0.4.32` (zero custom axioms; `17` compared statements in `lean/`, byte-identical to `v2`: `12` proved outright and `5` proved from weak Bombieri–Lang [Conjecture 1.1], cited results `[AV96, Abr97, Bre22]`, `[Bru20]`, `[Zar23]`, `[OSZ21]`, and an uninstantiated abstract arithmetic-geometry interface `ArithmeticGeomContext`; Lean does not construct actual algebraic or abelian varieties). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`comparator/README.md`](comparator/README.md) for the exact scope and verification instructions.

## What is in this repository (`v3`)

- `paper/goel_coleman_cube_v3.pdf` — Frozen manuscript PDF (`v3`, 19 pages, 4 figures; MD5 `9bf64a0dc4550d488b998ab95c726ac9`).
- `tex/goel_coleman_cube_v3.tex` — Public LaTeX source (`v3`; MD5 `72f1e64f7862a7772760055b44ab99c7`).
- `lean/` — Verified Lean 4 formalization companion (`ColemanCube`; zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`).
- `comparator/` — Independent `lake comparator` challenge harness.
- `SHA256SUMS` — SHA-256 manifest for all tracked repository files.

Earlier releases remain preserved at tags [`v1.01`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v1.01) and [`v2`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v2).

## Rights

- **Manuscript and LaTeX source (`paper/` and `tex/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/` and `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:40:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
