# Weak Bombieri–Lang Implies Coleman's Endomorphism Conjecture in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/MADSR.FAHDW  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25583029  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25142581  
**Hexagon:** https://hexagonmath.org/2612.01578  

## Summary

We prove that the weak Bombieri–Lang conjecture over number fields implies Coleman's endomorphism conjecture in every dimension: for abelian varieties of bounded dimension over number fields of bounded degree, only finitely many isomorphism classes of integral endomorphism rings occur, both over the ground field and over an algebraic closure.

The main unconditional input is a two-sided polynomial comparison in fixed dimension between the endomorphism trace discriminant of a principally polarized abelian variety over a subfield of the complex numbers and the number of inequivalent principal polarizations on its cube. The lower bound already holds within the local isometry genus of the product polarization, without mass formulas, and compatible level structures place all resulting classes on a fixed Siegel moduli space over a common extension of bounded degree.

## Repository Contents

- `paper/goel_coleman_cube_v4.pdf` — Frozen `v4` manuscript PDF (19 pages).
- `paper/goel_coleman_cube_v4.tex` — Public LaTeX source for `v4`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v2/lean), Apache License 2.0).
- Earlier releases: tags [`v2`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v2), [`v3`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v3).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 12 of 17 checked statements are proved unconditionally (the non-vacuity witness for abstract Rosati orders, Lemmas 2.1, 2.2, and 2.3, Lemma 3.1, Proposition 3.2, Lemmas 4.1, 4.2, and 4.3, the two-sided polynomial comparison and finiteness of polarization classes in Theorem 1.3 for abstract Rosati orders, the integer-matrix mod-3 rigidity step of Lemma 5.3, and the orthogonal trace splitting of Section 6), and 5 (Lemma 5.1, Corollary 5.2, parts (1)–(3) of Lemma 5.3, Proposition 5.4, and Theorem 1.2) are proved from weak Bombieri–Lang (Conjecture 1.1), cited uniformity, Siegel-moduli, Zarhin-trick, and ring-finiteness theorems from Abramovich and Voloch, 1996, Abramovich, 1997, Bresciani, 2022, Brunebarbe, 2020, Zarhin, 2023, and Orr, Skorobogatov, and Zarhin, 2021, and an uninstantiated abstract arithmetic-geometry interface encoding number fields, algebraic and abelian varieties, endomorphism rings, Weil pairings, Siegel moduli spaces, and Galois actions, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The geometric dictionary between principal polarizations of an actual abelian variety cube and matrix polarizations on an abstract Rosati order, the dimension-only consequence of Theorem 1.3, and any construction of algebraic varieties, abelian varieties, Weil pairings, or Siegel moduli spaces are not formalized as stated.

## Rights

- **Manuscript and LaTeX source (`paper/` and `tex/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/` and `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/blob/main/timestamps/v3/SHA256SUMS.txt) (35 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 15:40:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980949** (`2026-12-20 16:01:03 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/blob/main/timestamps/v4/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 22:40:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981359** (`2026-12-23 23:27:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
