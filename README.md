# Weak Bombieri–Lang Implies Coleman's Endomorphism Conjecture in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 12, 2026; This version: December 17, 2026; 19 pages, 4 figures)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25142581](https://doi.org/10.5281/zenodo.25142581) | [Hexagon 2612.01578](https://hexagonmath.org/2612.01578)  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v2/lean

## Abstract

We prove that the weak Bombieri–Lang conjecture over number fields implies Coleman's endomorphism conjecture in every dimension: for abelian varieties of bounded dimension over number fields of bounded degree, only finitely many isomorphism classes of integral endomorphism rings occur, both over the ground field and over an algebraic closure. The main unconditional input is a two-sided polynomial comparison in fixed dimension between the endomorphism trace discriminant of a principally polarized abelian variety over a subfield of the complex numbers and the number of inequivalent principal polarizations on its cube. The lower bound already holds within the local isometry genus of the product polarization, without mass formulas, and compatible level structures place all resulting classes on a fixed Siegel moduli space over a common extension of bounded degree. The comparison, in its algebraic matrix form, and the deduction of Coleman's conjecture from explicitly stated inputs are verified in Lean.

## What is in this repository (`v2`)

- `paper/goel_coleman_cube_v2.pdf` — Frozen manuscript PDF (`v2`, 19 pages, 4 figures; MD5 `57968ad06583e5ff7141b4fa66697942`).
- `tex/goel_coleman_cube_v2.tex` — Public LaTeX source (`v2`; MD5 `f68da0d830c594930eb79125f8ba54d9`).
- `lean/` — Verified Lean 4 formalization companion (`ColemanCube`; zero custom axioms; checked with `lake comparator` in paranoid mode, including `nanoda`). Start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md).
- `comparator/` — Independent `lake comparator` challenge harness.
- `SHA256SUMS` — SHA-256 manifest for all tracked repository files.

The initial `v1.01` release remains preserved at tag [`v1.01`](https://github.com/david44hello/paper_coleman-endomorphism-conjecture/tree/v1.01).

## Rights

- **Manuscript and LaTeX source (`paper/` and `tex/`):** Copyright © Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization and comparator harness (`lean/` and `comparator/`):** Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
