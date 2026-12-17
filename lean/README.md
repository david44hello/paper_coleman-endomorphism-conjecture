# Lean 4 Formalization: Principal Polarizations on a Cube and Coleman's Conjecture

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_coleman-endomorphism-conjecture).

This Lean 4 formalization proves all 17 mapped results of the paper:
- **Unconditional (three standard Lean axioms alone):** Theorem 1.3 (`theorem_1_3_cube_bounds`, two-sided polynomial bounds between the trace discriminant and principal polarizations on `A^3` for any Rosati-equipped endomorphism order `RosatiEndOrder g` with `g >= 1`, together with finiteness of `PolClass O`), Lemmas 2.1–2.3, Lemma 3.1, Proposition 3.2 (including `p`-adic square roots in `Z_p tensor E` for the product genus), Lemmas 4.1–4.3, the `GL_m(Z)` mod-3 rigidity core of Lemma 5.3, the orthogonal trace splitting lemma of Section 6, and a non-vacuity witness (`E = Z`) for every `g >= 1`.
- **Conditional on explicit named hypotheses (zero custom axioms):** Theorem 1.2 (`theorem_1_2_coleman`), Lemma 5.1, Corollary 5.2, Lemma 5.3(1)–(3), and Proposition 5.4, taking Conjecture 1.1 (Weak Bombieri–Lang over number fields), four named literature inputs from six refereed works (`[AV96, Abr97, Bre22]`, `[Bru20]`, `[Zar23]`, `[OSZ21]`), and the abstract arithmetic-geometry interface (`ArithmeticGeomContext`) as explicit `Prop`/structure hypotheses while proving the Sections 5–6 deductions in Lean.

For full details of what is proved, what is taken as explicit hypothesis, route differences, and how the release was checked, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install Lean 4 via `elan` (the toolchain is pinned in `lean-toolchain`), then run from `lean/`:

```sh
./scripts/check.sh
```

A successful run ends with:

```text
PASS Source scan and claim-map format.
Audited 17 distinct declarations across 17 mapped rows (0 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
