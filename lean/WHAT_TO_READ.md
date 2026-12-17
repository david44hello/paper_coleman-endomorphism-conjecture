# Reading Guide — ColemanCube

Start with [ColemanCube/Paper/Statements.lean](ColemanCube/Paper/Statements.lean),
which states all 17 paper declarations (Theorems 1.2 and 1.3, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.2, Lemmas 4.1–4.3, Lemmas 5.1 and 5.3, Corollary 5.2,
Proposition 5.4, the orthogonal trace splitting divisibility lemma of Section 6,
and the non-emptiness witness `nonempty_rosatiEndOrder`).

Every declaration uses only Lean's three standard kernel axioms (`propext`,
`Classical.choice`, `Quot.sound`); zero custom `axiom` declarations appear.
See [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the theorem-by-theorem mapping and
[AUDIT_NOTES.md](AUDIT_NOTES.md) for the explicit hypothesis ledger and
route differences.

## Definitions and Explicit Hypotheses

- [ColemanCube/Defs/RosatiOrder.lean](ColemanCube/Defs/RosatiOrder.lean):
  `RosatiEndOrder g` (a finite-rank free `ℤ`-order `E` of rank `r` with
  positive-definite Rosati involution `†` and ordinary integer homology trace
  `tr`), its trace discriminant `δ(E)`, cube matrices `Mat_3(E)`, principal
  polarizations `PrincipalPolarization O`, polarization equivalence
  `PolEquiv O`, quotient `PolClass O`, the product-genus count
  `U = productGenusCount O`, and the upper-bound constant
  `C_0 = 2^{b^2} δ^{3/2}` (`b = 3 r`).
- [ColemanCube/Defs/SuccessiveMinima.lean](ColemanCube/Defs/SuccessiveMinima.lean):
  the successive minima `succMin` and `bVal`, the short rational subspace
  `S_i = shortSubspace O i` and saturated sublattice `O_i = shortLattice O i`,
  the shear/rescaling matrices `matJ`, `matV`, `matDm`, `matTm`, the scaled
  intersection lattice `scaledLambda`, the relative covolume `relCovolume`,
  and the congruence subgroup `R_m = congSubgroupRm O i z m`.
- [ColemanCube/Defs/ArithmeticGeom.lean](ColemanCube/Defs/ArithmeticGeom.lean):
  the abstract arithmetic-geometry interface (`ArithmeticGeomContext`),
  Conjecture 1.1 (`WeakBombieriLang`), and four named literature inputs from
  six refereed published works (`CitedUniformityInput` for `[AV96, Abr97, Bre22]`,
  `CitedBrunebarbe` for `[Bru20]`, `CitedZarhinTrick` for `[Zar23]`, and
  `CitedOSZRingFiniteness` for `[OSZ21]`).

### Scope of `ArithmeticGeomContext`
Because Mathlib does not construct abelian varieties, duals, Weil pairings,
Siegel moduli spaces, or resolution of singularities, the five arithmetic-geometry
declarations (Lemma 5.1, Corollary 5.2, Lemma 5.3(1)–(3), Proposition 5.4, and
Theorem 1.2) are parametrized over `ArithmeticGeomContext`. Its fields record
standard functorial properties of number fields, varieties, abelian varieties,
`N`-torsion, Weil pairings, fine Siegel moduli at level `N ≥ 3`, Galois actions,
the smooth-model and singular-locus reduction implications used by cases in
Lemma 5.1, and the Zarhin product and non-unital corner / trace-compatibility
data (`zarhinProduct`, `zarhinCorner`) used in Theorem 1.2. The 12 algebraic
and geometry-of-numbers declarations — including Theorem 1.3, Lemma 5.3's
`GL_m(ℤ)` mod-3 rigidity core, and the Section 6 orthogonal trace splitting
divisibility lemma — do not depend on `ArithmeticGeomContext` or any cited
hypothesis.

## Proof Modules

### Section 2 — Upper bound on principal polarizations
- [ColemanCube/Proofs/Section2HKZ.lean](ColemanCube/Proofs/Section2HKZ.lean):
  Schur-complement Cholesky induction on positive-definite real matrices,
  unimodular completion of shortest primitive integer vectors, and existence of
  an HKZ-reduced unimodular representative.
- [ColemanCube/Proofs/Section2Upper.lean](ColemanCube/Proofs/Section2Upper.lean):
  proves `nonempty_rosatiEndOrder`, Lemmas 2.1–2.3, and the upper half of
  Theorem 1.3 (`Finite (PolClass O)`, `U ≤ π_F(A^3)`, and
  `π_F(A^3) ≤ (1 + 2 C_0^2)^{r b (b + 1) / 2}`). Instead of Euclidean ball
  volumes, the count reduces `E` modulo `1 + 2 C_0^2`, yielding the exact
  polynomial upper bound without measure theory.

### Section 3 — Constructing polarizations in the product genus
- [ColemanCube/Proofs/Section3ScalarW.lean](ColemanCube/Proofs/Section3ScalarW.lean):
  proves Lemma 3.1 (for every odd `m > 1`, existence of `W ∈ SL_3(ℤ)` and
  `B, u` coprime to `m` with `Wᵀ W ≡ J(B, u) (mod m^3)`) and the pure
  `GL_m(ℤ)` mod-3 rigidity core (`lemma_5_3_gl_int_mod3_rigidity`).
- [ColemanCube/Proofs/Section3ConstructHm.lean](ColemanCube/Proofs/Section3ConstructHm.lean):
  proves Proposition 3.2: for every odd `m ≥ 1` (`T_m = W V d_m` for odd
  `m > 1`, and `T_1 = I` separately for `m = 1`), `H_m = T_m* T_m` is a
  principal polarization in the product genus with `m T_m, m T_m⁻¹ ∈ Mat_3(E)`
  and `H_m - Wᵀ W ∈ m Mat_3(E)`. Invertibility uses an explicit integral inverse
  via the inverse scalar form modulo `m^3`, and the `l`-adic local square roots
  for odd primes `l | m` use the convergent `l`-adic power series for
  `(I + l M)^{1/2}` and its inverse.

### Section 4 — Distinguishing polarization classes by relative covolumes
- [ColemanCube/Proofs/Section4Index.lean](ColemanCube/Proofs/Section4Index.lean):
  proves Lemma 4.2 (`c_m = [O_i^2 : R_m] / m^i`, using unimodular `W ∈ SL_3(ℤ)`
  invariance of the lattice index and splitting by projection onto the first
  two coordinates, with `m = 1` handled directly) and Lemma 4.3 (strict `p`-adic
  valuation growth `v_p(c(p^e)) < v_p(c(p^{e+1}))` for every odd prime `p`,
  coprime multiplicativity `c(m n) = c(m) c(n)`, and injectivity on odd
  integers).
- [ColemanCube/Proofs/Section4Gap.lean](ColemanCube/Proofs/Section4Gap.lean):
  proves Lemma 4.1 (under a gap `b_{i+1} > (4 U^2 - 1) b_i`, equivalence of
  `H_m` and `H_n` for distinct odd `m, n ≤ 2 U + 1` traps the rational
  isometry inside `S_i^3`, preserving `relCovolume` and forcing `c_m = c_n`)
  and assembles the lower half of Theorem 1.3
  (`δ ≤ (2 g)^r (4 U^2 - 1)^{r (r - 1)}`).

### Sections 5–6 — Moduli finiteness and removal of principal polarization
- [ColemanCube/Proofs/Section5Moduli.lean](ColemanCube/Proofs/Section5Moduli.lean):
  proves Lemma 5.1 (uniformity at exact relative degree `[L : k] = e`, applying
  the smooth-model and singular-locus reduction fields of `ArithmeticGeomContext`
  by cases), Corollary 5.2 (uniform finiteness on fine Siegel moduli spaces
  `A_h(N)` over extensions of bounded degree `[L : ℚ] ≤ d_0`), Lemma 5.3
  (mod-3 rigidity for abelian varieties), and Proposition 5.4 (uniform
  trace-discriminant bound for principally polarized abelian varieties via
  `3`-adic lifting, Weil pairing adjoint transport, mod-3 Galois descent, and
  Theorem 1.3).
- [ColemanCube/Proofs/Section6Removal.lean](ColemanCube/Proofs/Section6Removal.lean):
  proves the orthogonal trace splitting divisibility lemma (`δ(A) ∣ δ(R)` and
  `δ(A) ≤ δ(R)` via a non-unital corner embedding) and Theorem 1.2 (Coleman's
  endomorphism conjecture in every dimension and base-field degree under weak
  Bombieri–Lang).

## How to Verify

From `lean/`:
1. Run `./scripts/check.sh` to verify `FROZEN_STATEMENTS_SHA256SUMS`, scan all
   Lean sources for prohibited constructs, build `ColemanCube` with
   `lake --no-cache build`, and verify that [AUDIT.md](AUDIT.md) matches
   `#print axioms` for all 17 declarations in [CLAIM_MAP.tsv](CLAIM_MAP.tsv).
2. Run `lake env lean PrintAxioms.lean` to inspect the elaborated type and
   kernel axiom list of every mapped declaration directly.
3. Run `./scripts/kernel_replay.sh` to replay every `ColemanCube` `.olean`
   with `leanchecker` and check the full `leanexport` closure across the
   independent external kernels (`leanchecker --from-export`,
   `leanchecker-paranoid --from-export`, `lean4lean`, `nanoda`, `con-leche`,
   `con-ron`).
4. Follow [../comparator/README.md](../comparator/README.md) to run
   `lake --no-cache comparator --config=comparator.json --paranoid` against
   the open-proof statements in [../comparator/Challenge.lean](../comparator/Challenge.lean).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
