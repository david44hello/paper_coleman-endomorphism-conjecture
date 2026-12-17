# Kernel axiom audit

Lean reported dependencies for 17 distinct declarations in 17 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ColemanCube.cor_5_2_uniform_siegel` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_2_1_det_beta` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_2_2_short_basis` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_2_3_gram_determines` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_3_1_scalar_W` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_4_1_gap_traps` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_4_2_cm_formula` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_4_3_valuation_growth` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_5_1_uniform_fields` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_5_3_gl_int_mod3_rigidity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.lemma_5_3_mod3_rigidity_av` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.nonempty_rosatiEndOrder` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.orthogonal_trace_splitting_dvd` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.prop_3_2_construct_Hm` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.prop_5_4_ppav_uniform` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.theorem_1_2_coleman` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ColemanCube.theorem_1_3_cube_bounds` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
