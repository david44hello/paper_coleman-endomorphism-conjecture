# Comparing the Lean statements

The challenge states all 17 mapped declarations of `ColemanCube.Paper.Statements` relative to the three shared definition files imported at `comparator/Challenge.lean` (`ColemanCube/Defs/RosatiOrder.lean`, `SuccessiveMinima.lean`, and `ArithmeticGeom.lean`). Each challenge theorem has an open proof; the solution in `lean/` supplies the proofs. The comparison permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository.

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp -R comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$comparison_dir/"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json --paranoid
```

To run with a standalone external `nanoda` binary (such as `nanoda 0.4.32`) instead of the bundled binary, add an `"external_kernels": { "nanoda": ["<path-to-nanoda-binary>"] }` field to `comparator.json` with `enable_nanoda` omitted or `false`.

Lake compares the declarations and checks the solution. A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
