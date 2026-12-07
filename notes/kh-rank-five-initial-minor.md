# The first two pivots at ordinary reduced rank five

[KhovanovMinimumPivot.lean](../Proofs/KhovanovMinimumPivot.lean)
scans the actual coefficient matrix for a nonzero entry of minimum
quantum increase. The degree-one condition excludes diagonal
entries. The empty case therefore detects a zero differential.

[KhovanovRankFivePivots.lean](../Proofs/KhovanovRankFivePivots.lean)
uses the selected pivot, then the selected pivot of the reduced
matrix. Their removal leaves one basis coordinate. The verified
comparison maps preserve the filtration of the canonical class, so
the surviving quantum degree is its filtration level. The second
selected coefficient is the two-by-two determinant using the first
pivot as the leading entry, because that entry equals one over F₂.

[BarNatanRankFiveMinor.lean](../Proofs/BarNatanRankFiveMinor.lean)
uses the exact signed Euler coefficients. At canonical level zero
the survivor accounts for the unit Jones polynomial. If the two
pairs had different lower endpoints, the smaller one would
contribute alone. If they had different upper endpoints, the larger
one would contribute alone. Thus both pairs use the same quantum
interval, and the nonzero minor lies between the same two levels
at minimum quantum increase. Distinct selected intervals give a
nontriviality certificate via the verified unknot level.

## Checks

Built the rank-five theorem with the pinned Lean toolchain. Replayed
the pivot selector, rank-five reduction, and braid theorem with
Lean's kernel checker and inspected their axioms. Nix was unavailable,
so the task commands used `scripts/tasks` directly.
