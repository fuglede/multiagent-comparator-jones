# Weighted Euler balance and oriented Bar–Natan pairs

Write \(s\) for the canonical survivor's quantum degree. The survivor
has homological degree zero. The ordinary degree pairing and the unit
Jones Euler identity imply that, for every integer-valued quantum
weight \(w\), the paired signed sum equals \(w(0)-w(s)\). Representing
the basis as Laurent terms lets `weightedSum_congr` transfer the
coefficient identity to the weighted sum.

For \(w(q)=1_{q\le c}\), the signed sum counts the pairs crossing the
cutoff \(c\). For \(w(q)=q\), it expresses the survivor as the sum of
the quantum increases weighted by source homological sign. At rank
five and level zero the two cutoff contributions cancel everywhere.
Their intervals must agree, and their source parities are opposite.

Orient even-source pairs upward in quantum degree and odd-source pairs
downward. Weighting by the indicator of the degrees reachable from
zero yields a directed path to \(s\). At \(s=0\), weighting by the
degrees reachable from the end of any edge gives a return path to its
start. Uniform parity would orient every edge in the same quantum
direction, so a return path rules out such an edge. In that case the
ordinary basis has only the survivor.

The port depends on `Proofs.BarNatanDegreePairing` and
`Proofs.LaurentAtOne`. The three new modules compiled with the pinned
Lean 4.36.0 toolchain using the existing main-branch dependencies.
Each passed `leanchecker` separately. The public balance, cutoff,
moment, rank-five, and path results depend only on `propext`,
`Classical.choice`, and `Quot.sound`.
