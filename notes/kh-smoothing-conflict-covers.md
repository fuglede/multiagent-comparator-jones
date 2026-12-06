# Jones detection at an all-loop corner with no nonzero conflict minor

[Detection theorem](../Proofs/AllLoopRankOneDetection.lean) ·
[Crossing-excess reduction](../Proofs/AllLoopCornerExcess.lean)

Suppose a knot braid has a constant resolution in which every crossing
is a loop. The absence of a nonzero two-by-two binary conflict minor
means that the conflict graph is a complete bipartite graph on its
nonisolated vertices. If all vertices are isolated, the opposite
corner is adequate and the existing adequate-corner theorem detects
the unknot. [Conflict criterion](../Proofs/CornerLoopMergePattern.lean) ·
[Opposite adequacy](../Proofs/IsolatedLoopPersistence.lean)

For a nonempty core, each isolated crossing can be summed out of the
reduced Euler coefficient by changing the sign and shifting the quantum
argument by two. The shifted endpoint, the next coefficient, and an
inward coefficient show that the nonisolated sides have sizes one and
two. The unit coefficient occurs at quantum degree zero, which then
forces exactly two crossings to have vertical smoothings at the chosen
corner. [Factorization](../Proofs/IsolatedLoopEuler.lean) ·
[Complete core](../Proofs/IsolatedCompleteLoopCorner.lean)

Switching the caps and cups reaches the all-vertical resolution. Its
circle count is the number of strands. The cap selection has at most
one merge, so the number of cap-and-cup smoothings exceeds the number
of braid gaps by at most two. Together with the two vertical smoothings,
this gives crossing excess at most four. The four-excess detection
theorem on main gives the Markov conclusion for the original braid
with all of its isolated crossings present.
[Four-excess detection](../Proofs/FourExcessDetection.lean)

Consequently every all-loop corner of a unit-Jones counterexample
would contain a four-crossing witness to at least two merges.

The new proof and the composed four-excess theorem compiled and passed
targeted kernel replay with Lean 4.36.0. The axiom audit reported
`propext`, `Classical.choice`, and `Quot.sound` only. The build reused
the previously checked seven-crossing certificate after its unchanged
source reached the fifteen-second build cap. Task lint passed.

## Short four-type paths

For a rank-two all-loop corner whose nonisolated types form a path on
four vertices, the shifted endpoint vanishes. The first inward
coefficient, up to the common sign, is the number of singleton endpoint
types minus one. When this coefficient survives, a unit-Jones knot
with at most seven nonisolated crossings has crossing excess at most
six. The case with one crossing of every type always has a surviving
coefficient. The existing six-excess theorem gives a Markov conclusion
in both cases. [First inward coefficient](../Proofs/SplitConflictRankTwoSecond.lean) ·
[Detection theorems](../Proofs/AllLoopRankTwoDetection.lean)

Both detection modules and the new path deductions compiled and passed
targeted kernel replay with Lean 4.36.0. The axiom audit reported only
the three Comparator-permitted axioms. The build reused the existing
bounded-search certificates from source-matched caches. Task lint passed.
