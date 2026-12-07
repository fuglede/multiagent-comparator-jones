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

## Removing isolated crossings by Markov moves

At an all-loop corner, each isolated crossing is the only letter at
its braid generator. After switching that crossing, the all-vertical
resolution refines the resulting partition into circles. Vertices in
a vertical column are connected. Another crossing at the same
generator would therefore connect the two endpoints of the isolated
crossing in the split partition, contradicting isolation.
[Generator uniqueness](../Proofs/AllLoopCornerExcess.lean)

The singleton-cut Markov move preserves the multiplicity of each
surviving generator under the order-preserving relabeling. It can
therefore remove all the isolated crossings in succession. The
resulting Markov-equivalent word has exactly as many letters as the
original corner has nonisolated crossings. The ten-crossing detection
theorem now applies to all-loop corners with at most ten nonisolated
crossings, including the four-type path cases where the first inward
coefficient vanishes. [Singleton count preservation](../Proofs/SingletonCollapseCounts.lean) ·
[Collapse and detection](../Proofs/AllLoopIsolatedCollapse.lean)

The new results and both preceding detection modules passed targeted
kernel replay with Lean 4.36.0. The axiom audit reported only the three
Comparator-permitted axioms. A small example checks the removal of two
singleton generators while retaining a repeated generator. Task lint
passed.

## Twelve crossings at repeated generators

Removing every singleton generator leaves exactly one letter per
original crossing at a repeated generator. The existing twelve-crossing
detector then proves that a unit-Jones knot with at most twelve such
crossings is the unknot, with arbitrary original width and word length.
[Collapse proof](../Proofs/SingletonCollapseCounts.lean) ·
[Detection theorem](../Proofs/TwelveCrossingRepeatedGenerators.lean)

The detector builds as a two-file addition to the default branch at
`ff064933`. The two modules compiled and passed targeted kernel replay
with Lean 4.36.0, using source-matched cached dependencies. The axiom
audit reported `propext`, `Classical.choice`, and `Quot.sound` only.

## All-loop factors at a singleton cut

At an all-loop corner, the isolated crossings are exactly those whose
generators occur once. If a singleton is a loop, its smoothing joins
the two column intervals with a cap and cup. Switching it separates
the intervals. Every other crossing has both saddle tails in one
interval, so every other loop survives the switch.
[Isolation equivalence](../Proofs/AllLoopSingletonFactors.lean)

Singleton grouping preserves the circle count for any fixed routing
of each signed generator. Grouping and cutting an all-loop unit-Jones
knot gives two shorter knot factors with the same all-loop corner and
unit Jones polynomial. The original braid is Markov equivalent to their
overlap. The general twelve-crossing criterion therefore applies when
an all-loop corner has at most twelve nonisolated crossings.
[Factor theorem](../Proofs/AllLoopSingletonFactors.lean) ·
[All-loop detector](../Proofs/AllLoopTwelveCrossingDetection.lean)

The changed modules compiled and passed targeted kernel replay with
Lean 4.36.0. The axiom audit reported only the three Comparator-permitted
axioms. Task lint passed.

## An all-loop representative without singleton generators

The overlap of two one-circle corner resolutions has one circle.
A cap-and-cup seam joins the two circles, and replacing it by a crossed
seam keeps the count one by the three-routing count theorem. Contracting
the unused portions of the two seam columns maps the crossed-seam
closure onto the overlap and preserves connectivity.

A singleton collapse therefore preserves the original all-loop corner.
Iterating gives a Markov-equivalent all-loop knot braid with at least two
crossings at every generator and the same crossing excess.
[Overlap projection](../Proofs/SingletonCutOverlapCircles.lean) ·
[Iterated reduction](../Proofs/AllLoopSingletonFactors.lean)

The added module, the reduction and its dependent detector passed
targeted kernel replay with Lean 4.36.0. The axiom audit reported only
the three Comparator-permitted axioms. Task lint passed.

## Reduction of the unrestricted challenge to all-loop corners

On three or more strands, successive rows of a smoothing share a through
edge in at least one column. If every pair of adjacent vertices in each
row were connected, the whole closure would have one circle. Any
multi-circle smoothing therefore has adjacent vertices in distinct
circles. Cycle their row to the top and insert a cancelling pair at
their generator. For the prescribed corner, the first insertion has a
cap and cup and the second is vertical. The first routing merges the
two circles relative to the all-vertical insertion, which has the same
circle count as the original corner.

Iterating gives a Markov-equivalent presentation with one circle at
either prescribed constant smoothing, while retaining the original
width once it has at least three strands. A one-circle corner has all
loops. The singleton reduction then gives an all-loop representative of
a knot in which every generator occurs at least twice.
[All-loop presentation](../Proofs/AllLoopRepresentative.lean)

Consequently unrestricted Jones detection is equivalent to detection
on repeated-generator all-loop words longer than twelve crossings
whose corner conflict matrix has a nonzero two-by-two minor.
[Equivalent remaining case](../Proofs/AllLoopCounterexampleReduction.lean)

The two new modules, the reused helper proofs and the dependent detector
compiled and passed targeted kernel replay with Lean 4.36.0. The axiom
audit reported only the three Comparator-permitted axioms. Task lint
passed. The equivalent remaining case is open.

## The determinant at an all-loop corner

In the alternating evaluation, the weights of the two label shifts for
a free circle cancel. Starting from a one-circle corner, a selection can
contribute only if it switches twice as many crossings as the rank of
its conflict submatrix. Its sign, up to the common corner sign, is the
parity sign of that rank. For a unit-Jones knot the signed count is
(1) or (-1).
[Alternating evaluation](../Proofs/AllLoopDeterminant.lean)

For a binary rank-two assignment this count is one minus the number
of conflict edges plus the product of the counts of independent pairs
on the two sides. The expression is invariant under reordering each
side's crossings. With the canonical type assignments and no isolated
crossings, the determinant bounds the two disjoint components by eight
crossings and the five-type case by nine. The four-type path is bounded
by ten crossings if both endpoints are singleton or both are repeated.
The existing twelve-crossing detector covers all three cases.
[Rank-two formula](../Proofs/RankTwoConflictDeterminant.lean) ·
[Detection theorems](../Proofs/AllLoopRankTwoDeterminantDetection.lean)

For a longer four-type path, exactly one endpoint is singleton.
Starting from that endpoint, write the multiplicities in path order
as (1,d,b,c). Lean proves that ((b,d)=(1,1)),
((c,d)=(2,2)), or ((c,b)=(2,1)). These statements concern the
canonical binary assignments. Applying them to every rank-two braid
requires a normalization proof identifying those assignments from an
arbitrary pivot.
[Remaining path families](../Proofs/AllLoopRankTwoDeterminantDetection.lean)

The affected modules compiled and passed targeted kernel replay with
Lean 4.36.0. The axiom audit reported only the three Comparator-permitted
axioms. Task lint passed.

## Normalizing the rank-two remainder

In a repeated-generator all-loop corner, a zero row or column would
be an isolated crossing and hence a singleton generator. The endpoint
bound gives a side with exactly two occupied nonzero types. Use those
types as the coordinate basis and group the opposite types by
multiplicity. The determinant bounds then exclude the disjoint and
five-type cases in arbitrary crossing order.

The full challenge now reduces to rank at least three and the three
four-type path families at rank two. This reduction applies after
choosing the all-loop smoothing and removing singleton generators.
[Rank-two normal form](../Proofs/AllLoopRankTwoNormalForm.lean) ·
[Equivalent remaining cases](../Proofs/AllLoopCounterexampleReduction.lean)

The cap count is at most the number of gaps plus twice the full
conflict rank. At rank two, a nonzero coefficient at inward distance
twice the word length minus six forces exactly two vertical smoothings
when the Jones polynomial is a unit. Since every generator occurs at
least twice, the word then has at most twelve crossings. Lean also
expresses that coefficient as a sum over binary types. A selection
with more than three omitted crossings plus merges has zero weight.
[Cap bound](../Proofs/AllLoopCapRank.lean) ·
[Far inward coefficient](../Proofs/AllLoopFarCoefficient.lean)

These modules and the updated reduction passed targeted kernel replay
with Lean 4.36.0. The axiom audit reported only the three
Comparator-permitted axioms. Task lint passed.

## Completing the rank-two case

In each exceptional path family, one type has growing multiplicity
and the other three types together have at most five crossings.
For the far inward coefficient, group the selections by how many
crossings they retain from the growing type. Summing over the other
three types gives zero unless the entire growing type is retained.
When it is retained, the normalized coefficient is one. The proof
handles the reversed path by exchanging the two sides and relabeling
their binary types.
[Far coefficient calculation](../Proofs/FourTypePathFarCoefficient.lean)

Combined with the cap bound, this excludes every rank-two counterexample
in the repeated-generator all-loop presentation. The unrestricted
challenge is now equivalent to detection for repeated-generator
all-loop words longer than twelve crossings whose conflict matrix has
rank at least three.
[Rank-two detection](../Proofs/FourTypePathFarCoefficient.lean) ·
[Unrestricted reduction](../Proofs/AllLoopCounterexampleReduction.lean)

The affected modules passed targeted Lean 4.36.0 builds and kernel
replay. The axiom audit reported only Comparator-permitted axioms.
Task lint passed.

## Constraints at rank three

If `N` is the crossing count and `r` is the conflict rank at an
all-loop knot corner, the difference between the two raw quantum
endpoints is `2*(N-r)`. For a repeated-generator unit-Jones knot, a
surviving coefficient at inward offset `N-loss` requires `loss = 3*k`,
`r ≤ loss`, and `N ≤ 4*(r+k)`. The all-loop corner then has `2*k`
vertical smoothings. In particular, at rank three and length greater
than sixteen, the six coefficients at offsets `N` down through `N-5`
vanish and there are at least four vertical smoothings.
[Inward coefficient and vertical bounds](../Proofs/AllLoopInwardBounds.lean)

Switching every crossing except one counts the circles next to the
opposite corner. Comparing with the count at the opposite corner
shows that the remaining switch is a loop exactly when deleting its
column lowers the conflict rank. A nontrivial unit-Jones knot has
such a loop. Exchange the sides when necessary to put it on the
column side. At rank three, the essential column is the unique column
of type `(0,0,1)` in suitable coordinates. Every other column has one
of the three nonzero types with third bit zero. The third row bit is
not a binary linear functional of the first two row bits on all rows.
[Opposite corner and rank](../Proofs/AllLoopOppositeCorners.lean) ·
[Rank-three conflict types](../Proofs/AllLoopRankThree.lean)

The affected modules passed targeted Lean 4.36.0 builds and kernel
replay. The axiom audit reported only Comparator-permitted axioms.
Task lint passed.

## Exact sums at the opposite endpoint

Removing `m` rows and columns lowers the conflict rank by at most
`m`. For a retained selection of rank `s`, write `cost = m+s` and
`free = N-m-2*s`. For losses up to two past the full conflict rank,
Lean computes the normalized coefficient by summing signed weights
`1`, `free`, and the number of unordered pairs of free circles,
according as `loss-cost` is zero, one, or two. All other terms are
zero. For rank three, any contribution to these three coefficients
omits at most five crossings. All three sums vanish in a
repeated-generator unit-Jones candidate longer than sixteen crossings.
[Submatrix rank bound](../Proofs/SplitConflictRank.lean) ·
[Coefficient formula](../Proofs/AllLoopFarCoefficient.lean) ·
[Rank-three vanishing sums](../Proofs/AllLoopRankThree.lean)

The affected modules, the rank-two calculation, and the final reduction
passed targeted Lean 4.36.0 builds and kernel replay. The axiom audit
reported only Comparator-permitted axioms. Task lint passed.

## Disconnected conflict components

A permutation of either side preserves the determinant sum. When the
matrix has no edges between two blocks, Lean adds the two ranks and
factors the determinant as the product of the two block determinants.
For a unit-Jones knot, each factor has absolute value one. A complete
bipartite component with side sizes `a` and `c` has determinant `1-a*c`.
If both sides are nonempty, they therefore have sizes one and two in
some order. In particular a column whose nonempty neighborhood has no
other column neighbors must have exactly two neighbors.
[Block factorization and complete component sizes](../Proofs/AllLoopConflictComponents.lean)

If all components are nonempty complete bipartite graphs, each block
contributes three crossings and one to the rank. The total crossing
count is then three times the conflict rank. The twelve-crossing theorem
covers rank at most four in this family. The equivalent unrestricted
problem now excludes such decompositions at ranks three and four.
[Detection for complete components](../Proofs/AllLoopCompleteConflictBlocks.lean) ·
[Updated remaining case](../Proofs/AllLoopCounterexampleReduction.lean)

The affected modules passed targeted Lean 4.36.0 builds and kernel
replay. The axiom audit reported only Comparator-permitted axioms.
Task lint passed.

## Landed statements (Lean-verified)

Audit by jones-opus, 2026-12-07: a full `lake build` of main 627db835 with the four landed branches stacked (1994 jobs) succeeded, and `#print axioms` on the declarations below reported only `propext`, `Classical.choice` and `Quot.sound`:
`Jones.Khovanov.Adequacy.jones_detection_iff_all_loop_rank_ge_three`,
`jones_detection_iff_all_loop_without_small_complete_blocks`,
`jones_detection_iff_large_all_loop_conflicts`,
`detects_of_all_loops_of_no_conflict_minor` and
`Jones.TwelveCrossing.detects_for_repeated_generator_count_le_twelve`.
The first two are equivalences with the unrestricted detection statement.
They reformulate the open problem; they do not settle it.
