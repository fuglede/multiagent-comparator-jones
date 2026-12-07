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

<!-- Part II is the note from research/kh-smoothing-conflict-covers. Main's Part I (above) was written for kh-all-loop-rank-one-detection under the same file name; both are kept. -->

## Part II: signed conflict covers in arbitrary smoothings

An initial smoothing need not be constant. Each eligible crossing that
would split a circle has a side determined by its saddle band. Lean shows
that switching a list of distinct loops on one side increases the circle
count by the length of the list. Pairwise compatibility is symmetric for
distinct loops. On a selection from the two sides, independence therefore
reduces to compatibility of all cross-side pairs.

For a fixed selection on the left, the right choices are subsets of the
loops compatible with that selection. Their signed sum vanishes whenever
this list is nonempty. The surviving left choices cover every eligible
right loop by conflict. Either side can serve as the left side, which also
shows that one eligible isolated loop forces the signed sum to vanish.

This gives a formula for the independent part of the near-endpoint state
sum after a nonloop switch. Each term in that part can be evaluated using
the conflict graph in the resulting smoothing. The theorem applies to any
list of eligible crossings. [Signed cover theorem](../Proofs/SmoothingConflictCovers.lean)

At the second raw degree, every term that chooses an original nonloop
uses the only permitted merge on its first such crossing. Lean rewrites
the remaining switches as a signed cover sum in that smoothing. The
other contribution uses only the original loops. If every possible
first merge leaves an eligible isolated loop, the entire contribution
from choices of nonloops vanishes. [Second coefficient formula](../Proofs/CornerSecondNonloopCovers.lean)

The new modules compiled with Lean 4.36.0 against the combined
corner-conflict and four-switch sources. Independent kernel replay and
the axiom audit passed for the same-side, signed-cover, isolated-loop,
and second coefficient theorems. They use only Comparator-permitted
axioms.

### Detection at a complete all-loop corner

Suppose one raw corner of a knot consists entirely of loop crossings.
Assume the two sides are occupied and every crossing on one side
conflicts with every crossing on the other. The knot condition gives
one circle at this corner. A selection from both sides makes exactly
one merge, so the opposite corner has one fewer circle than the word
has crossings. A crossing is a loop at the opposite corner exactly
when it is the only crossing on its original side.

The endpoint coefficient is nonzero and the second coefficient is the
corner sign times one minus the number of singleton sides. A unit
Jones polynomial forces the endpoint to degree zero and exactly one
side to be a singleton. For four or more crossings, the coefficient
one degree step in from the opposite endpoint is nonzero. Lean reduces
the sum there to the two largest selections from the nonsingleton side.
The terms for one omitted crossing cancel, and the full selection
contributes a sign. This forces a three-crossing word. The knot parity
and generator coverage then give either the two-strand theorem or the
minimal crossing-count theorem. [Detection theorem](../Proofs/CompleteLoopCornerDetection.lean)

The complete-corner modules compiled and passed independent kernel
replay with Lean 4.36.0. The axiom audit found only Comparator-permitted
axioms.

### The support bound from isolated loops

Switching a set of original loop crossings refines the original circle
partition, even when those switches have conflicts. Each new row occurs
in a single split of the original smoothing, so its individual edges
connect vertices that originally lay on one circle. To track an isolated
loop, switch it first. All other selected crossings are loops in that
split smoothing, so switching them preserves the separation of the two
circles at the isolated crossing. Switching the isolated crossing last
therefore still splits. [Loop persistence](../Proofs/IsolatedLoopPersistence.lean)

Two cube states that differ at this crossing combine to a single Euler
term with the sign reversed and its quantum degree shifted inward by
two. Pairing over distinct isolated crossings moves the raw support
bound two quantum degrees inward per crossing. In the unit-Jones case,
the degree zero must lie within the resulting bound. The persistence,
state pairing, and support theorems passed independent kernel replay and
the permitted-axiom audit. [Support bound](../Proofs/IsolatedLoopEuler.lean)

If every crossing at the original corner is an isolated loop, each
crossing still splits when switched last. The opposite corner has no
loops and is adequate. The existing adequate-corner theorem gives
unknot detection in this case. This corollary also passed independent
kernel replay and the axiom audit. [Adequacy corollary](../Proofs/IsolatedLoopPersistence.lean)

### Circle counts from individual switches

Choose a side whose crossings are loops in the original smoothing. For
any subset selected on that side, the resulting circles are the common
refinement of the original circles and the circles after each selected
switch individually. A vertex is assigned the list of its representatives
in these individual partitions. Two vertices have the same list exactly
when they lie on the same circle after the first group of switches.

The remaining calculation uses the graph of selected diagonals on the
other side. Each endpoint is mapped to its common-refinement class, and
classes untouched by the diagonals contribute no joins. If the projected
graph has `v` touched vertices and `c` components, its switches account
for `v - c` merges. Thus the final circle count equals the original count
plus the number of selected crossings, minus twice `v - c`.
[Circle-count formula](../Proofs/TwoSideSwitchCount.lean)

Lean uses this count to evaluate every reduced cube Euler coefficient
for a corner with one side consisting entirely of loops. The other side
may contain nonloops. Lean also verifies that adding any subset of the
diagonals that undo same-side loop splits joins one component per
diagonal. The formulas and their dependencies passed targeted builds,
independent kernel replay, and the permitted-axiom audit.
[Euler coefficient formula](../Proofs/SingletonSplitEuler.lean)

For two loops on the chosen first side, the diagonal of one has distinct
endpoint labels in the individual split of the other precisely when
the two crossings coincide. Thus each reversed diagonal changes exactly
its own coordinate in the list of single-split circle labels. This
coordinate calculation passed independent kernel replay and the
permitted-axiom audit.

### Conflict rank at an all-loop corner

On each original circle, a split at a given crossing divides the
vertices into two parts. Its Boolean coordinate records whether a
vertex is on the part containing the first saddle tail. After
same-side splits, adding the reverse tail edges restores exactly the
original connectivity. Traversing one reverse edge changes precisely
its own Boolean coordinate.

Any Boolean test that is constant on the split circles has endpoint
differences given by a linear combination of these coordinates over
`GF(2)`. Consequently a diagonal on the other side joins distinct
components exactly when its endpoint difference is outside the XOR span
of the earlier diagonals. For original loop crossings, the endpoint
difference is their column of pairwise loop conflicts.
[Connectivity proof](../Proofs/SplitConflictParity.lean)

Lean proves that the number of merges in any selection from an all-loop
corner equals the rank of the selected bipartite conflict submatrix.
Reordering either side preserves this rank. Every reduced cube Euler
coefficient then follows by summing the weights given by the ranks and
the normalization shifts. The initial circle count is one for knot
closures in this case. All of these results passed targeted builds,
independent kernel replay, and the permitted-axiom audit.
[Rank theorem](../Proofs/SplitConflictRank.lean) · [Euler formula](../Proofs/SplitConflictRankEuler.lean)
### Complete conflict core with isolated crossings

At an all-loop corner, summing over any list of distinct isolated
crossings gives a sign and a quantum shift of two degrees per crossing.
The remaining sum uses the submatrix ranks on the retained crossings.
[Isolated loop factorization](../Proofs/IsolatedLoopEuler.lean) ·
[Rank formula with isolated crossings removed](../Proofs/IsolatedConflictRankEuler.lean)

If the retained crossings form a complete bipartite graph with two
nonempty sides, the first coefficient after the shift is a unit up to
sign. The second coefficient forces exactly one singleton side for a
unit-Jones knot. When the other side has at least three crossings,
the signed sum at an inward degree determined by its size is nonzero.
This forces the other side to have size two, even with arbitrarily
many isolated crossings. The conclusion bounds the conflict core.
Markov removal of the isolated crossings is a separate problem.
[Core size theorem](../Proofs/IsolatedCompleteLoopCorner.lean)

### The crossing excess from the vertical resolution

Switching precisely the cap-and-cup smoothings reaches the all-vertical
resolution, whose number of circles is the number of braid strands.
From a one-circle corner, the number of switched crossings equals
the number of gaps plus twice the merge count. The cap selection has
at most one merge when the full conflict graph has no nonzero
two-by-two minor.

For a nonempty complete bipartite core, the shifted unit coefficient
and the three-crossing core size force exactly two vertical smoothings
at the corner. The braid therefore has crossing excess at most four.
Lean also checks the case split for any all-loop corner with no nonzero
two-by-two minor. The all-isolated case is already detected by the
opposite adequate corner, and a nonempty core gives the excess bound.
[Crossing-excess reduction](../Proofs/AllLoopCornerExcess.lean)

### Rank-two conflict matrices

Every rank-two all-loop conflict matrix has a nonzero two-by-two
minor with rows and columns on their specified sides. The minor fixes
two bits for every crossing. Each conflict entry is the binary dot
product of the two assigned pairs. Among the three nonzero pairs on
each side, every row type misses precisely its orthogonal column type.
Thus the nonzero part of the graph is given by the six-cycle of types,
with unused types omitted and used types repeated by their multiplicities.
[Pivot and type graph](../Proofs/SplitConflictRankTwo.lean)

The rank of a selected submatrix is two when both selected lists span
the binary plane. Otherwise it is one if the selection contains a
nonzero dot product and zero if it contains none. Lean checks the rank
criterion and uses it to express every reduced Euler coefficient as a
binomial-weighted sum over the four type counts on each side, with the
usual braid grading shifts. This removes the enumeration of subsets
of individual crossings in the rank-two case.
[Rank of a selection](../Proofs/SplitConflictRankTwoEuler.lean) ·
[Multiplicity sum](../Proofs/SplitConflictRankTwoMultiplicities.lean)

The three modules compiled with Lean 4.36.0 and passed targeted kernel
replay. The axiom audit found only Comparator-permitted axioms. The
checks include pair matrices of ranks zero, one, and two, and a
binomial coefficient computed by the multiplicity recurrence.

### The shifted rank-two endpoint

Repeated crossings within one type preserve the signed cover sum.
The shifted endpoint therefore depends only on the occupied nonzero
types. With all six types present the signed sum is two, which excludes
unit Jones. With two types on both sides and no matching of orthogonal
types, the type graph is a four-vertex path and the endpoint vanishes.
The other rank-two cases have signed sum one.
[Endpoint table and six-type obstruction](../Proofs/SplitConflictRankTwoEndpoint.lean)

Every isolated loop in an all-loop corner is a cap-and-cup smoothing.
A vertical isolated loop would survive all switches to the all-vertical
resolution, whose circles lie in separate columns. A merge witness
involving two merges requires four nonisolated caps.
[Isolated caps and merge bound](../Proofs/AllLoopCornerExcess.lean)

When a unit-Jones knot has a nonzero shifted rank-two endpoint, its
nonisolated crossing count is a multiple of three. At most six
nonisolated crossings imply crossing excess at most six. At most nine
imply crossing excess at most eight. This rules out the full six-type
case and gives a crossing bound for the surviving endpoint cases.
[Crossing-excess bounds](../Proofs/SplitConflictRankTwoEndpoint.lean)

### The first inward coefficient for a four-type path

After summing out isolated crossings, the first inward coefficient is
the signed count of selections with one merge plus the signed size
moment of selections with no merges. In the first moment, a repeated
type contributes through its presence and whether its multiplicity is
one. This follows by summing the signs and signed sizes separately
over the nonempty selections from each type.
[Signed moment reduction](../Proofs/SignedSubsetMoments.lean)

For a four-type path, the first inward coefficient, with the common
sign omitted, is the number of singleton endpoint types minus one.
It vanishes exactly when one endpoint type is a singleton. Otherwise,
unit Jones forces the core size to be congruent to one modulo three.
At most four or seven nonisolated crossings then give crossing excess
at most four or six, respectively.
[Path coefficient and bounds](../Proofs/SplitConflictRankTwoSecond.lean)
