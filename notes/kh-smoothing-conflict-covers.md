# Signed conflict covers in arbitrary smoothings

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

## Detection at a complete all-loop corner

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

## The support bound from isolated loops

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

## Circle counts from individual switches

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

## Conflict rank at an all-loop corner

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
## Complete conflict core with isolated crossings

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

## The crossing excess from the vertical resolution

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

## Rank-two conflict matrices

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

## The shifted rank-two endpoint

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

## The first inward coefficient for a four-type path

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
