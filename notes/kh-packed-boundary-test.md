# Canonical filtration cutoffs from packed boundary columns

A representative of the canonical class can be raised to quantum
filtration cutoff \(q\) exactly when its coordinates below \(q\) agree
with the low coordinates of a boundary. This follows by adding that
boundary to the fixed representative. The finite check is therefore
membership in the span of the projected boundary columns over
\(\mathbb F_2\).

`KhovanovPackedColumnSpan` verifies a row-by-row elimination algorithm
on `BitVec` columns. A pivot clears a row with one packed xor per
selected column. A zero target returns immediately.
Each elimination step discards zero columns. The checker defers column
construction until the projected target has a nonzero coordinate.

`BarNatanPackedBoundaryTest` relates the solver to both the original
monomial braid cube and the transferred ordinary homology basis. The
two tests agree at every cutoff. For a knot, the canonical class has a
degree-zero representative, and taking a homological component commutes
with the differential after shifting the degree by one. The cutoff can
therefore be computed from the incoming block from degree minus one
to degree zero. `KhovanovStatesAtDegree` selects just the resolutions
in these degrees before building the enhanced states. A binary tree
indexes the rows by resolution code. A source column visits just the
indexed rows reached by raising a single crossing. The local saddle
test reuses the source state's labeled circle partition to identify
the affected circles. A path in an unaffected source circle survives
the crossing change, so the checker compares labels at one vertex
per unaffected circle. The ordinary and correction saddle gradings
restrict possible targets to quantum degree changes of zero or two.
Lean proves the sparse column equals the packed dense column at every
row. The right-hand side comes from the tensor coefficient of the
single canonical idempotent.

On any braid, acceptance is equivalent to knot closure, exact unit
Jones and a nonzero canonical level. Markov invariance of the level
gives `Challenge.HasCounterexample` on acceptance.

A failed cutoff produces a packed row mask. Its binary dot product
with each incoming column is zero and its dot product with the target
is one. A successful cutoff admits a list of source indices whose
columns xor to the target. The positive certificate checker builds
only the columns named by those indices.
An exclusion at cutoff zero or a boundary at cutoff one proves
nontriviality. Either certificate, together with the knot and exact
unit-Jones hypotheses, proves the counterexample statement.

The modules compile and pass separate `leanchecker` replays with only
Comparator-permitted axioms. The kernel harness checks a positive and
negative column-span case, failure to accept the unknot, and the
canonical thresholds of the positive and negative trefoils. The
transferred implementation exceeded a 20-second cap on the trefoil
harness. Both the direct original-cube and the degree-block versions
passed within a 10-second cap. The updated sparse degree-block version
also passes the small kernel checks, including the dual mask on the
negative trefoil and rejection of an invalid source index. On the first
eleven-crossing representative, cutoff zero gave 343 rows and 535
columns. A Lean execution measured about 1.25 seconds for the target
and row enumeration, 2.20 seconds for column construction, and 19
milliseconds for solving. It returned true. The cutoff-one execution
reached its cap during the concurrent repository verification. A
second profile recorded 1,428 rows and 1,397 columns, with roughly
2.54 seconds for the target and row enumeration and 7.86 seconds for
column construction before the twelve-second cap.
With representative-based label comparisons and quantum tags, the
cutoff-one profile completed within that cap. It returned false after
about 2.18 seconds for the target and row enumeration, 7.77 seconds
for column construction, and 0.29 seconds for elimination. These are
Lean execution measurements on this particular representative.
