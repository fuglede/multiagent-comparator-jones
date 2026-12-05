# The exact saddle count for braid resolutions

The proof applies to every row of every smoothed braid closure. It uses
the existing `componentCount` fold and the generic graph correctness
theorem in `ComponentGraph`.

## Orienting the smoothing circles

Orient vertical strands downward in even columns and upward in odd
columns. The columns paired by a cap or cup have opposite parity, so
the cap and cup continue these directions at the paired endpoints.
Give each closure arc the direction that completes its column.

In Lean, each slot is a row index and a column. The final row index
is reserved for the closure arcs. The two maps from slots to edge
tails and heads are bijections of the rectangular grid. The head map
first applies the column exchange at a cap-and-cup row. The cyclic
row shift applies in even columns at the head and in odd columns
at the tail. Thus heads as a function of tails give a permutation.
The edge comparison proves that the directed permutation graph and
the original undirected resolution graph have the same connectivity.

At row `r`, changing the vertical smoothing to cap and cup exchanges
the successors of just two sources, one in each of columns `i` and
`i+1`. Every other successor stays fixed.

## Why the count changes by one

Cut the two outgoing edges of a finite permutation, with tails
`a,b`. A connected component of the cut graph has at least one fewer
edge than vertices, since each step of the component fold reduces
the number of blocks by at most one. A component containing both
tails would have at least two fewer edges than vertices. Hence
`a` and `b` are in distinct components.

In each cut component, the number of cut tails equals the number
of cut heads. The permutation gives equality of the total incoming
and outgoing counts, and each uncut edge contributes equally to both
counts within its component. Each tail component therefore contains
exactly one cut head. One of the two ways of restoring the edges
closes both components separately. The other joins them. Every
other component is unaffected.

## Scope of the Lean result

- `ResolutionComponents` specializes the generic partition theorem to
  smoothed braids and identifies the unique block containing the marked vertex.
- `DirectedCutComponents` checks the cut pairing, the resulting connectivity
  and the exact change in component count for a finite permutation.
- `SmoothingOrientation.componentCount_switch` transfers that result to the
  actual resolution graph in the statement.
- `Khovanov.Adequacy.hasSaddleBound` discharges the local graph hypothesis
  in the adequacy proof. The resulting detection theorem for two-sided
  adequate knot closures is `isUnknot_of_jones_unit_of_adequate`.

The exact saddle classification also supplies the merge-or-split geometry
needed to certify the reduced cube. The Frobenius maps and the square
relations for its differential are further work.
