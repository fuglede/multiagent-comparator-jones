# First returns at the braid row interfaces

The local model uses four levels, two columns, and four bearings.
After following the incident band, the boundary advances to the
next bearing. At a free dart it advances at the same vertex. The
first-return search stops at a north or south dart on level zero
or three.

In the vertical tile a bridge changes the top-left and bottom-right
routes into turnbacks. In the cap-cup tile a bridge changes the
top-right and bottom-left routes into through paths. In each case
the changed routes agree on one tag relative to the alternating
strand direction, and the outgoing tags equal the incoming ones.
Separate bounded Lean checks certify all entry routes and that
every local dart reaches an interface in at most sixteen steps.

The partner calculation agrees with the actual grid matching at the
active tile, including the free darts beside it. In untouched
columns the first return is vertical. The seam joins the last row
to the first in both directions. These facts show that every dart
of the full grid reaches an interface, including an empty braid
word and the one-column case.

Project a dart to its first marked interface dart. Fibers of this
projection are connected along boundary paths. Elementary steps
away from an interface project to a vertex, and steps from an
interface project to a first-return edge. Every first-return edge
lifts to its actual boundary path. The graph projection theorem
therefore preserves the number of boundary circuits.

The checked table is ready to identify with two copies of the
original directed smoothing graph. Use the existing successor
along the agreed orientation and the predecessor along the
opposite orientation. For each tag, the local cap choice changes
exactly at selected crossings assigned to that tag. Comparing the
sum of the two component counts with the ribbon Euler count
would then give the parallel saturation needed for one-sided
adequate Jones detection.
