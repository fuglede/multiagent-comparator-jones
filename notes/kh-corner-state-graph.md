# Reduced corner graphs and the second Jones coefficient

The vertices are the circles in the constant smoothing. At each
crossing, the two opposite corners of the crossing row select the two
arcs of either smoothing. Use the head of the corresponding circle as
the representative of each endpoint, order the endpoints, and remove
repeated edges. This retains loops and identifies parallel edges.

A proper two-coloring of this graph, with the marked circle relabeled
to carry the reduced label, gives an idempotent state. At every crossing
the chosen smoothing accepts the coloring and the opposite corner
colors differ. There is therefore no free crossing. Uniqueness of the
forced coloring for a knot identifies this state with the canonical
state. The canonical smoothing is constant only when all crossings
have the sign corresponding to that corner.

For connectivity, color the circles reachable from a given vertex with
one color and the remaining circles with the other. The crossing
endpoints now agree at every edge. Both smoothings preserve this
coloring at every row, so the four local colors agree and the original
crossed routing preserves the coloring as well. The original crossed
closure is connected for a knot. This forces the graph coloring to be
constant on all circles, proving connectivity.

If the reduced graph has `v - 1` edges, removing an edge whose endpoints
are still connected would leave a connected graph with too few edges.
Lean's graph edge bound excludes this. The graph is therefore a forest
and has a proper two-coloring. Sign-uniform detection applies to its
unit-Jones knot closure.

For an adequate corner, the second reduced Euler coefficient is the
sign of that corner times `v - 1 - e`, where `e` is the number of reduced
edges. The coefficient is evaluated two quantum degrees inward from
the adequate edge. It vanishes when Jones is unit, since the extreme
coefficient puts the edge at zero. This last calculation is an explicit
hypothesis of `detects_for_adequate_corner_of_second_coefficient`.
[Stoimenow's formula as presented by Dasbach and Lin](https://arxiv.org/abs/math/0604230)

Formalizing the coefficient calculation requires two switch-count
facts. States using at least two distinct reduced edges lose a circle
at each of the first two selected switches. A nonempty selection from
one parallel class loses a circle at the first switch and gains one at
each subsequent switch. The second fact requires the planar order of
the saddle arcs. These facts would identify the states contributing to
the second coefficient and permit the alternating sum over each class.
