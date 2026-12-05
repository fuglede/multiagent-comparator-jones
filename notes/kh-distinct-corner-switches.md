# Circle counts by reduced edge class

The old and new smoothing graphs of a single switch have the
connectivity of a cut graph and that cut graph with an added bridge.
The directed sources at a crossing correspond to the same two local
smoothing arcs as the opposite corners. Both descriptions therefore
identify the same two circles. If those circles are distinct, the old
graph has cut connectivity and the new graph has bridge connectivity.
The latter keeps every old path and joins the two circles.

Every edge of an adequate corner has distinct endpoints. Consider two
different reduced edge classes. Color the original circles so that
the endpoints of the first edge agree and the endpoints of the second
edge differ. Such a coloring exists even when the edges share one
endpoint. Changing the first smoothing preserves this coloring. The
second crossing still has different colors at its two opposite
corners, so the second switch also merges circles.

The choice of switch order does not affect the resulting smoothing.
Choose these two switches first. If `r` crossings are selected, the
remaining `r - 2` switches can add at most `r - 2` circles. The resulting
count is at most the initial count plus `r - 4`. The quantum shift at
the second coefficient requires a circle count of at least the initial
count plus `r - 2`. The label coefficient is therefore zero.

For two parallel edges, the first switch joins the two circles that
contain the second edge's endpoints. The second switch splits that
merged component, restoring the initial count. More generally, if a
state with `r` switches has circle count equal to the initial count
plus `r - 2`, its second-coefficient quantum degree is an endpoint of
the reduced label interval, where the multiplicity is one.

For parallel selections of size at least three, the remaining geometric
step is to show that each additional switch splits a circle. This
requires control of the planar order of the arcs after the earlier
splits. The signed sum over each parallel class then supplies the
remaining part of the second-coefficient formula.
