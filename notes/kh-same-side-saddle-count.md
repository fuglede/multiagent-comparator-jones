# Same-side saddle counts and corner cancellation

The ribbon subgraph for a smoothing with selected bands projects to
the old smoothing with the selected saddle diagonals added as
ordinary graph edges. The projection preserves components because
its fibers are connected and every new diagonal lifts through its
saddle band. Thus the augmented component count can be computed
in the original closure graph.

For `v` original smoothing circles the original ribbon boundary has
`2*v` circuits. Euler equality implies that its band count equals
its vertex count. Adding `r` bands gives `2*c + r` boundary
circuits, where `c` is the augmented graph component count.
When the selected bands all use one tag, the other tag still has
`v` circles. The switched smoothing therefore has
`2*c + r - v` circles, written in Lean with natural-number addition.

If every chosen saddle is a loop in the old state graph, adding its
diagonal never changes components. If some chosen saddle joins
two old circles, add it first. It drops the component count by one
and later additions cannot increase it. Consequently a same-side
selection reaches `v + r` circles exactly when it consists of loops.

For any selection that contains a nonloop, switching that crossing
first limits the total circle count to `v + r - 2`. Such selections
contribute zero at the raw endpoint from the constant smoothing.
If all loops use one tag, each subset of them reaches `v + r`
circles, contributing its Euler sign once at the raw endpoint.
Pairing subsets that differ by a fixed loop cancels the entire
coefficient. With zero loops the empty selection gives the corner
sign.

The state-sum support is contained between its raw corner degrees
for every braid. With unit Jones and a same-side loop, the raw
lower degree is strictly negative or the raw upper degree is
strictly positive at the corresponding corner. If a nontrivial
unit-Jones knot braid has raw degree zero at a corner, the
adequate detection theorem excludes the zero-loop case and this
cancellation excludes the one-side case. That corner must have
loops on both sides. The unrestricted detection problem is open.
