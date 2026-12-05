# Adequacy and the extreme Jones coefficients

Use the zero resolution for the smoothing of bracket weight `A` and
the one resolution for the smoothing of bracket weight `A⁻¹`. Mark
the column-zero closure arc as in the reduced cube. A state of a
planar closed braid has `m = k−1` free circles if its resolution has
`k` circles.

For a planar diagram, the two resolutions at one saddle differ by a
merge or split. This follows by cutting out the crossing disk and
following the two arcs outside it. Changing their pairing separates
one circle into two or merges two circles into one. Both resolutions
have a marked circle. Hence the number of free circles changes by
one in absolute value. `HasSaddleBound` expresses the upper bound
of one additional free circle for either direction of an edge. The
Lean theorem takes this local bound for the graph-based component
counter as a hypothesis.

A diagram is adequate at a constant state when changing just one
resolution there decreases its circle count. Equivalently, no
saddle edge at that state connects a circle to itself in the
associated state graph. `IsAdequateAt` expresses this strict
decrease. Let `m₀,m₁` be the free-circle counts of the all-zero
and all-one states, and let `N` be the crossing count. At a state
of height `r > 0`, zero-adequacy and the saddle bound give
`m + 2 ≤ m₀ + r`. The first step loses a circle and each later
step adds at most one. At height `r < N`, one-adequacy similarly
gives `m + 2 ≤ m₁ + N − r`.

For writhe `w` and negative crossing count `n₋`, the quantum shift
is `r + w − n₋`. The free labels contribute quantum degrees between
`−m` and `m`, and there is exactly one labeling at either endpoint.
Thus the all-zero state supplies the unique contribution at
`j_min = w − n₋ − m₀`, with every other state strictly above it.
The all-one state similarly supplies `j_max = N + w − n₋ + m₁`,
with every other state strictly below it. Under both adequacy
conditions the two Euler coefficients have absolute value one.
Substitution `q = −A⁻²` gives Jones exponents `−2j_max` and
`−2j_min`. Their difference is `2N + 2(m₀ + m₁)`, which is positive
when `N > 0`. The unit condition therefore forces an empty braid
word. Lean checks that the closure of an empty braid word has one
component for each strand, so the knot hypothesis leaves the
one-strand unknot.

For one-sided adequacy, the positive stabilization `σ₁` of the
one-strand unknot has two circles at the all-zero state and one at
the all-one state. It is zero-adequate, and its surviving extremal
Jones coefficient occurs at exponent zero. In quantum degree two
the all-one term cancels the other contribution from the all-zero
state. Lean checks this cancellation, unit Jones, and the explicit
Markov stabilization. A nugatory crossing can therefore coexist
with one adequate side and invalidate the inference of a positive
span from two surviving extremes.

The geometric condition and state graph terminology follow the
[adequacy survey](../background/papers/jones-volume-surfaces/source/).
The coefficient statements, component count at zero crossings, and
stabilization example are checked in
[KhovanovAdequacy.lean](../Proofs/KhovanovAdequacy.lean).
