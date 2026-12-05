# The signed sum at the second adequate coefficient

The reduced cube Euler sum can be indexed by the list of Boolean
choices with the original multiplicities. The constant state at the
chosen corner has `v - 1` free circles. Two quantum degrees inward from
its extreme label degree, it has `v - 1` labelings.

After factoring out the Euler sign of the constant state, a selection
of `r` switches has sign `(-1)^r` at either corner. The distinct-class
circle bound gives zero contribution whenever the selection uses more
than one reduced edge. A nonempty selection from a single class is
assumed to have `v + r - 2` circles. At that count the second quantum
degree is a label endpoint with multiplicity one.

The signed sum of the selections restricted to a fixed class, including
the empty selection, is zero if that class occurs. Pair the selections
that include the first crossing of that class with those that omit it.
Only the selected-cardinality parity changes. The Lean proof uses the
same cancellation in an induction on the list of crossing classes.
Therefore removing the empty selection leaves `-1` per class, and the
total after factoring out the corner sign is `v - 1 - e`.

If each parallel class has at most two crossings, the nonempty
selections within each class have one or two switches. One switch
merges circles by adequacy. Two parallel switches merge and then split,
so both counts equal `v + r - 2`. The formula then holds without an
extra circle-count hypothesis. Unit Jones makes this coefficient zero,
which gives the tree edge count and sign-uniform detection.

The remaining geometric input for arbitrary one-sided adequacy is the
saturated circle count for selections of three or more crossings from
a single parallel class.
