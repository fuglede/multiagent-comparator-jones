# The Bar–Natan survivor and mixed quantum support

The marked canonical idempotent coloring is the unique forced coloring
of a knot and lies in homological degree zero. The change to the
ordinary circle basis only combines labels at a fixed smoothing. Thus
the canonical class has a representative in degree zero in that basis
as well.

A degree-one differential shifts the filtration defined by `k * h` by
`k`, where `h` is homological degree and `k` is any integer. The pivot
homotopy shifts the same filtration by `-k`, so the projection preserves
it. Both the ordinary pivot transfer and the minimum-gap Bar–Natan
reduction preserve these filtrations. Applying this to `k = 1` and
`k = -1` shows that the single remaining generator supports a nonzero
class in homological degree zero. Its quantum degree is the threshold
already identified by the quantum-filtered reductions.

Call a quantum degree mixed when it has generators of both homological
parities. Each directed pair ends at its odd endpoint. The unit Jones
Euler coefficients are nonnegative, so any quantum degree supporting an
odd generator also supports an even generator. Thus all directed pairs
end at a mixed degree. If there is at most one such degree `m`, every
pair ends at `m` and starts at a degree distinct from `m`.

Testing the weighted Euler balance with the indicator `w` of `m` gives
`-numberOfPairs = w(0) - w(q)`, where `q` is the canonical threshold.
There is at most one pair. If it exists, `q = m` and `m` is nonzero, so
the ordinary reduced rank is three and its support contains `(0,m)`.
This gives a rank-one criterion even when a mixed degree is allowed.

The reduction is entirely checked for the concrete braid complex over
the two-element field. The geometric rank-one detector and a proof that
all unit-Jones knots satisfy such a support restriction are further
inputs to the general challenge.
