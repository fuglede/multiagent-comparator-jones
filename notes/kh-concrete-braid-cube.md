# Concrete reduced braid cube differential

The target enumeration uses the actual component fold for both
resolutions. It tests the Frobenius coefficient at the two saddle
sources and checks unchanged colors over the finite grid. Padding is
preserved by the unchanged-label clause, so the finite test is
equivalent to the vertex-color relation. Every eligible target
coloring has a unique reduced circle labeling.

Encoding each state as its Boolean coordinate and vertex coloring
gives precisely the valid enhancements of the reference cube. Every
edge yields the same targets up to permutation under that encoding.
The reference face law therefore transports back to the executable
lists, including repeated targets. The cube signs cancel the routes
over the integers, and the unsigned counts cancel modulo two.

Each uphill edge raises the count of true bits by one, so the
homological and quantum shifts each rise by one. The single-saddle
grading theorem decreases the sum of circle label weights by one.
The reduced weight differs from that sum by the same marked-label
shift at both endpoints, so the quantum degree is preserved. The
Boolean crossing choices give exactly the resolutions in the Euler basis. The
duplicate-free enumeration of their enhancements matches the basis
with the same bidegrees, so its signed counts give the Jones Euler
coefficients.

Verified with `lake build Proofs.KhovanovConcreteCube` and separate
kernel replays of `Proofs.KhovanovSaddleEnumeration` and
`Proofs.KhovanovConcreteCube`. The axiom audit found only
`propext`, `Quot.sound`, and `Classical.choice`. Small Lean
checks on one positive trefoil generator give three outgoing
summands and six two-step paths before cancellation.
