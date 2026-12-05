# Concrete reduced braid cube differential

The target enumeration uses the actual component fold for both
resolutions. It tests the Frobenius coefficient at the two saddle
sources and checks unchanged colors over the finite grid. Padding is
preserved by the unchanged-label clause, so the finite test is
equivalent to the vertex-color relation. Every eligible target
coloring has a unique reduced circle labeling.

The two paths across a face agree as lists up to permutation.
The proof transports the two lists from the abstract face law
and reads each coloring back at the same final Boolean coordinate.
Thus any repeated targets contribute the same multiplicities on
the two routes. The generic cube signs cancel the routes over the
integers, and the unsigned counts cancel modulo two.

Each uphill edge raises the count of true bits by one and therefore
raises normalized homological degree by one. The Boolean crossing
choices give exactly the resolutions in the Euler basis, and their
enhanced states correspond bijectively, with the same bidegrees.

Verified with `lake build Proofs.KhovanovConcreteCube` and separate
kernel replays of `Proofs.KhovanovSaddleEnumeration` and
`Proofs.KhovanovConcreteCube`. The axiom audit found only
`propext`, `Quot.sound`, and `Classical.choice`. Small Lean
checks on one positive trefoil generator give three outgoing
summands and six two-step paths before cancellation.
