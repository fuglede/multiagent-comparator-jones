# Directed quantum support of Bar–Natan pairs

Each Bar–Natan pair gives an edge between its quantum degrees. The edge points from the end with positive Euler contribution to the end with negative contribution. Thus it points upward in quantum degree when the source has even homological degree and downward when the source has odd homological degree.

For a unit-Jones knot, the list of edge starts with the survivor added is a permutation of the list of edge ends with zero added. The proof uses the Euler balance at each quantum degree, including multiplicities. Consequently the sum of the changes of any integer weight over all edges is its value at the survivor minus its value at zero.

The support graph uses every edge that could occur between two ordinary homology bidegrees with the required homological and quantum shifts. Lean proves that the canonical level is reachable from zero in this graph. The proof takes the indicator of the set reachable from zero as its weight. At level zero, each used edge lies on a cycle of the support graph. Taking the indicator of the vertices reachable from that edge's end proves that a return path must exist. If the support graph is acyclic, a unit-Jones knot at canonical level zero therefore has ordinary reduced rank one.

`checkJonesCounterexampleByPairingPotential` takes a braid and an integer weight on quantum degrees. It checks the knot condition, the exact unit Jones polynomial, excess ordinary rank, and strict increase across every supported edge. Acceptance gives a witness of `Challenge.HasCounterexample` because an unknot has canonical level zero. The potential is a supplied certificate. The checker has been tested on the unknot and on small synthetic acyclic and cyclic degree tables. No accepted braid is known from these checks.

The proof module compiled with Lean 4.36.0 and passed `leanchecker`. The main declarations use only Comparator-permitted axioms. The exact `Challenge.HasCounterexample` statement and the three examples were checked in a local audit. [Lean proof](../Proofs/BarNatanPairingSupportGraph.lean)
