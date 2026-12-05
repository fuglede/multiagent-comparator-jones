# Canonical filtration under braid cycling

The comparison first moves the leading crossing to the end of the word.
The vertex maps `afterCut` and `beforeCut` are mutually inverse after
identifying the duplicated top and bottom vertices. The same row
rotation reindexes crossing bits. It preserves height, quantum shift,
and connectivity in every smoothing. The projection theorem for total
circle weight respects the resulting labeled component correspondence.

The state comparison uses the vertex in the source closure that maps
to the standard target mark. At that source vertex, the relative mark
color is X. Transport gives a valid reduced coloring at the target, and
reverse transport recovers the source relative coloring. Corresponding
states have equal quantum degree. The change-of-basis coefficient can
be read from the colors at grid vertices, so transport preserves it on
each fiber. The free-bit predicate and updates commute with the crossing
rotation. The induced cochain maps are inverse and commute with the
monomial differential.

For knot braids, the canonical isolated coloring goes to the canonical
isolated coloring because transport preserves all free-bit predicates.
The filtered basepoint theorem identifies the source relative-mark
thresholds with the standard ones. Iteration proves
`Jones.Khovanov.BarNatanCycling.canonical_cycle`, including an empty
prefix or suffix. `knot_cycle` proves knot status is preserved without
assuming one component at the start.

The remaining Markov case is the Artin moves. The challenge still needs
a mechanism that uses the Jones polynomial constraint to certify the
unknot or construct a counterexample.

## Checks

- `lake build Proofs.BarNatanFilteredCycling Proofs.JonesCyclicInvariance Challenge`
  passed on Lean 4.36.0. The existing `Challenge.goal` placeholder was
  reported.
- Kernel replay with `lake env leanchecker -v` passed for
  `Proofs.ResolutionLabelDegree`, `Proofs.CircularSmoothingGraph`,
  `Proofs.KhovanovChainBasis`, `Proofs.BarNatanBasepointGeometry`,
  `Proofs.BarNatanCyclingCodes`, `Proofs.BarNatanCyclingStates`, and
  `Proofs.BarNatanFilteredCycling`.
- `#print axioms` checked the path and weight comparisons, the state
  and chain maps, and both canonical cycling theorems against
  `comparator.json`.
