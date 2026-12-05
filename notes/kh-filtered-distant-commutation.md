# Canonical filtration under distant commutation

For two distant generators, each of the nine pairs of routing choices
has a common boundary diagram and no interior circles when realized
on the four affected strands. `DistantSmoothing` checks the finite
prefix reductions in Lean and places them at arbitrary disjoint strand
pairs using the existing embedding theorem. This includes the crossed
routing used to check knot status.

`SmoothingBlockColors` extends the existing prefix projection from
component counts to colorings, comparisons of two colorings, and total
circle weight. Both projections fix the top boundary and agree along
the tail. For the middle row of the two-crossing block, a column
affected by the original first crossing takes its transported color
from the top boundary. Every other column takes it from the bottom
boundary. These rules follow from straight edges in the unaffected
strands and hold for all smoothing choices.

Thus swapping the first two bits preserves the normalized quantum
degree and the free-coordinate predicate, and commutes with changing
a free bit. The degree computation uses the common diagram with the
same marked color. On a single resolution, each tensor basis
coefficient is a comparison of the two grid colorings and is unchanged
under the same transport. The cochain maps therefore commute with both
the idempotent and monomial differentials. The canonical coloring
is characterized by having no free coordinates on a knot, so the
filtered maps preserve its coefficient. To commute distant crossings
within a word, cycle the preceding prefix to the end and cycle back
after applying the leading-crossing theorem.

The remaining Artin relations are inverse-generator cancellation and
the adjacent three-crossing relation. The general Jones detection
question also requires a link from the Jones coefficient constraint
to a certificate of unknotness or a checked counterexample.

## Checks

- `lake build Proofs.BarNatanFilteredDistant Proofs.JonesArtinInvariance Challenge`
  passed on Lean 4.36.0. The existing `Challenge.goal` placeholder was
  reported.
- `lake env leanchecker -v` replayed `Proofs.GraphComponentProjection`,
  `Proofs.SmoothingBlockReduction`, `Proofs.SmoothingBlockColors`,
  `Proofs.BarNatanColoring`, `Proofs.DistantSmoothing`,
  `Proofs.BarNatanDistantCodes`, `Proofs.BarNatanDistantStates`, and
  `Proofs.BarNatanFilteredDistant`.
- `#print axioms` checked the component, weight, state, chain, and
  canonical filtration comparisons against `comparator.json`.
