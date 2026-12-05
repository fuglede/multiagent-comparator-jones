# Canonical filtration under right stabilization

`Jones.Khovanov.StabilizationColors.canonical_stabilization` proves that
for a knot braid `b`, either stabilization sign, and every integer `q`,
`canonicalClassAbove (rightBraid b sign) q` is equivalent to
`canonicalClassAbove b q`. `rightBraid_step` identifies this move with
the stabilization constructor of `MarkovStep`. `rightBraid_knot` follows
from an equivalence of crossed-closure components. The closure connects
the new strand's top and bottom, so the two swapped edges at the added
crossing join the same components as the cap and cup.

For positive stabilization, the vertical smoothing gives an old state
and a new circle. `vertical_quantum_positive` gives the original degree
with the X label on the new circle, and a shift of two with the 1 label.
`coefficient_vertical` factors the change of basis over that circle.
`multiplyAt_filtration` shows that multiplication by X on the old
circle meeting the attaching vertex lowers the quantum filtration by
at most two. The proof uses the two-label change-of-basis matrix on
that circle and the identity on the other circles.

The inclusion uses the forced idempotent color. In the monomial basis,
the X summand is the input and the 1 summand is the input multiplied by
X at the attaching vertex. Projection onto the X summand is a chain
map. In idempotent coordinates it adds the two colors of the new circle
in the vertical smoothing. At the old canonical state, the matching
color term vanishes on cycles. Its value is the differential at the
matching cap-cup state, where the only free coordinate is the final
crossing. Hence projection preserves the canonical coefficient. These
two maps transfer representatives in both directions. Mirroring
exchanges the stabilization signs and negates the canonical filtration
level, yielding the negative stabilization theorem.

The remaining Markov cases are the Artin moves and cyclic permutation
of braid words. The challenge still needs a mechanism relating the
Jones polynomial constraint to a certificate of unknotness.

## Checks

- `lake build Proofs.BarNatanFilteredStabilization Challenge` passed.
  The existing `Challenge.goal` placeholder was reported.
- `lake env leanchecker -v` replayed `Proofs.ResolutionLabelDegree`,
  `Proofs.StabilizationSmoothing`, `Proofs.BarNatanStabilizationVertical`,
  `Proofs.BarNatanMarkedMultiplication`, and
  `Proofs.BarNatanFilteredStabilization` on Lean 4.36.0.
- `#print axioms` checked the two canonical stabilization theorems,
  the knot and component-count comparisons, and the degree bounds.
  All use only the permitted `propext`, `Classical.choice`, and
  `Quot.sound`. `rightBraid_step` is axiom-free.
