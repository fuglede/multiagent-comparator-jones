# Right stabilization in the idempotent cube

The stabilized word is the widened original word followed by the defining
crossing in the last gap. At each old row, the new column carries its
color through unchanged. The closure arcs determine the colors on the
new bottom boundary. On the final row, the cap and cup both require
agreement between the new column and the rightmost old column. Those
conditions also imply that the restricted coloring satisfies the
old closure condition.

The recovered parameters are an old enhanced state, the new column
color, and the final routing. For equal colors both routings are
admissible and joined by the monochromatic differential. For unequal
colors only the vertical routing is admissible and its final
coordinate is forced. The normalized canonical coloring alternates
by column, so the canonical extension is in the forced sector.

The proof splits the differential into its sum over old coordinates
and its term at the final coordinate. The old terms preserve the extra
color and act by the original updates. The contraction at the final
coordinate commutes with the old updates, which is the fixed-coordinate
case of the idempotent contraction identity. This gives explicit inverse
homology maps and preservation of the canonical evaluation.

To compare quantum filtrations, conjugate the maps into the monomial
basis. On the vertical sector the old circle labels are retained and
there is one new free circle. In the positive case the inclusion is
expected to give the old label tensored with X plus the product with X
tensored with 1. Restricting to the X coefficient gives a candidate
filtered chain map in the reverse direction. Both formulas and their
quantum bounds need Lean proofs. The mirror-filtration theorem supplies
a route from the positive case to the negative case.

## Verification

- Lean 4.36.0 targeted build of the stabilization and challenge modules.
- Kernel replay of the resolution components, stabilization smoothing,
  idempotent differential, and stabilization coloring modules.
- Axiom audit of the state inverses, chain homotopy, homology inverses,
  and canonical coefficient comparison.
- Task registry lint and Git whitespace check.
