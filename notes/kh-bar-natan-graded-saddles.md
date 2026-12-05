# Bar–Natan correction on the concrete braid cube

Use the common cut graph at a switched row. One smoothing retains the
cut components and the other joins the two components at the saddle
sources. Every vertex in either affected component is reachable along
cut edges from its source in both smoothings. This reduces equality of
the full vertex colorings to equality at both sources and on circles
away from the saddle. The finite rule uses the same unchanged-circle
test as the reference executable differential.

Let the common label weight be `w`. A split gains a copy of that label
weight, and a merge loses one. The correction at a split is `1 ↦ 1 ⊗ 1`
and the correction at a merge is `X ⊗ X ↦ X`. Both gain one in total
weight, and the cube height gains one. The reduced weight adds one to
both total weights to account for the marked `X`, so the normalized
difference is two.

The full coefficient sum verifies that `extendWith saddleRule` is the
ordinary differential, `extendWith idempotentRule` is the differential
used by the canonical-class proof, and `extendWith deformedRule` is the
sum of the ordinary differential and the graded correction. The
resolution-wise tensor matrix is a linear involution on those same
cochains. The intertwining proof still needs the tensor factorization
through the cut, so that summation over unaffected circle labels
cancels their two changes of basis and leaves the local merge or split
identity.

## Checks

- `./scripts/tasks lint`
- `lake build Proofs.BarNatanCubeBasis Proofs.BarNatanConcreteDifferential`
- `lake env leanchecker -v` on the four new modules and the two changed
  concrete cube modules
- `#print axioms` on the geometric grading, both differential
  identifications, the correction support theorem, and the cochain
  involution
