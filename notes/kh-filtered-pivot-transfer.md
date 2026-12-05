# Bar–Natan on the certified ordinary homology basis

Write `d(s,t)` for the coefficient from `s` to `t`. Canceling a pivot
from `a` to `b` updates the coefficient to
`d(s,t) XOR (d(s,b) AND d(a,t))`. An ordinary pivot has equal endpoint
quantum degrees, so the coefficient in the deformed map is the same.
To compare the updated cross terms when `q(t) < q(s)+2`, either both
factors agree by the leading coefficient identity or one of them can
differ only when the other decreases quantum degree and is zero in
both maps. The homological degree-one condition also persists.

The ordinary normal form now records its pivot path. Replaying only
these pivots on the filtered deformation gives a differential on the
same terminal basis whose Euler coefficients are already connected to
the Jones coefficients. The new differential has nonzero coefficients
only between homological degrees differing by one and quantum degrees
differing by at least two. Each pivot preserves the deformed homology.
For a knot the terminal deformed homology therefore retains the unique
Boolean coordinate. The verified matrix cache reads the terminal
coefficients by the same rank-one updates used for the ordinary matrix.

If the terminal basis has no eligible pair of degrees, its new
differential is zero. Its homology then consists of all Boolean vectors
on the basis. A basis with no elements has only one vector and a basis
with at least two elements has at least three, so a Boolean homology
coordinate forces the basis to have exactly one element.

## Checks

- `./scripts/tasks lint`
- `lake build Proofs.BarNatanOnHomology`
- Kernel replays of the two new modules and the revised pivot,
  reduction, and concrete differential modules
- `#print axioms` on the common pivot, the path transfer, the inverse
  homology maps, and the rising-pair obstruction
- `lake env lean --run scripts/kh-certified-homology.lean` reproduced the
  ordinary basis for the unknot, both single stabilizations, and the
  positive trefoil. The transferred matrix has no nonzero coefficient
  on the unknot and one coefficient `(2,6) → (3,8)` on the trefoil.
