# Certified homology of the reduced braid cube

The reducer searches a finite coefficient matrix for a nonzero entry.
Every such entry has bidegree change ((1,0)), so its source and target
are distinct. Removing them uses the rank-one update from the single
pivot proof. The new columns are materialized once per step, avoiding
repeated expansion of the earlier updates during the next search.

The number of current basis elements bounds the recursion. Each pivot
removes two elements. If no pivot remains, every column is zero, and
linearity and the finite basis expansion prove that the differential
is zero on all vectors. Composing the pivot maps identifies quotient
homology with vectors on the surviving coordinates. The maps are
mutually inverse on homology and preserve addition and bidegree.

The terminal bidegrees give a list with one entry per surviving basis
element. The checked Euler identity relates its alternating counts to
the challenge coefficients. If homology is parity-pure in each
quantum degree, unit Jones forces this list to have length one.
Any unit-Jones braid with a different homology rank therefore has
both homological parities present in some quantum degree.

| Braid closure | Pivots | Surviving bidegrees |
| --- | ---: | --- |
| Empty one-strand braid | 0 | `(0,0)` |
| Positive one-crossing stabilization | 1 | `(0,0)` |
| Negative one-crossing stabilization | 1 | `(0,0)` |
| Positive trefoil | 6 | `(0,2), (2,6), (3,8)` |

Verified with Lean 4.36.0 using
`lake build Proofs.KhovanovReduction`,
`lake env leanchecker -v Proofs.KhovanovReduction`, and
`lake env lean --run scripts/kh-certified-homology.lean`.
The small run agrees with the prior diagnostic outputs for the unknot
and positive trefoil. The axiom audit found only the permitted standard
axioms.
