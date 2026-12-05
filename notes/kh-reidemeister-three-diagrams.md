# The local three-crossing relation

## Checked geometry

The positive word `aba` acts on adjacent strand pairs `a` and `b`.
For `bab`, exchange `a` and `b` throughout the table.

| Bits in crossing order | Boundary shape | Interior circles |
| --- | --- | --- |
| 000 | Identity | 0 |
| 100 | `a` | 0 |
| 010 | `b` | 0 |
| 001 | `a` | 0 |
| 110 | `ab` | 0 |
| 101 | `a` | 1 |
| 011 | `ba` | 0 |
| 111 | `a` | 0 |

[ReidemeisterThreeSmoothing.lean](../Proofs/ReidemeisterThreeSmoothing.lean)
certifies these diagrams on the three local strands and extends each
projection over other strands and any suffix. The crossed diagrams
certify equal knot status for the two words with the same suffix.

[BarNatanReidemeisterThreeDiagonal.lean](../Proofs/BarNatanReidemeisterThreeDiagonal.lean)
identifies the idempotent matrix entry of each local edge. Colors must
agree on the top row and all rows at or below the bottom boundary.
On the edge `100 → 101`, the extra circle must have the color of
the bottom cap in the single-smoothing sector. On `001 → 101`,
it must have the color of the top cap. On `101 → 111`, it must
have the color of the through strand in the all-one sector. The
fixed-width computations only check graphs on three strand columns.

## Filtered cancellation

[BarNatanReidemeisterThreeReduction.lean](../Proofs/BarNatanReidemeisterThreeReduction.lean)
proves the reduction for a differential whose interior-circle sector
is split into `X` and `1` according to the matrix in `Model.d`.
The two pivot maps are identities, from the last single smoothing
to the `X` summand and from the `1` summand to the all-one
smoothing. Each pair shares a filtration degree. Adding the two
corresponding coboundaries eliminates the `X` and all-one cycle
components. The `X` equation identifies the first and last single
smoothing components. Conversely, prescribe those components to be
equal and use the all-one equation to determine the `1` component.
The remaining equation follows from the square-zero relation at the
all-one smoothing. Both directions preserve the threshold and the
cochain's all-zero component.

The next step is to use the boundary and marker projections to
construct enhanced-state charts for the concrete cube. In those
charts, the tensor change of basis should exhibit the pivot
identities. One must identify the retained suffix and local maps,
including the all-zero chart's canonical coefficient, before
instantiating the abstract theorem.

## Checks

Built the two new theorem modules and the existing
`Proofs.JonesArtinInvariance` with the pinned Lean toolchain.
Replayed the new theorem modules with Lean's kernel checker and
inspected their axioms. The repository's Nix environment was
unavailable in this session, so the task commands used
`scripts/tasks` directly.
