# The concrete differential for the three-crossing relation

The sector maps commute with the suffix differential because each
suffix coordinate reads colors only from the suffix rows. The local
idempotent differential can be evaluated by its unique predecessor
when the changed coordinate is free. For a saddle with no circle
condition, the predecessor is specified by the suffix bits and the
exterior colors. This description makes the retained saddle maps
commute with ordinary color transport.

[BarNatanReidemeisterThreeDecomposition.lean](../Proofs/BarNatanReidemeisterThreeDecomposition.lean)
splits the complete idempotent differential into the suffix and
local terms. [BarNatanReidemeisterThreeCircleLocalD.lean](../Proofs/BarNatanReidemeisterThreeCircleLocalD.lean)
checks both identities into the circle's X coefficient and the
identity out of its 1 coefficient on arbitrary cochains.

[BarNatanReidemeisterThreeMatrix.lean](../Proofs/BarNatanReidemeisterThreeMatrix.lean)
proves that the concrete differential has the abstract cancellation
matrix after changing the independent circle basis. Its square is
zero. Reindexing the retained sectors by their boundary shapes
identifies the matrices for both sides, including the suffix maps.
[BarNatanReidemeisterThreeCoordinates.lean](../Proofs/BarNatanReidemeisterThreeCoordinates.lean)
also proves that, in monomial sector coordinates, the quantum
filtration is exactly the filtration in the abstract model.

The remaining step is to factor the global tensor change of basis
into the independent circle factor and the five ordinary transforms.
Each ordinary transform stays inside its suffix-bit fiber. The
ordinary chart's tensor coefficient identity should commute with
the fiber sum, and the circle chart's tensor coefficient
factorization separates the two label slices. The identities in
`Model.transport_d` and `diagonalCore_swap` then give the concrete
inputs for the filtered cycle comparison.

## Checks

Built the matrix and its dependencies with the pinned Lean toolchain.
Replayed the matrix, the sector coordinates, and the abstract
transport with Lean's kernel checker and inspected the axioms of
the main theorems. Nix was unavailable, so the task commands used
`scripts/tasks` directly.
