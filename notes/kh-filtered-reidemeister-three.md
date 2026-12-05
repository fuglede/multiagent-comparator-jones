# The filtered three-crossing braid relation

[BarNatanReidemeisterThreeTensor.lean](../Proofs/BarNatanReidemeisterThreeTensor.lean)
factors the global tensor over the fixed-suffix fibers of each local
sector. Ordinary state transport gives a permutation of the
corresponding fibers and preserves their tensor coefficients. The
outer-sector fiber consists of two circle labels over each ordinary
state. Its tensor sum gives the required independent circle factor.

[BarNatanReidemeisterThreeMonomial.lean](../Proofs/BarNatanReidemeisterThreeMonomial.lean)
uses this factorization to transport the cancellation matrix to the
monomial coordinates. The two retained matrices stay equal after
exchanging the local shapes because the ordinary basis changes
commute with that exchange. The monomial differential supplies
square zero and preservation of the quantum filtration.

[BarNatanFilteredReidemeisterThree.lean](../Proofs/BarNatanFilteredReidemeisterThree.lean)
reads the canonical coefficient by applying the ordinary tensor on
the all-zero local sector. The state chart carries that canonical
state across the relation. The abstract cancellation now compares
cycles with that coefficient at every filtration threshold. Moving
the prefix to the end by braid cycling extends the result to the
positive adjacent relation in any context.

## Checks

Built the filtered theorem and its dependencies with the pinned
Lean toolchain. Replayed the tensor, monomial, and filtered theorem
modules with Lean's kernel checker and inspected the axioms of their
main declarations. Nix was unavailable, so task commands used
`scripts/tasks` directly.
