# State charts for the adjacent three-crossing relation

[BarNatanReidemeisterThreeStates.lean](../Proofs/BarNatanReidemeisterThreeStates.lean)
constructs the state maps from the local component projections. The
ordinary transport is reversible, fixes the exterior colors and
suffix code, and preserves the quantum degree after the local height
shift. It also transports the canonical state between all-zero
sectors. Inserting a labeled circle in the first sector produces an
outer-sector state, with a reversible inverse given by forgetting
and reading the circle label. The degree shift is zero for X and
two for 1. The basis-change tensor factors as the ordinary tensor
coefficient times the scalar coefficient of the interior label.

[BarNatanReidemeisterThreeCircleEdges.lean](../Proofs/BarNatanReidemeisterThreeCircleEdges.lean)
checks both splits and the merge in these state coordinates. At each
edge, precisely one circle idempotent is selected over matching
ordinary colors. Summing the two possible idempotent outputs therefore
gives the identity on the ordinary labels for the X coefficient of
either split. Summing the two idempotent inputs gives the identity
on the ordinary labels for the merge from the label 1.

The next comparison should carry the suffix differential through the
ordinary and circle charts, identify the retained saddle maps on
matched sectors, and instantiate the previously checked abstract
filtered cycle theorem. The calculation of the circle entries uses
idempotent coordinates on the ordinary components, so that comparison
also needs the tensor change of basis on those components.

## Checks

Built the state charts, circle edges, and abstract cancellation with
the pinned Lean toolchain. Replayed both new modules with Lean's kernel
checker and inspected the axioms of their main declarations. Nix was
unavailable, so the task commands used `scripts/tasks` directly.
