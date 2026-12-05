# Square zero for the reduced braid Khovanov differential

The basis consists of a smoothing bit vector and a vertex coloring
constant on each circle. The top vertex in column zero is labeled X.
Colors outside the finite diagram grid are fixed to false, so each
enhanced resolution has one representation.

For an edge, color each circle in the target resolution once, then retain
the assignments satisfying the saddle coefficient and unchanged-circle
conditions. The definition uses the two resolutions and the two
saddle sources. Its output specification agrees with the local
saddle-face enumeration. Raising two distinct coordinates produces
exactly the four resolutions of that face, so the two unsigned paths
agree with multiplicities. This instantiates the generic signed
cancellation theorem over the integers and its unsigned version
modulo two.

The basis enumeration is executable. The uniform differential uses
classical tests of the saddle relation. Its coefficients still need
an agreement proof with the executable diagnostic edge list. The
homological degree rises by one. Quantum-degree preservation remains
to be shown. The state table is equal to the one already used by the
Euler normalization.

## Checks

- Task lint and the targeted build of `Proofs.BraidCubeStates` and
  `Challenge` passed on Lean 4.36.0.
- Individual `leanchecker -v` invocations replayed
  `Proofs.BraidCubeDifferential` and `Proofs.BraidCubeStates`.
- The axiom audit of the two square-zero identities, homological degree,
  state table, and duplicate-free enumeration reported only
  `propext`, `Quot.sound`, and, where used, `Classical.choice`.
- Small Lean checks found one generator for the one-strand unknot,
  three for its positive stabilization, and fifteen for each of the
  positive and negative trefoils. The unknot and positive trefoil
  counts agree with the reported diagnostic chain ranks.

## Verification on the task branch

The merge into `main` at `657dae3` passed the repository's full
`scripts/check` gate. The claimed checkout reproduced the targeted
`Proofs.BraidCubeStates` build and replayed `ResolutionLabeling`,
`BraidCubeDifferential`, and `BraidCubeStates` with Lean's kernel
checker. The audit covered the saddle output specification, both
square-zero identities, basis uniqueness, state table, and the
homological edge degree. Task lint and the whitespace check passed.
