# Reduced Khovanov saddle faces

Cut the outgoing edges of the four sources belonging to the two crossings.
Since every vertex of the uncut graph has one predecessor and one successor,
each component after cutting is either an unaffected cycle or a path with
one cut head and one cut tail. The direction alternates between columns as
in the exact saddle proof. Number the paths by the four tails. Following
a new outgoing edge and then its cut path determines a permutation of the
tails. It models connectivity between those paths in each resolution.

An enhanced resolution labels every component by `1` or `X`. The finite
edge test imposes the multiplication or comultiplication rule on the
components of the two ports and keeps all unaffected labels. Kernel
reduction checks the two orders on the 24 permutations and 16 label
assignments. The check compares lists up to permutation, so it preserves
repeated outputs. Extending labels from the tails with the same background
outside the cut recovers exactly the full outputs. The mark may lie on
any of the cut paths or in the background. In both cases an input marked
`X` yields only outputs marked `X`.

`Face.mem_stepImages` specifies the allowed outputs, and
`Face.commute_of_enumerations` transfers the full face identity to any
duplicate-free edge lists meeting that specification. `CubeSteps` weights
each edge by the parity of the number of earlier raised coordinates. The
two paths through each face have opposite signs. The coefficient of the
second differential is therefore zero over the integers. With unsigned
coefficients the same paired paths cancel modulo two.

The local construction of `stepImages` depends on the face. The diagnostic
edge implementation still needs an agreement proof with the output
specification, followed by an instantiation of `CubeSteps` for the whole
braid. The grading and Euler identities also remain separate.

## Lean checks

- `lake build Proofs.BraidFaceDifferential Proofs.CubeDifferential Challenge`
  passed with Lean 4.36.0. The challenge statement still has its original
  proof placeholder.
- Separate `lake env leanchecker -v` invocations replayed
  `Proofs.BraidFaceDifferential` and `Proofs.CubeDifferential`.
- `#print axioms` on the reduced face, edge-enumeration face,
  integral square-zero, and modulo-two square-zero theorems found only
  `propext`, `Quot.sound`, and, where used, `Classical.choice`.
