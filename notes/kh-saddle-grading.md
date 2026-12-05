# Quantum grading at one braid saddle

The two smoothing graphs come from exchanging two permutation
successors. The cut graph has two distinct components at their sources.
One reconnection leaves these components separate and the other joins
them. The classification applies to either direction of a smoothing
change and uses only the crossing being changed.

The circle weight sums the label degrees, with 1 contributing +1 and
X contributing -1. It is independent of the order of the component
partition and of the choice of a vertex from each component. Components
that miss both cut paths contribute equally to the source and target
weights. Multiplication and comultiplication lower the total weight by
one on every nonzero term. The same rules preserve the marked X,
whether its cut path participates in the saddle or lies outside it.

Adding one to the circle weight gives the reduced label degree. On an
uphill edge the cube height increases by one, so the normalized quantum
shift increases by one and the quantum degree stays fixed.

A local Lean integration applied this result to `edge` in
`proposal/kh-concrete-braid-cube` at commit `d320ac74`. The theorem
`edge_bidegree` in that integration gives the full bidegree of each
executable edge. The current proposal keeps the single-saddle theorem
independent of the executable enumeration, which is under separate
review. The diagnostic bit-mask implementation still needs an edge
agreement proof.

## Checks

- `lake build Proofs.BraidSaddleGrading Proofs.BraidFaceDifferential Challenge`
  passed with Lean 4.36.0.
- Individual `leanchecker -v` invocations replayed
  `Proofs.BraidSaddleGrading` and `Proofs.BraidFaceDifferential`.
- The connectivity and saddle grading theorems use only
  `propext`, `Quot.sound`, and `Classical.choice`.
- The local bidegree application compiled and passed targeted replay.
