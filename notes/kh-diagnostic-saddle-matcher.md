# Verification of the diagnostic saddle matcher

A braid smoothing edge gives two partitions of the same vertex grid.
The finer partition has two distinguished circles. Their union is a
circle of the coarser partition, and all other circles have identical
vertex sets in both partitions. The fine circle count exceeds the
coarse count by one.

The diagnostic matcher has two loops. The first finds the coarse circle
containing the head vertex of each fine circle, checks containment of
the entire fine circle, and adds its index to that owner's array entry.
The proof identifies each entry with the corresponding filtered list of
fine indices. The second loop classifies each owner list. Exactly one
list has length two. The other entries yield the unchanged index pairs.
The partition count comparison chooses the merge or split direction.

The proof targets the exact range loops in the independently reviewed
diagnostic implementation at commit `36a3d34`. The branch exposes the
circle and saddle declarations so the proof can live in separate modules.
The mask theorems characterize each output bit and relate the changed
bits to the same Frobenius rule used in the executable graded cube.
The remaining work is to compare the mask encoding and the full
differential with that cube, then verify the rank computation.

## Checks

- Task lint and the targeted Lake build of
  `Proofs.KhovanovDiagnosticSaddleMatcher`,
  `Proofs.KhovanovDiagnosticMaskRules`, and `Challenge` passed on
  Lean 4.36.0.
- Individual `leanchecker -v` invocations replayed the two new
  diagnostic proof modules.
- The axiom audit of the braid matcher, the merge and split rules, and
  split output distinctness found only `propext`, `Quot.sound`,
  and `Classical.choice`.
