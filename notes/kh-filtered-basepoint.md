# Basepoint independence of the reduced Bar–Natan filtration

The comparison allows any vertices of the braid grid, including its
closure endpoints. On each resolution, `moveMark` preserves the old
idempotent labels if the new marked circle has color X and complements
all labels otherwise. Applying it with the original mark recovers the
original labels. This identifies the alternate state bases using the
existing `ConcreteCube.State` index. At every grid vertex the relabeled
color is the original color or its complement, determined by the color
at the new mark. The free-coordinate test still agrees with the original
one, and changing a free coordinate retains all relabeled grid colors.

When two marks lie on distinct circles, the mark-change matrix factors
into the keep and complement branches. On a circle away from both
marks, the keep branch becomes the identity, and the complement branch
sends 1 to 1 and X to X plus 1. The old free label contributes the
input weight, and the new free label contributes the output weight.
Only the input 1 and output X combination could drop the degree by two.
Both branches contribute then. Their sum cancels the identity on the
other circles, so every remaining term increases their degree by at
least two. If the marks share a circle, the two bases agree there.

The cube comparison uses the common idempotent differential and the
involutive changes of basis at the two marks. `rebase_chain` commutes
with the differentials, `rebase_back` makes the maps inverse, and
`rebase_filtered` controls degree in both directions. The original
mark recovers the existing monomial differential and quantum grading.
Since the maps leave the common idempotent cochain unchanged, cycles
with canonical coefficient one transfer both ways, proving
`canonical_basepoint` on knot braids.

For braid cycling, the next comparison is rotation of the closed
smoothing graphs at matching marked vertices, including the reindexing
of crossing bits and the resulting correspondence of enhanced states.
The basepoint theorem then allows the mark to return to the repository's
chosen vertex after rotation. Artin move invariance and the general
Jones detection question remain open.

## Checks

- `lake build Proofs.BarNatanBasepointCube Challenge` passed on Lean
  4.36.0 and reported the existing `Challenge.goal` placeholder.
- `lake env leanchecker -v` replayed `Proofs.KhovanovChainBasis`,
  `Proofs.KhovanovLinearization`, `Proofs.BarNatanConjugation`,
  `Proofs.BarNatanBasepointTensor`, and `Proofs.BarNatanBasepointCube`.
- `#print axioms` checked the tensor matrix and degree statements, the
  chain isomorphism, and the canonical threshold theorem against
  `comparator.json`.
