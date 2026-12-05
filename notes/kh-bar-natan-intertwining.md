# Bar–Natan intertwining on braid cochains

For two valid labelings of a resolution, the tensor change-of-basis
coefficient is the pointwise condition that every source label `X`
remains `X`. The condition is invariant under choosing circle
representatives by reading it at every vertex.

The ordinary deformation and the diagonal saddle both fix the labels on
unchanged circles. During a composite, this fixes the intermediate
background to the input labeling when the saddle is applied first, and
to the output labeling when the basis change is applied first. In each
case the pointwise condition on the unchanged circles is the same. The
finitely many intermediate local labels are recovered from their values
at the two sources. One smoothing joins those sources, so its two local
values agree. A cut component containing the mark must have label `X`.
The local identity uses case analysis on seven Booleans for the split or
merge, the two mark conditions, and the two pairs of endpoint labels.

On the full cube, the basis matrix is block diagonal with respect to the
crossing choices. Each composite along a given coordinate is supported on
its two adjacent smoothings, so the single-edge calculation applies.
Summing the equalities proves the chain identity. This transfers square
zero and the canonical homology coefficient to the ordinary circle
basis. The quantum correction raises filtration by two, so in each
filtration quotient only the ordinary differential acts.

The remaining problem is to extract constraints on ordinary homology
under the Jones coefficient hypothesis. One approach is to transfer the
filtered correction through graded pivot cancellation and identify the
possible supports of the induced higher-degree entries.

## Checks

- `./scripts/tasks lint`
- `lake build Proofs.BarNatanFilteredComplex`
- Kernel replays of the five new modules and the changed linearization
  and cube basis modules
- `#print axioms` on the local and full intertwining identities, square
  zero, the associated graded calculation, and the two inverse maps
