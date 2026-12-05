# Canonical filtration under inverse-crossing cancellation

The local cube of an adjacent inverse pair has four sectors. The
oriented sector has two through rows and gives the original enhanced
states. The sector with both cap–cup smoothings has the same boundary
diagram as the upper sector and one extra circle. The small prefix
checks identify its two vertices, and the reductions extend over
every braid suffix. The closure permutation loses two identical
transpositions, so the move preserves knot status.

The original quantum degree agrees with the through sector. Adding
the extra circle with label 1 gives the same degree as the upper
sector, while adding X drops it by two. The tensor change of basis
factors over the extra circle. Thus copying both idempotent labels
conjugates to monomial label 1 insertion. The suffix differential
commutes with both comparisons.

For an original cycle, the differential of its through-sector
insertion is supported in the upper sector. It is itself a cycle
by square-zero. The differential of its interior-circle correction
is exactly that upper-sector residual. The sum is a cycle in the
same filtration step. The correction has zero coefficient at the
canonical state, which lies in the through sector, and the oriented
insertion preserves that coefficient.

The construction works in both sign orders, giving a lower bound
after inserting the pair. Applying it to the mirror gives the
opposite inequality, since mirroring negates the canonical quantum
level. Cycling the preceding prefix to the end and back proves the
comparison in an arbitrary context.

The adjacent three-crossing relation remains to establish full Artin
invariance of the canonical filtration. The general Jones detection
problem still needs a mechanism that links the polynomial constraint
to a certificate of unknotness or a checked counterexample.

## Checks

- `lake build Proofs.BarNatanFilteredInverseCancellation Proofs.BarNatanFilteredDistant Challenge`
  passed on Lean 4.36.0. The existing `Challenge.goal` placeholder was
  reported.
- `lake env leanchecker -v` replayed the eight new sector and lift
  modules, the six modified supporting modules, and
  `Proofs.BarNatanFilteredInverseCancellation`.
- `#print axioms` checked the interior-circle geometry, change of
  basis, cycle lift, knot criterion, and canonical comparison against
  `comparator.json`.
