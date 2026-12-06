# Signed conflict covers in arbitrary smoothings

An initial smoothing need not be constant. Each eligible crossing that
would split a circle has a side determined by its saddle band. Lean shows
that switching a list of distinct loops on one side increases the circle
count by the length of the list. Pairwise compatibility is symmetric for
distinct loops. On a selection from the two sides, independence therefore
reduces to compatibility of all cross-side pairs.

For a fixed selection on the left, the right choices are subsets of the
loops compatible with that selection. Their signed sum vanishes whenever
this list is nonempty. The surviving left choices cover every eligible
right loop by conflict. Either side can serve as the left side, which also
shows that one eligible isolated loop forces the signed sum to vanish.

This gives a formula for the independent part of the near-endpoint state
sum after a nonloop switch. Each term in that part can be evaluated using
the conflict graph in the resulting smoothing. The theorem applies to any
list of eligible crossings. [Signed cover theorem](../Proofs/SmoothingConflictCovers.lean)

The two new modules compiled with Lean 4.36.0 against the combined
corner-conflict and four-switch sources. Independent kernel replay and
the axiom audit passed for the same-side, signed-cover, and isolated-loop
theorems. All three use only Comparator-permitted axioms.
