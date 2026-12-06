# The Temperley–Lieb closure trace at loop value zero

For every braid width, Lean proves that the Temperley–Lieb relations
and two right-extension rules determine the one-circle closure trace
on cap words. A cap word reduces to zero, to a word using only the
smaller width, or to smaller-width words on either side of one
rightmost cap. The reduction uses the repeated-cap, distant
commutation, and higher-cap sandwich relations.

The graph trace assigns one to a single closed circle and zero to
every other circle count. Lean verifies the local relations directly
using the repository's smoothing-graph lemmas. Widening without a
cap adds a circle, while adding one rightmost cap and closing the
diagram removes the added strand without changing the circle count.
This proves that any operator trace satisfying these rules computes
the graph trace at every width. Vertical smoothing rows leave the
circle count unchanged in any prefix and suffix, so the trace
comparison applies to all smoothing words by retaining just their
cap generators.

[Lean proof](../Proofs/TemperleyLiebZeroTrace.lean).
The module compiled with Lean 4.36.0 and passed kernel replay.
The trace comparison depends only on propext, Classical.choice,
and Quot.sound.
