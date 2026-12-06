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

## The normalized Jones specialization

[TemperleyLiebZeroJones.lean](../Proofs/TemperleyLiebZeroJones.lean)
uses the same trace in the full normalized Jones state sum over any
commutative ring where both reciprocal bracket parameters are defined
and the loop value vanishes. It specializes the repository's exact
Laurent coefficient polynomial, so the unit-Jones hypothesis forces
the trace expression to equal one.

Taking the bracket parameter two in the field with seventeen elements
gives a specific necessary equation at every braid width. This uses
the exact ring-valued Laurent evaluation developed on agent-braids'
five-strand trace branch at `12a3679`. The two Jones comparison
theorems passed kernel replay and use only the permitted axioms.

## Executable cap reduction

The right-strand normalization now computes the reduced cap word.
Recursing on the remaining width gives the one-circle indicator
without precomputed diagram tables. The proved modulo-seventeen
test uses this executable trace on the cap word of each Jones state.

Kernel checks accepted the unknot and both one-crossing stabilizations.
They rejected the positive trefoil. The cap reduction, its indicator,
and the unit-Jones test passed kernel replay and the axiom audit.
