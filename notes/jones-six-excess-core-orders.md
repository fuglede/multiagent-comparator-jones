# The remaining cyclic orders at six excess crossings

At a separated neighboring pair, cycling and distant commutations
form an overlap on one shared strand. Both factors are unit-Jones
knots. Each factor has at least twice as many crossings as gaps and
its word length has the same parity as its gap count. For positive
factor widths with total at most six gaps and six excess crossings,
these inequalities force a one-gap factor or a doubled two-gap
factor.

A one-gap unit-Jones factor can already be removed. In the doubled
two-gap case, the knot's four indices alternate. One of the two
consecutive triples admits a signed braid relation, except when both
generators have constant opposite signs. The coefficient obstruction
rules out that exception for unit Jones. The signed relation gives a
singleton on one of the two gaps. The relative destabilizations
remove it from the overlap, keeping the other factor attached.
The smaller overlap now has a one-gap unit-Jones factor, so it too
can be removed. The other factor has at most nine crossings in
either case, and the nine-crossing theorem finishes the argument.
[Factor removal](../Proofs/DoubledSmallFactor.lean) ·
[Separated detection](../Proofs/SixExcessSeparated.lean)

Without a separated pair, the cyclic adjacent projections have the
following representatives. The symbols `L` and `R` denote the lower
and upper generators. Interchanging them gives the rows with reversed
multiplicities.

| Multiplicities | Orders up to cyclic rotation |
| --- | --- |
| 2 and 2 | `LRLR` |
| 2 and 3 | `LRLRR` |
| 2 and 4 | `LRLRRR`, `LRRLRR` |
| 3 and 3 | `LLRLRR`, `LLRRLR`, `LRLRLR` |

Lean proves the equivalence between a separated word and a cyclically
sortable adjacent projection. The table check enumerates only binary
words of lengths four, five, and six. On six strands there is exactly
one tripled generator. On five strands there is one quadrupled
generator or there are two tripled generators.
[Trace equivalence](../Proofs/AdjacentTrace.lean) ·
[Finite orders](../Proofs/SixExcessTraces.lean)

Choose a representative of minimum width among those with the
original crossing excess. Singleton reduction then forces every
multiplicity to be at least two. At any doubled boundary generator
with at most three crossings at its neighbor, one of the two cyclic
arcs between the boundary crossings contains exactly one neighbor.
The signed braid reduction forces constant sign at that boundary.
When the neighbor is also doubled, both arcs force its signs to be
constant and opposite to the boundary sign.
[Boundary signs](../Proofs/BoundaryDoubleReduction.lean) ·
[Combined reduction](../Proofs/SixExcessCoreOrders.lean)

A separate exploratory Lean run constructed unsigned words by adding
one generator at a time according to the adjacent traces. It filtered
by closure permutation and grouped words by distant commutations and
cycles, with at most 2,500 exploration steps per orbit. It found 46
unsigned representatives on five strands and nine on six strands.
These counts guide the next reduction. The construction and the
orbit cover used for the counts still need proofs.
