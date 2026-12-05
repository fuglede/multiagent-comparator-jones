# The thirteen-crossing reduction

`reduce_thirteen_to_nonseparated_core` assumes detection through twelve crossings. A remaining knot at thirteen crossings has three or five gaps. The one-component closure forces the gap count to have the parity of the crossing count. Three-strand detection removes lower widths, and six-excess detection removes gap counts of seven and higher.

A singleton generator or a reducible doubled boundary returns to the twelve-crossing assumption. The other boundary cases give the checked sign constraints. A separated pair of neighboring generators yields two overlapping knot factors with unit Jones polynomial. A one-gap factor can be removed at any length. For a split with two and three gaps, repetition and parity put at most six crossings in the two-gap factor. The existing four- and six-crossing factor removals then apply. Reversal and horizontal reflection transfer the six-crossing removal to the other end.

Lean checks the reduction for all knot braids at this bound and the stated hypotheses. The unseparated four- and six-strand cores are the remaining cases. [Reduction](../Proofs/ThirteenCrossingReduction.lean)

`reduce_thirteen_to_normal_core` further chooses an adjacent-projection normal representative. Its unsigned order is minimal under normalized rotations, horizontal reflection, and reversal, and is least among normal words of the same length reachable by Markov moves. Every generator occurs twice plus its multiplicity in a list of (13 - 2n) extra crossings, where (n) is the gap count. The two widths therefore have seven and three extra crossings, respectively.

`reduce_thirteen_to_unsigned_orders` uses the completed twelve-crossing theorem. It assembles a finite list from the adjacent projections whose cyclic rotations fail the separation test. It filters by the closure permutation and the symmetry bounds, and Lean proves that the resulting unsigned list contains a representative of every surviving case. The signed cover at thirteen crossings remains open. [Unsigned cover](../Proofs/ThirteenCrossingOrderCover.lean)
