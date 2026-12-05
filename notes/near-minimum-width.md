# Width reduction two crossings above the gap count

[GeneratorRepetition](../Proofs/GeneratorRepetition.lean) classifies
the multiplicities of a knot word whose length is its gap count
plus two. One generator occurs three times or two adjacent generators
occur twice. Every other index occurs once.

[LeftDestabilization](../Proofs/LeftDestabilization.lean) removes a
singleton outer generator by a Markov destabilization. Each removal
reduces the gap count and the word length by one and preserves the
multiplicities of the remaining generator positions. The interval
form of the theorem removes all singleton generators outside a
selected contiguous block.

[NearMinimumWidth](../Proofs/NearMinimumWidth.lean) selects the
interval containing the repeated indices. It produces either a
two-strand word of length three or a three-strand word of length
four, together with a proof of Markov equivalence to the original
arbitrary-width braid.

For Jones detection in this length class, the remaining comparison
is equality of the normalized coefficient functions across the
singleton trims. The reduced words have bounded length as well as
bounded width.
