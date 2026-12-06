# Fourteen-crossing reduction

`Jones.FourteenCrossing.reduce_to_unsigned_orders` uses detection through thirteen crossings to eliminate every shorter representative. A surviving word has fourteen letters, five or seven strands, and each generator appears at least twice. The knot permutation gives the parity restriction on the strand count. Coxeter normal order and the established cyclic, reflection, and reversal reductions give the unsigned cover.

A separated core factors into an overlap of unit-Jones knots. Away from the middle split of a seven-strand word, length and parity give a factor covered by the earlier overlap removals. At the middle split both factors have four strands, seven crossings, and repeated generators.

The middle split uses the lower factor. Cycling the prefix before its first crossing on the shared strand lifts to the overlap and gives 58 eligible unsigned orders beginning with that crossing. For each sign assignment Lean checks the integer trace obstruction or replays signed Artin moves and cycles supported away from the shared strand. The replay either shortens the lower factor or exposes a singleton generator whose multiplicity is preserved in the full overlap. Its collapse then shortens the full braid.

The modules were built with pinned Lean 4.36.0. The order cover and overlap shortening were rechecked in the kernel and use only the permitted axioms. The two unsigned order families still require signed checks for a detection result at fourteen crossings.
