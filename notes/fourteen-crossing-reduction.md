# Fourteen-crossing reduction

`Jones.FourteenCrossing.reduce_to_unsigned_orders_or_middle_split` uses detection through thirteen crossings to eliminate every shorter representative. A surviving word has fourteen letters, five or seven strands, and each generator appears at least twice. The knot permutation gives the parity restriction on the strand count. Coxeter normal order and the established cyclic, reflection, and reversal reductions give the unsigned cover.

A separated core is detected unless it has seven strands and the split is between its two middle generators. For every other split, the overlap factors have unit Jones coefficients, and the length and parity bounds give a factor covered by one of the checked overlap removals. At the middle split the two factors each have four strands, seven crossings, unit Jones coefficients, and repeated generators. The resulting overlap has an equivalent unknot claim.

Built `ThirteenCrossingReduction`, `FourteenCrossingReduction`, and `FourteenCrossingOrderCover` with the pinned Lean 4.36.0 toolchain. Rechecked the theorem bodies in the kernel. The cover depends on `propext`, `Classical.choice`, and `Quot.sound`.

The middle overlap and the unsigned order families are the remaining cases. The theorem supplies a reduction at fourteen crossings. The detection theorem applies through thirteen crossings.
