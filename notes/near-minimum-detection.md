# Jones detection within two crossings of minimum braid word length

[The Lean theorem](../Proofs/NearMinimumDetection.lean)
`Jones.isUnknot_of_jones_unit_of_length_le_gaps_add_two` proves
`IsUnknot b` when `b` satisfies `IsKnot`, its Jones coefficient
function is `oneCoefficient`, and its word length is at most its
gap count plus two. It applies at arbitrary strand count and
for every pattern of crossing signs.

The [repetition obstruction](generator-repetition-obstruction.md)
places all repeated indices in an interval of width at most two.
At the minimum length every generator occurs once, so the interval
can be empty. The next possible length is two crossings above the
minimum. Its repeated indices are either a single triple occurrence
or two adjacent double occurrences.

The trim theorems split the word at a singleton outer crossing
and give a Markov equivalence to the narrowed prefix followed by
the narrowed suffix. Keeping that order lets each step also use
[coefficient preservation](outer-jones-coefficients.md).
`jonesCoefficient_reduce_interval` carries both statements along
the entire sequence. The resulting word has at most three strands,
and the [three-strand theorem](three-strand-automatic-detection.md)
proves that its unit Jones coefficient function forces the unknot.
