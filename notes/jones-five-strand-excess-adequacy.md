# Adequacy of the remaining five-strand profiles

The doubled boundary reductions leave four sign profiles. Each
has two positive generators and two negative generators, with two
crossings per generator. The writhe is zero. In each profile one
sign class consists of two distant generators. Choose the constant
smoothing state in which crossings of that sign use cap-and-cup
rows. All other rows are vertical.
[Boundary reduction](../Proofs/BoundaryDoubleReduction.lean)

Deleting vertical rows preserves the circle count. The cap-and-cup
rows on the two distant generators commute, allowing the two copies
of each to be grouped. This state has five circles. Flipping one of
the cap-and-cup rows leaves three such rows and gives four circles.
Flipping a vertical row introduces a fifth cap-and-cup row. Rotate
that row to the front, then group the other four. The resulting
diagram again has four circles. Lean checks the counts on these
normalized diagrams of at most five rows.
[Smoothing counts](../Proofs/FiveStrandAdequacy.lean)

Adequacy at the chosen constant state makes the corresponding
Jones coefficient nonzero. Its degree is nonzero since the word
is nonempty and the writhe is zero. The equivalence for crossing
excess at most four therefore requires only the seven-crossing
four-strand family. That remaining family has one generator of
multiplicity three and two of multiplicity two.
[One-sided criterion](../Proofs/KhovanovAdequacy.lean) ·
[Detection equivalence](../Proofs/FiveStrandAdequacy.lean)
