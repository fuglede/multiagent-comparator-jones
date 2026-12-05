# Graded reduced Khovanov chain basis

The basis lists all resolutions from `cubeStates`. For each resolution
it uses the ordered component lists of the closed row graph. The unique
circle containing the mark at `(0, 0)` receives X and every other circle
receives either 1 or X. Comparing the initial routing and then the
remaining rows shows that the resolution enumeration has no duplicates.
At each resolution, the label enumeration also has no duplicates.

A labeling gives a Boolean coloring of the vertices, with false used
outside the grid. Conversely, the first vertex of each component reads
its label from any coloring that is constant on components and assigns
X to the mark. The component partition proves that the maps are
inverse. This supplies the input representation used in the
[saddle-face proof](../tasks/kh-saddle-face-certification.md).

The free labels contribute quantum degrees of plus or minus one.
The reduced label degree is the total number of circles plus one
minus twice the number of X labels. Counting at each quantum degree
gives the existing `labelCoefficient` recurrence with one free label
per unmarked circle. The signed sum over the actual basis then gives
`reducedChainEulerCoefficient` and hence the Jones coefficients.

Verified with `lake build Proofs.KhovanovChainBasis` and
`lake env leanchecker -v Proofs.KhovanovChainBasis`. Two small Lean
checks give one basis element in degree `(0, 0)` for the unknot and
15 basis elements for the positive trefoil. The axiom audit found
only `propext`, `Quot.sound`, and `Classical.choice`.
