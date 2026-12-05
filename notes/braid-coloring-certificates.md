# Nontriviality certificates from braid colorings

For a right quandle, write `x ▷ y` for the action of the over-strand
color `y` on `x`. The positive crossing sends `(x, y)` to
`(y, x ▷ y)`. The negative crossing uses the inverse of that map.
A closed braid coloring is a fixed assignment of colors on the top
strands under propagation through the word. This is the set-level
form of the trace construction for the braid action.
[Eisermann, *Knot colouring polynomials*, §4](https://arxiv.org/abs/0707.3895)

[The Lean proof](../Proofs/BraidColoring.lean) preserves nonconstant
fixed colorings under every defining move of `MarkovEquivalent`.
Cancellation uses the inverse crossing. Far crossings act on
disjoint coordinates, and right self-distributivity gives the braid
relation on three consecutive coordinates. For a cyclic permutation,
propagating through the moved block transports the fixed coloring
and preserves nonconstancy. At either signed stabilization, the
fixed-point equations force the new color to be the old rightmost
color. Conversely, duplicating this color extends every fixed point.
The one-strand unknot admits only constant colorings.

The executable `checkColoring` takes a braid and one proposed list
of colors. Acceptance proves `HasColoring` by `checkColoring_sound`,
then `not_isUnknot_of_coloring` proves that the braid cannot be Markov
equivalent to `unknot`. The check evaluates only the supplied assignment.

## Example with no nonconstant Fox coloring

[PermutationColoring](../Proofs/PermutationColoring.lean) builds
a quandle using `x ▷ y = y⁻¹xy`. For the three-strand word
`(σ₁σ₂)^5`, use the first three of these five permutations
of 0, 1, 2, 3, 4. Each permutation equals its own inverse.

| Color | Images of 0, 1, 2, 3, 4 |
| --- | --- |
| A | 0, 3, 4, 1, 2 |
| B | 2, 4, 0, 3, 1 |
| C | 3, 1, 4, 0, 2 |
| D | 2, 3, 0, 1, 4 |
| E | 3, 4, 2, 0, 1 |

The two-letter step takes `(A, B, C)` to `(B, C, D)`, then to
`(C, D, E)`, `(D, E, A)`, `(E, A, B)`, and back to `(A, B, C)`.
Lean checks each step, the nonconstant fixed assignment, and the
one-component criterion for the closure.

The Fox operation on integer lifts is `x ▷ y = 2y - x`.
Reduction modulo any positive integer commutes with the operation.
For the same braid, Lean computes the propagated integer triple as
`(2x - 2y + z, x, y)`. Its last two coordinates force all three top
residues to agree at a fixed point. Thus permutation colorings
certify this knot's nontriviality even though Fox colorings are
constant for every modulus.

For a proposed counterexample, a passing coloring certificate
would supply the nontriviality condition. Knothood and the unit
Jones coefficient equality are checked separately.
