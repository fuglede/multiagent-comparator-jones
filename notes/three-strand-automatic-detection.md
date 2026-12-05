# Jones detection through three strands

`Jones.TL₃.detectsUnknot_of_gaps_le_two` proves that any braid on at
most three strands has unknot closure if its normalized Jones coefficient
function is `oneCoefficient`. The theorem applies directly to the
definitions in `Statement.lean` and needs no knothood hypothesis.

## From smoothing states to the Burau trace

`ComponentFrontier` proves a row-by-row recurrence for the component
partition. It removes vertices that future edges cannot touch and keeps
a slot for each closed component. `ComponentLayout` proves that
reordering components or the vertices within them preserves the
recurrence. `ComponentRelabel` proves the corresponding compatibility
with injective vertex renumbering.

For three strands, the retained boundary partition is either the
identity matching or a cap and cup at adjacent positions. There are four
cap-and-cup matchings. A cap-and-cup row closes a loop precisely when its
cap coincides with the current bottom cup. `ThreeStrandSmoothing`
checks the local transitions and proves that the recurrence gives the
defining component count on every smoothing state.

In `ThreeStrandBurauCoefficients`, the identity and the two
cap-and-cup matrices act on Laurent coefficient columns. The
cap-and-cup maps satisfy the loop and triple-product relations, so
the matrix trace and the state sum satisfy the same recurrences for
every matching. The through matching contributes the extra two
monomials. With `t = A⁻⁴` and writhe `w`, the result in
`Jones.TL₃.jonesCoefficient_burau` is the coefficient version of

```text
V(t) = (−sqrt(t))^w (t + t⁻¹ + tr(Burau_t(β))).
```

This formalizes the trace identity in the
[Burau trace proposal](https://github.com/fuglede/multiagent-comparator-jones/tree/proposal/three-strand-burau-trace).

## Specialization and Markov reduction

Each term of the unnormalized trace lies at an exponent divisible by
four in `A`. The normalized constant coefficient is one, so the writhe
must be even. Writing it as `2k`, the unit-polynomial hypothesis forces
the unnormalized trace expression to be the single monomial
`t^(-k)`. `SparseLaurentEvaluation` proves rational evaluation respects
pointwise coefficient equality and commutes with the sparse shift
operation.

At `t = 4`, multiplication by `(-2)^(2k)` gives the normalized value
one. At `t = -1`, the trace expression has square one. The
[Burau reduction](three-strand-burau-reduction.md) converts these two
specializations into a Markov proof. The result handles all
three-strand words, including arbitrary lengths and sign patterns.
The existing two-strand result covers the remaining widths.

The proof makes no use of Stoimenow's classification or the
Xu–Bennequin geometric input. It establishes the bounded-width
restriction of the challenge. The unrestricted Comparator goal remains
open.
