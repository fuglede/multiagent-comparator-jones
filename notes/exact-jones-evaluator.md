# Exact Jones evaluation in Lean

Build the proof modules with `lake build`. The evaluator takes the number of
strands followed by the word in row order as signed one-based generator
indices. For instance, a positive trefoil is `2 1 1 1`.

```sh
lake env lean --run scripts/evaluate-jones.lean 2 1 1 1
lake env lean --run scripts/evaluate-jones.lean --verify 3 1 -2 1 -2
lake env lean --run scripts/evaluate-jones.lean --self-check
```

The result lists nonzero `(exponent, coefficient)` pairs in increasing
exponent order. The variable is `A` with `t = A⁻⁴`. A positive crossing
contributes the vertical monomial `A` and the cap and cup monomial `A⁻¹`.
A negative crossing reverses the weights. The normalization is
`(-1)^w A^(-3w)` for the writhe `w`, and the empty one-strand word gives 1.

## Transfer across a row

A boundary matching records the partner of each top endpoint and each endpoint
at the current row. The initial matching connects equal columns. A vertical
smoothing leaves the matching unchanged. For a cap and cup, first consider the
two current endpoints. If they are partners, their path closes a circle and
contributes `-A² - A⁻²`. Otherwise the cap pairs their former partners. The
new cup pairs the two current endpoint positions in both cases.

The transfer combines Laurent coefficients of equal matchings after each row.
Its coefficient at a given matching includes the factors for circles closed so
far. At the end, closure identifies the top and bottom points at each column.
The evaluator counts the resulting circles by merging labels, adding a loop
factor for each circle beyond the first. Its matching transfer and closure
count are independent of `bracketStates` and `componentCount`.

## Verification

Lean proves `Jones.ExactEvaluator.referencePolynomial_correct` for every braid
and every integer exponent. It identifies the sparse accumulation of the
reference states and loop polynomials with the defining coefficient sum in
`Statement.lean`. If the transfer and reference lists agree on a word, then
`fastPolynomial_correct_of_eq` gives coefficient equality at every exponent
for that word. General equivalence of the matching algorithm and the row graph
remains a formalization obligation.

The self-check compares complete coefficient lists for all 360 words of length
at most three on one through four strands, including unreduced words. It also
checks exact expected lists for 13 fixtures covering unlinks, both stabilization
signs, Hopf links, trefoils and their mirrors, the figure-eight knot, and an
adjacent cancellation. The `--verify` option compares the two lists for a
specific input. It runs the direct state sum, which has two choices per row.
