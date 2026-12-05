# Jones coefficients across a singleton outer trim

Fix the smoothing choices before and after the unique crossing
involving the outermost strand. [OuterResolution](../Proofs/OuterResolution.lean)
compares both resulting closure graphs with the narrower graph.

The projection contracts the singleton crossing row and removes the
outer column. In the vertical smoothing, the outer column is a
connected fiber over an isolated target vertex and contributes one
extra circle. In the cap-and-cup smoothing, the path around the outer
column connects its two endpoints at the deleted row. The projection
contracts this path to the adjacent vertex, so the circle count is
the count in the narrower graph. These statements hold for either
outer column and at every position of the singleton crossing.

For a crossing with sign exponent `s`, the local terms have weights
`A^s` and `A^(-s)`. The circle count comparison pairs their
contributions as `A^s δ + A^(-s) = -A^(3s)`, where
`δ = -A² - A⁻²`. This is the factor canceled by adding that crossing
to the writhe normalization.

[OuterJonesCoefficients](../Proofs/OuterJonesCoefficients.lean)
proves the resulting equality directly for every integer coefficient
in the defining state sum. The narrowed braid retains the order of
its surviving crossings.
