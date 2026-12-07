# Hopf clasp and the two-component unlink polynomial

The diagram is Figure 1 of Eliahou–Kauffman–Thistlethwaite, with the two
boxes filled as in Section 4.1 and Figure 6. The four horizontal and
vertical basis closures are those of Proposition 2.1′. [Paper](../background/papers/eliahou-kauffman-thistlethwaite/paper.pdf)

## Endpoint connections

Read the central clasp as a four-strand braid. Each cabled crossing uses
the zero-based gap indices `[1, 0, 2, 1]`, so the clasp has eight crossing
rows. Columns 0 and 1 belong to the first box and columns 2 and 3 belong
to the second. Within a slot, its north-west and south-west ports attach
to the two top endpoints. Its north-east and south-east ports attach to
the corresponding bottom endpoints. The through pairing connects each
top endpoint to its bottom correspondent. The cap-and-cup pairing
connects the top pair and the bottom pair separately. The implementation
represents a cap-and-cup slot as a fixed outer cap-and-cup row in the
cyclic closure.

Each tangle port is recorded explicitly at an elementary crossing. The
horizontal sum connects the east ports of the first box to the west ports
of the second, preserving their north/south order. The vertical sum
connects the south ports to the north ports, preserving their west/east
order. The box for `5·1·2` is the horizontal sum of `2` after the vertical
sum of `5` over `1`. The second box has the same wires with the signs of
all eight crossings reversed. The closed graph therefore has 24
crossings. At each crossing the two ports on opposite diagonals are joined
in the underlying, unsmoothed graph.

## Lean checks

`claspBasisPolynomial_correct` relates the four basis computations to the
row state sum in `Statement.lean`. Each uses 256 clasp smoothings, with
circle counts from the verified fourteen-state four-strand model. The
through-through entry is

\[
-A^{-14}-A^{-6}-2A^{-2}-2A^2-A^6-A^{14}.
\]

With \(\delta=-A^2-A^{-2}\), the mixed entries are \(\delta^2\) and the
cap-and-cup entry is \(\delta\). `evaluate_claspBracket` gives the
bilinear pairing obtained by extending these four endpoint cases.

For each of the two eight-crossing boxes, Lean checks all 256 open
smoothings directly from the port graph. Each smoothing leaves one of
the two claimed boundary pairings. The evaluation counts interior circles
before adding the monomial weight to that pairing's Laurent coordinate.
`fiveOneTwo_diagram_bracket` and `mirror_fiveOneTwo_diagram_bracket`
check the two resulting vectors against the Laurent tangle operations.
Combining them in the clasp pairing gives exactly \(\delta\). The computation
contracts the three parts separately and uses 256 states per part and
evaluation of the clasp's four endpoint cases.

`ll₂_component_count` counts two components in the unsmoothed closed
endpoint graph. The orientation certificate follows the directed strands
through the clasp and the two boxes. Each box wire joins ports of opposite
directions, and the orientations agree at every attachment. The clasp
contributes zero writhe and the mirrored boxes' contributions cancel.
`ll₂_coefficient_eq_twoUnlink` therefore agrees at all exponents with
`jonesCoefficient ⟨1, []⟩`, the two-component unlink in the challenge model.

There is a separate task for constructing a braid word for this link and
certifying nontriviality. The result here certifies the bracket, oriented
normalization, and component count of the stated diagram.
