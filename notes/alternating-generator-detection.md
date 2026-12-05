# Alternating generator signs

A word has this sign pattern if each generator that occurs has a
uniform sign, and two adjacent generators that occur have opposite
signs. In a knot braid every generator occurs. The pattern includes
the four-strand words with signs (+,-,+) assigned to their successive
generators.

## Adequacy

At either constant corner of the zero/one cube, distinct generators
used for cap-and-cup smoothings occupy disjoint column pairs. The
exact saddle classification then gives the circle change at every row.

- If the vertical row's generator has no cap elsewhere, every edge
  stays on one side of the gap. A cap-and-cup at that row joins the
  two incident circles.
- If another row uses the same cap pair, its two columns are
  connected at every row boundary. At each row, either the cap and
  cup connect the pair there or both columns run straight through.
  Removing one of at least two uses of a cap pair loses a circle
  because it reverses the splitting saddle from the vertical state.

When no generator occurs exactly once, both corners are adequate.
The existing extreme coefficient theorem excludes unit Jones
coefficients for every nonempty word in this case.

## Singleton cuts

A generator with one occurrence gives two narrower interval
knot words whose Jones coefficient convolution is the original one.
If that convolution is one, both knot polynomials are one by the
Laurent unit theorem and the Jones first moment.

The groupings record the actual lists of crossings in the two
intervals. Each list inherits the alternating sign condition.
Induction on width proves that the two lists have distinct indices.
The lists have disjoint index ranges and avoid the singleton,
and their union with the singleton is a permutation of the original
crossings. Thus the original word also has distinct indices.
Knot closure forces each generator to appear, and the minimal braid
reduction gives an explicit Markov proof of unknotting.

`lake build Proofs.AlternatingGeneratorDetection` checks the
dependency chain. Kernel replay targets `DisjointCapSwitch`,
`KhovanovAdequacy`, `SingletonCutProduct`,
`SingletonCutUnitFactors`, `AlternatingGeneratorAdequacy`, and
`AlternatingGeneratorDetection` under `Proofs`.
