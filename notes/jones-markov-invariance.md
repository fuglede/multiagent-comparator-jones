# Exact Jones coefficients under Markov moves

`Proofs.JonesMarkovInvariance` proves coefficient-wise invariance for
`MarkovEquivalent`. It also computes the normalized state sum on the
one-strand empty word and transports that value across its Markov class.

## Local Artin moves

For each smoothing of a local move, retain the two boundary rows, put
an edge between connected pairs of boundary vertices, and mark each
interior circle with an isolated vertex. The finite check certifies
the projection onto this graph. Its fibers are connected, every
source edge projects to connected endpoints, and each target edge
lifts to a path. A projection certificate survives attachment to
an arbitrary suffix, followed by closure.

The block can also be widened along any injection of columns that
keeps both endpoints of each used generator consecutive. The
unused columns run straight through. This lets distant commutation
use a four-column block even when the two pairs are separated by an
arbitrarily large distance.

Each state of the two-, three-, or four-column templates has at
most one interior circle. Expanding its loop factor gives two
negative monomials. Each monomial carries a boundary diagram and
an exponent. Lean checks the state certificates and signed
monomial permutations by kernel reduction for both signs of free
cancellation, positive distant commutation, and the positive braid
relation. In free cancellation the surviving diagram is a straight
row, whose closure component count equals that of the suffix.

The three local rewrites preserve writhe. Cyclic coefficient
invariance moves a prefix to the end and back, so the resulting
Artin theorem covers replacement anywhere in a word. Together with
the existing cyclic and right stabilization theorems this proves
invariance under the generators and hence their reflexive,
symmetric, transitive closure.

## Verification

`lake build Proofs.JonesMarkovInvariance` builds the complete
dependency chain. Kernel replay targets
`SmoothingBlockReduction`, `SmoothingBlockEmbedding`,
`SmoothingBlockCheck`, `SmoothingIdentityDiagram`,
`SmoothingBlockBracket`, `JonesArtinInvariance`, and
`JonesMarkovInvariance` under `Proofs`. The axiom audit reports
only `propext`, `Classical.choice`, and `Quot.sound` for the
exported invariance and unknot class theorems.
