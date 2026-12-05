# Characteristic-two Khovanov deformation on braid colorings

In the two-dimensional algebra over `𝔽₂`, take `X² = X` and add a
`1 ⊗ 1` term to the ordinary split of 1. In the basis `X, 1 + X`
the product of different idempotents is zero, the product of equal
ones is that same idempotent, and comultiplication copies each
idempotent. Fixing X at the mark defines the reduced color space.
In monomial coordinates the added terms have normalized quantum
shift two, and the shift-zero terms agree with the ordinary rules.

A color assignment on the row grid is compatible independently with
either, both, or neither smoothing at each crossing. The diagonal
edge rule keeps the vertex colors fixed and requires the two
resolutions to accept them. Each color that admits both smoothings at
some crossing has a free coordinate. The reverse edge in that
coordinate gives an explicit contraction in characteristic two.

A rigid coloring admits exactly one smoothing at every crossing.
Its colors on diagonally opposite corners differ. Flipping the colors
in odd columns makes that condition equality along the original
crossed strands. The other row arcs and closure arcs stay in their
columns. The crossed graph of a knot closure is connected, so the
mark fixes the entire recolored assignment. The resulting original
colors alternate by column, and only vertical smoothing is legal at
each crossing. This choice has height equal to the number of
negative crossings, hence normalized homological degree zero.

The proof identifies the deformed homology with the coefficient on
this rigid generator. Every supported cycle differs from the
corresponding rigid representative by an explicit boundary, and
every boundary has zero rigid coefficient. The two maps on homology
are inverse and preserve addition. Comparing the full quantum
filtration and its associated graded with the undeformed complex
is the next step toward constraints on Jones cancellation.

## Checks

- Task lint and the targeted Lake build of
  `Proofs.KhovanovDeformationEdge` and `Challenge` passed on Lean
  4.36.0.
- Individual `leanchecker -v` invocations replayed
  `Proofs.KhovanovDeformationSector` and `Proofs.KhovanovDeformationEdge`.
- The axiom audit covered the contraction, the rigid coloring theorem,
  the local and geometric saddle comparisons, and the additive
  homology maps. It found only `propext`, `Quot.sound`, and
  `Classical.choice` where used. The two local shift-zero equivalences
  require no axioms.
