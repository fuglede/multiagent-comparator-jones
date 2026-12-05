# The Jones value and first derivative at one

Cutting the two active edges of a braid row leaves four
degree-one terminals. Every other vertex has degree two, with
loops counted at both endpoints. In any component of the cut
graph, the degree sum is twice the edge count. The connected
graph edge bound forces the number of degree-one vertices to
be at most two and the degree sum forces it to be even. Thus
the terminals lie in two separate pairs. One reconnection
preserves the cut component count and the two other reconnections
each merge the same two components.
[Cut graph](../Proofs/DegreeTwoCut.lean) ·
[Braid routings](../Proofs/ResolutionThreeRoutings.lean)

At A = 1 the bracket loop factor is -2. Because one reconnection
has one more circle and the others have the same count, the
vertical and cap-and-cup loop weights sum to the negative weight
of the crossed row. Repeating this identity throughout the state
sum replaces every smoothing by a crossed row. The writhe sign
cancels the accumulated crossing signs, leaving the value
`(-2)^(components - 1)` for the actual closure.
[Value at one](../Proofs/JonesValueAtOne.lean)

The derivative at one is the sum of each exponent times its
Laurent coefficient. For a knot, the oriented smoothing at a
crossing has two components. The routing count bounds its
component count by two, and deleting the crossing changes the
parity of the word length at fixed width, ruling out a knot.
The smoothing therefore has Jones value -2 at one.

The skein relation makes the first moment invariant under a
crossing change when both crossing signs give the same knot
component count. The degree shifts on its two sides cancel
because the crossing closures have value 1 and the smoothing
has value -2. Reversing all crossing signs preserves the first
moment by successive crossing changes and negates it by mirror
symmetry. The first moment is therefore zero.
[First derivative](../Proofs/JonesFirstMoment.lean)

A monomial Jones polynomial for a knot must then have coefficient
1 from its value and exponent zero from its first moment. It
follows that the two knot factors of a unit-Jones knot at a
singleton generator both have unit Jones polynomials. To turn
this into a minimal-counterexample reduction, a remaining step
is to lift Markov reductions of the two interval closures to
their joined braid.
[Unit factors](../Proofs/SingletonCutMonomials.lean)
