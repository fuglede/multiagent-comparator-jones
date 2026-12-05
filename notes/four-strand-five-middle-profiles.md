# Four-strand profiles with five middle crossings

Write (i) for the mixed doubled boundary, (j) for the middle
generator, and (k) for the opposite boundary. A profile starts
with (i^s j^p k^{-p} j^p i^{-s}) and finishes with three
copies of (j^q) and a single (k). The extra (k) is either
at an end of this final arc with arbitrary sign or between
two (j^q)'s with sign (-q).

At bracket parameter two the required unit Jones trace equality
fails for both end placements and for the internal placements
with (p=q). In the remaining cases, the checker starts with a
cycle of length three or eight according to the placement. Two
signed Artin moves and two distant commutations, interspersed
with cycles, expose (k) as a singleton. The resulting three-strand
word has the same Jones coefficients as the source.
[Lean profiles and certificates](../Proofs/FourStrandFiveMiddleProfiles.lean)

To prove coverage for arbitrary nine-crossing knots with these
multiplicities, use the mixed doubled boundary arc condition to
split the five middle crossings into two and three. The two-crossing
arc must move the inner endpoint and therefore has a (k) between
its two middle crossings. If both (k)'s lie in that arc, the
unsigned arc has the form (kjkj) or (jkjk). Move the extra (k)
past the doubled boundary using distant commutation and cycling.
This yields the four placements of the extra (k) in the other arc.

A compatible (jkj) Artin block would lower the middle count to
four while preserving the mixed doubled boundary. Opposite signs on
a consecutive middle pair would allow cancellation, giving seven
crossings. Those two reductions use earlier detection theorems.
If neither reduction applies, the signs have the form displayed
above. This coverage argument has yet to be formalized.
