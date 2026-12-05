# Exact integer Jones trace on six strands

The state set contains 132 noncrossing pairings of the twelve
boundary endpoints. A pair fits into one byte, with one endpoint
per nibble. A cap transition stores the new matching number and
the bit that records whether a circle closed. Vertical smoothings
keep the matching. Lean checks the initial row, every matching
transition, and every closure against the component fold.
[Matching model](../Proofs/SixStrandMatchingModel.lean)

The table generator recursively pairs the first remaining
endpoint with each endpoint that leaves an even number of
endpoints on the inside. It recurses independently inside and
outside that arc. It builds the transition table by applying the
component fold to one row and locating the resulting boundary
in the list. Running `lake env lean --run scripts/generate-six-strand-matchings.lean`
reproduces the table literals. The proof checks those literals
independently of the generator.
[Lean generator](../scripts/generate-six-strand-matchings.lean)

The generic trace recurrence stores the value of the remaining
suffix at every matching. A crossing combines the two table
lookups for its vertical and cap-and-cup smoothings. Induction
identifies that recurrence with the bracket state sum, including
one factor per circle. [Finite trace](../Proofs/FiniteMatchingTrace.lean)

At (A=2), the loop value is (-17/4). Multiplying each row by
eight clears the crossing denominator and the denominator of its
possible loop. Multiplying the closure by (4^6) clears the
remaining loop denominators. The resulting integer recurrence
uses only additions and multiplications. Its target for unit
evaluation starts at (-17\cdot 4^5) and gains a factor of
(-64) per positive crossing and (-1) per negative crossing.
[Integer trace and exact equivalence](../Proofs/SixStrandMatchingTrace.lean)

The leading crossing may be chosen positive by mirror symmetry.
If a boundary generator and its only neighbor are both doubled,
either a signed Artin move makes a width reduction possible or
the two generators have constant opposite signs. The signed
cover enumerates all pass assignments satisfying these sign
constraints and applies the exact trace test. When a width
reduction occurs, the proof returns to the five-strand family
after singleton and separated-seam reductions.
[Signed cover](../Proofs/SixStrandTraceCandidates.lean)

Compiled Lean evaluation counted 6,400 signings before the trace
filter and 752 after it. In increasing order of the tripled
generator, the survivor counts were 256, 112, 16, 112, and 256.
These counts were obtained by running the candidate-list
definitions. The theorem proves coverage by that list without
replaying the enumeration in the kernel.
