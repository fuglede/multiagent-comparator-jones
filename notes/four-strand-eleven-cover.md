# Four-strand cover at eleven crossings

A least four-strand representative in the unsigned block order must pass
the Jones trace test at two. The eleven-crossing cover checks short
downward Artin replays on the actual signed words. A separate table
contains 286 kernel-checked certificates that shorten a word to nine
crossings or expose a singleton generator.

The symmetry table relates 98 explicit words to 25 representatives using
reversal, reflection of the generator order, mirroring, and fixed-width
Markov replays. The checker compares the reached word and the source
after sorting commuting outer generators. Lean proves every row yields
an equivalence of unknot status.

The width-changing replay checks right and left Markov stabilizations,
destabilizations, exchange moves and flypes. Before a destabilization, it
re-embeds the smaller word and checks equality with the rotated larger
word. The flype proof works for a block of crossings at one generator
and one additional crossing at that generator. It uses the stabilization
sequence in Lipshitz, Ng and Sarkar, [*On transverse invariants from
Khovanov homology*, equation (2.1)](https://sites.math.duke.edu/~ng/math/papers/olga.pdf#page=5).
Exchanging opposite outer crossings is a special case. Reflecting the
gap indices gives the corresponding left moves.

Twenty-one representatives have kernel-checked sequences to the
one-strand braid. A checked exchange identifies two of the other four,
leaving three representatives. The search used bounded queues and stored
only the successful move lists in the checked module. The generators
and diagnostics are in this worktree's `.lake` directory.

Evaluating the computed cover gives 98 words after the first shortening
table and zero words outside the symmetry table. The reduction theorem
retains a case for words outside that table pending a kernel proof of
exhaustiveness. The orbit and unknot replay tables themselves are checked
by kernel reduction.

For the coverage check, the unsigned enumeration evaluates to 927
roots. The packed checker compares base-six codes and decodes each
successful lookup once to establish word equality. Its soundness and the
conditional reduction to the three representatives replay in the kernel.
Evaluation gives `true` for the whole cover. Kernel reduction checked
eight sample roots, taking about seven seconds. A suffix trace cache did
not speed up that sample and was discarded. The full packed cover still
needs kernel verification.

The four-strand Laurent transfer has fourteen checked boundary
matchings. It certifies normalized Jones polynomial one on all three
representatives. The strand permutation certifies each closure is a
knot.

The remaining three words now have checked unknot replays. A bounded
search in the Birman–Ko–Lee band generators found the paths. The
translation script expanded each band rewrite and strand removal into
Artin and Markov steps. The kernel checked the resulting replays using
the same checker as the other representatives. The search and translation
scripts remain in the research worktree's `.lake` directory. The sole
remaining premise for eleven-crossing detection is the full packed
coverage check.

For an eight-root sample, trace evaluation alone took about 6.6 seconds
in the kernel. Enumerating unsigned reduction recipes alone took 0.8
seconds. Running signed replays before the trace test took about 13
seconds, so the existing filter order was retained.

## Exhaustive cover under horizontal reflection

A least representative can be chosen from the normal forms of a braid
and its horizontal reflection. Reflection preserves the smoothing
component count and the normalized Jones coefficients. The reflected
rotations are block ordered before their unsigned codes are compared.
This reduces the computed order list from 927 to 467.

For a cycle followed by a braid rewrite, the all-positive replay
certifies the exposed indices and the lower target code. For a signing
of the same indices, three sign lookups suffice: the two alternating
patterns are the only ones that prevent the signed rewrite. The checker
applies this test before computing the integer Jones trace. A separate
four-column orbit test verifies a necessary condition for knot closure
during unsigned enumeration.

Lean checks the 467 orders in batches. Twenty-one prefix equalities
identify their concatenation with the full reflection-minimal
enumeration. The final theorem combines the resulting cover with the
286 shortening certificates and the checked orbit and band replays.
It proves detection for all knot braids of word length at most eleven.
The final axiom audit reports only `propext`, `Classical.choice`, and
`Quot.sound`.

## Twelve crossings

`Proofs/TwelveCrossingReduction.lean` uses eleven-crossing detection as
a premise to reduce twelve crossings to five strands. Every generator
must occur at least twice, with four additional occurrences distributed
among the generators. The existing doubled-boundary sign restrictions
still apply.

A separated five-strand word at this bound with every generator repeated
can always be resolved. The balanced split gives two six-crossing,
three-strand factors. `Proofs/SixCrossingOverlapFactor.lean` checks all
4,096 signed words of that length after two necessary Burau tests for
unit Jones coefficients. Each accepted replay uses local Artin moves
and cycles only crossings disjoint from the seam with the other factor.
It exposes a singleton that can be destabilized in the full braid.
The remaining factor is detected by the three-strand theorem. Lean's
kernel replay passed and the axiom audit reported only the permitted
trio.

A diagnostic for the nonseparated core assembled 26,108 unsigned
orders from the three neighboring traces in 35 multiplicity profiles.
The cyclic and horizontal reflection comparison leaves 1,677 orders
in the diagnostic. `TwelveCrossing.reduce_twelve_to_orders` proves that
these enumeration rules cover the unseparated case. The signed
reduction uses the short-boundary restrictions, run-constant signs, and
a signed braid-rewrite test that rejects any word with a lower unsigned
representative. It retains the full unit Jones hypothesis.

The first 64 orders have 16 survivors under the integer evaluation.
A bounded shortening search found reductions for eight of them.
These are run results. The exhaustive signed check and the claims for
the outstanding representatives remain open.

`unitAtTwoMod17_of_unitAtTwo` establishes a second necessary test.
After one closure loop is removed, terms with an additional loop
vanish modulo seventeen at bracket parameter two. The matching
recurrence proves the resulting congruence.

The exterior-operator table checks all 42 matchings, including every
cup transition and each supertrace modulo seventeen. The matching
recurrence and `Strands5.Exterior.exteriorTest_of_unit` certify this
representation as a necessary condition for unit Jones coefficients.

A separate Lean diagnostic evaluated the determinant of one minus
the reduced Burau matrix at parameter minus one. The determinant test
agreed with the checked matching residue on all 1,512 eligible signings
of the first 64 orders, keeping 83 signings. Its correspondence with the
exterior supertrace is still a proof obligation. Both matching-based
checks of six sample orders reached the 20-second kernel limit, so this
experiment does not establish a faster exhaustive check.
