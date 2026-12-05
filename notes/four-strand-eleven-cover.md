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

A checked prototype compares signs at the three precomputed positions
of a downward recipe before running the integer trace. Over all 927
unsigned orders, this leaves 13,472 of the 124,524 signings that pass
first-sign and seam checks. The eight-root kernel sample took 4.7
seconds with computed positions. Checking the folded trace modulo 273
first took 4.5 seconds on the same sample. The experimental proofs and
measurements remain under `.lake`. The full reflected cover is being
checked in a separate worktree.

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
in the diagnostic. Exhaustiveness of this smaller list and detection
of its signings remain to be shown.
