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
knot. Thus once the cover is checked, eleven-crossing detection is
equivalent to three explicit unknot claims. Bounded searches including
flypes, exchanges and singleton collapses have yet to find Markov
sequences for the three words.
