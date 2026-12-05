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

The width-changing replay checks the usual Markov stabilization and its
derived left-hand version. Before a destabilization, it re-embeds the
purported smaller word and checks equality with the rotated larger word.
Six representatives have checked sequences ending at the one-strand
braid, leaving 19 representatives in the table.

Evaluating the computed cover gives 98 words after the first shortening
table and zero words outside the symmetry table. The reduction theorem
retains a case for words outside that table pending a kernel proof of
exhaustiveness. The orbit and unknot replay tables themselves are checked
by kernel reduction.

The search generators and diagnostics are in this worktree's `.lake`
directory. The mixed-width search bounded the word length by 14 and
popped at most 460 states per representative. A separate search found
the rest of each successful sequence. The proof consumes the resulting
move lists and does not run either search.

A bounded exchange-move probe reached nine crossings for representatives
6, 9, 14, and 24, using zero-based indices in the orbit list. Those paths
are exploratory. The exchange step still needs a Markov certificate in
the repository's presentation. The remaining representative count
includes all four.

For the coverage check, the unsigned enumeration evaluates to 927
roots. A kernel smoke test checked eight explicit roots, spread across
that list, against the union of the shortening and orbit tables. The
full exhaustion proof still needs a scalable check of the signed cover.
