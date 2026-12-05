# Ascending two-pass form for the doubled seven-strand family

For each pair of generator indices at distance at most one, retain
only the signed crossings on those generators. Include equal-index
pairs so that the trace records the entire signed subword at one
gap. If two words have the same traces, they are related by distant
Artin commutations. Find the first target crossing in the source
using its one-generator trace. Each preceding crossing is distant
from it because the trace on a noncommuting pair must start with the
target crossing. Commute that crossing to the front and recurse.

Suppose each generator occurs twice and every adjacent pair
interleaves. Read all first occurrences, then read all second
occurrences in the order of the first ones. The one-generator
traces stay unchanged. Each adjacent trace has the pattern `abab`
or `baba`, and agrees with the trace of the two passes, including
the crossing signs. Hence the word is related to the two passes
by distant commutations. Each pass uses all generators in the
same order.

There are five neighboring pairs on six gaps. The two-pass word
with fixed signs is determined up to distant commutations by the
five Boolean relative-order choices. A canonical order for such
choices inserts each successive generator at the front for a
reversed pair and at the back for a forward pair. Cycling the head
of the first pass through the closure rotates the common order
one position and exchanges the two signs at that generator. The
Lean certificate checks the normalization of all 32 relative-order
choices in at most 15 rotations, regrouping to the canonical order
after each. The signed proof lifts this certificate to Markov
moves and preserves the multiset of signed crossings.

The preceding overlap and boundary reductions either remove a
crossing and a gap or give the interleaving and sign hypotheses.
In the latter case the common order can now be taken to be
ascending. The signs on generators 1 and 2 are opposite and fixed
across both passes. The same holds for 5 and 6. The four signs at
generators 3 and 4 are free across the two passes, giving 64
profiles from the two boundary sign choices and the four middle
sign choices.

## Exploratory evaluation

Lean's fast evaluator returned the constant polynomial for eight of
these 64 profiles. With both outermost generators positive, this
happens for the four profiles with exactly one negative middle
crossing. The other four are their mirrors. This run gives numerical
evidence only. The fast evaluator has not been compared against the
reference polynomial on these words. A bounded Lean reduction search
for the two positive-boundary representatives with the negative
crossing in the second pass did not find a singleton or narrower word
within seven moves and six length-preserving rewrites. The finite
Jones and Markov checks for the ascending profiles remain open.
