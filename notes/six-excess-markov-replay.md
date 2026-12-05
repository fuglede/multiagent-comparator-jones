# Markov replays for the six-excess trace candidates

The tables share edit recipes across signings of the same or different
unsigned words. An entry gives the unsigned indices and a list of
pairs consisting of a mask of negative crossings and a recipe index.
The checker reconstructs each signed word and replays the indicated
edits against the defining Markov presentation. The usual target has
at most nine crossings, or it has a singleton and at most six excess
crossings. A singleton on five strands then takes the word into the
nine-crossing theorem.
[Replay data](../Proofs/SixExcessMarkovCertificateData.lean)
· [Checked reductions](../Proofs/SixExcessMarkovCertificates.lean)

A bounded Lean search produced the initial recipes by cycling,
exposing crossings through distant commutations, applying a signed
braid relation, and cancelling. For harder words it tried inserting
one cancelling pair. Signed adjacent projections served as keys for
visited states. Each returned sequence was replayed. The search
and its bounds supply no premise to the replay theorems.
[Exploratory search](../scripts/search-six-excess-recipes.lean)

For the last two six-strand words, the first phase inserts a cancelling
pair and exposes an outer singleton at length thirteen. The singleton
can be removed on the right in one case and on the left in the other.
The resulting five-strand word has twelve crossings. A free
cancellation and one signed Artin move, after cycling and commuting,
give a ten-crossing word with a singleton. The final width reduction
then gives nine crossings.

All 610 recorded five-strand words have checked reductions to the
unknot under the knot and unit-Jones hypotheses. Each of the 44
recorded six-strand words either has that same conclusion or narrows
to a five-strand word of at most ten crossings. The cover
normalization preserves an upper bound on the width of its input, so
these narrowed words use only the five-strand trace cover.
[Reduction to coverage](../Proofs/SixExcessMarkovCompletion.lean)

Running `lake env lean --run scripts/check-six-excess-trace-table.lean`
compares the two trace candidate lists with the recorded tables in
compiled Lean. Both comparisons returned true. This evaluation
does not supply the two kernel equality proofs required by
`detects_excess_le_six_of_coverage`. An attempted direct kernel
count of the six-strand candidates was stopped at eighteen seconds.
The signed Markov replays and their soundness do not depend on
that exhaustive numerical check.
[Compiled diagnostic](../scripts/check-six-excess-trace-table.lean)
