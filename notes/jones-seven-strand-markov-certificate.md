# Markov certificate for the seven-strand profile

The search used breadth-first exploration of signed words in Lean.
It retained one representative for each list of signed adjacent
projections. At each step it exposed one, two, or three crossings
by commuting past distant crossings and then tried a cycle,
cancellation, or signed braid relation. The initial search from
the twelve-crossing word reached 64 classes and yielded no
outer singleton. Starting from single cancelling-pair insertions
found an outer singleton after examining 6,241 states.
The search found the remaining reductions without another insertion.

The replay checks each commute, verifies the indices and signs of
each proposed local move, and carries its proof in the defining
Markov presentation. The certificate consists of a fixed list of
edits with the target word checked by kernel reduction at each
width. It uses no search result as a premise.
[Replay checker](../Proofs/BraidReductionReplay.lean)

The words below use signed one-based generator numbers. Each row
follows one right destabilization and any indicated free
cancellations. The sole insertion adds (6,-6) in front of the
starting word.

| Strands | Word |
| --- | --- |
| 7 | `1 -2 3 4 -5 6 1 -2 3 -4 -5 6` |
| 6 | `5 -4 1 -2 3 4 5 1 -2 3 -4` |
| 5 | `4 -3 1 -2 3 -4 1 -2 3 4` |
| 4 | `3 -2 1 -2 3 1 2` |
| 3 | `2 -2 1 -2 1 2` |
| 2 | `1` |
| 1 | Empty word |

The exact trace task proves that all eight unit-Jones profiles
have the same unknot status. The Markov certificate therefore
discharges all eight. For an arbitrary unit-Jones knot braid
with at most six crossings above the gap count, removing
singleton generators gives at most six gaps. Six gaps forces
every multiplicity to be two. The doubled-family reduction
then either invokes this certificate or removes a crossing and
a gap. Further singleton removal preserves excess. The
three-strand theorem settles the cases with at most two gaps,
leaving four-, five-, and six-strand cases with every
multiplicity at least two.
[Unknot certificate and width reduction](../Proofs/SevenStrandCandidateUnknot.lean)
