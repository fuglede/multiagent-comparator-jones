# Jones detection through four excess crossings

Write (m) for the crossing count and (n) for the gap count.
Removing singleton generators preserves (m-n). At excess at
most four, width reduction, signed Artin moves, and one-sided
adequacy reduce detection to four-strand words with seven crossings.
The independently checked four-strand theorem covers this family.
[Width and adequacy reductions](../Proofs/FiveStrandAdequacy.lean) ·
[Four-strand detection](../Proofs/FourStrandSevenCrossings.lean)

A knot permutation has (mequiv nmod 2). Thus a knot
with (mle n+5) already satisfies (mle n+4). For any
word of length at most eight, either (nle 2) and three-strand
detection applies, or (nge 3) and the excess is at most five.
Any counterexample therefore needs at least nine crossings and
at least six excess crossings in every braid representative.
[Combined theorem](../Proofs/FourExcessDetection.lean)

At crossing excess at most six, the new Lean reduction leaves
the following families. The residual positions can be assigned
to any generator, including repeats.

| Strands | Crossings | Occurrences beyond two per generator |
| --- | --- | --- |
| 4 | 9 | 3 |
| 5 | 10 | 2 |
| 6 | 11 | 1 |
| 7 | 12 | 0 |

Detection for these families remains open.
[Six-excess equivalence](../Proofs/FourExcessDetection.lean)
