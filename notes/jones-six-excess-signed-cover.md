# A finite signed cover at crossing excess six

Treat an unsigned braid word as its generator counts and the
two-symbol traces on consecutive pairs. To realize the next trace,
insert the new largest generator before successive crossings at
its lower neighbor and after the entire lower word. This preserves
the lower subword and hence every lower trace. Lean proves that
every feasible collection of traces is covered by this assembly.
[Assembly](../Proofs/AdjacentTraceAssembly.lean)

Counts and traces determine the unsigned projections on single
and neighboring generators. To lift a target order to the signed
word, locate the first occurrence of its next generator. An
earlier crossing at a neighbor would contradict the common
projection onto that pair. The preceding crossings are therefore
distant, and the crossing can move to the front. Repeat on the
suffix to retain every signed crossing.
[Signed lift](../Proofs/UnsignedProjectionLift.lean)

For the six-excess core, assemble from the small cyclic-order
tables and discard the words without a single closure cycle.
A certificate for each assembled knot word specifies the
positions to expose and cycle, and the target representative.
Kernel replay checks the positions and the final unsigned
signature. It lifts the same cycles to signed Markov moves and
uses the projection lemma for the final rearrangement. There are
46 representatives for five strands and nine for six strands.
These are upper bounds for the required representatives.
[Cycle replay](../Proofs/UnsignedCycleReplay.lean) ·
[Checked representatives](../Proofs/SixExcessUnsignedCover.lean)

The signed cover chooses a positive first sign by mirroring and
enforces the boundary sign constraints. A proof-producing
shortening test, with fuel two and zero length-preserving Artin
edits, excludes any word that reaches at most nine crossings or
at most three strands. The signed enumeration and filter return
the following lengths when evaluated in Lean.

| Strands | After boundary signs and mirroring | After shortening |
| --- | ---: | ---: |
| 5 | 6,016 | 3,328 |
| 6 | 560 | 424 |

The signed-cover theorem proves that either the knot was already
detected or one of the retained words has unit Jones and the same
unknot status. The remaining question is the exact Jones and
Markov analysis of those words.
[Signed cover](../Proofs/SixExcessSignedCover.lean)

A bounded diagnostic run of the fast matching evaluator flagged
610 of the retained five-strand words and 44 of the six-strand
words as unit. A shortening search on those flagged words with
fuel six and at most three length-preserving edits left 178 and
36 respectively. These are exploratory computations. The fast
matching evaluator has no general correctness theorem in this
branch, and this diagnostic does not establish exact coefficients
or exhaust the possible Markov reductions.
