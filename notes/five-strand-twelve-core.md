# The five-strand core at twelve crossings

Assume detection for four-strand words with eleven crossings. A counterexample at length at most twelve then has exactly twelve crossings and five strands. The width restriction uses the closure-parity theorem, the six-excess detection theorem, and the unrestricted three-strand result. A singleton generator or a reducible doubled outer crossing drops the word length to eleven, so the existing outer sign restrictions apply. The remaining generator multiplicities are two of each generator plus four extra letters.

If neighboring generators are separated in cyclic order, the factors are themselves unit-Jones knots. An outer cut removes a two-strand factor and leaves no more than nine crossings. At a central cut, the factor widths are three strands each. A four-crossing factor is removable by the doubled-factor theorem. The remaining split has six crossings on each side. A separate Lean proof removes its lower factor, so the three-strand detection theorem applies to the upper factor. The core therefore has no separated cut. The separated-case theorem itself is independent of the eleven-crossing premise. [Checked core reduction](../Proofs/FiveStrandTwelveCore.lean)

For the six-crossing factors, the finite coverage check uses the closure permutation, generator counts and the verified matching trace at two. A short Artin replay can insert or cancel inverse pairs and can cycle a crossing disjoint from the seam with the upper factor. Every replay preserves the overlap and ends at a singleton generator. The eight schedules requiring an insertion are checked separately. Reflection of crossing signs reduces verification to the cases whose first letter is positive. [Six-crossing factor proof](../Proofs/SixCrossingOverlap.lean)

The parallel research commit `5dfce5e` proves the separated case using Burau specializations. This branch uses a checked matching trace and applies the result to the recorded balanced sample.

## Balanced search

The exploratory Lean driver scans words with three occurrences of each generator. It uses minimal commutation and cyclic representatives, local Artin pruning, the hypothesized core restrictions, and a modular evaluation at bracket parameter two. The enumeration and modular pruning are diagnostic computations. Their exhaustiveness has yet to be proved in Lean. In the completed run, 16,500 signed words survived the representative filters and 724 passed the modular test.

The fixed-width search found 211 replays that reach ten crossings. All 211 replays are checked in the kernel. For the other 513 words, the verified matching evaluator computed the unit Jones polynomial. A separately checked example establishes the exact coefficients and knot closure in the kernel for the first residual.

The writhe check found no violations of the unknot interval among the 513 words. The bounded quandle search fixed the first color to zero and tried the 24-color transvection quandle on all 513. It recovered a known coloring on a stabilized Conway braid as a positive control and produced no nonconstant coloring on the residual words. These are diagnostic results. A negative result from either test leaves unknot status to be decided by other means.

A search in band generators found a left destabilization and a shortening to nine crossings for one residual. The kernel checks the expanded moves, knot hypothesis and Jones coefficients, and the nine-crossing theorem proves that residual unknotted. The kernel also checks central cut certificates for 18 distinct residuals, to which the separated-case theorem applies. This leaves 494 words from the balanced diagnostic sample without a checked unknot certificate. [Checked shortening and separation certificates](../Proofs/FiveStrandTwelveShortenings.lean)

The drivers and data are under `.lake/categorification` in the repository root. `ThreeStrandSixFactorHints.lean` generates the short protected Artin schedules used by the finite proof. `ThreeStrandSixFactorExpandedTagged.lean` generates the eight expanded schedules. `FiveStrandTwelveSeparatedAudit.lean` finds the cut positions in the balanced sample. The completed diagnostic stages each took under twelve seconds. The Lean modules compiled with the pinned Lean 4.36 and replayed individually with `leanchecker`. The public reduction and certificate results use only Comparator-permitted axioms.

## Additional Markov replays using the eleven-crossing theorem

The local replay branch combines the twelve-crossing research with the submitted eleven-crossing theorem at `3a20d27`. The new checker moves each listed input to a braid covered by an existing detection theorem. If the replay reaches twelve crossings with a singleton generator, the checked singleton collapse lowers the word length to eleven, including for an internal generator. The table contains 290 distinct additional words after removing the 19 cases already certified separately from the residual sample.

The first bounded search exposed singletons and cancellations with fixed-width moves. A second search also used flypes and width changes. An expanded run supplied fifteen certificates before its fourteen-second cap. The three search stages contributed 85, 190, and 15 new rows after excluding the prior certificates. The kernel checks all 290 rows, and separately checks knot closure and the exact unit Jones polynomial for the first listed word, giving an unconditional unknot proof for that word. This leaves 204 of the 513 sampled residual words without a certificate in this work. The sample is separate from the exhaustive signed cover for twelve crossings. [Replay table and proof](../Proofs/FiveStrandTwelveMarkovReplays.lean)

The new replay module compiled with Lean 4.36 in under six seconds. An independent kernel check re-admitted the exact theorem bodies of all seven certificate batches and the public soundness theorem. The whole-module replay reached its eighteen-second cap. The declaration audit reported only Comparator-permitted axioms. The eleven-crossing dependency is pinned to the reviewed proposal tip in this local checkout.

## Shared sample and the signed order cover

The bounded Artin search found paths for the eleven words left by the initial search on the shared sample of 24 unsigned orders. These paths use cycles, signed braid relations, cancellations, and flypes. All eleven pass the kernel checker. A 22-second run on the balanced residuals checked 50 inputs and found thirteen further paths, which the kernel also verifies. The replay table has 314 distinct words, including 303 of the balanced residuals beyond the 19 certificates recorded separately. This leaves 191 balanced residuals unproved by these tables.

Lean compiled the expanded replay table in about eight seconds. An independent check re-admitted the exact nine batch declarations and four soundness declarations in about two seconds. The declaration audit reported only Comparator-permitted axioms.
