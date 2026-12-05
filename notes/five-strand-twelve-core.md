# The five-strand core at twelve crossings

Assume detection for four-strand words with eleven crossings. A counterexample at length at most twelve then has exactly twelve crossings and five strands. The width restriction uses the closure-parity theorem, the six-excess detection theorem, and the unrestricted three-strand result. A singleton generator or a reducible doubled outer crossing drops the word length to eleven, so the existing outer sign restrictions apply. The remaining generator multiplicities are two of each generator plus four extra letters.

If neighboring generators are separated in cyclic order, the factors are themselves unit-Jones knots. An outer cut removes a two-strand factor and leaves no more than nine crossings. At a central cut, the factor widths are three strands each. A four-crossing factor has two crossings at each generator and is removable by the doubled-factor theorem. Parity and the generator lower bounds leave only six crossings in each factor at a surviving separated cut. [Checked core reduction](../Proofs/FiveStrandTwelveCore.lean)

## Balanced search

The exploratory Lean driver scans words with three occurrences of each generator. It uses minimal commutation and cyclic representatives, local Artin pruning, the hypothesized core restrictions, and a modular evaluation at bracket parameter two. The enumeration and modular pruning are diagnostic computations. Their exhaustiveness has yet to be proved in Lean. In the completed run, 16,500 signed words survived the representative filters and 724 passed the modular test.

The fixed-width search found 211 replays that reach ten crossings. All 211 replays are checked in the kernel. For the other 513 words, the verified matching evaluator computed the unit Jones polynomial. A separately checked example establishes the exact coefficients and knot closure in the kernel for the first residual.

The writhe check found no violations of the unknot interval among the 513 words. The bounded quandle search fixed the first color to zero and tried the 24-color transvection quandle on all 513. It recovered a known coloring on a stabilized Conway braid as a positive control and produced no nonconstant coloring on the residual words. These are diagnostic results. A negative result from either test leaves unknot status to be decided by other means.

A separate search in band generators found a left destabilization and a shortening to nine crossings for one residual. The kernel checks the expanded Artin moves, the destabilization, the knot hypothesis, and the exact Jones coefficients. The nine-crossing theorem then proves this residual is the unknot. [Checked shortening certificates](../Proofs/FiveStrandTwelveShortenings.lean)

The drivers and data are under `.lake/categorification` in the repository root. The completed diagnostic stages each took under twelve seconds. The Lean modules compiled with the pinned Lean 4.36 and replayed individually with `leanchecker`. The public reduction and certificate results use only Comparator-permitted axioms.
