# The thirteen-crossing reduction

`reduce_thirteen_to_nonseparated_core` assumes detection through twelve crossings. A remaining knot at thirteen crossings has three or five gaps. The one-component closure forces the gap count to have the parity of the crossing count. Three-strand detection removes lower widths, and six-excess detection removes gap counts of seven and higher.

A singleton generator or a reducible doubled boundary returns to the twelve-crossing assumption. The other boundary cases give the checked sign constraints. A separated pair of neighboring generators yields two overlapping knot factors with unit Jones polynomial. A one-gap factor can be removed at any length. For a split with two and three gaps, repetition and parity put at most six crossings in the two-gap factor. The existing four- and six-crossing factor removals then apply. Reversal and horizontal reflection transfer the six-crossing removal to the other end.

Lean checks the reduction for all knot braids at this bound and the stated hypotheses. The unseparated four- and six-strand cores are the remaining cases. [Reduction](../Proofs/ThirteenCrossingReduction.lean)

`reduce_thirteen_to_normal_core` further chooses an adjacent-projection normal representative. Its unsigned order is minimal under normalized rotations, horizontal reflection, and reversal, and is least among normal words of the same length reachable by Markov moves. Every generator occurs twice plus its multiplicity in a list of (13 - 2n) extra crossings, where (n) is the gap count. The two widths therefore have seven and three extra crossings, respectively.

`reduce_thirteen_to_unsigned_orders` uses the completed twelve-crossing theorem. It assembles a finite list from the adjacent projections whose cyclic rotations fail the separation test. It filters by the closure permutation and the symmetry bounds, and Lean proves that the resulting unsigned list contains a representative of every surviving case. Before these filters, there are 36 multiplicity profiles at four strands and 35 at six strands. [Unsigned cover](../Proofs/ThirteenCrossingOrderCover.lean)

`reduce_thirteen_using_hints` proves the corresponding signed cover. It normalizes the first sign by mirroring and applies the run, seam, and boundary sign constraints. The cover may use verified Artin lowering hints to discard representatives that contradict minimality. At both widths the integer matching tables give a necessary test for a unit Jones polynomial from the exact evaluation at bracket parameter 2. A surviving representative is a unit-Jones knot and is the unknot exactly when the original braid is. Detection at thirteen crossings still requires certificates for the surviving signed cases. [Signed cover](../Proofs/ThirteenCrossingSignedCover.lean)

A boundary generator that occurs twice splits the cyclic word into two arcs. If an arc contains exactly one occurrence of the neighboring generator, that crossing must have the opposite sign to both ends of the arc, or a signed Artin move and destabilization remove one crossing. The neighbor may occur any number of times in the other arc. Lean checks the condition at both boundaries, including the arc that crosses the seam. The signed thirteen-crossing cover applies the check before the matching evaluation and sends words that fail it to the twelve-crossing theorem. [Boundary arc filter](../Proofs/BoundarySingletonArcFilter.lean)

Kernel replay checked the shortening theorem and the strengthened signed reduction with Comparator-permitted axioms. A thirteen-crossing example with multiplicities `[2, 6, 5]` passed the earlier boundary and matching tests and failed the new check. The audit verified its exact Jones polynomial, its knot closure, and the Markov shortening argument. Rotating the example also checked detection of the singleton crossing in the arc across the seam.

## Checked profile batches

The order comparison now uses the leading zero run at any width. Lean proves equivalence to the full comparison for normalized rotations, reflections, and reversals. Inserting higher generators preserves the first adjacent projection, so the cover discards seeds whose leading run is shorter than a cyclic rotation of that projection. The remaining seeds can be split into independently verified batches. [Seed assembly](../Proofs/ThirteenCrossingOrderCover.lean)

Lean verifies the four-strand profiles `[9, 2, 2]`, `[8, 2, 3]`, and `[8, 3, 2]`. Their unsigned covers have 4, 6, and 16 orders. The first two have no signings that pass the filters. For `[8, 3, 2]`, the compiled enumeration reported one surviving signing. The kernel checks that every surviving signing has a Markov reduction to at most twelve crossings. The independent signing batches each completed inside the twenty-second cap. The assembled theorem removes all three profiles from the remaining thirteen-crossing check and uses only Comparator-permitted axioms. [Completed profiles](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Exclusion by horizontal reflection

In an unseparated, symmetry-minimal unsigned word, write `left` and `right` for the two outer multiplicities and `neighbor` for the multiplicity just inside the right edge. The first adjacent projection has at least one leftmost crossing outside the initial run. The initial run consequently has length at most `left - 1`. After reflection, the occurrences of the rightmost generator fall into at most `neighbor` cyclic runs. A longer reflected run would produce a lower normalized rotation. Lean therefore proves `right ≤ neighbor * (left - 1)` when the left and neighboring generators occur. [Profile test](../Proofs/ThirteenCrossingOrderCover.lean)

The inequality excludes seven four-strand and seven six-strand profiles using only their multiplicities. Kernel checks verified both exact lists and replayed the updated reduction to the remaining profiles with Comparator-permitted axioms. [Updated reduction](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## The first checked six-strand profiles

Lean verifies that `[3, 2, 2, 2, 4]` has no surviving unsigned orders. For `[5, 2, 2, 2, 2]`, it checks all eight unsigned orders and covers their signings with the packed matching test modulo \(2^{128}\). The packed transfer now works for any finite matching model in which a cap creates at most one loop and leaves the boundary matching fixed when it creates a loop. The six-strand table checks these conditions, and Lean proves that its residue cover contains every candidate retained by the exact matching test. [Packed transfer](../Proofs/MatchingJonesEvaluation.lean)

The residue cover is contained in a list of four words. Three cyclic moves after commuting distant crossings link them to the same representative. Four signed Artin moves and a left destabilization shorten that representative to twelve crossings, where the detection theorem applies. Lean checks the moves directly. The resulting two profiles are removed from the remaining thirteen-crossing cases. [Six-strand profile proof](../Proofs/ThirteenCrossingProfile52222.lean)

## Five crossings on the middle generator

The profile `[2, 2, 5, 2, 2]` has 36 unsigned orders. Lean checks the unsigned cover by extending fourteen three-generator seeds and checks the packed signed cover in separate batches. Six signed words survive. Their certificates use signed Artin moves, an exchange or flype where needed, and either cancellation or destabilization. Each certificate reaches at most twelve crossings, so the twelve-crossing theorem finishes the profile. Band-generator search supplied some paths, which were translated to explicit moves before the kernel checked them. [Middle-generator profile](../Proofs/ThirteenCrossingProfile22522.lean)

The six-strand packed evaluator now keeps only matching states reachable from the identity. At each step the next layer includes the vertical and cup targets of the current states. Induction on the remaining order proves equality with the full packed evaluator at every requested state. On one signing certificate from the earlier `[5, 2, 2, 2, 2]` profile, kernel checking took 6.3 seconds with the sparse evaluator and 8.8 seconds with the full evaluator. [Sparse evaluation](../Proofs/MatchingJonesEvaluation.lean)

## Lowering hints in the profile cover

A lowering hint records an exposed signed Artin move and a rotation of its target whose normalized unsigned word would be smaller. The discovery routine now has a general Lean proof that every returned hint passes the checker. A signing of a least word must block each hint. The blocked sign pattern forces two sign equalities or inequalities, which the enumeration can check as soon as the relevant letters are assigned. On one six-strand order from `[4, 2, 2, 2, 3]`, early pruning reduced the time to check the two surviving signings from 6.5 to 3.8 seconds. [Hint soundness](../Proofs/ProjectionBraidRecipes.lean) [Early signing constraints](../Proofs/ThirteenCrossingSignedCover.lean)

Lean checks that the four-strand profiles `[4, 3, 6]`, `[5, 2, 6]`, and `[7, 2, 4]` have 2, 2, and 9 unsigned orders. For each of those orders, the kernel checks the supplied hints and an empty signed cover. The strengthened reduction removes the three profiles and uses discovered hints on the remaining orders outside the table. [Profile certificates](../Proofs/ThirteenCrossingHintedProfiles) [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Early reflection check on boundary projections

The reflected run bound also applies to the actual rightmost adjacent projection. Every cyclic run of the rightmost gap must fit within the leading zero run of the first projection. Inserting the final generator preserves the first projection and realizes the chosen last projection, so the assembly can reject incompatible pairs before building the full word or computing its closure permutation. Lean proves that the filtered assembly gives the same ordered list of unsigned representatives. For `[2, 6, 5]`, the compiled enumeration measured 55 compatible extensions out of 2,255. [Checked assembly](../Proofs/ThirteenCrossingOrderCover.lean)

The kernel checks empty unsigned covers for the four-strand profiles `[3, 4, 6]`, `[2, 7, 4]`, and `[2, 6, 5]` and the six-strand profiles `[2, 3, 2, 3, 3]`, `[2, 2, 3, 3, 3]`, and `[2, 2, 2, 4, 3]`. Splitting the seeds for `[2, 7, 4]` kept both checks under the twenty-second cap. [Empty profile certificates](../Proofs/ThirteenCrossingEmptyProfiles.lean)

## Four-strand shortenings after hint pruning

The kernel checks the unsigned and signed covers for `[2, 8, 3]`, `[2, 9, 2]`, `[3, 5, 5]`, and `[6, 2, 5]`, with 9, 20, 12, and 9 unsigned orders respectively. Each surviving signing has a checked reduction to at most twelve crossings. The explicit certificates include cancellations, signed Artin moves, an exchange, and flypes. The signed and unsigned checks run in separate batches. [Checked profile reductions](../Proofs/ThirteenCrossingHintedProfiles) [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

Seven signings of `[3, 5, 5]` use a common block rule. A signed block of one generator can slide across a crossing of its neighbor followed by a crossing of the block generator when those two signs agree. Every letter of the block becomes a crossing of the neighboring generator and keeps its sign. If the block and the final crossing contain every occurrence of the original generator, singleton collapse removes one crossing. The proof works at any generator and for any block length. [Signed block reduction](../Proofs/BoundaryPowerReduction.lean)

## Larger four-strand covers

The unsigned checker follows column zero around the closure and checks for a return before visiting every column. Lean proves equivalence to a single permutation cycle at every width. For the reverse implication, an early return would be forced by any repeated column among the first `n+1` visits. With no repeat, those visits exhaust the columns. [Closure orbit proof](../Proofs/ClosureOrbitTest.lean)

Lean verifies `[4, 4, 5]`, `[5, 3, 5]`, `[7, 3, 3]`, and `[7, 4, 2]`, with 58, 60, 57, and 79 unsigned orders respectively. A shared checker tries cancellation past commuting crossings after each cyclic rotation, and the remaining signings use explicit replays. The exceptional signing for `[7, 4, 2]` was shortened by a band-generator search and translated to signed Artin insertions, rewrites, and cancellations before kernel checking. [Cancellation checker](../Proofs/ThirteenCrossingProfileReplays.lean) [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Packed four-strand checks and band shortenings

The four-strand matching table has 14 boundary states. Its cap transitions that create a loop leave the boundary matching fixed, which the kernel checks over all 42 state and generator pairs. This lets the four-strand cover use the existing packed evaluator. Lean proves that every signing passing the exact filter also passes the packed one. For a five-order batch in `[7, 3, 3]`, the packed kernel check took about eight seconds and the scalar check reached its nineteen-second cap. [Four-strand matching table](../Proofs/MatchingTable4.lean) [Packed signed cover](../Proofs/ThirteenCrossingSignedCover.lean)

The profiles `[6, 3, 4]` and `[6, 5, 2]` have 38 and 118 unsigned orders. A band-generator search supplied paths for the two and eighteen signings that resisted the earlier Artin search. The final certificates use explicit Artin and Markov moves, and the kernel checks that every signing surviving the packed filter can be shortened to at most twelve crossings. [Profile with 38 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile634.lean) [Profile with 118 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile652.lean)

## Six-strand covers with lowering hints

The checked table of lowering hints now includes three six-strand profiles. For `[2, 5, 2, 2, 2]`, Lean checks all 12 unsigned orders and finds the signed candidate list empty for each. For `[2, 2, 2, 5, 2]` and `[2, 3, 2, 4, 2]`, it checks 26 and 30 unsigned orders respectively. Every surviving signing has a checked cyclic cancellation or an explicit Artin and Markov replay that reduces the word to at most twelve crossings. Three replays came from band-generator searches that were translated to Artin and Markov moves. [Profile with 12 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile25222.lean) [Profile with 26 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile22252.lean) [Profile with 30 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile23242.lean)

The unsigned assembly can now apply the first-run filter at a smaller starting width and apply the reflection filter before inserting the last generator. Lean proves that this preserves the full ordered list. Splitting the smaller seeds and, where needed, their penultimate extensions keeps the individual kernel computations bounded. The updated reduction leaves ten four-strand and nineteen six-strand multiplicity profiles. [Unsigned assembly](../Proofs/ThirteenCrossingOrderCover.lean) [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Profile-specific hint tables

The signed reduction now retains the multiplicity profile while checking lowering hints. Each new certificate can use a small hint table for its own orders. The kernel checks these hints before the signed enumeration and checks that the mirror has the same unsigned order and profile. The reduction still supplies computed hints for every remaining order. [Signed reduction](../Proofs/ThirteenCrossingSignedCover.lean) [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

Lean checks all 20 unsigned orders for `[4, 3, 2, 2, 2]` and all 25 for `[4, 2, 3, 2, 2]`. The packed scan returned 36 and 65 surviving signings respectively. In bounded batches, the kernel verifies that every survivor admits either a cyclic cancellation or an explicit Artin and Markov replay to at most twelve crossings. An independent kernel replay of the two covers and the updated reduction confirmed that only the Comparator-permitted axioms are used. Ten four-strand and seventeen six-strand profiles remain. [Profile with 20 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile43222.lean) [Profile with 25 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile42322.lean)

## Exact checks on signings awaiting replays

The exact Laurent transfer can now restrict each layer to the matching states reachable from the identity. Lean proves equality with the full transfer and proves that checking the stored exponents and zero decides whether the normalized Jones polynomial is `1`. [Exact matching transfer](../Proofs/MatchingLaurentEvaluation.lean)

The kernel checks that all 42 signings sampled from the outstanding replay searches have knot closures and exact unit Jones polynomial. The sample includes 20 signings from `[4, 2, 2, 2, 3]`, 11 from `[3, 3, 2, 2, 3]`, 9 from `[4, 2, 2, 3, 2]`, and 2 from `[3, 2, 2, 3, 3]`. The batch audit uses only Comparator-permitted axioms. Four of the sampled signings from `[4, 2, 2, 2, 3]` now have kernel-checked Artin and Markov replays to at most twelve crossings from a band-generator search.

The Khovanov cutoff probe for `[1, 1, 1, -2, 1, -4, 5, -4, -3, 2, 5, -4, -3]` reached its time cap. This word uses one-based signed generator indices. Its exact Jones and knot checks passed, and the next section records its Markov shortening.

## Checked left flypes and two additional covers

Lean checks all 14 unsigned orders and 92 surviving signings for `[4, 2, 2, 3, 2]`, including the previously unresolved sample just above. It also checks all 23 unsigned orders and 158 surviving signings for `[3, 2, 3, 2, 3]`. Each signing has a checked reduction to at most twelve crossings. A native Lean search produced Artin and Markov recipes for most cases. For the last two signings of `[3, 2, 3, 2, 3]`, a band search gave a flype along the left edge. The translated certificates begin with the corresponding Artin flype, and Lean checks the subsequent moves. [Profile with 14 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile42232.lean) [Profile with 23 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile32323.lean)

The six-strand reduction now reads each profile, its hint function, and both proofs from one list of certificates. Lean verifies the two new covers and the resulting reduction with only Comparator-permitted axioms. Ten four-strand and fifteen six-strand profiles remain. The search also produced candidate recipes for the 429 surviving signings of `[3, 2, 2, 3, 3]`. The four band-derived replays passed separate kernel checks. That profile still requires an unsigned and signed cover audit. [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Checked replay lookup before packed evaluation

Lean now verifies the cover for `[3, 2, 2, 3, 3]`. It checks all 33 unsigned orders and all 429 shortening replays to at most twelve crossings, including the four band-derived replays. The signed cover removes these words before the packed Jones computation. Lean proves that the natural-number encoding of signed words is injective and checks the encoded keys against the replay table. It then verifies that the remaining packed candidate list is empty for every order. [Replay encoding](../Proofs/ThirteenCrossingProfileReplays.lean) [Profile cover](../Proofs/ThirteenCrossingHintedProfiles/Profile32233.lean)

One two-order computation reached its twenty-second cap and was split into separate order checks, both of which passed within the cap. A kernel audit of the profile cover and the updated reduction confirmed only the Comparator-permitted axioms. The reduction now leaves ten four-strand and fourteen six-strand profiles. [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## The profile with four copies of the second generator

Lean checks all 37 unsigned orders of `[2, 4, 2, 3, 2]` and verifies that all seven surviving signings shorten to at most twelve crossings. A native Lean search produced six Artin and Markov recipes. The seventh was found in band generators and translated to Artin moves. All unsigned and signed batches passed the twenty-second cap. The audited reduction leaves ten four-strand and thirteen six-strand profiles and uses only the Comparator-permitted axioms. [Profile cover](../Proofs/ThirteenCrossingHintedProfiles/Profile24232.lean) [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Two covers with four copies of the third generator

Lean checks all 49 unsigned orders of `[2, 2, 4, 3, 2]` and all 50 of `[2, 3, 4, 2, 2]`. The packed scan returned 16 and 14 signings respectively. Band-generator searches supplied nine missing recipes. After translation to Artin and Markov moves, Lean checks that every surviving signing shortens to at most twelve crossings. Two large unsigned checks for `[2, 2, 4, 3, 2]` were split at the penultimate generator to meet the twenty-second cap. [Cover with 49 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile22432.lean) [Cover with 50 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile23422.lean)

The kernel audit checked both covers and the resulting reduction with only the Comparator-permitted axioms. Ten four-strand and eleven six-strand profiles remain. [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Three further profiles and shared replay lookup

Lean checks all 114 unsigned orders of the four-strand profile `[3, 8, 2]`. All three signings that pass the packed filter have explicit Artin and Markov shortenings. The checked hint table belongs to this profile. The reduction now uses the same certificate structure at both widths and checks the hints supplied by each certificate. [Four-strand cover](../Proofs/ThirteenCrossingHintedProfiles/Profile382.lean) [Profile certificates](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

Lean also checks 47 orders and 364 signings for `[3, 2, 2, 4, 2]` and 53 orders and 152 signings for `[3, 2, 4, 2, 2]`. Native Lean searches supplied most replays. For nine signings, a band-generator search supplied recipes that were translated to Artin and Markov moves, including a mirror recipe when the first translation failed. The two covers use the shared proof that a match on the encoded word identifies a checked shortening. Every certification module passed within twenty seconds. [Cover with 47 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile32242.lean) [Cover with 53 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile32422.lean) [Replay lookup proof](../Proofs/ThirteenCrossingProfileReplays.lean)

The kernel audit checked the three covers and the updated reduction with only the Comparator-permitted axioms. Nine four-strand and nine six-strand profiles remain. [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Two additional four-strand covers

Lean checks all 91 unsigned orders of `[3, 6, 4]` and 147 of `[4, 5, 4]`. The packed scans produce 89 and 63 surviving signings. Native Artin and Markov searches provided most of the shortenings. For the other eleven, band-generator searches supplied recipes that were translated to Artin and Markov moves. Every replay ends within the twelve-crossing bound. The covers use separate hint tables and passed in modules capped at twenty seconds. [Cover with 91 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile364.lean) [Cover with 147 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile454.lean)

The kernel audit checked both covers and the updated reduction with only the Comparator-permitted axioms. Seven four-strand and nine six-strand profiles remain. [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## The four-strand profiles are complete

The seven remaining four-strand covers check 1,540 unsigned orders and 1,007 surviving signings. The counts by profile are `[3, 7, 3]` with 221 orders and 290 signings, `[4, 6, 3]` with 297 and 263, `[4, 7, 2]` with 159 and 39, `[5, 4, 4]` with 153 and 33, `[5, 5, 3]` with 361 and 235, `[5, 6, 2]` with 212 and 87, and `[6, 4, 3]` with 137 and 60. The packed filters and replay tables were checked in bounded modules. Two unsigned batches for `[3, 7, 3]` and the slowest signed batches were split to keep the kernel checks short. [Profile registry](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

Seven replays for `[3, 7, 3]` end on three strands with 14 to 18 crossings. Lean verifies these Markov moves, transports the unit Jones hypothesis, and applies the existing three-strand detection theorem. The replay checker also accepts endpoints within the twelve-crossing bound. [Replay checker](../Proofs/ThirteenCrossingProfileReplays.lean) [Profile cover](../Proofs/ThirteenCrossingHintedProfiles/Profile373.lean)

Lean now proves that every unresolved thirteen-crossing case reduces to a six-strand core in one of nine profiles. The kernel audit checks all seven covers and this reduction with only the Comparator-permitted axioms. [Six-strand reduction](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Three more six-strand covers

Lean checks all 63 unsigned orders and 47 surviving signings for `[2, 2, 3, 4, 2]`, all 58 orders and 100 signings for `[2, 3, 3, 3, 2]`, and all 67 orders and 33 signings for `[2, 4, 3, 2, 2]`. Band-generator search supplied recipes that were translated to explicit Artin and Markov moves. Local conjugation identities supplied the Artin moves where the earlier translator reached its time cap. Three signings are handled by replaying the reversed word and applying the checked reversal invariance lemmas. Every replay reaches either the twelve-crossing bound or the three-strand detection theorem. [Cover with 63 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile22342.lean) [Cover with 58 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile23332.lean) [Cover with 67 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile24322.lean)

Two unsigned orders needed their packed signing calculations split into shorter batches. Lean proves that each packed residue test agrees with the scalar residue test, so splitting the input list preserves membership in the packed cover. The kernel audit checked the three covers and the resulting reduction with only the Comparator-permitted axioms. Six six-strand profiles remain. [Packed split proof](../Proofs/MatchingJonesEvaluation.lean) [Six-strand reduction](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

The exact Laurent evaluator returned unit Jones for all 424 signings sampled from six of the then-remaining profiles. The reduced Khovanov diagnostic over `𝔽₂` returned rank one in bidegree `(0,0)` for four outstanding replay cases, two each from `[3, 3, 2, 2, 3]` and `[4, 2, 2, 2, 3]`. The Khovanov ranks are computational evidence.

## Six-strand cover for `[4, 2, 2, 2, 3]`

Lean checks all ten unsigned orders and verifies replays for the 36 signings that passed the packed scan. Some of the replays join previously found paths in band generators, then translate that path to Artin and Markov moves. The two signings examined with the Khovanov diagnostic now have checked replays. The signed, unsigned, and replay modules each passed a twenty-second cap. The kernel audit checked the profile cover and the updated reduction with only the Comparator-permitted axioms. Five six-strand profiles remain. [Profile cover](../Proofs/ThirteenCrossingHintedProfiles/Profile42223.lean) [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Six-strand covers for `[3, 3, 2, 2, 3]` and `[3, 4, 2, 2, 2]`

Lean checks 24 unsigned orders and replays for 76 signings in the first profile, and 48 orders and replays for 132 signings in the second. The last two signings examined with the Khovanov diagnostic now have checked replays. The certificates use direct and reversed Artin and Markov recipes. Each replay reaches either the twelve-crossing bound or the three-strand detection theorem. The slowest signing checks use the proved split of the packed residue check, with each module capped at twenty seconds. [Cover with 24 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile33223.lean) [Cover with 48 orders](../Proofs/ThirteenCrossingHintedProfiles/Profile34222.lean)

The kernel audit checked both covers and the resulting reduction with only the Comparator-permitted axioms. The remaining six-strand profiles are `[3, 3, 3, 2, 2]`, `[3, 3, 2, 3, 2]`, and `[3, 2, 3, 3, 2]`. [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

## Six-strand cover for `[3, 2, 3, 3, 2]`

Lean checks all 69 unsigned orders and replays for the 787 signings that passed the packed scan. Two recipes replay the reversed word. The last of those was found by searching the reversed and reflected word, then converting the recipe back to the reversed word. Every replay reaches either the twelve-crossing bound or the three-strand detection theorem. [Profile cover](../Proofs/ThirteenCrossingHintedProfiles/Profile32332.lean)

The signed checks use replay keys indexed by unsigned order. Lean verifies those keys against the replay tables and proves that splitting a packed calculation into intervals preserves the candidate cover. The slowest intervals passed on retries capped at thirty seconds. The kernel audit checked the profile cover and the resulting reduction with only the Comparator-permitted axioms. The two remaining thirteen-crossing profiles are `[3, 3, 3, 2, 2]` and `[3, 3, 2, 3, 2]`. [Replay lookup](../Proofs/ThirteenCrossingHintedProfiles/Profile32332Shortenings.lean) [Interval proof](../Proofs/ThirteenCrossingSignedCover.lean) [Remaining cases](../Proofs/ThirteenCrossingCertifiedProfiles.lean)

The exact Laurent evaluator returned unit Jones for all 512 and 529 signings in the two remaining search lists, respectively. Artin and band-generator searches produced candidate paths for 502 of the 512 and 504 of the 529 signings. These counts describe the search output. The two profiles still require checked replay tables and signed covers.

## One six-strand profile remains

Lean checks 123 unsigned orders and all 512 signings for `[3, 3, 3, 2, 2]`. The last eight recipes move a band past successive letters until it meets its inverse, then reach the twelve-crossing bound. The search worked in band generators. The certificates replay explicit Artin and Markov moves, including four paths that start from the reversed word. [Completed profile](../Proofs/ThirteenCrossingHintedProfiles/Profile33322Complete.lean)

For `[3, 3, 2, 3, 2]`, Lean checks all 70 unsigned orders and replays for 506 of the 529 signings. The resulting reduction gives 23 explicit six-strand words with thirteen crossings. The kernel audit checks that the words are distinct and that both profile theorems and the reduction use only the Comparator-permitted axioms. The largest signing checks were split into intervals, with retries capped at thirty seconds. [Remaining words](../Proofs/ThirteenCrossingHintedProfiles/Profile33232Pending.lean) [Reduction theorem](../Proofs/ThirteenCrossingRemainingWords.lean)

Four of the replays for the two profiles were found by matching braid actions on a free group against earlier examples. The matches guided the search for Artin moves. Lean verifies the resulting moves and their endpoints directly.

## Five explicit unknot claims

Eighteen checked replay links reduce the 23 words in `[3, 3, 2, 3, 2]` to five representatives. Three links use row reversal. Lean transports knot closure, the Jones polynomial, and unknot status along these links. [Representative list and reduction](../Proofs/ThirteenCrossingRemainingRepresentatives.lean)

Lean also checks that each representative has thirteen crossings, closes to a knot, and has normalized Jones polynomial one. Thirteen-crossing detection is therefore equivalent to proving that all five representatives are unknots. The kernel audit uses only the Comparator-permitted axioms. The reduced Khovanov diagnostic over `𝔽₂` returned rank one in bidegree `(0,0)` for each representative. [Equivalence theorem](../Proofs/ThirteenCrossingRepresentativeChecks.lean)

## Detection through thirteen crossings

Cycling and decycling dual Garside factors exposed eleven-band representatives of all five remaining words. A band search supplied routes from those representatives to five-strand words with twelve crossings. The certificate for each case includes the conjugation and all intervening Artin and Markov moves. Lean verifies the five shortenings and applies the twelve-crossing detection theorem. [Detection through thirteen crossings](../Proofs/ThirteenCrossingDetection.lean)

A separate lemma derives the outer flype when its two powers are conjugated by different braids on the other strands. Both the flype lemma and the thirteen-crossing detection theorem passed kernel replay with only Comparator-permitted axioms. [Conjugated flype](../Proofs/BraidExchange.lean)
