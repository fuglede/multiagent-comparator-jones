# Twelve-crossing Jones detection

Lean proves that a knot closure with unit Jones polynomial is an unknot if it has a braid word of length at most twelve, at any width. The assembled theorem passed kernel replay with `propext`, `Classical.choice`, and `Quot.sound`. [Detection theorem](../Proofs/TwelveCrossingDetection.lean)

## Width and separated cases

`Proofs/TwelveCrossingReduction.lean` uses eleven-crossing detection as
a premise to reduce twelve crossings to five strands. Every generator
must occur at least twice, with four additional occurrences distributed
among the generators. The existing doubled-boundary sign restrictions
still apply.

A separated five-strand word at this bound with every generator repeated
can always be resolved. The balanced split gives two six-crossing,
three-strand factors. `Proofs/SixCrossingOverlapFactor.lean` checks all
4,096 signed words of that length after two necessary Burau tests for
unit Jones coefficients. Each accepted replay uses local Artin moves
and cycles only crossings disjoint from the seam with the other factor.
It exposes a singleton that can be destabilized in the full braid.
The remaining factor is detected by the three-strand theorem. Lean's
kernel replay passed and the axiom audit reported only the permitted
trio.

A diagnostic for the nonseparated core assembled 26,108 unsigned
orders from the three neighboring traces in 35 multiplicity profiles.
The cyclic and horizontal reflection comparison leaves 1,677 orders
in the diagnostic. `TwelveCrossing.reduce_twelve_to_orders` proves that
these enumeration rules cover the unseparated case. The signed
reduction uses the short-boundary restrictions, run-constant signs, and
a signed braid-rewrite test that rejects any word with a lower unsigned
representative. It retains the full unit Jones hypothesis.

The first 64 orders have 16 survivors under the integer evaluation.
A bounded shortening search found reductions for eight of them.
These were run results. The exhaustive signed check and the claims for
the outstanding representatives were pending at that stage.

`unitAtTwoMod17_of_unitAtTwo` establishes a second necessary test.
After one closure loop is removed, terms with an additional loop
vanish modulo seventeen at bracket parameter two. The matching
recurrence proves the resulting congruence.

The exterior-operator table checks all 42 matchings, including every
cup transition and each supertrace modulo seventeen. The matching
recurrence and `Strands5.Exterior.exteriorTest_of_unit` certify this
representation as a necessary condition for unit Jones coefficients.

The determinant of one minus the reduced Burau matrix at parameter
minus one now gives the same test. Lean proves the column transvection
identity for all exterior minors and identifies their supertrace with
the determinant. The resulting executable test uses four integer rows.
The determinant-only kernel check for 104 eligible words took about
1.8 seconds and kept seven words.

A lowering hint records the initial cut, three exposed positions, and
a final cut witnessing a lower normalized unsigned order. Lean checks
each hint on the all-positive word. Its signed applicability then
takes three sign lookups. The twelve-crossing reduction accepts any
checked hint table, including an incomplete one. A six-order kernel
sample checked the hints and the exact signed filter in 15.7 seconds.
The exact signed filter kept one word in that sample. Lean checked a
Markov replay for that word in about 3.4 seconds. The sample module
checks equality with the singleton list and proves that every signing
it retains closes to the unknot. The six-order check took about 23 seconds
with the replay included.

`detect_twelve_of_order_certificates` combines these local certificates
for all unsigned orders, without requiring the same data layout for
different batches. Each certificate must resolve the retained signings
that still have unit Jones coefficients. The sample satisfies the
stronger claim that every retained signing is an unknot.

`Proofs/TwelveCrossingSixOuterCrossings.lean` checks the complete unsigned
enumeration for profiles `[6, 2, 2, 2]` and `[2, 2, 2, 6]`. The first has
eight orders. Lean verifies the supplied lowering hints and the empty
signed candidate list. The second has no orders after symmetry
reduction. The revised symmetry test brought the joint check from
about 22 seconds to 15 seconds.

`ordersFor_eq_flatMap_firstTraces` factors each profile into batches by
its first two adjacent projections. For `[2, 4, 3, 3]`, the two unsigned
orders both have projections `010111` and `0010101`. Its signed cover
has one survivor, which Lean checked by a direct Markov replay.

When a band joining the first strand is a singleton, its Artin word has
the form `d σ₁^±1 d⁻¹`. All other bands use higher generators. Cycling to
put `σ₁^±1` last permits a direct left destabilization. The conjugators
then meet by cycling and cancel freely. This gives shorter checked
replays for both the new batch and the six-order sample.

`symmetryMinimumFour_eq` checks a faster symmetry test against the
original test for every word with indices below four. The initial
zero run of a normalized rotation comes from the leading false bits
of its first adjacent projection. Different run lengths settle the
base-four comparison. Equal run lengths use the full normal order.

For words containing generator zero, `ordersForFirstTrace_true_eq_empty`
rules out an entire projection batch if that projection starts with
generator one. On one empty `[2, 4, 3, 3]` batch, the older executable
test exceeded 15 seconds and the revised test took about 3.3 seconds.
The structural theorem resolves that batch directly.

A rotation of the reflected word can put any cyclic run of generator
three before the other crossings of the reflected first pair. Thus
`reflectedRunsFit_of_symmetryMinimumFour` rules out a third projection
if its cyclic true run is longer than the initial false run in the
first projection. The enumerator applies the test before assembling
the complete word. The full unsigned check for `[2, 4, 3, 3]` now takes
about 3.3 seconds, and the complete profile certificate takes about
20 seconds. `Proofs/TwelveCrossingEmptyProfiles.lean` verifies eight
more empty unsigned covers in about seven seconds.

The updated unsigned executable still returns 1,677 orders across
35 profiles. Exact evaluation of the first 64 orders returned 16
signed survivors. All 16 appear in the separately checked replay
catalog of 3,927 words. This comparison used compiled Lean. The
general signed coverage theorem still required a kernel certificate at that stage.

The task definition depended on integration of the eleven-crossing theorem.

## Batched signings and the combined profile reduction

The packed matching evaluator computes traces of multiple signings of one unsigned order together. Lean proves that its residue test retains every signing that passes the exact integer test. Applying the lowering constraints during sign generation prunes partial assignments as soon as the relevant letters are present. The proof transfers every signing from the original filter to the new calculation.

The profiles `[3, 2, 3, 4]` and `[4, 2, 2, 4]` contribute six and five unsigned orders, respectively. Their verified covers use nine words already present in the checked Markov replay list. The unsigned orders, lowering hints, packed sign tests, and replay memberships are checked individually in Lean.

The combined reduction excludes these two profiles, the eight empty profiles, the two profiles with six occurrences of an outer generator, and `[2, 4, 3, 3]`. It reduces any remaining twelve-crossing counterexample to one of the other 22 multiplicity profiles. [Combined reduction](../Proofs/TwelveCrossingCertifiedProfiles.lean)

## Separate checks for unsigned orders and signed traces

`ordersFor_eq_traceBlock` reduces an unsigned cover to independently checked blocks of adjacent projections. The identity excludes first projections starting with generator one and lets each block reuse lists of the other projections. For a signed block, Lean first checks the exact list of signings that pass the boundary and determinant tests. It then checks the packed matching trace and replay membership on those explicit signings. The proof of the signed cover uses the lowering-hint conditions already imposed during sign generation.

The new certificates cover the nine unsigned orders in `[2, 2, 5, 3]`, the 25 in `[2, 6, 2, 2]`, and the 20 in `[5, 2, 2, 3]`. The packed trace retains seven, zero, and four signings, respectively. Lean checks membership of all eleven in the Markov replay catalog. This brings the combined reduction to 16 certified profiles out of 35. [Combined reduction](../Proofs/TwelveCrossingCertifiedProfiles.lean)

The three new profile certificates and the combined reduction were rebuilt with Lean 4.36 and admitted again by the kernel. The combined reduction uses only `propext`, `Classical.choice`, and `Quot.sound`.

The `[2, 3, 4, 3]` certificate checks eight more orders and six replay memberships. The first projections give two unsigned slices. The second projection splits each slice further, and Lean verifies the concatenation. The combined reduction now certifies 17 profiles and leaves 18.

## Checking the signings without replays

The replay checker now looks up a word by skipping whole catalog chunks with verified lengths. Lean proves equality with ordinary list indexing at every index. After verifying the list of eligible signings, the new coverage lemma evaluates the matching trace on any words absent from the supplied replay list. Replay membership discharges the other signings. The lemma transfers the resulting empty list to the original signed cover.

For eight orders of `[3, 4, 2, 3]` whose eligible signings all have replays, the matching coverage check took about 0.7 seconds, compared with about 7.5 seconds when it recomputed their traces. Both checks ran in the kernel. The independent eligibility and replay membership checks still run for the new certificate.

The new covers certify `[2, 2, 6, 2]`, `[3, 4, 2, 3]`, `[4, 3, 2, 3]`, and `[5, 2, 3, 2]`. Together these profiles give 131 unsigned orders and 113 checked replay memberships. No signing of `[2, 2, 6, 2]` passes the packed trace. The combined reduction certifies 21 out of 35 profiles. [Combined reduction](../Proofs/TwelveCrossingCertifiedProfiles.lean)

The certificate for `[4, 2, 4, 2]` covers 47 unsigned orders and verifies all 68 replay entries retained by the packed trace. Each of the twelve signed batches checked in under twelve seconds. The combined reduction now excludes 22 of the 35 profiles. [Profile certificate](../Proofs/TwelveCrossingPacked4242.lean)

`coverageChecked_of_allSigningsReplayed` uses the full eligible signing list whenever every entry in it has a replay. The packed trace can only discard words from that list. On eight `[4, 2, 4, 2]` orders, the direct inclusion check took 87 milliseconds of kernel time, compared with about six seconds for the trace check. Ten of this profile's twelve batches now use the direct proof.

## Profiles with five first crossings or three final crossings

Lean verifies all 53 orders of `[5, 3, 2, 2]` and 54 orders of `[4, 2, 3, 3]`. The respective certificates check 16 and 91 replay entries. The trace check runs only on eligible signings missing from the replay list. The combined reduction excludes 24 of the 35 multiplicity profiles. [Combined reduction](../Proofs/TwelveCrossingCertifiedProfiles.lean)

## Reversal of the crossing order

`jonesCoefficient_reverseWord` proves that reflecting the row boundaries of the smoothing graph preserves the circle count. Reversal permutes the bracket states and preserves the writhe, so it preserves each normalized Jones coefficient. The same graph argument preserves the one-component closure test. The existing reversal of Markov moves preserves the unknot condition.

`leastNormalReversalReflection` minimizes the unsigned code among normal words of the same length that preserve these three detection properties. The representative is minimal among normalized rotations of both horizontal orientations of its original and reversed words. `detect_twelve_of_remaining_reversal_certificates` combines the verified profiles with certificates for only those remaining orders.

A compiled Lean count found 826 reversal-minimal orders among the 1,463 orders in the 14 unresolved profiles. This is a measurement of the executable enumeration. The reduction and its preservation of the candidate conditions were kernel checked. [Reversal proof](../Proofs/JonesRowReversal.lean) [Combined reduction](../Proofs/TwelveCrossingCertifiedProfiles.lean)

## Three crossings on each of the first two generators

For `[3, 3, 4, 2]`, reversal retains 158 of the 294 unsigned orders in the executable enumeration. Lean checks the exact filtered list in sixteen projection blocks and checks its signed cover, lowering hints, and 592 replay entries in forty batches. The combined theorem now requires certificates for just ten profiles. The new profile and combined theorem use only `propext`, `Classical.choice`, and `Quot.sound`. [Remaining profiles](../Proofs/TwelveCrossingRemainingProfiles.lean)

## Profiles with two crossings at each boundary

The reversal-filtered certificates for `[2, 3, 5, 2]` and `[2, 5, 3, 2]` cover 30 and 36 unsigned orders, respectively. Lean checks the signed cover and 98 replay entries across the two profiles. The combined twelve-crossing proof now needs certificates for eight profiles. [Remaining profiles](../Proofs/TwelveCrossingRemainingProfiles.lean)

## Profiles with four crossings of the first generator

The reversal-filtered covers for `[4, 4, 2, 2]` and `[4, 3, 3, 2]` contain 38 and 48 orders. Lean verifies the signed covers and the 24 and 104 replay entries. Six profiles remain in the combined twelve-crossing reduction. [Remaining profiles](../Proofs/TwelveCrossingRemainingProfiles.lean)

## Pruning first projections by their leading zero run

A symmetry-minimal order starts with a run of generator zero at least as long as every run in the cyclic first adjacent projection. Lean proves `ordersFor_eq_traceBlock_maximalRun`, which preserves the exact order list after filtering the first projections by this condition. The profiles `[3, 2, 5, 2]` and `[3, 2, 4, 3]` each use one first projection out of the three in the earlier enumeration.

Each profile has 46 reversal-minimal orders. The certificates check 154 and 256 Markov replay entries, respectively. Lean verifies the combined reduction to four remaining profiles with only the permitted axioms. [Remaining profiles](../Proofs/TwelveCrossingRemainingProfiles.lean)

## Profiles with four or five crossings of the second generator

The certificates for `[3, 5, 2, 2]` and `[3, 4, 3, 2]` cover 66 and 121 reversal-minimal orders, respectively. Lean verifies the signed covers and the 14 and 316 replay entries. The combined reduction has two remaining profiles. [Remaining profiles](../Proofs/TwelveCrossingRemainingProfiles.lean)

## Completion of the signed cover

The final two profiles are `[3, 3, 3, 3]`, with 80 reversal-minimal orders and 356 replay entries, and `[2, 4, 4, 2]`, with 77 orders and 489 replay entries. Their order and signing batches check with the same verified filters and replay catalog. `remainingReversalProfiles_eq_nil` verifies that the complete list of 35 profiles has been covered. [Profile assembly](../Proofs/TwelveCrossingRemainingProfiles.lean)
