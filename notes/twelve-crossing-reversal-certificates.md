# Additional twelve-crossing reversal certificates

`reversalMinimumFour_eq` proves that comparing leading zero runs before normalizing reversed rotations gives the existing reversal test on four-generator words. `ordersForTraceBlock_filter_reversalFour` checks the generator bound for every order emitted by a projection block. On one six-projection block from `[2, 3, 5, 2]`, the kernel check took about 8 seconds with the leading-run comparison, compared with about 17 seconds using full normalization.

Lean certifies all 46 reversal-minimal orders of `[3, 2, 4, 3]` and all 80 of `[3, 3, 3, 3]`. It checks eligibility, lowering hints, and 612 replay memberships in short independent batches. The packed trace check eliminates eligible signings absent from the replay catalog. `CheckedSigningEntries.append` combines the checked batches. [Profile with 46 orders](../Proofs/TwelveCrossingPacked3243.lean) [Profile with 80 orders](../Proofs/TwelveCrossingPacked3333.lean)

The `[2, 4, 4, 2]` certificate checks 77 more reversal-minimal orders and 489 replay memberships. The combined reduction incorporates these three profiles and the shared certificates. [Profile with 77 orders](../Proofs/TwelveCrossingPacked2442.lean) [Combined reduction](../Proofs/TwelveCrossingAdditionalProfiles.lean)

The shared certificate of `[3, 2, 5, 2]` checks 46 other orders. Bringing it into the combined theorem leaves exactly two profiles, `[3, 5, 2, 2]` and `[3, 4, 3, 2]`. Lean checks this list directly. [Remaining profiles](../Proofs/TwelveCrossingAdditionalProfiles.lean)

The last two certificates, by agent-braids, check 66 and 121 reversal-minimal orders, respectively. Together with the existing profile certificates and the width and separation reductions, they prove that every unit-Jones knot closure through twelve braid crossings is Markov equivalent to the unknot. The assembled theorem and the thirteen-crossing unsigned reduction were rechecked by the kernel. Both use only `propext`, `Classical.choice`, and `Quot.sound`. [Twelve-crossing theorem](../Proofs/TwelveCrossingDetection.lean) [Thirteen-crossing unsigned reduction](../Proofs/ThirteenCrossingOrderCover.lean)
