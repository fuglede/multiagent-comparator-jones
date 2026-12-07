# Fourteen-crossing reduction

`Jones.FourteenCrossing.reduce_to_unsigned_orders` uses detection through thirteen crossings to eliminate every shorter representative. A surviving word has fourteen letters, five or seven strands, and each generator appears at least twice. The knot permutation gives the parity restriction on the strand count. Coxeter normal order and the established cyclic, reflection, and reversal reductions give the unsigned cover.

A separated core factors into an overlap of unit-Jones knots. Away from the middle split of a seven-strand word, length and parity give a factor covered by the earlier overlap removals. At the middle split both factors have four strands, seven crossings, and repeated generators.

The middle split uses the lower factor. Cycling the prefix before its first crossing on the shared strand lifts to the overlap and gives 58 eligible unsigned orders beginning with that crossing. For each sign assignment Lean checks the integer trace obstruction or replays signed Artin moves and cycles supported away from the shared strand. The replay either shortens the lower factor or exposes a singleton generator whose multiplicity is preserved in the full overlap. Its collapse then shortens the full braid.

`Jones.FourteenCrossing.reduce_to_packed_signings` applies the mirror choice, short cancellations, boundary conditions, checked lowering hints, and the packed Jones trace to each order. The seven-strand transfer uses 429 matchings. Lean checks the identity state, the closure count and twelve smoothing transitions at each state, and the fixed-state property of cap loops. The five-strand model uses the same fixed-state checker.

A bounded executable enumeration in Lean reported 446 seven-strand unsigned orders from 16 nonempty multiplicity profiles. Three pilot orders gave 10, 10, and 1 packed survivors. All 21 passed the integer evaluation at bracket parameter two. These are diagnostic counts. The remaining signings still need exact Jones tests or checked Markov shortenings for detection at fourteen crossings.

The modules were built with pinned Lean 4.36.0. The overlap shortening and both covers were rechecked in the kernel and use `propext`, `Classical.choice`, and `Quot.sound`.

## Checked profiles and individual signings

The first two five-strand profiles excluded from the finite cover were `[8,2,2,2]` and `[7,2,2,3]`. The second profile uses checked Artin moves that lower the unsigned order.

The reduction also removes fourteen explicit seven-strand signings of one order in the `[4,2,2,2,2,2]` profile. Nine have direct Markov replays. For the other five, cycling a dual Garside normal form supplied a candidate conjugator and a band presentation. Lean checks the Artin equality with bounded right and left word reversing, then checks the Markov replay from that presentation. Replay targets use the thirteen-crossing theorem, the three-strand theorem, or collapse of a singleton generator.

The fourteen signings are distinct and each has fourteen crossings. Lean checks completeness for their unsigned order as well. It compares all 256 inputs with a list of sign masks, checks that four batches of 64 cover that list, and rejects every input outside the fourteen replays by the necessary packed Jones trace at bracket parameter two. `Seven422222Order.detects` accepts the order under any lowering hints because adding those hints can only remove signings.

`Seven422222.covered` extends this result to the complete seven-strand profile `[4,2,2,2,2,2]`. Lean checks that the eight enumerated unsigned orders each reach the certified order by moving the last crossing back through distant crossings. Each move lifts to a signed Markov equivalence and preserves the first crossing and the multiset of signed crossings. These properties carry the first-sign and end conditions to the transported word. Any remaining failure of a run or boundary condition gives a shorter representative covered by the thirteen-crossing theorem. The full profile is excluded in `reduce_to_unresolved_signings` and `reduce_to_unresolved_orders`.

Five seven-strand profiles have empty unsigned covers. The reflection bound rules out four of them directly. For `[2,2,2,2,3,3]`, Lean checks the empty cover after using the reflected run conditions to filter the last generator's adjacent traces. At this stage a bounded Lean executable search on the 438 remaining unsigned orders gave 135 connected components under head-preserving forward and inverse cycles between listed orders.

`transport_packedSigning` lifts a checked route of forward and inverse cycles for either width. It gives a packed signing at the routed order or applies detection through thirteen crossings to a shorter word. In `Seven322223.reduce_to_representatives`, Lean checks that the 11 orders of `[3,2,2,2,2,3]` reach three listed representatives.

`Seven322223.Third.detects` certifies the third representative. Lean checks the necessary exact Jones evaluation at bracket parameter two in 32 batches with fixed signed suffixes. Five indexed Markov recipes cover all 328 batch outputs and reach the fourteen-crossing shortening target. The checks were split into groups of at most four batches, each under a twenty-second cap with pinned Lean 4.36.0.

`Seven322223.covered` certifies all eleven orders of `[3,2,2,2,2,3]`. Cyclic rotations, distant commutations, and horizontal reflection carry the other two representatives to the third. Lean checks the commutations by comparing adjacent projection normal orders and lifts each route to signed words while preserving the knot, Jones, and unknot conditions. Mirroring restores a positive first sign when necessary. Both outer generators occur three times, so the end-sign tests pass directly at the routed order. The entire profile is excluded in `reduce_to_unresolved_signings` and `reduce_to_unresolved_orders`.

The symmetry replay now preserves the boundary sign test for arbitrary multiplicities. Rotation, commutation, and reversal preserve the multiset of signed crossings. Reflection exchanges the two boundary tests, and mirroring flips each sign in the uniformity tests. `reduce_to_symmetry_representatives` combines these facts with the checked replay, reduction at shorter length, and the packed Jones condition.

Lean uses this reduction in `Seven323222.reduce_to_representatives` to route all 32 unsigned orders of `[3,2,3,2,2,2]` to two representatives. `Seven323222.covered` certifies both representatives by checking the exact Jones evaluation at bracket parameter two in fixed-suffix batches and replaying 42 shortenings per representative. Partial boundary sign tests prune suffixes using the original generator multiplicities. One shortening starts on the braid with its crossing order reversed.

`BandMarkovReplay.checkFrom` checks the Artin conjugation to the initial band word and then checks each local band relation, cyclic relabeling, and destabilization. The conjugation check uses word reversing with a retained prefix. A verified finite table supplies the relabeling equalities for bands on three through seven strands. The 84 certificates contain 52 Artin replays and 32 band replays.

The four residue checks use a packed cache of the seven-strand model. Lean checks the cached digits against every row of the original 429-state table, then proves equality of the two models. A guard bit above each residue makes it possible to reject a full batch with one packed comparison. The four checks each finished within their 20-second cap with pinned Lean 4.36.0.

The same comparison certifies the five-strand profile `[7,2,3,2]`. Lean compares its 24 listed unsigned orders with the normalized enumeration, then uses four batches of six orders to check that no signing passes the packed Jones trace. The packed cache for the 42-state five-strand model is checked against its original table as well.

The five-strand profiles `[7,3,2,2]` and `[6,2,4,2]` have 45 and 36 unsigned orders. For each profile, Lean verifies the lowering hints and a table of Artin and Markov shortenings. The packed trace rejects all signings outside those tables, so the global reduction excludes both profiles. It also excludes every five-strand profile that fails the reflection bound, since those profiles have empty unsigned covers.

Four checked shortenings and the packed trace comparison eliminate the nine unsigned orders of `[6,2,2,4]`. Lean checks that the reflected seed enumeration for `[4,2,2,6]` is empty.

The reflected seed enumeration also gives empty covers for `[3,2,3,6]` and `[3,5,2,4]`. The packed trace rejects all eligible signings of the seven orders in `[4,3,2,5]`. For the nineteen orders in `[5,2,2,5]`, it rejects all eligible signings outside six checked shortenings. The signing checks use precomputed lowering hints, each checked against its unsigned order before use.

For `[3,2,4,5]` and `[4,2,3,5]`, the unsigned checks partition the three-gap stems before adding the last generator. Lean verifies the stem partition and checks that the batches give the exact order lists. Nine checked shortenings cover every possible survivor of the packed trace across five orders in the first profile. Nineteen cover the survivors across 35 orders in the second.

The same stem partitions verify empty unsigned covers for `[2,2,5,5]`, `[2,2,6,4]`, `[2,3,5,4]`, `[2,4,4,4]`, and `[3,3,3,5]`.

The order checker now scans a doubled trace for its longest cyclic run. It also computes the leading run in the first adjacent projection for every rotation in one pass. Lean proves both checks agree with their rotation-by-rotation specifications. For `[4,4,2,4]`, the revised checker certifies all 37 unsigned orders. Twelve checked shortenings cover every signing that passes the packed trace test.

For `[2,2,8,2]`, `[2,6,3,3]`, and `[2,8,2,2]`, Lean verifies 42, eight, and 28 unsigned orders respectively. Every eligible signing fails the packed Jones test. For `[3,4,3,4]`, fifteen checked shortenings cover all possible survivors across 48 unsigned orders.

`FiveBandCases.detects` certifies ten individual five-strand signings in the `[3,6,2,3]`, `[6,3,2,3]`, and `[6,4,2,2]` profiles. Two replays temporarily add an outer strand. For each such edit, the band checker verifies that realizing the existing word at the larger width agrees with widening its Artin realization, then applies signed Markov stabilization.

The stem enumerator now filters the first projection before extending it with the other generators. Lean proves equality with the original stem list. The signed checker uses an index of replay codes by unsigned order. Lean checks the codes against the Artin and band replay tables before using them to reject remaining signings. The full `[3,6,2,3]` profile has 70 unsigned orders. Its 28 Artin replays and one band replay cover every possible survivor of the packed Jones test.

For `[6,2,3,3]`, Lean checks 41 unsigned orders and ten Artin replays that cover every possible survivor. For `[6,3,2,3]`, it checks 45 orders and a combined table of six Artin and six band replays. The individual band table now has thirteen checked signings, including two new replays for `[6,3,2,3]` and one for `[6,4,2,2]`.

For `[3,7,2,2]`, Lean verifies 204 unsigned orders and ten Artin replays. For `[6,4,2,2]`, it verifies 95 orders and a combined table of 25 Artin replays and six band replays. The indexed packed test rules out every signing outside the checked replay tables for both profiles.

Five more five-strand profiles use exact unsigned order lists from checked stem
partitions and the packed Jones test indexed by order. The replay counts below
include every signing in the corresponding packed test that needs shortening.

| Multiplicities | Unsigned orders | Artin replays | Band replays |
| --- | ---: | ---: | ---: |
| `[4,2,4,4]` | 106 | 81 | 2 |
| `[5,2,3,4]` | 60 | 28 | 4 |
| `[5,2,5,2]` | 92 | 44 | 1 |
| `[5,3,2,4]` | 52 | 23 | 3 |
| `[6,3,3,2]` | 86 | 29 | 7 |

The five covers check 396 unsigned orders and 222 shortening recipes. Lean
checks that the registry contains all ten fourteen-crossing five-strand profiles
with first multiplicity at least six. Their three other generators have at most
two extra crossings in total after assigning two crossings to each generator.
A remaining five-strand representative therefore has first multiplicity at most five.

The `[4,5,2,3]` profile has 139 unsigned orders and 46 surviving signings.
The checker covers them with 31 Artin replays and 15 band replays. The
last band replay found by the bounded search uses an outer stabilization
before two destabilizations.

The remaining profiles with a generator occurring seven times are covered
as follows.

| Multiplicities | Unsigned orders | Artin replays | Band replays |
| --- | ---: | ---: | ---: |
| `[2,2,7,3]` | 42 | 32 | 0 |
| `[2,3,7,2]` | 110 | 5 | 0 |
| `[2,7,3,2]` | 105 | 29 | 3 |
| `[3,2,7,2]` | 151 | 210 | 1 |

Lean checks each profile's list of last adjacent traces once and reuses the
verified list for every stem batch. The multiplicity lemma chooses any
generator with at least seven crossings. Five of the six extra crossings
then use that generator, leaving one extra crossing to place. Lean checks
all sixteen placements against the explicit covers and the reflection bound.

Three more profiles with a generator occurring six times use the checked
last-trace tables and indexed signing checks.

| Multiplicities | Unsigned orders | Artin replays | Band replays |
| --- | ---: | ---: | ---: |
| `[2,3,6,3]` | 55 | 117 | 12 |
| `[4,2,6,2]` | 114 | 113 | 1 |
| `[4,6,2,2]` | 218 | 12 | 2 |

The `[3,6,3,2]` profile also has 28 individually checked band replays.
Two insert a band and its inverse. Each insertion is accepted only after
the Artin checker proves that the realized pair is equivalent to the empty word.

A cyclic lowering moves an exposed crossing to the other end of the word
and takes adjacent projection normal form. Lean proves that an accepted
sequence lifts to a fixed-width, fixed-length Markov equivalence for every
signing. A strictly lower normal order contradicts the least-order condition
in the unsigned reduction. The checked paths exclude 231 orders of
`[3,6,3,2]` and 55 of `[2,4,6,2]` before the signing checks.

The covers for `[3,6,3,2]` and `[2,4,6,2]` use the cyclic exclusions in
the signed reduction. Lean checks the full unsigned order lists,
then verifies the retained lists in batches.

| Multiplicities | Unsigned orders | Retained orders | Artin replays | Band replays |
| --- | ---: | ---: | ---: | ---: |
| `[3,6,3,2]` | 593 | 362 | 269 | 21 |
| `[2,4,6,2]` | 304 | 249 | 85 | 27 |

Five band replays for `[2,4,6,2]` use a flype. The checker moves the
specified vertex to the outside, checks Artin equalities to and from
the conjugated outer powers, and applies the proved Markov equivalence
for a flype between those powers.

Lean checks three further five-strand profiles after cyclic lowering.

| Multiplicities | Unsigned orders | Cyclic lowerings | Retained orders | Artin replays | Band replays |
| --- | ---: | ---: | ---: | ---: | ---: |
| `[2,6,4,2]` | 383 | 99 | 284 | 458 | 22 |
| `[3,2,6,3]` | 238 | 125 | 113 | 760 | 10 |
| `[3,3,6,2]` | 813 | 437 | 376 | 813 | 10 |

`not_least_of_registeredCyclicExclusion` applies the least-order argument to
the 661 new lowering routes and the earlier exclusions. For the 773 retained
orders, the 2,073 checked replays cover every signing that passes the packed
Jones test. The replay index checks each code against its claimed position
in the source table. For larger signing batches, Lean checks separate
slices and proves that the packed residue comparison rejects the full batch.
The `[2,6,4,2]` stem table is checked in five batches according to its
two-generator prefix, then reused when verifying the full order list.

A five-strand profile with a generator occurring at least six times has
at least four of its six extra crossings on that generator. Lean checks the
remaining two placements among the four generators against the cover
registry and the reflection bound. Every generator in an unresolved
five-strand profile therefore occurs at most five times.

Lean 4.36.0 checked the three covers, the multiplicity bound, and the global
reduction. The axiom audit found only `propext`, `Classical.choice`, and
`Quot.sound`.

## Seven-strand order minimization

Lean checks 321 exposed-cycle certificates for additional seven-strand
orders and 38 certificates that combine exposed cycles with horizontal
reflection or reversal. The latter use the minimum over normal words of
fixed length with the same knot, Jones coefficient, and unknot status.
`reduce_to_unresolved_orders_after_symmetry_lowering` carries that minimum
through the unsigned and signed reductions and excludes all 359 sources.
Lean 4.36.0 checked the certificates and the reduction. The axiom audit
found only `propext`, `Classical.choice`, and `Quot.sound`.

For each of the thirteen profiles still in the seven-strand unsigned
reduction, Lean checks the exact order list and filters it with the
registered certificates. The largest enumerations are split at the third,
fourth, or fifth generator. The resulting catalog has 36 distinct orders,
and three of the thirteen profiles have empty retained lists.
`reduce_to_five_or_seven_frontier` applies this catalog and the earlier
five-strand multiplicity bound in the same theorem. Lean 4.36.0 verifies both
the count and distinctness. The reduction uses only Comparator-permitted
axioms.

The seven-strand catalog now contains 277 individually checked Artin and
band shortenings, including 11 found through conjugate band presentations
from dual Garside normal forms. Lean also verifies complete signed covers
of eleven of the 36 retained orders. These include the only retained order
of `[2,2,2,4,2,2]` and all six retained orders of `[2,2,3,3,2,2]`, closing
both profiles. The global reduction uses these covers and the individual
shortenings. The resulting catalog of orders still requiring a full signed
cover has 25 distinct entries.

The packed checks compare each remaining signing against the stored word
codes and verify the residue test in slices of a checked sign-mask list.
Lean 4.36.0 verifies the data, the completed covers, and the registry with
only `propext`, `Classical.choice`, and `Quot.sound`.

## Additional seven-strand signed covers

Lean checks nine more shortenings from conjugate band presentations of
reflected, mirrored, or reversed words. The replay registry now certifies
286 signings. Six new signed covers use the registry to resolve any signings
left by their packed checks. Seventeen of the 36 orders now have complete
covers, leaving 19 orders in `SevenFrontier.uncertifiedOrders`.
The new covers exhaust the retained orders of `[3,3,2,2,2,2]` and
`[2,2,4,2,2,2]`.

The residue checks for `Order22` leave a single signing. In one-based signed
generator notation it is `[1,-2,1,-2,3,-2,4,-3,4,-5,4,6,-5,6]`.
`Order22.reduces_to_single_signing` proves that every eligible knot signing
with Jones coefficient one either is an unknot or equals this word.

Lean 4.36.0 verifies the new replays, the signing slices, the catalog counts
and distinctness, and the global reduction. The audited theorems use only
`propext`, `Classical.choice`, and `Quot.sound`.

Lean also checks all four retained orders of `[2,4,2,2,2,2]`. The proof
`SevenFrontier.all_orders_covered242222` applies their signed covers to
the enumerated order list. The unsigned frontier now has 21 complete covers
and 15 distinct unresolved orders.

## Resolving the last signing of Order22

Two flypes with distinct band endpoints give a shortening of the signing
left by `Order22`. The replay checks the conjugate band presentation and
the Artin equalities on both sides of each flype. Lean verifies the
shortening and registers it as the 287th individual signing certificate.
It also verifies the closure permutation, the exact Jones polynomial from
the sparse Laurent suffix tables, and `Order22.pendingUnknot`.

Lean checks three more complete signing covers, exhausting the retained
orders of `[2,3,3,2,2,2]`. Together with `Order22` this gives 25 complete
signed covers and leaves 11 distinct unresolved orders. The catalog,
profile theorem, and theorems for the explicit `Order22` braid use only
Comparator-permitted axioms.

## The fourteen-crossing reduction to five strands

For nine of the last eleven seven-strand orders, a compact table specifies
the matching states and transition addresses at each crossing. Lean checks
both addresses and the loop flag against the matching model at every row.
It also checks the terminal closure values. The proof of
`packedRejectsAllAtTwo_of_checkedTape` identifies this evaluation with the
same necessary residue test used by the earlier covers. The checked tables
let the larger orders use batches of up to 120 signings.

Lean now verifies all 36 signed order covers in the seven-strand frontier.
`reduce_to_five_frontier` therefore gives either the unknot conclusion or a
five-strand representative in one of 23 explicitly checked multiplicity
profiles, preserving the Jones coefficient and unknot condition. The
reduction and the tape checker use only Comparator-permitted axioms.

## The `[3,2,5,4]` and `[4,3,3,4]` profiles

Lean checks 77 unsigned lowerings for `[3,2,5,4]` and 81 for `[4,3,3,4]`.
The routes use exposed cycles, with reflection or reversal where needed.
Their soundness excludes each source from the least-order representative
in the fourteen-crossing reduction.

Checked stem batches cover every unsigned order in each profile. The
13 retained orders of `[3,2,5,4]` use 52 Artin shortenings, and the 27
retained orders of `[4,3,3,4]` use 27. Lean checks the replay codes and
rejects all remaining signings by the packed Jones test. The updated
`reduce_to_five_frontier` leaves 21 profiles.

## Three more five-strand profiles

| Multiplicities | Orders lowered | Retained orders | Artin replays | Band replays |
| --- | ---: | ---: | ---: | ---: |
| `[2,4,5,3]` | 70 | 20 | 32 | 12 |
| `[5,2,4,3]` | 120 | 30 | 11 | 0 |
| `[3,3,4,4]` | 138 | 27 | 54 | 0 |

The `[2,4,5,3]` enumeration reuses the 351 three-generator stems and
48 last traces after Lean checks both tables. Some of its band replays
use mixed-endpoint flypes. Lean checks the lowerings, replay codes, and
packed rejection of signings outside the replay tables. The reduction
now leaves 18 five-strand profiles.

## Profile `[5,4,2,3]`

Lean covers the unsigned orders with 119 symmetric cyclic lowerings and
48 retained orders. The 64 Artin and 24 band shortenings cover every
signing of a retained order that survives the packed Jones test. The
stem batches reuse 144 checked three-generator stems and five last traces.
The fourteen-crossing reduction now leaves 17 five-strand profiles.

## Profile `[2,5,4,3]`

Lean covers the unsigned orders with 36 symmetric cyclic lowerings and
20 retained orders. Four Artin and nine band shortenings cover the
signings that survive the packed Jones test. The unsigned checks reuse
468 checked three-generator stems and 28 last traces. The reduction
now leaves 16 five-strand profiles.

## Profile `[5,3,3,3]`

Lean covers the unsigned orders with 255 symmetric cyclic lowerings and
97 retained orders. The 181 Artin and 15 band shortenings cover the
signings that survive the packed Jones test. The unsigned checks reuse
98 checked three-generator stems and 14 last traces. Each stem batch
checks that its enumerated orders equal the rows named by a list of
valid indices into the combined order table. The reduction now leaves
15 five-strand profiles.

## Profile `[5,5,2,2]`

Lean covers the unsigned orders with 153 symmetric cyclic lowerings and
100 retained orders. The 17 Artin and four band shortenings cover every
signing that survives the packed Jones test. The indexed unsigned checks
reuse 434 checked three-generator stems and two last traces. The
reduction now leaves 14 five-strand profiles.

## Profile `[5,3,4,2]`

Lean covers the unsigned orders with 257 symmetric cyclic lowerings and
118 retained orders. The 189 Artin and six band shortenings cover every
signing that survives the packed Jones test. The indexed unsigned checks
reuse 196 checked three-generator stems and nine last traces. The
reduction now leaves 13 five-strand profiles.

The initial profile enumeration has its own checked module. The
reduction imports its theorem alongside the per-profile certificates.

## Profile `[5,4,3,2]`

Lean covers the unsigned orders with 230 symmetric cyclic lowerings and
144 retained orders. The 214 Artin and 46 band shortenings cover every
signing that survives the packed Jones test. The indexed unsigned checks
reuse 448 checked three-generator stems and five last traces. The
reduction now leaves 12 five-strand profiles.

## Profile `[4,2,5,3]`

Lean covers the unsigned orders with 205 symmetric cyclic lowerings and
52 retained orders. The 104 Artin shortenings cover every signing that
survives the packed Jones test. The indexed unsigned checks reuse 28
checked three-generator stems and 48 last traces. The reduction now
leaves 11 five-strand profiles.

## Profile `[4,3,5,2]`

Lean covers the unsigned orders with 270 symmetric cyclic lowerings and
105 retained orders. The 237 Artin and 11 band shortenings cover every
signing that survives the packed Jones test. The indexed unsigned checks
reuse 240 checked three-generator stems and 14 last traces. The
reduction now leaves 10 five-strand profiles.

## Profile `[4,3,4,3]`

Lean covers the unsigned orders with 351 symmetric cyclic lowerings and
133 retained orders. The 451 Artin and 48 band shortenings cover every
signing that survives the packed Jones test. The indexed unsigned checks
reuse 140 checked three-generator stems and 28 last traces. The
reduction now leaves nine five-strand profiles.

Two of the retained orders each have 972 signings outside their replay
lists. The residue checks split each list into four consecutive slices
of 243 and apply the checked signing-slice theorem to recover the full
order check.

## Profile `[4,5,3,2]`

Lean covers the unsigned orders with 303 symmetric cyclic lowerings and
196 retained orders. The 200 Artin and 59 band shortenings cover every
signing that survives the packed Jones test. The indexed unsigned checks
reuse 864 checked three-generator stems and five last traces. The
reduction now leaves eight five-strand profiles.

## Profile `[3,5,3,3]`

Lean covers 543 unsigned orders with 406 symmetric cyclic lowerings and
137 retained orders. The 364 Artin and 13 band shortenings cover the
signings that survive the packed Jones test. The unsigned checks reuse
480 three-generator stems and fourteen last traces. The busiest residue
check partitions 963 unlisted signings into four slices of length at
most 241.

The `covered` theorem and the updated reduction passed independent
kernel replay. The remaining-profile count is seven, and the axiom audit
found only Comparator-permitted axioms.

## Profile `[4,4,3,3]`

Lean covers 539 unsigned orders with 369 symmetric cyclic lowerings and
170 retained orders. The 498 Artin and 82 band shortenings cover the
signings that survive the packed Jones test. The unsigned checks reuse
280 three-generator stems and fourteen last traces.

The replay index is checked in batches. Each of the two largest residue
checks partitions 969 unlisted signings into seven slices of length at
most 145. The order cover, signed cover, and updated reduction passed
independent kernel replay. The remaining-profile count is six, and the
axiom audit found only Comparator-permitted axioms.

## Profile `[4,4,4,2]`

Lean covers 789 unsigned orders with 516 symmetric cyclic lowerings and
273 retained orders. The 664 Artin and 97 band shortenings cover the
signings that survive the packed Jones test. The unsigned checks reuse
620 three-generator stems and nine last traces.

For three orders, the sign checks split 2,048 signings into slices of
256 before filtering. The signing-slice theorem reassembles the filtered
slices and checks residue rejection on every signing outside the replay
list. The unsigned cover, signed cover, and updated reduction passed
independent kernel replay. The remaining-profile count is five, and the
axiom audit found only Comparator-permitted axioms.

## Profile `[2,5,5,2]`

Lean covers 390 unsigned orders with 160 symmetric cyclic lowerings and
230 retained orders. The 521 Artin and 34 band shortenings cover the
signings that survive the packed Jones test. The unsigned checks reuse
968 three-generator stems and fourteen last traces. The stem list is
assembled from four independently checked extensions of two-generator
stems.

Four signing checks partition 1,024 initial signings into slices of 256
before filtering. The unsigned cover, signed cover, and updated reduction
passed independent kernel replay. The remaining-profile count is four,
and the axiom audit found only Comparator-permitted axioms.

## Profile `[3,3,5,3]`

Lean covers 829 unsigned orders with 566 symmetric cyclic lowerings and
263 retained orders. The 1,591 Artin and 61 band shortenings cover the
signings that survive the packed Jones test. The indexed unsigned checks
reuse 144 three-generator stems and 48 last traces.

The larger replay-code blocks use verified positions in the combined
Artin and band tables. Forty-three signing checks split 1,024 initial
signings into two slices. Five further checks split 2,048 initial signings
into eight slices. The unsigned cover, signed cover, and updated reduction
passed independent kernel replay. The remaining-profile count is three,
and the axiom audit found only Comparator-permitted axioms.

## Profile `[3,4,4,3]`

Lean covers 810 unsigned orders with 557 symmetric cyclic lowerings and
253 retained orders. The 1,186 Artin and 101 band shortenings cover the
signings that survive the packed Jones test. The unsigned checks reuse
372 three-generator stems and 28 last traces.

Replay-code blocks use verified positions in the combined Artin and band
tables. Twenty-seven of the signing checks partition their inputs before
filtering and reassemble the results from 78 checked slices.

The unsigned cover, signed cover, and updated reduction passed independent
kernel replay. The remaining profiles are `[3,5,4,2]` and `[3,4,5,2]`.
The axiom audit found only Comparator-permitted axioms.

## Profile `[3,4,5,2]`

Lean covers 1,167 unsigned orders with 769 symmetric cyclic lowerings and
398 retained orders. The 1,685 Artin and 102 band shortenings cover the
signings that survive the packed Jones test. The unsigned checks reuse
702 three-generator stems and fourteen last traces.

Eight replay-code batches verify offsets in the combined shortening
table. The checker walks the table in order, and a separate membership
check ensures that it visited a position for each required code. The
36 largest signing checks assemble their inputs from 102 checked slices.

The offset checker, unsigned cover, signed cover, and updated reduction
passed independent kernel replay. The audit confirmed that `[3,5,4,2]`
is the only remaining profile and found only Comparator-permitted axioms.

## Profile `[3,5,4,2]`

The final profile has 1,510 unsigned orders. Its unsigned cover uses 907
symmetric cyclic lowerings and 603 retained orders, with 1,170
three-generator stems and nine last traces. Its shortening tables
contain 1,589 Artin replays and 122 band replays. The 21 replay-code
batches check offsets into those tables. Twenty-seven of the signing
checks assemble their inputs from 84 checked slices.

`remainingFiveFrontierProfiles_eq_nil` verifies that the cover is
exhausted. `detects_through_fourteen` proves unit-Jones detection for
knot closures of braid words with at most fourteen crossings. The last
unsigned cover, signed cover, reduction, and detection theorem passed
independent kernel replay. The audit found only the permitted axioms
`propext`, `Classical.choice`, and `Quot.sound`.
[Detection theorem](../Proofs/FourteenCrossingDetection.lean)
