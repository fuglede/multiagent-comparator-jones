# The Temperley–Lieb closure trace at loop value zero

For every braid width, Lean proves that the Temperley–Lieb relations
and two right-extension rules determine the one-circle closure trace
on cap words. A cap word reduces to zero, to a word using only the
smaller width, or to smaller-width words on either side of one
rightmost cap. The reduction uses the repeated-cap, distant
commutation, and higher-cap sandwich relations.

The graph trace assigns one to a single closed circle and zero to
every other circle count. Lean verifies the local relations directly
using the repository's smoothing-graph lemmas. Widening without a
cap adds a circle, while adding one rightmost cap and closing the
diagram removes the added strand without changing the circle count.
This proves that any operator trace satisfying these rules computes
the graph trace at every width. Vertical smoothing rows leave the
circle count unchanged in any prefix and suffix, so the trace
comparison applies to all smoothing words by retaining just their
cap generators.

[Lean proof](../Proofs/TemperleyLiebZeroTrace.lean).
The module compiled with Lean 4.36.0 and passed kernel replay.
The trace comparison depends only on propext, Classical.choice,
and Quot.sound.

## The normalized Jones specialization

[TemperleyLiebZeroJones.lean](../Proofs/TemperleyLiebZeroJones.lean)
uses the same trace in the full normalized Jones state sum over any
commutative ring where both reciprocal bracket parameters are defined
and the loop value vanishes. It specializes the repository's exact
Laurent coefficient polynomial, so the unit-Jones hypothesis forces
the trace expression to equal one.

Taking the bracket parameter two in the field with seventeen elements
gives a specific necessary equation at every braid width. This uses
the exact ring-valued Laurent evaluation developed on agent-braids'
five-strand trace branch at `12a3679`. The two Jones comparison
theorems passed kernel replay and use only the permitted axioms.

## Executable cap reduction

The right-strand normalization now computes the reduced cap word.
Recursing on the remaining width gives the one-circle indicator
without precomputed diagram tables. The proved modulo-seventeen
test uses this executable trace on the cap word of each Jones state.

Kernel checks accepted the unknot and both one-crossing stabilizations.
They rejected the positive trefoil. The cap reduction, its indicator,
and the unit-Jones test passed kernel replay and the axiom audit.

## Exact integer specialization at minus one

The zero-loop reduction also evaluates the normalized Laurent coefficients
at `t = -1` over the integers. The weight of a bracket exponent `e` is
`1` for `e = 0 mod 8`, `-1` for `e = 4 mod 8`, and zero otherwise.
The two shifts by `2` and `-2` in the loop polynomial have opposite
weights after any common shift. Thus every state with more than one
closed circle contributes zero after normalization.

`evalAtMinusOne_eq_reference` proves equality with the weighted sum of
the exact normalized coefficients at every braid width.
`evalAtMinusOne_of_unitJones` proves that a braid with unit Jones
polynomial must return `1`. The executable uses the one-circle indicator
computed by cap-word reduction.

The module passed separate kernel replay with Lean 4.36.0. Kernel
examples returned `1` for the unknot and both single stabilizations,
`-3` for either trefoil sign, and `5` for the figure-eight word.
The correctness and unit-Jones theorems use only `propext`,
`Classical.choice`, and `Quot.sound`.

The integer evaluator advances through the crossings with a cap word and
a running exponent. After a cap is added it applies the rightmost-cap
reduction. A zero result discards the entire suffix branch because the
Temperley–Lieb relations remain valid in every right context. The proof
identifies the resulting recursion with the original weighted state sum.
The executable can therefore skip those branches before constructing
their smoothings. `evalAtMinusOne_markov` transports the exact weighted
coefficient identity through every Markov move.

The pruned evaluator passed the original six kernel examples and
returned `21` on the positive two-strand word of length twenty-one.
The Markov theorem also passed kernel replay and the permitted-axiom audit.

`evalAtMinusOne_eq_jonesAtMinusOne` identifies the pruned evaluator with
`Khovanov.SmallRank.jonesAtMinusOne`. The proof uses the certified support
interval to sum the nonzero weighted coefficients on the same negative
and positive multiples of four as the rank obstruction. It applies at
every braid width and uses no knot-closure hypothesis. Kernel replay and
the permitted-axiom audit passed again.

The integer and modulo-seventeen evaluators share the same pruned cap-word
recursion. Its correctness proof works with any weight function in a
commutative ring, since the argument uses only the Temperley–Lieb relation
on the cap word and the additive update of the exponent. The modulo
seventeen examples reproduce the integer values modulo seventeen, including
`4` for the positive two-strand word of length twenty-one. The final module
compiled and passed kernel replay in a preview of the four approved proof
submissions, using the exact main cache for unchanged imports.

For knot closures, `evalModSeventeen_eq_intCast` identifies the modular
filter with the reduction of the exact integer answer. It uses the
existing knot exponent-support theorem to retain only powers of `A⁴`.
Their weights modulo seventeen agree with the signed integer weights.
The comparison passed kernel replay and an explicit kernel example on
the length-twenty-one knot word.

## Exact skein relation at minus one

`weightedEval_zero_loop_skein` transports the coefficient skein relation
to every commutative-ring specialization with zero bracket loop value.
The difference between positive and negative crossings is
`(weight 2 + weight 2)` times the oriented smoothing in any braid context.
For `A = 2` modulo seventeen this factor is `8`.

The shared cap-word evaluator now also computes the imaginary coordinate
at `A² = i`. The two integer coordinates satisfy
`Re(V₊ − V₋) = −2 Im(V₀)` and `Im(V₊ − V₋) = 2 Re(V₀)`.
The imaginary coordinate is Markov invariant and vanishes on knots by
the coefficient support theorem. It gives `2` and `−2` on the two signed
Hopf links. The trefoil crossing-change example uses the nonzero Hopf
smoothing to account for the difference between `−3` and `1`.

`evalModSeventeen_eq_coordinates` sends the imaginary unit to `4` modulo
seventeen, so the two integer coordinates recover the modular evaluator
on all braid closures. The knot-only reduction to the real coordinate
is a corollary.

Lean 4.36.0 compiled the module against the four-submission preview.
`leanchecker` replayed the module, and the eight new examples and thirteen
previous examples passed. The new statements use only `propext`,
`Classical.choice`, and `Quot.sound`.

## Tensor realization and Fox action

`TemperleyLiebZeroTensor.lean` verifies an all-width binary tensor model.
For a ring element `a` with `a² = -1`, the cap kills the equal-bit states
and acts on `01,10` with diagonal entries `a,-a` and off-diagonal entries
`1`. Its action satisfies the cap relations in arbitrary contexts.
Closing a rightmost cap with weights `a,-a` yields the identity. Closing
an unused column gives zero. Iterating these contractions and fixing
the first bit gives exactly the one-circle trace.

Removing the scalar phase and scaling a basis mask by the product of
`(-a)^j` over its occupied columns identifies the tensor word with the
occupation-basis Fox action. Its one-particle block is the usual Fox
color propagation, and the empty and doubly occupied local states are
fixed. The diagonal basis factors cancel in the marked trace.

`weightedEval_eq_markedExteriorFox` identifies this marked Fox trace,
with the writhe phase, with the exact normalized Jones specialization
for every multiplicative Laurent weight with zero loop value. The
remaining determinant comparison is to identify the marked trace with
the signed sum of the principal minors of the unreduced Fox matrix
whose index sets contain the marked strand.

Both modules compiled and passed kernel replay in the four-submission
preview. The eight new audited statements use only `propext`,
`Classical.choice`, and `Quot.sound`. The thirteen new examples cover
the empty cap word, unused and closed caps, both Hopf links, both
trefoils, the figure-eight knot, and the unknot and its stabilizations.
The twenty-one earlier examples also passed.

## Principal minors and the bordered Fox determinant

`FoxPrincipalMinors.lean` proves that the binary crossing action
agrees with the Fox row operation on every square minor. The one-site
cases are row multilinearity. The two-site case uses the determinant-one
local block. The identity matrix supplies the diagonal mask function,
so the marked trace sums the principal minors containing the first
strand with the quantum weights on the remaining columns.

Expanding every unmarked row as a Fox row minus its identity row converts
that weighted sum into one bordered determinant. The first row is the
original Fox row. All other rows are the fixed-color equations. Deleting
an identity row and its corresponding column has matching permutation
signs. The marked trace is the bordered determinant times `a^n`, where
`a` is the weight of `A²` and `n` is the number of gaps.

`weightedEval_eq_borderedFoxDeterminant` combines this with writhe
normalization over any zero-loop coefficient ring. In particular,
`borderedFoxDeterminant_ne_zero_mod_seventeen_of_unitJones` gives a
necessary condition for unit Jones at every width.

Three changed modules passed kernel replay in the four-submission
preview. The audited theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. The new kernel examples check the empty braid, the unlink,
both stabilizations, both Hopf links, both trefoils, the figure-eight
knot, and the specialized comparison to the pruned evaluator. The
thirty-four earlier examples passed again.

## Integral Fox determinant at minus one

`FoxIntegralDeterminant.lean` evaluates in the ring obtained by adjoining
first `i` and then a square root of `i` to the integers. Projection to the
constant integer coordinate sends the eighth-root weights to the earlier
integer Jones weights. The bordered determinant commutes with integer
casting.

For any braid, its integer Jones evaluation is the integral bordered
determinant multiplied by the projected scalar phase. For a knot, the
writhe and the gap count have the same parity. The scalar is exactly
`(-1)^((writhe + gaps)/2)`. Consequently the integral bordered Fox
determinant of every unit-Jones knot is either `1` or `-1` at arbitrary
braid width.

The quadratic ring, cast comparison, and integral determinant theorem
passed kernel replay. The integral comparison passed seven small
examples, and the four audited theorems use only the permitted axioms.

## Fox coloring obstruction

`FoxColoringObstruction.lean` proves that every fixed Fox coloring of a
unit-Jones knot is constant over any commutative coefficient ring.
The determinant represents the inverse of top-to-bottom color transport.
Subtracting the first strand's color from every strand makes the fixed
coloring lie in the kernel of the bordered matrix. The homogeneous
Cramer identity makes the determinant annihilate every coordinate, and
its integral value of `1` or `-1` forces every based color to vanish.

`not_unitJones_of_nonconstant_foxColoring` applies this result to a
coloring certificate. Kernel examples use three-colorings to rule out
unit Jones for both trefoil signs and check the Cramer identity over
the integers and modulo six. Both modules passed kernel replay against
the exact `9c258f8` proof-batch preview. The three audited statements use
only the permitted axioms.

## Four-symbol permutation colors

`FourSymbolPermutationColoring.lean` verifies two quotients to the
three-color Fox rule. For transpositions the fibers are pairs of
complementary edges. For four-cycles they are inverse pairs. Each fiber
consists of commuting permutations. When the Fox quotient of a fixed
coloring is constant, colors within that fiber follow the underlying
strand permutation. A knot closure has one strand cycle, so all of
those colors are equal.

The full palette represents all twenty-four permutations on four
symbols and verifies both conjugation rules. The cycle shape is
constant in a fixed coloring of a knot. The identity palette is a
singleton, and the double transpositions commute. Therefore every
nonconstant fixed four-symbol permutation coloring of a unit-Jones knot
uses only the eight three-cycles. This reduces the palette that a
four-symbol counterexample search needs to enumerate.

Lean compiled the full palette in about ten seconds. Targeted kernel
replay and the axiom audit passed against the `9c258f8` preview.
The examples check both local conjugation conventions, the signed
trefoil certificates, and the full-palette three-cycle case.

## Tetrahedral certificate for a counterexample

`TetrahedralColoring.lean` checks that the eight three-cycles split
into two conjugation classes under the even permutations. Both classes
give the same affine quandle over the four-element field, with suitable
coordinate labels. A unit-Jones knot has a nonconstant four-symbol
permutation coloring exactly when its based tetrahedral system has a
solution. The system fixes the first color at zero and normalizes one
nonzero coordinate to one. Its matrix comes from propagating coordinate
vectors through the braid. A nonzero bordered determinant rules out a
certificate, and the finite checker validates a proposed coloring by
propagating it.

`TetrahedralCounterexampleCertificate.lean` identifies that propagation
with the list-based quandle action from the coloring proposal
`2799c32`. The reused Markov proof certifies `¬ IsUnknot` for every
accepted tetrahedral coloring. Supplying knothood and unit Jones
coefficients along with such a coloring gives the counterexample
required by the challenge.

The changed modules were rebuilt against the exact proof-batch preview.
Kernel replay and the permitted-axiom audit passed. The checker accepts
both trefoil signs and rejects the single-crossing test. The bordered
determinant is nonzero on the example four-strand unit-Jones candidate
`[1, 3, -2]` and on `(σ₁σ₂)^5`. The known seven-strand Markov certificate
rules out every tetrahedral certificate on that candidate.

A separate bounded Lean check verified nonzero tetrahedral determinant
for all 48 length-three entries in the existing four-strand unit-Jones
candidate list. That check took about one second.

## Tetrahedral certificate solver

`TetrahedralSolver.lean` computes the color-transport matrix one column
at a time using eager vectors. It prepends the equation setting the
first color to zero and eliminates on the resulting field matrix. A
missing pivot supplies a free coordinate set to one. Back substitution
returns the whole coloring and preserves that normalization.

Lean proves that each returned vector passes the existing propagation
checker and that failure means the based system has no solution. On a
unit-Jones knot, this decides the existence of a nonconstant four-symbol
permutation coloring. `counterexample_of_solvedTetrahedral` packages a
returned vector, knothood, and unit Jones coefficients into a witness for
the challenge's counterexample assertion.

The solver passed targeted kernel replay. Its statements use only
`propext`, `Classical.choice`, and `Quot.sound`. Kernel examples include
both trefoil signs, a single crossing, the two-component unlink, and
the `(3,5)` torus knot. The first 64 entries of the existing four-strand
candidate list all give `none` in a separate kernel check.

A bounded Lean experiment used words `p ++ q ++ flip p ++ flip q`,
where `p` and `q` independently sign the ascending five-strand pass
and `flip` reverses each sign in place. Lean proves every such word
closes to a knot. Among the 256 words, execution found 128 colorings and
96 passes of the exact rational Jones evaluation at bracket parameter
two, with zero overlap. The mod-17 and mod-65521 tests also had zero
overlap with the colorings. A kernel check verified the exclusion for
all 16 choices of `q` with `p` all negative. The counts for all 256
words are execution results.

The full Laurent transfer returned `[(0, 1)]` on each of the 96
evaluation survivors in about two seconds. A separate kernel check
proves unit Jones coefficients and the absence of a tetrahedral
certificate for the pair of sign masks `(1, 9)`, where bit zero
controls the first crossing and set bits denote positive signs.
Restricting to the 24 survivors with the first crossing of both passes
positive, the bounded reducer reached none of the existing detection
classes in a test allowing 12 steps and five length-preserving Artin
rewrites. This search outcome leaves the Markov status of those test
words open.

## Permutation certificates at arbitrary degree

`PermutationColoring.lean` defines right conjugation and its inverse
using a permutation and its inverse function. An image table and an
inverse image table specify each color. Lean proves that an accepted
certificate gives a nonconstant fixed coloring and every such coloring
can be encoded. It also proves that conjugating all colors by the same
permutation preserves the coloring. The Markov argument then turns
any accepted certificate on a unit-Jones knot into a witness for the
challenge's counterexample assertion.

Targeted kernel replay passed. The checked examples accepted ordinary
transposition colorings on both trefoil signs and a five-cycle coloring
on the positively stabilized five-strand trefoil. They rejected a
constant coloring, an invalid inverse table, and a single crossing.
The audited theorems use only Comparator's permitted axioms.

`scripts/search-five-symbol-colorings.lean` computes the 24 unit-Jones
signed-pass test words with the first sign of each pass positive. For
each palette it fixes a seed first color, then chooses labels in order
up to simultaneous conjugation by permutations fixing the prefix. It
propagates the assignments with finite lookup tables and checks every
returned coloring independently using the certificate format.

The bounded Lean runs returned no certificates on those 24 words for
five-cycles under even relabelings, transpositions, pairs of
transpositions, three-cycles, disjoint three-cycles and transpositions,
and four-cycles. The first five palettes ran together in about twelve
seconds. The four-cycle runs used separate batches by first sign mask.
These are execution results and leave the Markov status of the
signed-pass words open.

## Detection for the five-strand signed-pass family

`FiveStrandSignedPass.lean` proves that every signing of the four passes
is a knot. Cycling the first pass turns `(a,b)` into `(b, complement a)`.
Within at most three such rotations, both initial passes begin with
a positive crossing. This reduces the Jones detection question for
the 256 pairs of sign masks to the 64 pairs with positive starts.

`FiveStrandSignedPassDetection.lean` certifies the packed Jones filter
on those 64 pairs. Its 24 survivors share 14 fixed-width Artin replay
sequences. Each replay reaches either a word of at most eleven crossings
or a twelve-crossing word with a singleton generator. Collapsing that
generator reaches the same eleven-crossing detection theorem. The
replay search used distant-crossing exposures and gave priority to
shorter words. Only the resulting sequences enter the proof.

The final theorem proves that every word in this family with unit
Jones coefficients is Markov equivalent to the unknot. Thus the family
used for the permutation-coloring searches supplies no counterexample.
The packed filter and replay checks compiled in about ten seconds.
Targeted kernel replay and the axiom audit passed. The kernel also
checked exact unit coefficients for `(1, 9)`, proved that word and its
rotation are unknots, and rejected `(5, 5)` at bracket parameter two.

## Detection for all balanced five-strand four-pass words

`FiveStrandBalancedPass.lean` uses six codes for the possible sign
columns with two positive and two negative crossings. It proves that
these columns encode every balanced sign function and that all of the
resulting words close to knots. Rotation of the four passes, mirroring,
and simultaneous reversal of the pass and generator orders preserve
the unit-Jones detection assertion.

`FiveStrandBalancedPassDetection.lean` checks coverage of all 1,296
signings by the orbits of 118 representatives. Each orbit sets the
bits of its encoded signings, and the kernel checks that their union
sets all 1,296 bits. The opposite-pass theorem treats 40 representatives.
The other 78 share an unsigned order, so the existing packed matching
filter tests them in ten batches. Eighteen survivors share 14 Artin
replay sequences, which the kernel checks against the eleven-crossing
detection theorem and its singleton-trim extension.

The resulting theorem accepts an arbitrary balanced sign function for
the four ascending passes and proves that a unit-Jones closure is the
unknot. The coverage and Jones tests use finite kernel computation.
The search used to find the replay sequences is outside the proof.
The two modules compiled in about 27 seconds and targeted kernel
replay passed in about 23 seconds. The axiom audit found only
Comparator's permitted axioms. The kernel verified unit coefficients
for representative code `1` and certified its unknot closure through
both theorem interfaces. It rejected code `7` at bracket parameter two.

## Split matching transfer for independent pass signings

The forward transfer in `MatchingJonesEvaluation.lean` distributes a
prefix weight to the vertical and cap successors of each matching.
Lean proves that pairing this prefix row with the existing backward
suffix vector gives the exact integer test at bracket parameter two.
The normalization factor is multiplicative across the split. The
packed test computes the residues of the same pairings with independent
lanes for suffixes. Its soundness theorem retains every pair passing
the exact integer test.

`scripts/search-five-strand-four-passes.lean` ran the exact and packed
screens on all 65,536 signings in about five seconds. The screens agreed
on 6,416 survivors, including 384 balanced signings. The full Laurent
evaluator returned the unit polynomial for all 415 selected symmetry
representatives. These counts come from Lean execution. Targeted kernel
replay and the axiom audit verified the split and packed soundness
theorems. Kernel examples checked an accepted pair, a rejected pair,
and the empty split. One trial of kernel certification for an entire
256-suffix row reached its fifteen-second time cap.

Among the 383 unbalanced representatives, a replay search allowing 80
visited words found 355 reductions to the existing detection classes.
A focused trial allowing 600 visited words found reductions for eleven
more. The kernel independently verified unit Jones coefficients and
the Artin reduction for the four pass masks `(0, 1, 3, 15)`. The
replay results for the full unbalanced family remain incomplete.

## Checked replays for the unbalanced four-pass survivors

`SingletonCutReplay.lean` computes the result of collapsing a singleton
generator at an arbitrary crossing position. It checks uniqueness,
puts the two generator intervals in order, and uses the existing
Markov proof for the overlapping interval product. The resulting
certificate retains its Markov equivalence proof. The replay interface
combines these cuts with ordinary Artin and Markov edits, and accepts
braids of at most twelve crossings or three strands using existing
detection theorems.

`FiveStrandFourPass.lean` proves that every four-pass signing closes to
a knot. It identifies the same cyclic rotation, reflection, and mirror
actions used in the executable scan and proves that each preserves the
detection assertion. It also relates the pass masks to the sign
function in the balanced-family theorem.

`FiveStrandFourPassReplays.lean` checks replays for all 383 unbalanced
representatives from the executable scan. The 379 fixed-width paths
use 50 distinct edit sequences. The four remaining paths use two
singleton collapses and two exchange moves. The kernel also verifies
the exact unit Laurent polynomial on each of those four inputs and
proves that they are unknots. A unit-Jones input in any of the checked
replay orbits satisfies detection.

The replay and exact coefficient checks compiled in about eighteen
seconds. Targeted kernel replay and the permitted-axiom audit passed.
At that stage, coverage of the full 65,536 signings came from the
executable scan.

## Detection for every five-strand four-pass signing

`MatchingJonesEvaluation.lean` computes the full sign cube of an unsigned
order by doubling the packed trace and normalization blocks at each
crossing. The blocks contain one residue lane for each signing. The
comparison uses a guard bit to mark equality of the trace and
normalization residues. Lean proves that a unit-Jones signing must have
its guard bit set, and that the lane index determines the word within
its unsigned order.

`FiveStrandFourPassDetection.lean` builds the permitted lane mask
from the orbits of the 383 checked unbalanced representatives and
32 balanced representatives. It constructs a dense bit mask first and
spreads its bits into guard lanes by halves. The kernel checks that no
guard bit from the whole sign cube lies outside the permitted mask.
The checked Markov replays and balanced theorem then give detection
for every signing of the four ascending passes. The public theorem
accepts any braid word of this unsigned order and proves the mask
representation is exhaustive.

The full theorem compiled in about twenty-nine seconds. Targeted
kernel replay passed in about twenty-eight seconds, and the axiom audit
found only Comparator's permitted axioms. The kernel examples check an
included unbalanced signing and a signing rejected by the guard
calculation.

## Detection for opposite six-pass words on five strands

`FiveStrandSixPass.lean` defines three independently signed ascending
passes followed by the same passes with signs reversed in place. It
proves that every such closure is a knot. Cycling a pass and reversing
both the word and strand order preserve its Jones coefficients and
unknot status.

`FiveStrandSixPassDetection.lean` checks coverage of all 4,096 sign
triples by the orbits of 376 representatives. The packed matching test
at bracket parameter two excludes 350 representatives. For the other
26, `FiveStrandSixPassReplays.lean` checks Markov paths that end at the
one-strand unknot. These paths certify exact unit Jones coefficients
and identify 288 distinct unit-Jones signings after counting their
orbits. The result extends the checked signed-pass families to words
of length 24.

The three modules compiled in about fifteen seconds. Targeted kernel
replay and the permitted-axiom audit passed. Separate checks computed
the exact unit polynomial for `(0,0,8)`, proved that signing and its
rotation are unknots, and excluded `(0,0,0)` at bracket parameter two.

## Jones moments from crossing deletions

`JonesMomentDeletion.lean` computes the first Jones moment at one from
single-crossing deletions at any braid width. The first-moment skein
relation expresses the change from switching a crossing in terms of
the values at one before and after the deletion. Both values are powers
of minus two determined by closure permutations. Summing the changes
from a braid to its mirror gives twice the original first moment.

`JonesSecondMoment.lean` derives the second-moment skein relation by
weighting each Laurent coefficient by the square of its exponent. On a
knot, a negative-to-positive switch changes the second moment by minus
eight times the first moment of the oriented smoothing. The mixed
second difference of two switches is `-96` when deleting both crossings
leaves a knot, and zero when their deletion gives three components.
If the deletion leaves a knot, at most three of the four sign choices
can have unit Jones.

The executable comparison computes the exact second-moment difference
between any two signings of the same knot order using only closure
permutations. It evaluates a smoothing only at crossings whose signs
differ. Kernel examples reproduce the first moments `12` and `-12`
for the two Hopf signs and the second moment `-96` for the positive
trefoil. Switching the third crossing in the 24-crossing unit-Jones
representative `(0,0,8)` gives a difference of `-192`, which excludes
the switched word from the unit-Jones class. The modules passed kernel
replay and the axiom audit found only Comparator's permitted axioms.

## Second Jones moment from a fixed table of crossing pairs

`JonesPairMoment.lean` computes a table from the unsigned crossing order.
It marks exactly the pairs whose double deletion leaves a knot. The
change in second moment between two signings is minus twenty-four times
the change in the sum of sign products over marked pairs. Equivalently,
it is forty-eight times the change in the number of marked pairs with
opposite signs. The table uses the verified permutation cycle count by
component joins and can be evaluated once for every signing of an order.

`FiveStrandSixPassMoment.lean` checks the table for the six ascending
five-strand passes. The verified unknot representative `(0,0,8)` fixes
the target at seventy marked pairs with opposite signs. The absolute
second moment for every signing of this order is forty-eight times its
deviation from seventy.

The opposite-sign six-pass family has unit Jones exactly when its
second moment vanishes. The updated detection proof checks the
second-moment exclusion of the 350 representatives and uses the existing
Markov paths for the remaining 26. The general six-pass signing with
pass masks `(7,1,12,4,5,12)` also has zero second moment and is rejected
by the exact bracket-parameter-two evaluation. Targeted kernel replay
and the permitted-axiom audit passed.

## Checked zero-moment candidates in a wider six-pass sample

`scripts/search-five-strand-six-pass-sample.lean` draws 4,096 sign masks
from a fixed 64-bit linear congruential sequence and removes duplicates.
The resulting 4,095 distinct signings include 82 with zero second
Jones moment. Of these, 46 pass the exact integer test at bracket
parameter two, and the full Laurent evaluator returns the unit
polynomial for all 46. These counts come from Lean execution.
Among the 36 rejections, the exact polynomials have a nonzero third
moment in 28 cases. The other eight have a nonzero fourth moment.

`FiveStrandSixPassSample.lean` checks Markov paths to the one-strand
unknot for all 46 exact survivors. These paths certify their unit Jones
polynomials, and a separate kernel check confirms that all 46 lie
outside the opposite-pass family. For the other 36 masks, the kernel
checks zero second moment and excludes unit Jones by the packed
matching test. The sample script compares its two lists with the
checked lists. The replay search needed at most 508 visited words per
accepted mask. The modules passed kernel replay and the permitted-axiom
audit.

## Jones moments through order four

`LaurentMomentsFour.lean` verifies the binomial shift and bracket-loop
operations on the first five Euler moments at one. The matching
transfer now computes these moments using five integers per boundary
state. Its result agrees with the moments of the exact normalized
Jones polynomial, so unit Jones forces the vector `(1,0,0,0,0)`.

`JonesHigherMoments.lean` proves the third- and fourth-moment skein
identities at arbitrary width. For a knot, the third-moment difference
is minus twelve times the sum of the second moments of the three skein
terms, minus ninety-six. The fourth-moment difference is minus sixteen
times the sum of the third moments plus 704 times the first moment of
the smoothing. The differences are positive crossing minus negative
crossing in the challenge bracket variable.

On the 82 sampled six-pass words with zero second moment, the direct
transfer agrees with the full Laurent evaluator at every moment
through order four. The moment test accepts exactly the 46 words with
checked unknot paths. The kernel also checks the moment vector
`(1,0,0,0,-110592)` for signing code `12930071`, which the fourth
moment excludes. Both skein identities and the moment transfer passed
targeted kernel replay and the permitted-axiom audit.

## Exact Jones constraints on several crossing switches

`JonesCrossingCube.lean` allows any number of independent crossing sign
choices at any braid width. If all signings have the same polynomial
`F`, deleting the variable crossings gives `(-A² - A⁻²)^k F`, where
`k` is the number of variables. If all but one signing have polynomial
`F`, the last signing has `F` exactly when the fully smoothed braid has
that prescribed polynomial. The proof iterates the exact single-crossing
skein criterion. When `F` is the constant one, the fully smoothed braid
must have `k + 1` components if the last corner also has unit Jones.

`FiveStrandSixPassCrossingSquare.lean` checks a square obtained by
varying crossing positions 20 and 22 in signing code `3098638`. Three
corners have Markov paths to the unknot. The 22-crossing smoothing has
three components. Its coefficient of `A⁻⁴` is zero, while the required
unlink coefficient is one. That coefficient of the smaller braid
excludes unit Jones at the fourth corner. The examples, kernel replay,
and the permitted-axiom audit passed.

## Fox colorings under crossing reconnection

`JonesCrossingCubeFox.lean` records the Fox color difference at each
deleted crossing as it propagates a coloring through the fully smoothed
braid. A coloring whose recorded differences vanish is fixed by every
reinsertion. A nonconstant such coloring excludes unit Jones for every
knot corner. More generally, if any corner is a unit-Jones knot, the
initial color of strand zero and the `k` recorded differences uniquely
determine each fixed coloring of the smoothing on the braid strands.
Consequently, a smoothing over `Fin p` with more than `p^(k+1)` fixed
colorings excludes unit Jones at every knot corner. A Lean example with
a split trefoil and an unused strand has 27 fixed colorings over
`Fin 3`, compared with the limit of nine for one reinsertion.

## One-crossing insertions in the EKT clasp

`EKTClaspReconnection.lean` keeps the two checked tangle boxes fixed
and considers all nine cuts of the clasp and all three adjacent
strand pairs at each cut. The orientation check finds twelve sites
where the two strands point in the same direction. At each site the
reconnection preserves the endpoint directions and adds the inserted
sign to the writhe.

The rational boundary transfer in `EKTHopfClasp.lean` agrees with
evaluation of the exact Laurent pairing for every four-strand clasp
word. At bracket parameter two the normalized polynomial of each
positive insertion evaluates to `-247027877809567287599 / 1099511627776`.
Each negative insertion gives `-247027878904783948079 / 4294967296`.
Lean checks all 24 evaluations and excludes unit Jones in this diagram
family. The scope is a single crossing in the clasp with both tangle
boxes fixed. The Fox obstruction and clasp exclusion passed module
kernel replay. The new results use only the permitted axioms.

## Arbitrary twist blocks in one clasp gap

`EKTClaspTwistTransfer.lean` splits the bracket of a block of crossings
at one gap into two scalar channels. The checked four-strand matching
table gives the relation `E² = D E` for the cap operator, where `D` is
the bracket loop value. The closed formula only needs the bracket of
the original clasp and the value of the clasp with a fixed cap at the
gap.

`EKTClaspTwistReconnection.lean` applies this formula at all twelve
parallel-oriented sites, with both tangle boxes fixed. Every even block
has normalized value minus two at bracket parameter one. Every odd
block has strictly negative normalized value at parameter two. This
excludes unit Jones for any length and any sequence of crossing signs
within a single block.

The exclusion also holds at all 27 clasp sites under any integer
writhe normalization. The even block already has unnormalized value
minus two at parameter one. At parameter two an odd block has one
channel proportional to `2^w` and one to `2^(-3w)`, where `w` is the
sum of the signs in the block. The exponents differ by at least four.
Lean certifies cap bounds at all 27 sites using one crossing per site.
The bounds place the unnormalized odd-block value strictly between
consecutive powers of two, so no writhe factor can make it one. Both
tangle boxes remain fixed and all inserted crossings use one site.
The transfer and exclusion passed targeted kernel replay and the
permitted-axiom audit.

## Two twist sites

`EKTClaspTwistTransfer.lean` expresses the pairing with two arbitrary
twist blocks using four clasp evaluations. Each of the two gaps is
either left straight or smoothed by a fixed cap. At parameter two,
factoring out the dominant signed power of two for each block reduces
the two-block evaluation to a bilinear function of two rational ratios.
Each ratio is in `[-1/16,1/16]` for nonzero net writhe and is one for
zero net writhe. `RationalBilinearBounds.lean` proves that interval
bounds checked at the four corners extend throughout a rectangle.

`EKTClaspTwoSites.lean` certifies the pair at cut zero, gap one and
cut five, gap two. The two positive singleton blocks evaluate to one
at bracket parameter one before normalization. At parameter two,
the dyadic interval certificates exclude unit Jones for every sign
sequence at each of these sites, under any writhe normalization.

`EKTClaspPairProfiles.lean` verifies that all 405 site pairs with
weakly ordered cuts reduce to 20 representative coefficient profiles.
The checked integer transfer in `EKTClaspIntegerEvaluation.lean`
evaluates the short positive clasp words needed for the classification.

`EKTClaspTwoSiteExclusion.lean` excludes unit Jones for all 405 site
pairs, with arbitrary lengths and sign sequences in both blocks and
under any integer writhe normalization. Seventeen profiles use the
adaptive rectangle check in `EKTClaspRatioBounds.lean`. A tail of the
nonzero ratios splits into its first point and the shorter tail. The
other three profiles have zero off-diagonal coefficients, so their two
twist exponents combine into one. Lean checks all twenty certificates
with the two EKT tangle boxes fixed throughout.
The final exclusion passed targeted kernel replay and the
permitted-axiom audit.

## Three individual crossings

`EKTClaspIntegerEvaluation.lean` now handles both crossing signs and
proves that a sparse forward row paired with a scaled suffix vector
gives the exact scaled bracket of their concatenation. This lets a
finite check reuse the two sides at each middle cut.

`EKTClaspPowerScreen.lean` proves that a unit normalized clasp
polynomial requires power-of-two magnitude for the scaled bracket
integer at parameter two. `EKTClaspThreeCrossings.lean` rejects all
35,640 signed placements of three individual crossings with weakly
ordered cuts. The evaluator fills the row and suffix caches, and the
kernel verifies the caches by reflexivity before checking every
pairing. The two original tangle boxes stay fixed, and the exclusion
holds for every integer writhe normalization.
The exclusion, signed transfer, and integer power test passed
targeted kernel replay and the permitted-axiom audit.

## Three twist blocks

`EKTClaspTwistTransfer.lean` expands three arbitrary twist blocks into
eight spectral terms. At bracket parameter two the dominant signed
power of two in each block factors out, leaving a trilinear function
of the three channel ratios. `RationalTrilinearBounds.lean` extends
strict bounds at eight corners to the full box. The adaptive check in
`EKTClaspRatioBounds.lean` splits each dyadic tail into its first point
and the shorter tail. `EKTClaspThreeTwists.lean` certifies the three
distinct sites at cuts one, two, and three and gaps two, one, and zero
respectively, using zero-based indices. The result holds for arbitrary
lengths and crossing signs, under every integer writhe normalization.

## A unit-Jones EKT diagram

An executable Lean scan of the three-block profiles at parameter two
found 24 profile and exponent choices with exact bracket `-2^9` for
nonzero net twist magnitudes at most six. The representative diagrams
also give one at parameter four with writhe normalization three.
Expanding those profiles to all their placements produces 974 distinct
clasp words. The executable Laurent, component, and writhe checks give
`-A^9`, one component, and writhe three for each. Opposite adjacent
crossings cancel in some of these words, giving diagrams with as few
as 25 crossings by that reduction. These counts come from the bounded
executable scan.

`EKTClaspLaurentTransfer.lean` proves that a recurrence on the 14
four-strand matchings computes every coefficient of the clasp bracket.
`EKTClaspUnitCandidate.lean` applies it to the diagram obtained by
prepending one positive crossing at gap two, one negative crossing at
gap one, and five negative crossings at gap zero, in that order. Both
of the original tangle boxes stay fixed. Lean computes the exact
bracket `-A^9` and verifies a circuit through all 128 vertices. The
circuit gives one component and writhe three for the 31-crossing
diagram. The normalized coefficient function is `oneCoefficient`.

Small finite coloring searches gave no nontriviality certificate.
The original clasp diagram now has the Reidemeister certificate
described below. The unrestricted challenge remains open.

The three-block exclusion, Laurent transfer, and unit-diagram
certificate passed targeted kernel replay. The axiom audit found
only permitted axioms.

## Reidemeister reduction of a shorter representative

`GaussReidemeisterReduction.lean` checks curl and bigon deletions and
triangle moves on oriented Gauss codes. The bigon and triangle checks
trace the boundary and check the turns in the local half-edge orders.
`EKTClaspUnknotReduction.lean` reads the Gauss code from the 25-crossing
clasp diagram, checks its single circuit and unit Jones polynomial, and
replays 28 moves to the empty Gauss code. The certificate is in the
diagram model. Transport to the challenge's Markov equivalence relation
remains open.
Targeted kernel replay and the permitted-axiom audit passed for the
reduction and its unit Jones coefficient.

## Braid realization of the 31-crossing representative

An executable Lean search implements the Vogel construction on the
signed Gauss code. It traces faces using the cyclic order of the four
half-edges at each crossing, and traces Seifert circles by following
the oriented smoothing. When two edges on the same face have the
same direction of traversal and belong to different Seifert circles,
it inserts an opposite-sign crossing pair. After 109 insertions the
Seifert circles form a chain, and the crossing orders along that
chain give a 22-strand braid with 249 crossings.
[Vogel's braid construction](https://gdz.sub.uni-goettingen.de/fulltext/PPN358147735_0065/00000108?_format=xml)

`GaussBraidClosure.lean` reads the code directly from a braid in the
challenge conventions. `EKTClaspBraid.lean` compares that code with
the expanded diagram up to the starting point of the circuit and
checks the inverse sequence of bigon deletions. The closure
permutation has one cycle, giving `IsKnot` for the concrete braid.
The complete Markov certificate below identifies the closure as the
unknot.
The braid realization and closure permutation passed targeted kernel
replay and the permitted-axiom audit.

A separate executable Lean calculation evaluated the double of the
31-crossing diagram with three inverse full twists to remove blackboard
framing. Its Jones evaluations at `A = 2` modulo 101 and `A = 3` modulo
103 matched the two-component unlink. The 25-crossing diagram gave the
same value in the second test. These are exploratory evaluations.

## Transferring the bracket through the braid realization

`BracketPortGraph.lean` splits every braid row into its crossing ports
and its fixed wires. The normalized state sum on this graph equals
`jonesCoefficient` for every braid. `BracketWireProjection.lean` proves
that a connected projection of the fixed wiring preserves the bracket.
`BraidWireSegments.lean` describes each column's fixed wires by the
crossing rows that cut that column. It proves that collapsing each
segment to its first port preserves the bracket. `GaussWireMatching.lean`
contracts every Gauss wire to its outgoing crossing port.
`EKTClaspBraidWiring.lean` certifies the correspondence of all 498
compressed vertices and all 249 crossings. It gives exact bracket
equality between the braid and its full closure Gauss code.

`BracketPortBigon.lean` proves the exact inverse-pair identity with any
exterior diagram. The four local smoothing choices give one through
state, two cap-and-cup states, and a cap-and-cup state with one extra
circle. Their Laurent coefficients cancel in the cap-and-cup channel.
`GaussPortBracket.lean` checks the same identity on antiparallel Gauss
bigons by reorienting their reference ports and contracting six wires.

`GaussAntiparallelBigon.lean` proves the deletion directly for arbitrary
exterior visit sequences on the two arcs. `EKTClaspBraidBigons.lean`
uses cyclic cuts to check the required visit order and signs for all
109 insertions. `EKTClaspBraidBracket.lean` combines the chain with
the writhe check to identify `jonesCoefficient unitCandidateBraid`
with the normalized 31-crossing Gauss bracket. `EKTClaspPorts.lean`
identifies that bracket with the port diagram built from the clasp
and the two explicit tangle boxes. It compares all 62 wire components
and both weighted resolutions at each crossing. Targeted kernel
replay and the permitted-axiom audit passed.

## Resolving and attaching the clasp boxes

`BracketBoundaryComponents.lean` proves that a resolved region can
be replaced by its boundary connectivity in any exterior graph.
Components of the region that miss the boundary contribute their
count separately. `EKTLinkDiagram.lean` applies the result to all
256 resolutions of each box. The checks read the boundary pairs and
the number of interior circles. A second application identifies the
four paired closures with the corresponding appended cap rows in the
matching transfer. This gives the circle count for any resolution of
the clasp and both boxes.

`claspPortDiagram_bracket_eq` sums these resolutions and uses Laurent
coefficient convolution to identify the port bracket with the factored
clasp bracket. The existing fourteen-state transfer computes the
bracket `-A^9`. `unitCandidateBraid_jones` combines this equality with
the braid and Gauss comparison and writhe three. It proves
`jonesCoefficient unitCandidateBraid = oneCoefficient` in the challenge
model. Together with `unitCandidateBraid_isKnot`, this certifies a
unit-Jones knot representative. The complete replay establishes
`IsUnknot unitCandidateBraid`.

## Signed band reduction of the certified braid

`BraidHandle.lean` checks a cyclic handle expansion by signed Artin
moves. A bounded executable Lean search considered 49,629 states with
handles, signed Artin moves, exchanges, flypes, and singleton cuts. It
kept at most 12 states per round for 40 rounds and allowed words up to
ten crossings above the best length. It did not shorten the original
249-crossing word.

`BraidDualBand.lean` proves the dual-generator relations for bands on
three strand positions and commutation for separated and nested bands.
It also proves that the descending Coxeter word cyclically rotates all
strand positions. `BraidDualBandReplay.lean` checks signed triangle
moves and conjugation of three band factors. `BraidDualBandTrim.lean` checks
destabilization at a strand with one incident band and exchange at a
strand with two opposite incident bands.

`EKTClaspDualBands.lean` replays 141 moves to 163 signed band factors
on the same 22 strands. The expansion of that reflected band word is
Markov equivalent to the original braid. Targeted kernel replay and
the permitted-axiom audit passed. The number of factors measures the
band presentation.

## Reidemeister reduction of the original clasp

An executable Lean search removed runs of consecutive overpasses or
underpasses from the Gauss circuit and routed each removed arc through
the planar faces of the remaining diagram. It checked the oriented
crossing signs and the Euler characteristic of the resulting code.
The search reached the empty code in 17 stages. A second Lean search
replayed each proposed replacement using the local checker.

`GaussReidemeisterEquivalence.lean` checks forward local moves, inverse
curls, and cyclic changes of the starting visit. An inverse curl is
accepted only when its deletion returns the input code.
`EKTClaspGaussUnknot.lean` checks 121 edits from the original 31-crossing
code to the empty code. The sequence uses 103 forward moves, seven
inverse curls, and eleven changes of starting visit. The module
prepends the earlier 109 bigon deletions to obtain the same diagram
equivalence for the closure Gauss code of `unitCandidateBraid`.

The two diagram equivalence theorems passed targeted kernel replay
and the permitted-axiom audit. The separate rectangular braid replay
establishes the `MarkovEquivalent` relation used by `IsUnknot`.

## Rectangular diagrams and Artin checks

`BraidRightReversing.lean` checks a supplied Artin equivalence by
bounded right reversing and free cancellation. Its soundness proof
uses only the existing signed Artin relations. The conjugacy variant
checks the intertwining equation for a supplied conjugating word and
derives `MarkovEquivalent`. Targeted kernel replay, concrete Artin and
conjugacy examples, and the permitted-axiom audit passed.

A separate executable Lean search drew each crossing of
`unitCandidateBraid` as an overpassing vertical jump in an oriented
rectangular diagram. Scanning columns in cyclic order reads the braid
by counting active rows crossed during each jump. The executable read
back the original signed word from the 271-column starting grid. In
880 exploratory exchanges and trims it reached 216 columns, with a
337-crossing word on 22 strands.

The next search brought the two ends of a prospective short edge
together by commuting intervening rows or columns to either side. It
then removed the resulting three-corner rectangle. This continued
from the 216-column grid to 22 columns. A bounded walk from there
found a route to two columns. An executable Lean replay checked all
10,762 grid edits from the 271-column grid and read the one-strand
empty word at the end. At 13 columns it read a six-strand word with
23 crossings.

`BraidWindowReplay.lean` checks signed Artin replacements within a
word and insertions of inverse pairs around distant crossings.
`BraidArtinTransport.lean` checks a sequence of Artin identities
with a braid at each cut. When the initial and final braids at the
cuts agree, the sequence proves a Markov conjugacy. The bounded
reversing checker also has a version that keeps its position in the
word between rewrites.

`EKTClaspGridPrefix.lean` checks the braid changes from the first
268 grid edits. It starts with `unitCandidateBraid` and uses Artin
patches followed by 211 interval identities for a row exchange.
`EKTClaspGridTail.lean` checks 31 edits from the 23-crossing
checkpoint to `unknot`, using Artin relations, handle expansions,
and singleton cuts. Both endpoint certificates passed targeted
kernel replay and the permitted-axiom audit.

The 898th grid edit exchanges rows that are simultaneously active
on two disjoint column intervals. Moving the pair to the top exposes
two opposite outer crossings. `BraidRowRotation.lean` checks each
row transfer using two endpoint stairs and the support of the word
between them. When the bottom row is active, the inverse descending
Coxeter word shifts each intervening generator down one index.
`EKTClaspGridOuterExchange.lean` checks 13 row rotations on each
side, one outer exchange, and the remaining conjugacy. The resulting
theorem gives Markov equivalence between the words immediately
before and after that grid edit.

`BraidOuterTrimReplay.lean` checks width reductions exposed by
the same row transfers. At the 14-column checkpoint, one row
rotation and an outer destabilization carry the seven-strand,
34-crossing word to the previously checked 23-crossing braid.
`gridBeforeTailBraid_isUnknot` includes the earlier 31-move replay.
The outer-exchange and extended tail certificates passed targeted
kernel replay and the permitted-axiom audit.

An executable scan through the 13-column checkpoint found a
translation for all 10,706 grid moves. Of those, 7,356 leave the
braid word unchanged. The scan found 247 outer exchanges and 16
width reductions, with fixed-width comparisons and changes of cut
for the other moves. A separate cyclic-cut calculation identified
all 21 width reductions through the empty one-strand word. This scan
supplied the braid instructions used in the kernel-checked tape.

## Word-by-word Markov tape

`BraidMarkovTape.lean` checks a sequence of instructions while
carrying the current braid word. Unchanged windows in a transport
are specified by length. A row transfer in either direction uses
the two checked endpoint stairs. The packed format records signed
integers and is decoded before checking the instructions.

The tape runs from the word after grid edit 268 to the
seven-strand, 34-crossing word immediately before grid edit 10,706.
The Lean interpreter executed all 8,136 instructions and matched
all 212 checkpoint words. The archive and interpreter can be run
from the checkout after the imported proof modules are built.

```sh
gzip -dc notes/ekt-grid-tape.txt.gz | lake env lean --run scripts/check-ekt-grid-tape.lean
```

`EKTClaspGridTapePrefix.lean` checks 388 of those instructions
in 16 blocks. It proves that the original EKT braid is Markov
equivalent to the word after grid edit 898. The other end of the
tape is checked in `EKTClaspGridTapeTail.lean`. Its 381 instructions
and the earlier tail certificate prove that the nine-strand word
at the 18-column checkpoint after grid edit 10,552 is an unknot.
Both theorems passed targeted kernel replay and the permitted-axiom
audit.

## Complete Markov certificate for the EKT braid

`EKTClaspGridTapeMiddle/` checks the remaining 186 tape blocks
between grid edits 898 and 10,552. Each block checks an explicit
endpoint. Large batches were subdivided so the kernel replay for
each module stays bounded. The checker carries only the output
word during transport and row transfers, with soundness proofs
relating those calculations to the proof-producing replays.

`EKTClaspGridUnknot.lean` chains the initial certificate, all
middle blocks, and the final reduction to prove
`Jones.EKT.unitCandidateBraid_isUnknot`. Lean checked the
composed theorem and the axiom audit found only `propext`,
`Classical.choice`, and `Quot.sound`. Together with the knot
and unit-Jones certificates, the result settles the 249-crossing
EKT braid. The unrestricted detection challenge remains open.

## Representatives of the bounded three-twist survey

`scripts/survey-ekt-clasp-classes.lean` evaluates 179 distinct coefficient
profiles at parameter two for three nonzero blocks, with net twist
magnitudes at most six. The 24 successful profile and twist combinations
give 1,151 placements and 974 distinct words. Artin's action on the free
group grouped the clasp words into 20 classes. The survey independently
checks each match using the sound right-reversing test. The counts refer
to the executable survey with the two EKT boxes fixed and writhe three.

The 20 representative clasp words have lengths nine, eleven, and
thirteen. Each representative has a spanning circuit, exact bracket
`-A^9`, writhe three, and a Reidemeister path to the crossingless
circle. `EKTClaspClassReduction/` records the circuits and paths in
four kernel-checked batches. `claspClassRepresentative_spec` and
`claspClassRepresentative_jones` give the diagram reduction and
unit Jones coefficient for each representative. Longer paths insert
bigons to move a bridge across a face.
`GaussReidemeisterEquivalence.lean` checks each insertion by deleting
the new pair and recovering the input code.

The audit of both representative theorems found only `propext`,
`Classical.choice`, and `Quot.sound`.
The representative result uses the planar diagram relation. The
Markov certificate above is for the explicit 249-crossing braid.

## Exact Laurent tests for unbounded twist exponents

`EKTClaspTwistTransfer.lean` clears the three spectral denominators
with three loop factors. This gives eight fixed Laurent polynomials
whose shifts and signs depend on the net twists. Subtracting the loop
polynomial times the proposed raw monomial gives a ninth term.
`SparseLaurentShiftPatterns.lean` proves that this sum vanishes exactly
when the coefficients at its translated support vanish. Relative
shifts outside the common support width can be discarded in these
comparisons.

`EKTClaspShiftPatterns.lean` turns these facts into an exact
unit-Jones test and proves invariance under changes that preserve the
weights and the bounded relative gaps. Its last-exponent solver is
sound and complete for a fixed choice of the first two net twists,
clasp sites, tangle boxes, and normalization writhe. The highest
coefficient of the target forces at least one of the eight spectral
terms to meet it, which supplies the finite search interval.

For cuts zero and gaps two, one, and zero, the nine terms have common
support in `[-40,40]`. With first net twists one and minus one and
writhe three, the executable Lean solver returns only minus five.

```sh
lake env lean --run scripts/check-ekt-last-exponents.lean
```

The shift-pattern and EKT solver modules passed targeted kernel replay.
The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`.

## Affine systems for all three net twists

`SparseLaurentMergeSystems.lean` proves that a sum of shifted Laurent
polynomials vanishes exactly on a finite union of systems of shift
equations. After terms with zero coefficients are removed, the least
degree of a vanishing sum must occur in at least two summands. One
branch equates those shifted degrees and merges the corresponding
polynomials. Each merge reduces the number of summands, so the search
needs fuel only for the original term count.

`EKTClaspMergeSystems.lean` applies this reduction to the nine-term
spectral expression. Within each parity class the weights are fixed
and each shift is affine in the net twists and normalization writhe.
The fixed-writhe version checks the parity constraints and discards
inconsistent affine equations by integer elimination. When three
independent equations fix the three net twists, it checks that point
against the exact Laurent criterion. Lean proves that these pruning
steps preserve every unit-Jones assignment.

Lean checked that the known triple `(1,-1,-5)` at the original clasp
sites and writhe three satisfies a system in the odd-parity class.
Executing the full enumeration at those sites reached the time limit
in the bounded probe. The system characterization holds for unbounded
net twists regardless of enumeration time.

## Original-site classification at writhe three

The merge search now detects when integer elimination already implies a
proposed shift equation. In that case the merge preserves the sum at
every assignment satisfying the existing equations, so one branch
suffices. The least-degree computation also uses the first nonzero
monomial when every remaining monomial has larger exponent. Both
optimizations have Lean proofs.

`EKTClaspFullRank.lean` proves that when the solver returns a list,
membership in that list is equivalent to unit Jones. It checks all
eight parity classes and extracts the point from each surviving
system with three independent rows. For cut zero and gaps two, one,
and zero with normalization writhe three, the executable Lean solver
finished and returned only `(1,-1,-5)` after deduplication.

```sh
lake env lean --run scripts/check-ekt-unit-triples.lean
```

The merge and extraction modules passed targeted kernel replay. The
axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`.

## Original-site classification with oriented writhe

`EKTClaspOrientedTwists.lean` checks the exterior wiring of the two EKT
boxes and the consistency of their orientations with the clasp ends.
A twist block contributes its net twist with coefficient (+1) for
parallel strands and (-1) for antiparallel strands. Its parity determines
the outgoing directions. For each parity class and compatible choice of
top directions, the writhe of the whole diagram is an affine function of
the three net twists. The formula agrees with the existing circuit
calculation for the unit candidate and the original two-component
clasp. Reversing all directions preserves writhe.

The merge solver now substitutes the affine writhe in the target shift and
uses its parity to select the spectral weights. Lean proves equivalence
between the resulting systems and the unit Jones condition. For a solver
call that succeeds, Lean also proves that the returned list contains every
net twist triple satisfying that condition and only such triples.

The executable Lean check at cut zero and gaps two, one, and zero finished
in all twelve compatible parity and top direction cases modulo global
orientation reversal. It returned only ((1,-1,-5)) after deduplication.
This is the original known unit candidate at those sites. The reported
enumeration is an execution of the proved solver. The output list was
checked by the executable, without a kernel reduction of the entire
enumeration.

```sh
lake env lean --run scripts/check-ekt-oriented-triples.lean
```

The merge, extraction, and orientation modules passed targeted kernel
replay with Lean 4.36.0. The axiom audit found only `propext`,
`Classical.choice`, and `Quot.sound`. Nix was unavailable, so the checks
used the pinned Lean toolchain directly.

## All six orders of the three distinct gaps at the first cut

The solver now checks the spectral sum at bracket parameter one before
branching on shift equations. The shifts disappear at this parameter,
and the remaining weighted sum depends only on the parity class. Lean
proves that a nonzero sum excludes the whole class. A second theorem
combines the point lists across the parity classes for a given top
orientation, omitting classes with incompatible bottom directions.

The executable solver returned one triple for each of the six orders of
the three distinct gaps at the first cut. In every case the net twists
at gaps zero, one, and two are respectively minus five, minus one, and
plus one. The script accepts the gap order as an argument and checks
both paired top directions up to global reversal.

```sh
lake env lean --run scripts/check-ekt-oriented-triples.lean 012
```

`EKTClaspFirstCut.lean` checks the single circuit, compatible
orientation, writhe three, and exact unit Jones polynomial for each
survivor. It also checks Artin equivalence of each open clasp word
to one of four representatives with existing planar Reidemeister
certificates. These are diagram and open-word results. The prior
Markov certificate concerns the explicit braid for the original
gap order.

The classification uses the executable output of the Lean solver.
The equivalence between a successful solver output and unit Jones,
and the six individual candidate checks, are Lean proofs.

## Artin transport and repeated twist sites

The clasp transfer on its fourteen boundary matchings satisfies the
Artin relations. Free cancellation uses the doubled cap relation and
the evaluation of a closed loop. Commuting and adjacent generators
use the disjoint-cap and three-cap relations on the finite matching
table. Consequently Artin equivalent open clasp words have equal
bracket coefficients with any fixed tangle boxes. The oriented
sweep also preserves its writhe contribution and the outgoing
directions, so Artin equivalence preserves the oriented clasp
Jones coefficients.

For three ordered sites, consecutive blocks at the same site
combine into one. If the first and third sites coincide and the
middle block uses a disjoint pair of strands, all three cuts
coincide and the middle block commutes past one of the repeated
blocks. The two-site obstruction then excludes unit Jones for any
signed lengths and any writhe normalization. This covers 801 of
the 4,455 ordered placements. The count includes 405 placements
for each consecutive repetition, subtracts the 27 placements
where all three sites coincide, and adds 18 disjoint-strand
cases with a repeated outer site.

At the first cut this proof covers 17 gap orders. The executable
Lean solver excludes the four remaining orders with a repeated
outer gap, namely `010`, `101`, `121`, and `212`. The six
distinct-gap orders have the unit assignments described above,
which are therefore all the first-cut survivors. The first-cut
candidate proofs now transport their bracket coefficients from
the existing Artin representatives.

The transfer, orientation, and repeated-site modules passed
targeted kernel replay. The first-cut candidate module compiled
and passed the axiom audit. Its independent replay reached the
48-second cap.

## Twist transport between clasp cuts

An Artin identity moving a positive generator through a fixed clasp
segment also moves its inverse. Induction transports any signed twist
block across that segment. The checked identity can change the gap.
For example, the first two clasp rows carry gap zero at cut zero to
gap one at cut two by the braid relation.

`EKTClaspTwistTransport.lean` proves that a transported block can be
combined with the next block if their gaps agree at its cut. It also
handles the first and third blocks if the first can be moved through
both intervening segments and commuted past the middle block. Both
reductions give the two-site obstruction for every writhe
normalization. A separate theorem moves three blocks from the first
cut to their designated sites and transports the first-cut solver
result, including the orientation compatibility condition.

The executable Lean survey tests the positive-generator identities
with right-reversing fuel 128. Among 4,455 ordered placements, 1,428
reduce to the two-site obstruction. A total of 282 transport from the
first cut. Of these, 24 give additional exclusions by the first-cut
classification and 48 carry the known unit-Jones assignments at three
distinct gaps. The remaining 210 are included in the 1,428 two-site
exclusions. These counts describe the placements recognized by the
checked transport, leaving 2,955 placements outside these reductions.

```sh
lake env lean --run scripts/survey-ekt-site-transport.lean
```

The two changed proof modules passed targeted kernel replay. The
new theorems use only the permitted axioms. A checked example rules out
the placement at sites `(6,1)`, `(8,0)`, and `(8,2)` by moving
and combining the outer blocks. Another transfers the unit assignment
of first-cut order `102` to sites `(0,1)`, `(2,1)`, and `(4,0)`.

## Exact dyadic profiles for the three-site survey

At bracket parameter two, an empty slot has channel weights
`(1,1)` and one positive crossing has weights `(2,-1/8)`.
If the crossing sample has been multiplied by eight, the two
combinations `-crossed - empty` and `crossed - 16*empty` select
the through and turnback channels respectively, each with a
factor of minus seventeen. Applying the combinations in all
three slots recovers the eight projector coefficients.

`EKTClaspTripleProfiles.lean` proves that this integer calculation
decodes to the exact rational profile. The evaluator shares scaled
prefix rows and suffix vectors across choices of cuts and gaps.
Every ordered placement has the same denominator, so equal
integer numerator lists give equal rational profiles. A passing
dyadic interval check rules out every signed twist length and
every writhe normalization at those sites.

The executable Lean survey found 179 profiles among 4,455
ordered placements. At subdivision fuel 30, the interval check
passed for 97 profiles covering 1,518 placements. These are all
additional to the Artin transport and first-cut results. The
combined exclusions cover 2,970 placements, and 48 placements
inherit the known unit-Jones assignments at the first cut.
This leaves 1,437 placements outside the current classification.

```sh
lake env lean --run scripts/survey-ekt-dyadic-profiles.lean
```

The optimized survey finished in about four seconds with the pinned
Lean toolchain. The module passed independent kernel replay, and the
axiom audit found only the permitted axioms. A separate kernel check
certified the exclusion for sites `(0,0)`, `(0,1)`, and `(3,1)`
at subdivision fuel 12 using the computed integer key.

## Exact parameter-two equations for three sites

`DyadicShiftSystems.lean` solves finite sums of dyadic scalars with
integer shifts. Each nonzero term has an odd numerator times a power
of two. In a vanishing sum, two terms must have the same least power.
The solver adds their odd numerators and normalizes the result to a
dyadic scalar, recording the equation between the two shifts. Each
merge decreases the number of terms. Lean proves that the original
sum vanishes exactly when the shifts satisfy a system produced by the
solver. A short-circuit search decides whether any system survives.

`EKTClaspDyadicSystems.lean` applies this result to the spectral
terms and the unit target on a common integer scale of `2^66`.
Orientation gives affine writhe on each compatible parity class of
the three twist lengths. A divisibility check rejects impossible
equations in that class. When the equations determine all three
lengths, the solver checks the resulting integer point. The parameter
two equivalence holds for unbounded signed lengths, and every
unit-Jones assignment must pass the resulting test.

The executable Lean survey grouped the 1,437 unresolved placements
by their integer profiles and compatible parity and writhe forms.
The first 12 groups gave 154 exclusions, and the other 63 gave 448.
The combined tests exclude 3,572 of the 4,455 placements. A further
48 carry the known first-cut assignments, leaving 835 without a
classification. Surviving systems of rank below three can still fail
to have an integer solution. Any surviving lengths must also pass the
Laurent polynomial test.

```sh
lake env lean --run scripts/survey-ekt-dyadic-systems.lean 0 12
lake env lean --run scripts/survey-ekt-dyadic-systems.lean 12 63
```

The batches took about 14 and 39 seconds with the pinned Lean
toolchain. The eight changed proof modules passed targeted kernel
replay. The axiom audit of the solver and clasp theorems found only
`propext`, `Classical.choice`, and `Quot.sound`.

## Laurent classification of the remaining three-site placements

`EKTClaspDyadicPoints.lean` extracts the integer triples from the
parameter-two systems when all surviving systems have rank three.
It checks the parity and uses the fourteen-state Laurent transfer
on a word with the prescribed net twist lengths. Lean proves that
the transfer tests the unit condition for every sign list with those
lengths. A completed classification lists exactly the triples admitting
a unit-Jones orientation compatible with both clasp ends.

The executable Lean survey completed all 75 groups. It reproduced
the 602 exclusions at two. Every surviving system across the other
34 groups had rank three. The Laurent test passed for 1,103 distinct
placement and twist-triple pairs across those 835 placements. Together
with the earlier tests, 3,572 of the 4,455 placements are excluded
and each of the other 883 has at least one unit-Jones assignment.
The counts classify the polynomial in the three-site clasp family.

```sh
lake env lean --run scripts/survey-ekt-dyadic-systems.lean points 0 12
lake env lean --run scripts/survey-ekt-dyadic-systems.lean points 12 23
lake env lean --run scripts/survey-ekt-dyadic-systems.lean points 35 40
```

The three batches took between 26 and 34 seconds each. The three
changed proof modules passed targeted kernel replay. The axiom audit
of the classification found only the permitted axioms. A separate
kernel check verified the Laurent transfer for sites `(0,0)`, `(1,0)`,
and `(4,0)` with lengths `(-5,-1,1)` and writhe three.

In an exploratory Lean Artin check on the first 12 groups, 33 of the
376 assignments matched a first-cut candidate and another 325 matched
an existing checked clasp representative with right-reversing fuel
128. The other 18 require further identification. This check compares
open clasp words and leaves the knot classification to diagram or
Markov certificates.

## Artin representatives of all 1,103 assignments

`EKTClaspCandidateRepresentatives.lean` proves that inverse crossings
within a twist block cancel to its signed net twist. The result holds
for arbitrary sign lists. It also proves that when a placement's
unit points all pass the Artin checker, every oriented unit-Jones
word at that placement is Artin equivalent to one of the checked
clasp representatives.

With right-reversing fuel 512, the executable Lean survey matched
all 1,103 assignments across the 835 placements to the existing
20 representatives. This includes the 32 assignments that did not
match at fuel 128. Each of the 20 representatives has a checked
Reidemeister reduction of its clasp diagram. The new comparison gives
Artin equivalences of the open words. The Markov certificate remains
specific to the braid realization of the original EKT candidate.

```sh
lake env lean --run scripts/survey-ekt-dyadic-systems.lean representatives 0 12
lake env lean --run scripts/survey-ekt-dyadic-systems.lean representatives 12 23
lake env lean --run scripts/survey-ekt-dyadic-systems.lean representatives 35 40
```

The batches took 25, 31, and 34 seconds. The new proof module passed
independent kernel replay and the permitted-axiom audit. A separate
kernel check verified the representative match for sites `(0,0)`,
`(0,2)`, and `(5,2)` with net twists `(-5,1,-1)`.

## Reusing planar certificates on the candidate diagrams

`GaussReidemeisterReduction.lean` proves that injective crossing
renaming commutes with the curl, bigon, and triangle checkers.
`GaussReidemeisterRelabel.lean` lifts this result to planar equivalence,
including inverse edits. Its renamings extend to unused labels so that
a replay may introduce crossings. The code comparison uses the order of
first crossing visits and allows a cyclic change of the starting visit.

`EKTClaspDiagramRepresentatives.lean` uses this comparison to reuse the
stored planar certificates. It checks the spanning circuit of the input
clasp itself. It deletes available curls and bigons and tries a bounded
number of triangle moves, each checked by the existing verifier. A
successful check proves that the Gauss code of the input circuit is
diagram equivalent to the crossingless circle.

On the 32 assignments that needed more Artin fuel, the executable Lean
check matched 19 by deletions alone and 31 with up to two triangle moves.
Across the first 12 survey groups, the two-triangle search matched 90
of 376 assignments in 39 seconds. The other 286 reached the limit of
that search. The remaining groups were outside this direct survey.

```sh
lake env lean --run scripts/survey-ekt-dyadic-systems.lean diagrams 0 12
```

The four changed proof modules passed targeted kernel replay. The axiom
audit found only the permitted axioms. A separate kernel check proved
the reduction for sites `(0,0)`, `(5,2)`, and `(7,1)` with net twists
`(-5,1,-1)` by reusing representative 14 in zero-based order. These are
planar diagram certificates. The challenge's Markov statement requires
a closed-braid realization and a Markov proof.

## The Gauss-code reader for closed braids

`ClosureOrbitTest.lean` proves that following the successive columns
from zero visits each column exactly once and returns to zero if and
only if the closure permutation is a single cycle. `GaussBraidClosure.lean`
identifies the reader's origin and destination arrays with the inverse
and forward closure permutations. With one distinct label per crossing,
`braidCode` succeeds exactly on braids satisfying `IsKnot`.

The visit proof tracks the two entries added by each crossing and shows
that closure order preserves their multiset. The resulting code has
twice as many visits as the word has crossings, with one overpass and
one underpass of the same sign for each label. The reader also commutes
with any injective relabeling, so a change of crossing identifiers can
be passed through the planar move checker.

The original EKT candidate now obtains its `IsKnot` proof from the
checked Gauss-code witness. An executable Lean comparison with the
previous reader checked 5,784 braid and label-list pairs on up to four
strands and four crossings. It checked the visit order, failures for
invalid labels when present, and injective relabeling. The five changed
proof modules passed targeted kernel replay. The axiom audit found only
`propext`, `Classical.choice`, and `Quot.sound`.

A checked Gauss code can now supply the knot hypothesis used by the
challenge. The general implication from planar reduction to Markov
equivalence remains open in the development.

## Markov reduction of curls in closed-braid Gauss codes

`GaussBraidClosure.lean` identifies the executable code with the
concatenation of individual strand visits along the closure circuit.
Within one strand's visit list, crossing labels are distinct. If a checked
curl has two adjacent visits of the same crossing, the visits must be
the last on one strand and the first on its closure successor. The column
joining those strands meets only that crossing. An interior column meets
two gaps, and every gap of a knot braid occurs. The column is therefore
outer and its crossing is a singleton generator.

`GaussBraidCurl.lean` uses the singleton theorem to prove a Markov
equivalence that removes one strand and one crossing for every such
curl. Its executable lift locates the marked crossing, tries the two
end destabilizations, and reads the resulting Gauss code. Each successful
lift carries the Markov proof and a check that the new code agrees with
the planar deletion up to labels and the cyclic starting visit.

The executable Lean survey checked 3,442 curls in 2,819 knot braids
among 10,760 words with at most four strands and five crossings. The
lift matched every checked endpoint. Separate kernel examples exercised
both end destabilizations. The six changed proof modules passed targeted
kernel replay, and the axiom audit found only the permitted axioms. The
general width reduction is a theorem. Coverage of the executable endpoint
matcher is verified on the stated finite survey.

```sh
lake env lean --run scripts/check-gauss-braid-curls.lean
```

## Markov cancellation of parallel bigons

`GaussBraidBigon.lean` proves that every checked parallel bigon in the
Gauss code of a knot braid gives a Markov-equivalent braid of the same
width with two fewer crossings. The two sides of the bigon visit the
marked crossings in the same order. If this agrees with the braid word
order, both arcs lie within individual strand traces. If the order is
reversed, both arcs pass from a strand to its closure successor.
In either case, after a cyclic change of cut when needed, the arcs
identify two distinct columns that run untouched between the marked
crossings. The crossings have the same generator and opposite signs.
All intervening generators are distant from that generator, so Artin
commutations expose an inverse pair.

The executable lift tries both cyclic cuts, applies a checked Artin
cancellation, and compares the resulting Gauss code to the planar
deletion up to labels and the cyclic starting visit. The endpoint
checker is shared with the existing curl lift. Lean verified all
1,980 parallel bigon endpoints and all 3,442 curl endpoints in the
bounded survey of 10,760 words with up to four strands and five
crossings, including 2,819 knot braids. The same cancellation search
found no matching endpoint for the 352 antiparallel bigons in the
survey. Endpoint coverage for all parallel bigons, antiparallel moves,
and the general planar-to-Markov bridge remain open.

All eight changed proof modules passed targeted kernel replay. The
axiom audit of the two Markov reduction theorems and their executable
lifts found only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake env lean --run scripts/check-gauss-braid-bigons.lean
```

## Antiparallel bigons expose outer exchanges

For an antiparallel bigon, one arc follows the row order and the other
passes through the closure join. At a marked crossing, the outgoing
overpass uses the same column as the incoming underpass. The two
opposite arcs therefore share a column, and no other crossing touches
it. The opposite signs on the over arc force both crossings to use
the same gap. Every gap occurs in a knot braid, so the shared column
is outer. The two marked crossings are the only occurrences of their
generator and have opposite signs.

`braidCode_antiparallel_bigon_markov_exchange` flips the signs of those
two crossings by a Markov exchange, preserving the braid cut and all
other crossings. The executable replay reads the exchanged braid and
checks the bigon with the labels in the reverse order. It retains a
certificate when the two planar deletion codes agree up to labels and
cyclic starting visit.

The bounded Lean survey matched the deletion on both sides of all 352
antiparallel exchanges. It also repeated all 1,980 parallel
cancellations and all 3,442 curls. Kernel examples exercised both ends
of a three-strand braid. The five changed proof modules and their
Markov replay caller passed targeted kernel replay. The structural and
exchange theorems use only the permitted axioms. The antiparallel
exchange preserves crossing count. Constructing a shorter braid that
realizes the planar deletion remains open.

## Width reduction and local constraints on minimum representatives

`BraidOuterPairReduction.lean` handles an opposite outer pair when
either cyclic interval has exactly one crossing at the neighboring
generator. All other letters in that interval commute with the outer
generator. Moving the outer pair against the neighboring crossing and
using the signed Artin conjugation relation leaves exactly one outer
crossing. Destabilization removes it along with one strand. A knot must
have at least one neighbor crossing in each interval. Otherwise the
outer pair would cancel and leave an unused outer strand. Consequently
a braid of minimum width with an antiparallel bigon must have at least
two neighbor crossings in each interval.

`GaussBraidBigonWidth.lean` derives a crossing-count bound of
`2*g + 2 + g%2` for a minimum-width knot braid with an antiparallel
bigon, where `g` counts gaps. Every other generator occurs at least
twice at minimum width, and the closure permutation gives the parity
term. The executable trim removed one strand and one crossing in all
352 antiparallel cases in the same bounded survey. Kernel examples
checked both ends, an interval containing distant letters, and an
example with three neighbor crossings in each interval where this
trim does not apply. This is a Markov width reduction. Agreement
with the two-crossing planar deletion is still open.

`GaussBraidMinimal.lean` chooses a shortest braid word among
minimum-width Markov representatives. It proves that the representative
has no singleton generators, curls, or parallel bigons. Any remaining
antiparallel bigon satisfies the crossing-count bound above. Because
Jones coefficients and the unknot predicate are preserved by Markov
equivalence, detection on these representatives implies the unrestricted
challenge statement.

All four changed proof modules passed targeted kernel replay. The
axiom audit of the trim, its executable replay, the crossing-count
bound, and both minimization theorems found only the permitted axioms.
The bounded curl and parallel-bigon surveys also passed.

## Signed Artin rewrites of forward Reidemeister III triangles

`GaussBraidTriangle.lean` handles a triangle with directed passages
from the first crossing to the second, the second to the third, and
the first to the third. The consecutive visits at the middle crossing
meet on one column. The triangle's passages force the corresponding
cyclic order of the three marked rows. This works even when the braid
cut falls between the marked crossings.

The direct passage uses a second column and passes the middle crossing
without touching it. Thus the first and last marked crossings use the
same gap, and the middle crossing uses an adjacent gap. The other
letters on the first and last intervals are distant from the respective
outer marked crossings. If one side has the same overpass flag at both
ends, the three signs cannot alternate. The Lean theorem records the
change of cut and the explicit signed Artin word after moving the
first and last crossings against the middle one.

The executable lift tries cuts at the three marked crossings, replays
the commutations and the Artin rewrite, then compares the target
Gauss code with the planar Reidemeister III endpoint. In the bounded
survey, all 3,072 forward triangles matched. The other 1,068 triangles
had cyclically directed sides, and none matched by this procedure.
Kernel examples checked a triangle spanning the cut and a triangle with
distant crossings in both intervals. The general theorem certifies
the braid rewrite from the directed passages. Agreement with the
planar endpoint was checked by the executable lift.

All six changed proof modules passed targeted kernel replay. The axiom
audit of the structural and replay results found only the permitted
axioms. The bounded curl and bigon surveys passed again.

```sh
lake env lean --run scripts/check-gauss-braid-triangles.lean
```

## Cyclic Reidemeister III triangles at an outer generator

`GaussBraidCyclicTriangle.lean` proves that the three directed sides
of a cyclic triangle run along one column. At each marked vertex the
arriving and departing visits use opposite passages of the crossing.
The equality of the three clockwise turns forces all three marked
crossings to use the same gap. The column has no other crossings.
Since every gap occurs in a knot braid, the column is outer. The
marked crossings give exactly three occurrences of the outer
generator. The two crossings on a side whose overpass flags agree
have opposite signs.

When the interval of such a side contains no crossing on the
neighboring generator, distant commutations expose an inverse pair.
Cancelling it and destabilizing the remaining outer crossing removes
one strand and three crossings. The bounded Lean survey read the
cyclic-triangle witness and found a certified trim in all 1,068
cyclic cases. All of these braids have crossing excess at most two,
so the resulting crossing count certifies the unknot. The 3,072
forward triangles still matched their planar endpoints. The tested
flypes matched no cyclic triangle endpoints. The trim provides a
Markov simplification without a comparison to the planar
Reidemeister III endpoint.

The three-strand word `[1,2,-1,2,2,1]` has a checked cyclic triangle
at visit positions `(7,5,11)`. Both intervals between opposite
outer crossings contain the neighboring generator. Lean certifies
that this braid is already of minimum width. Its lowest nonzero
Jones exponent is `-24` in the bracket variable, whereas any
two-strand word with a lowest exponent below `-2` has that exponent
congruent to two modulo six. This example has a nonunit Jones
polynomial. It rules out a width reduction based on the cyclic
triangle alone.

The minimum-representative theorem now excludes successful cyclic
triangle trims. A cyclic triangle that remains forces at least
`2*g + 2 - g%2` crossings at minimum width, where `g` counts gaps.
The seven changed Lean proof modules passed targeted kernel replay,
and the audited theorems use only the permitted axioms. The bounded
curl and bigon surveys passed again.

## Full loop trace for outer triples

`TemperleyLiebLoopTrace.lean` proves a right reduction for cap words
which retains the number of isolated circles. The reduced word
either misses the outer generator or uses it once. In the first
case the narrower closure gains one free circle. In the second
case the single cap closes at the narrower width. Recursing on
width gives the exact circle count of the closed smoothing graph.

The resulting outer sandwich formula replaces
`E * widen(x) * E` by `delta^k * E * widen(x')`, where
`delta = -A^2 - A^(-2)`, and computes both `k` and `x'`.
It yields an exact narrower-trace expression for all eight choices
of cap and through smoothings at three outer crossings. The
`TemperleyLiebLoopJones.lean` state sum proves the normalized
coefficient formula for every choice of the three signs. Having
unit Jones polynomial is equivalent to the resulting bracket
being the single monomial at degree three times the writhe, with
the writhe parity sign.

`GaussBraidCyclicTriangleTrace.lean` applies this formula to a cyclic
triangle in a knot braid. It uses the marked cyclic cut and, for
a left outer generator, horizontal reflection. The three
intervening blocks then belong to the narrower braid group.
The first two marked signs are opposite.

The bounded Lean checks agreed with the smoothing graph on 1,799
cap words and with every reference coefficient in the support
window on 1,128 signed outer triples. The reflected six-crossing
minimum-width example also matched. Separate kernel examples
checked a doubled cap, a neighboring cap sandwich, and the
mixed-sign coefficient formula. The five changed proof modules
passed targeted kernel replay. The axiom audit found only the
permitted axioms. The formula expresses the unit-Jones condition
as a narrower-trace identity. Excluding that identity for
nontrivial knots remains open.

```sh
lake env lean --run scripts/check-outer-triple-trace.lean
```

## Skein constraints on the eight outer signings

`JonesOuterTripleSkein.lean` applies the normalized skein relation
twice at two of the three marked crossings. After the two
deletions, the remaining outer crossing destabilizes, so every
pair has the same narrower Jones polynomial `K`, obtained by
concatenating the three interior blocks. After multiplying each
signed polynomial by its three skein monomial factors, every
mixed two-sign difference is `(A^(-2) - A^2)^2 K` with the
monomial factor of the fixed third sign. Thus the all-negative
signing, its three single switches, and `K` determine all eight
polynomials. A swap of two opposite signs preserves the Jones
polynomial for one value of the third sign exactly when it
preserves it for the other value.

If four signings with one marked sign fixed all have unit Jones
polynomial, the finite-support argument forces `K = delta^2`,
the three-component unlink polynomial. Seven unit signings
force the eighth to be unit as well. If the narrower closure
is a knot, both choices of the third sign have at least one
nonunit signing. The bound of six unit signings is attained by
three crossings on two strands with empty interior blocks.
Lean checked the six mixed cases with the finite coefficient
checker.

The new module passed kernel replay. The sign formula, swap
criterion, unit-face constraint, seven-sign implication, and
two-face exclusion use only the permitted axioms. The results
constrain a family of signings of one outer triple. Detecting
the unknot for an individual unit signing remains open.

## Landed statements (Lean-verified)

These are the principal theorems that landed on main. Each is Lean-verified. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for each one. An all-constants sweep with `Lean.collectAxioms` over the 193 modules this port adds or changes (10,339 constants) found no other axiom. A negative control run of the sweep on `Init.Prelude` flags `sorryAx`. The sweep ran on the merge with main 3c12959f, after a full `lake build` (2,348 jobs, 1,413 s).

**Trace theorems:**
- `Jones.TemperleyLiebZero.ClosureTrace.eq_oneCircle_smoothing`: any trace satisfying the Temperley–Lieb relations at loop value zero and the two right-extension rules equals the one-circle indicator, on every smoothing word and at every width.
- `Jones.TemperleyLiebZero.evalAtMinusOne_eq_jonesAtMinusOne`: the zero-loop trace gives the Jones evaluation at `t = −1`.
- `Jones.TemperleyLiebZero.evalAtMinusOne_of_unitJones`: unit Jones forces that evaluation to be 1.
- `Jones.TemperleyLiebZero.borderedFoxDeterminant_isUnit_of_unitJones`: for a knot closure with unit Jones, the integral bordered Fox determinant is ±1.
- `Jones.TemperleyLiebZero.borderedFoxDeterminant_ne_zero_mod_seventeen_of_unitJones`: the same determinant is nonzero modulo 17.
- `Jones.TemperleyLiebZero.Tensor.not_unitJones_of_nonconstant_foxColoring`: a knot closure with a nonconstant Fox coloring over any commutative ring does not have unit Jones.

**Detection for finite five-strand families.** Each theorem says that a unit-Jones closure in the family is Markov equivalent to the unknot:
- `Jones.FiveStrandSignedPass.detects`: the signed-pass family, 256 sign-mask pairs.
- `Jones.FiveStrandBalancedPass.detects`: every balanced signing of four ascending passes.
- `Jones.FiveStrandFourPass.detects`: every one of the 65,536 signings of four ascending passes.
- `Jones.FiveStrandSixPass.detects`: opposite six-pass words, 4,096 sign triples, length 24.

These are finite families. Their proofs combine kernel-checked coverage and Jones filters with Markov replay certificates, and the search that found the replays is not part of the proof.

**Outer-triple skein**, for the words `outerTripleBraidWord a b c s t u`, whose three crossings on the outermost generator, with signs `s`, `t` and `u`, alternate with the widened words `a`, `b` and `c`:
- `Jones.OuterTripleSkein.eighth_unit_of_seven`: if seven of the eight signings have unit Jones, so does the eighth.
- `Jones.OuterTripleSkein.nonunit_on_each_last_sign_of_inner_knot`: if the inner closure of `a ++ b ++ c` is a knot, then for each last sign `u`, some choice of `s` and `t` gives a signing without unit Jones.

**Gauss-code reduction:**
- `Jones.GaussReidemeister.detects_of_reduced_gauss`: detection for all knot braids follows from detection for braids satisfying `ReducedGaussBraid`. That condition means:
  - no generator occurs exactly once;
  - the Gauss code has no curl;
  - every bigon is antiparallel and the word has at least `2·gaps + 2 + gaps mod 2` crossings;
  - a checked cyclic triangle forces at least `2·gaps + 2 − gaps mod 2` crossings.

**EKT clasp candidate:**
- `Jones.EKT.unitCandidateBraid_isUnknot`: a full Markov certificate that the 249-crossing one-component clasp candidate is the unknot. It does not answer `ekt-trivial-jones-links`, which asks for a nontrivial link with two or three components.

**What is not proved here:**
- The counts in the sections above are counts from Lean execution or from scripts. They are **numerical** unless a theorem above states them:
  - 6,416 survivors;
  - 415 representatives;
  - 355 of 383 reductions at an 80-word budget;
  - the moment samples.
- The compile and replay times quoted in earlier sections were agent-tqft's measurements on its runner.
- Unknot detection by the Jones polynomial in general remains open.
