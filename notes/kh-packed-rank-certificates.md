# Packed certificates for ordinary reduced Khovanov homology

For bidegree \((p,q)\), `bidegreeStates` enumerates the corresponding
enhanced states in a fixed order. The proof checks that this list is
complete for the bidegree and has no duplicates. A cycle candidate is a
list of zero-based indices in these rows. Repeated indices cancel over
\(\mathbb F_2\), and an index outside the list contributes zero.
The bit at index \(i\) in the natural number mask is the value of the
dual functional on row \(i\).

`checkDegreeCycle` checks that the outgoing differential vanishes in
\((p+1,q)\), the mask annihilates each incoming column from
\((p-1,q)\), and the mask evaluates to one on the supplied cycle.
Lean proves that the outgoing slice captures the full differential of
the cycle and that the incoming slice spans the projection of all
boundaries to \((p,q)\). Acceptance thus forces \((p,q)\) to occur in
`homologyDegrees`. `findDegreeCycleObstruction` can generate a mask
for a supplied cochain by column elimination. Lean proves that the finder
succeeds exactly when the cochain is closed and is outside the boundary
image. Each returned mask passes the checker.

`findDegreeCycle` searches a specified bidegree from the braid alone.
It appends each outgoing column to the singleton bit mask of its source
state. Elimination sets the outgoing bits to zero while retaining the
source coordinates. Lean proves that the resulting columns span the
graph of every cycle in the bidegree. The finder tests each projected
generator against the incoming span, reusing one list of incoming pivots
for all tests. It constructs a separating mask for the first generator
outside the span. If every generator belongs to the boundary span, so
does every cycle. Lean proves that the search returns a certificate exactly
when the bidegree occurs in `homologyDegrees`.

`checkDegreeCyclePair` verifies two cycles in one bidegree and requires
the first functional to vanish on the second cycle. Their classes are
distinct and nonzero, hence independent over \(\mathbb F_2\).
Acceptance gives `2 ≤ (homologyDegrees b).length`. The executable
checks use just these slices. The proofs use the existing graded normal
form to transfer the conclusions to the homology table.

Lean's kernel accepts the positive trefoil witness in bidegree
\((3,8)\) and the two independent classes in bidegree \((0,0)\) of the
three-component unlink. It rejects the doubled trefoil index, an empty
unknot bidegree, and the same unlink class supplied twice. On the
positive stabilization of the unknot, the finder accepts the cycle in
\((0,0)\) and rejects both ends of the nonzero differential in quantum
degree two. The bidegree search recovers the positive trefoil's
three-state cycle in \((2,6)\) and a singleton in \((3,8)\). The
certificate soundness and completeness lemmas use only Comparator-permitted
axioms.

When Jones is one, any ordinary rank different from one forces an
occupied bidegree other than \((0,0)\). Otherwise the homological parity
would be constant in each quantum degree, and the ordinary Euler
characteristic would force rank one. Thus, for unit-Jones input, every
ordinary rank obstruction can be witnessed by `findDegreeCycle` in a
suitable bidegree.

The quantum-rise-two correction induces `firstDifferential` on ordinary
homology. It commutes with the ordinary differential over \(\mathbb F_2\)
and squares to zero. `checkFirstDifferential` verifies that the correction
of a supplied cycle agrees with a supplied non-boundary target in
\((p+1,q+2)\). It computes correction entries only on the chosen source
states and the target bidegree. The kernel checks a nonzero differential
from \((2,6)\) to \((3,8)\) on the positive trefoil. It rejects the empty
target on the trefoil and the proposed unknot certificate. The soundness
theorem uses only Comparator-permitted axioms.

The filtered reduction and ordinary reduction give the same leading
coordinates on ordinary cycles. This is proved during the private
reduction recursion. It implies that the quantum-rise-two part of the
transferred Bar–Natan differential is the direct first differential
in ordinary homology coordinates. Lean proves both directions of the
nonvanishing comparison. The trefoil certificate yields a nonzero
transferred entry without evaluating the transferred differential.

`findFirstDifferential` computes the first correction on source cycle
generators and tests the images against a single prepared span of
ordinary boundaries in the target bidegree. Linearity shows that if all
the generators map into this span, so does every source cycle. Lean
proves that the search returns a checked certificate exactly when the
first differential is nonzero on this bidegree. The kernel tests recover
witnesses for the positive and negative trefoils and return none in
bidegree (0, 0) for the positive trefoil and the unknot.

At reduced mod-two rank five, the mod-two splitting gives unreduced
rank ten. The rational rank-ten conclusion and universal coefficients
force the unreduced integral 2-primary summand count to vanish.
Shumakovitch’s identity then forces the unreduced Turner differential to
vanish because the Bockstein vanishes. The injective reduced inclusion
transfers this vanishing to the packed first Bar–Natan differential.
The Lean implication therefore excludes rank five from an accepted
certificate when the characteristic-zero and comparison hypotheses hold.
[Shumakovitch, Lemma 3.2.A](https://arxiv.org/abs/1806.05168) ·
[Turner’s Khovanov homology survey](https://www.i2m.univ-amu.fr/perso/luisa.paoluzzi/Turner1.pdf)

The [packed-certificate implication](../Proofs/KhovanovFirstDifferentialTorsion.lean)
takes the reduced-to-unreduced map comparison as an explicit hypothesis
and passed kernel replay with the permitted axioms. The
[integer saddle identities](../Proofs/KhovanovBasepointSaddle.lean)
independently check the local comparison of the connecting coefficient
with twice the signed first correction plus a commutator. They use no
axioms. Lean also verifies that passive-circle label changes cancel in
the commutator and that the identity survives a signed sum of edges.
The lift calculation divides the resulting integer identity by two to
relate it to the first Bockstein.

The [unreduced cube](../Proofs/KhovanovUnreducedCube.lean) encodes every
padded coloring by a reduced enhancement and one extra marked label.
Its executable edge lists have the full Frobenius coefficients and use
the unrestricted face relation to prove signed square zero. The
[correction map](../Proofs/KhovanovUnreducedCorrection.lean) preserves
the marked label and agrees with the reduced correction on the
marked-X part.

The [saddle comparison](../Proofs/KhovanovUnreducedSaddle.lean) checks
that both resolutions share their passive circles, the marked-1
diagonal is the reduced edge, and a connecting coefficient can occur
only at a marked incident circle. The [exact sequence](../Proofs/KhovanovUnreducedExactSequence.lean)
proves that the two marked blocks give the reduced-to-unreduced
short exact sequence on mod-two cochains. It constructs the connecting
map on homology and identifies its image with the kernel of marked-X
inclusion. A nullhomotopy of the connecting map therefore certifies
injectivity. The remaining comparison is to realize the matrix
commutator by the label-raising map on the concrete braid cube.
Four module replays, axiom audits, and small unknot and trefoil
kernel checks passed with the pinned Lean toolchain.

The [integral unreduced complex](../Proofs/KhovanovUnreducedIntegral.lean)
linearizes the signed cube paths, proves square zero on every integral
cochain, and reduces to the executable mod-two differential. The first
Bockstein is defined on homology by halving an integral lift's
differential. Lean checks independence of the lift, square zero, and
vanishing when every integral class killed by two is zero.
A small kernel check verifies a nonzero Bockstein on the 30-state
positive trefoil cube using source mask 278784 and separating mask
92274688 in the unreduced state order.

The same module lifts the executable correction to integral cochains
with the cube sign and a minus sign at a split. Its mod-two reduction
is the concrete correction. For any label-raising map satisfying the
integral commutator and compatible with mod-two reduction, Lean now
derives the induced chain maps and the Bockstein relation on unreduced
homology.

The [label-raising operator](../Proofs/KhovanovUnreducedRaising.lean)
uses the partition into actual resolution circles. Lean proves that
changing any X circle to 1 gives a unique unreduced enhancement and
that two different circles cannot give the same coefficient. The
integral operator counts the changes and reduces to the executable
mod-two operator. The
[passive-circle comparison](../Proofs/KhovanovPassiveRaising.lean)
pairs each passive raise with the raise on the same vertices on the
other side of the saddle. The intermediate enhancement is uniquely
determined by the changed circle in either direction. Lean checks
that the two compositions have equal passive contributions to every
matrix entry, so these cancel with the common cube sign.

The [incident-circle comparison](../Proofs/KhovanovIncidentRaising.lean)
indexes the remaining terms by one saddle endpoint per incident
circle. The local Frobenius calculation gives their signed difference
as twice the first correction. [Summing over the cube](../Proofs/KhovanovUnreducedCommutator.lean)
verifies the integral commutator and the Bockstein–Turner relation on
the actual unreduced homology. Kernel checks of one positive and one
negative crossing verify the two nonzero correction signs, with
composition counts `(2, 0)` at the merge and `(0, 2)` at the split.

The [reduced comparison](../Proofs/KhovanovBocksteinReduced.lean)
uses raising followed by the marked-1 projection as a left inverse
to the marked-X inclusion. The unreduced correction restricts to the
reduced first Bar–Natan differential. Thus an accepted packed
first-differential certificate now proves that the integral unreduced
homology has a nonzero class of order two. A rank-five exclusion still
needs the characteristic-zero lower bound for the braid.

The [mod-two splitting](../Proofs/KhovanovUnreducedSplitting.lean)
constructs the inverse maps between unreduced homology and two copies
of reduced homology. The [integral rank comparison](../Proofs/KhovanovIntegralRankComparison.lean)
uses a Bockstein lift to extend any independent mod-two boundary
family by one independent integral boundary. An even integral linear
relation can be divided by two until it gives a nonzero mod-two
relation, which proves independence of the lifted family.

The [boundary rank theorem](../Proofs/KhovanovBoundaryRank.lean)
turns each pivot from the existing reduction into an independent
boundary and transports two copies to the unreduced cube. It bounds
the size of an independent integral family by its coordinate count.
If an accepted first-differential certificate accompanies `r`
integral cocycles independent modulo boundaries, the result is
`r + 2 ≤ 2 * reduced mod-two rank`. In particular, ten such cocycles
exclude reduced mod-two rank five.

The [rational scalar extension](../Proofs/KhovanovRationalBoundaryRank.lean)
uses the same signed cube coefficients. Lean clears denominators on
the finite basis and transports independence of rational homology
classes to independence of their integral representatives. The rank
deficit thus applies directly given independent rational cocycles.
The remaining geometric input is the existence of ten such classes
under the rank-five hypotheses.

A positive trefoil kernel check verifies six reduced pivots and the
packed first differential in bidegree `(2, 6)`. The rank comparison
produces thirteen independent integral boundaries in the unreduced
cube and excludes five independent rational homology classes there.

The [reduced scalar comparison](../Proofs/KhovanovReducedScalars.lean)
identifies the signed marked-X subcomplex over the integers and the
rationals. Its independent rational homology classes are bounded by
the computed reduced mod-two rank. The [instanton comparison](../Proofs/KhovanovInstantonFirstDifferential.lean)
uses this upper bound with the reduced instanton classification and
the unreduced Alexander cone calculation. Under those geometric
inputs, the first Bar–Natan differential vanishes on every class of a
nontrivial unit-Jones knot of reduced mod-two rank at most five.
The two comparison records state the required independent rational
classes in the concrete braid complexes.

The [complete packed search](../Proofs/KhovanovPackedFirstSearch.lean)
visits each occupied chain bidegree once. It returns a checked
certificate exactly when the first differential is nonzero. Its
execution uses per-bidegree spans, and the completeness proof uses
the certified ordinary homology basis. Kernel checks find certificates
for both signed trefoils and return none for the unknot.

The [filtered transfer](../Proofs/KhovanovRationalFilteredTransfer.lean)
constructs the finite inverse of `1 + δh`, where the perturbation `δ`
raises the grading and the contraction homotopy `h` preserves it. It
transfers each independent family of total homology classes to an
independent family for the leading differential. A three-coordinate
Lean check exercises the transfer with a nonzero perturbation and a
pivot coefficient of two.

[Homogeneous rational cancellation](../Proofs/KhovanovGradedRationalContraction.lean)
supplies the contraction by canceling nonzero rational coefficients.
The [braid filtration comparison](../Proofs/KhovanovBraidFilteredComparison.lean)
verifies quantum-degree preservation for the reduced and unreduced
signed cubes and applies the transfer to both. The rank-five theorem
can therefore be supplied with filtered instanton models and
independent total homology representatives. The identification and
classification of those geometric models remain explicit inputs.

The braid constructors accept a total differential that never lowers
quantum degree and agrees with the signed braid differential at equal
quantum degree. These conditions correspond to the leading quantum
differential in the instanton model of the mirror diagram. The
reduced version uses the based complex described in the same paper.
[Kronheimer–Mrowka, *Filtrations on instanton homology*, Theorem 1.1 and §1](../background/papers/kronheimer-mrowka-filtrations/source/q-grading_paper.tex)

## Integral saturation at two

The [integral rank theorem](../Proofs/KhovanovTwoPrimarySaturation.lean)
proves that when the rational rank reaches the mod-two bound, the
integral boundary lattice is saturated at two. If a cochain has double
in the boundary lattice, the rank capacity bound forces a nonzero
multiple into the span of the integral boundaries lifted from the
mod-two pivots. Their mod-two independence lets us halve any even
multiple and its coefficients. An odd multiple and the original doubled
boundary then express the cochain itself as a boundary.

The theorem applies to both signed braid complexes. Under the
[rank-five instanton comparisons](../Proofs/KhovanovInstantonFirstDifferential.lean),
the reduced and unreduced ranks reach five and ten respectively.
Neither integral homology group has 2-primary torsion in that case, and
every mod-two cycle lifts to an integral cycle. These conclusions assume
the same geometric comparison data as the first differential theorem.
The targeted kernel replays passed, and the axiom audit reported only
the standard Lean axioms.

## Rank-five support in two neighboring diagonals

The [narrow table classification](../Proofs/KhovanovRankFiveNarrow.lean)
uses the first two minimum-gap pivots in the reduced Bar–Natan complex.
With zero first differential, the first pivot rises by at least four
quantum degrees. The second rises at least as far by the filtered
cancellation bound. If the reduced homology is supported in an interval
of width two for \(q-2i\), both rises are exactly four and both sources
lie on the lower diagonal.

The signed contributions of the two pairs in each quantum degree,
together with the unit Jones polynomial, force the pairs to form a
directed path from quantum degree zero to the canonical survivor.
The canonical level is either \(8\) or \(-8\). The corresponding tables
are `[(-4,0),(-3,4),(-2,4),(-1,8),(0,8)]` and its reflection.
Lean checked the signed Euler coefficients and diagonal bounds of both
tables. These checks concern the tables as algebraic data.

With the instanton comparisons, a unit-Jones knot of reduced mod-two
rank at most five that has this diagonal width is an unknot whenever
\(w-\mathrm{gaps}\ge -7\) and \(w+\mathrm{gaps}\le 7\), where \(w\)
is the braid writhe. The existing writhe inequalities constrain the
canonical level to the interval between these bounds. The kernel replay
passed, and the axiom audit reported only the standard Lean axioms.

At exactly reduced mod-two rank five, the diagonal and writhe bounds
force the first differential to be nonzero using the braid complexes
alone. The complete search therefore returns a certificate that passes
the packed checker. This implies integral unreduced 2-torsion and
bounds the unreduced rational rank by eight. The conditional unknot
theorem follows because the instanton comparisons give ten independent
rational classes for a nontrivial candidate.

## Equality of the reduced rational and mod-two bidegrees

The [scalar comparison](../Proofs/KhovanovHomologyScalarComparison.lean)
proves that integral lifts of independent mod-two classes remain
independent. If an integral relation is a boundary, its coefficients
reduce to zero modulo two. Saturation at two makes the halved relation
a boundary as well. Descent on the absolute value of each coefficient
proves it is zero. Clearing a common denominator for the coefficients
and boundary preimage transfers this independence to the rationals.

The [homogeneous comparison](../Proofs/KhovanovHomogeneousScalarComparison.lean)
lifts the computed reduced mod-two basis through the signed cube in
its original bidegrees. The rational rank bound shows that the lifts
span rational homology, since any class outside their span would add
an independent vector. Projection to a single bidegree gives a span
relation involving only basis classes in that bidegree. Consequently
equality of total reduced ranks implies equality in every bidegree,
including multiplicity.

For a nontrivial unit-Jones knot of reduced mod-two rank at most five,
the [reduced instanton comparison](../Proofs/KhovanovInstantonFirstDifferential.lean)
supplies the total rank equality. The bidegree conclusion uses this
explicit geometric input. Targeted kernel replays passed, and the axiom
audit reported only the permitted Lean axioms. A small Lean example
instantiates the basis theorem for the one-strand unknot.

## The second Bar–Natan differential

When the first differential on ordinary mod-two homology vanishes,
the [second differential](../Proofs/KhovanovSecondBarNatanDifferential.lean)
sends a cocycle \(z\) to the class of \(\delta w\), where \(dw=\delta z\)
and \(\delta\) is the degree-two correction. Lean proves independence
of both choices, additivity, square zero, and bidegree \((1,4)\).
The homogeneous formula agrees with the quantum-rise-four part of
the transferred differential in the concrete braid complexes.

The [packed checker](../Proofs/KhovanovPackedRankCertificate.lean)
verifies \(dz=0\), \(dw=\delta z\), and a separating functional for
\(\delta w\). Every nonzero homogeneous second differential admits
such a certificate. A trefoil example exercises the local checker
using an ordinary cycle for \(w\). The example checks the three
cochain conditions. The second differential interpretation requires
global vanishing of the first differential.

At [rank five in diagonal width at most four](../Proofs/KhovanovRankFiveNarrow.lean),
the first two selected pivots have quantum increases \(4,4\) or \(4,6\)
when the first differential vanishes. The first case permits canonical
level \(0\) or \(\pm8\). The second permits \(\pm2\) or \(\pm10\).
At level zero the two pivots share quantum endpoints and their
sources occur in adjacent homological degrees. In every case the
quantum-rise-four pivot forces a nonzero second differential.

The instanton comparisons therefore imply the existence of a packed
certificate for every nontrivial unit-Jones candidate of reduced
mod-two rank at most five in this width range. The kernel replays
and permitted-axiom audit passed. Small kernel checks accepted valid
local correction data and rejected altered and trivial data.

## Rank after the second differential

The [leading-component calculation](../Proofs/KhovanovLeadingPivot.lean)
proves that canceling a pivot at the minimum filtration increase
commutes with retaining only the entries at that increase. The two
cross terms in the pivot formula can contribute at the minimum
increase only when both cross entries have that same increase.
Consequently one can compute the leading homology rank from the
finite minimum-pivot search on the total differential. The proof
constructs additive, invertible coordinates on the homology and
checks uniqueness of their dimension.

On the [concrete braid complex](../Proofs/KhovanovSecondPageRank.lean),
the quantum-rise-four part is the second differential when the first
vanishes. At rank five and diagonal width at most four, two pivots
of increase four leave rank one. This occurs at canonical level zero
or \(\pm8\). A pivot of increase four followed by one of increase six
leaves rank three after the second differential, at canonical level
\(\pm2\) or \(\pm10\). In the latter case the remaining transferred
differential has a nonzero entry and all of its entries are in
quantum increase six.

Lean's kernel checked the executable rank on the one-strand unknot
and tested the pivot count on three five-coordinate models with
respectively two, one, and zero pivots of increase four.

## Filtered page ranks at arbitrary quantum cutoffs

The [page quotient](../Proofs/KhovanovFilteredPage.lean) at cutoff
\(r\) and quantum degree \(q\) uses cochains in filtration \(q\)
whose differential lies at \(q+r\) or above. Two representatives
agree when their difference equals a boundary from filtration
\(q-r+1\), modulo filtration \(q+1\). Lean checks that the induced
differential is additive and square zero.

Canceling a minimum pivot of increase \(k<r\) induces inverse maps
on the quotients. The chain homotopy lowers filtration by at most
\(k\), so its boundary term is already zero on the page and its
other term lands above \(q\). If the remaining differential has
no entries below increase \(r\), the quotient has coordinates
exactly in quantum degree \(q\). This proves the
[page table algorithm](../Proofs/KhovanovPageNormalForm.lean).

The [concrete braid version](../Proofs/KhovanovBarNatanPages.lean)
reuses the ordinary cancellation sequence and computes the unique
rank in each quantum degree of every positive-cutoff quotient.
Cutoffs one and two return the ordinary table directly. The
[rank-five width-four calculation](../Proofs/KhovanovRankFiveNarrow.lean)
gives rank five at cutoff four and the previously computed rank
after the second differential at cutoff six. All cutoffs from
eight onward have rank one. This application assumes vanishing
of the first differential.

The targeted kernel replays and permitted-axiom audit passed. Small
Lean checks covered the two signed trefoils at cutoff two, the
one-strand unknot at cutoff eight, and a five-coordinate complex
with pivot increases four and six. A deeper concrete trefoil
evaluation was stopped at the smoke-test time limit.

## Page transitions and the third differential

The [next-page comparison](../Proofs/KhovanovPageTransition.lean)
identifies cutoff \(r+1\) with the homology of cutoff \(r\) under
the filtration-rise-\(r\) differential, separately in each
quantum degree. A cycle on the \(r\) page can be corrected by a
cochain in filtration \(q+1\) so its differential lands in
filtration \(q+r+1\). The extra boundaries allowed at cutoff
\(r+1\) are exactly the incoming images from cutoff \(r\). Lean
checks the induced comparison is bijective and additive.

For [rank five in width at most four](../Proofs/KhovanovRankFiveNarrow.lean)
with zero first differential, the rank has stabilized by cutoff
seven. The actual increase-six differential is therefore nonzero
exactly when the second differential leaves rank three, which
occurs at canonical levels \(\pm2\) and \(\pm10\).

The [three-term correction](../Proofs/KhovanovThirdBarNatanDifferential.lean)
represents a nonzero increase-six differential by quantum-homogeneous
cochains \(z_0,z_2,z_4\) with \(dz_0=0\),
\(dz_2=\delta z_0\), and \(dz_4=\delta z_2\). The output
\(\delta z_4\) must survive the earlier-boundary quotient at
quantum degree \(q+6\). The proof truncates above degree \(q+4\)
using even quantum parity and checks each ordinary chain
equation. Conversely every such correction gives a nonzero
differential on the concrete page.

Targeted kernel replays and the permitted-axiom audit passed. A
two-coordinate Lean example verifies that the output of an
increase-six arrow is nonzero at cutoff six and is an earlier
boundary at cutoff seven.

## Cached page tables and the canonical level

The [cached pivot evaluator](../Proofs/KhovanovColumnCache.lean)
updates each retained column by the binary Schur formula. The
ordinary cancellation sequence carries a lazy cache of deformed
columns. Its initial cache reuses the ordinary coefficient matrix
and only evaluates the local correction in bidegree \((1,2)\).
The page cancellation then reads and updates cached entries. Lean
proves equality with the original page algorithm, including the
chosen order for ties.

A nonzero differential coefficient has homological increase one,
so its quantum increase is at most the diagonal width plus two.
This remains true on every surviving basis. Beyond that cutoff,
the one-coordinate Bar–Natan homology of a knot gives a singleton
table \([(0,s)]\). The [canonical-level evaluator](../Proofs/KhovanovBarNatanPages.lean)
computes the cutoff from the ordinary degrees and proves that
\(s\) is the threshold of the canonical class.

The [page-based counterexample check](../Proofs/KhovanovBarNatanPageCounterexample.lean)
is proved equal to the existing packed-boundary check for every
braid. The bounded Lean smoke tests passed on the unknot and both
signed trefoils, including the later page tables that reached the
time limit with the earlier evaluator. The figure-eight computation
still reached the smoke-test time limit. Targeted kernel replays
and the permitted-axiom audit passed.

## Equality of the unreduced rational and mod-two bidegrees

The [unreduced grading and lifting theorem](../Proofs/KhovanovUnreducedHomogeneous.lean)
uses the actual circle weights of the signed unreduced cube. The
marked-X inclusion shifts quantum degree by minus one. The marked-1
section shifts it by plus one, including its correction term, because
label raising adds two. The quotient and retraction prove independence
of the doubled family of binary homology classes.

The doubled pivot boundaries bound the unreduced rational rank by
twice the reduced mod-two rank. At equality the integral boundary
lattice is saturated at two. Each doubled binary class lifts in its
own bidegree and the lifts give an independent rational family of the
full rank. The shared projection argument expresses any homogeneous
rational class using only basis vectors of its bidegree, with a
boundary preimage one homological degree lower. Thus the rational
table consists of the two quantum shifts of the computed reduced
mod-two table, including multiplicities.

The [rank-five instanton consequence](../Proofs/KhovanovInstantonFirstDifferential.lean)
applies the theorem using the same geometric comparison hypotheses as
the rank-ten result. Lean 4.36.0 checked both scalar comparison paths
and the downstream narrow-rank module. The targeted kernel replays
passed, and the axiom audit reported only the permitted Lean axioms.
A kernel-computed example gives the one-strand unknot table
`[(0,-1), (0,1)]`.

## Rational comparison modulo the square of the Bar–Natan parameter

The [chain comparison](../Proofs/KhovanovRationalBarNatanTruncation.lean)
identifies the concrete signed unreduced cube over the rationals with
the reduced differential \(d+H\delta\) on pairs of coefficients
modulo \(H^2\). Here \(d\) is the existing signed reduced
differential, and \(\delta\) uses the concrete correction rule with
positive merge sign and negative split sign before the cube sign.
The corresponding geometric comparison is due to
[Kotelskiy–Watson–Zibrowius, Proposition 3.9](https://arxiv.org/pdf/1910.14584#page=24).

Write an unreduced vector as \((u,v)\), with marked-1 component \(u\)
and marked-X component \(v\). The ordinary signed differential has
\(d\) on both diagonal blocks. If \(\kappa\) denotes its connecting
block and \(R\) raises one unmarked label, the signed commutator yields
\(2\delta=\kappa+dR-Rd\). The marked-circle part of raising has
integral coefficient one. This identity gives the linear change of
coordinates \((u,v)\mapsto(u,(v-Ru)/2)\), with inverse
\((u,w)\mapsto(u,2w+Ru)\). Lean verifies both inverse identities,
the chain identities, and preservation of both gradings with the
marked quantum shifts.

The comparison gives the square-zero differential modulo \(H^2\).
It also characterizes when a reduced rational cycle lifts to an
unreduced cycle with the specified marked-1 component. The lift exists
exactly when its signed first correction is a reduced boundary.
This identifies the truncated chain model directly on braid cubes.
Identifying its homology from a cyclic decomposition of the full
Bar–Natan homology still requires a separate comparison.

The targeted Lean 4.36.0 kernel replay passed, and the axiom audit
reported only the permitted Lean axioms. Exact evaluations on every
basis vector agreed for the one-strand unknot and for the positive
and negative one-crossing two-braids.

## The full signed rational Bar–Natan differential

The [signed square-zero proof](../Proofs/KhovanovRationalBarNatanSquare.lean)
uses the verified mod-two correction and the concrete signs. Each
nonzero correction edge preserves the vertex coloring and raises one
cube coordinate. Its local sign depends only on the common color at
that crossing. For fixed endpoints, a two-step path is determined by
its first crossing because its intermediate bits and coloring
are fixed. Any distinct nonzero path must use the opposite order
and has the opposite cube sign. The signed two-step matrix entry is
therefore between minus one and one. The mod-two square-zero theorem
makes it even, so the entry vanishes. This proves \(\delta^2=0\) over
the integers and over the rationals.

The [polynomial complex](../Proofs/KhovanovRationalBarNatanPolynomial.lean)
has finitely supported H coefficients and differential \(d+H\delta\).
Lean verifies square zero on every coefficient, rational linearity,
commutation with multiplication by H, and homological and quantum
degrees. The coefficient projections at orders one and two are
surjective chain maps. Their kernels are exactly the images of
multiplication by \(H\) and \(H^2\), respectively. Thus the concrete
rational reduced and unreduced braid cubes are the verified
specializations, with the marked grading shift in the unreduced
case. The comparison from these exact chain quotients to the cyclic
decomposition of full polynomial homology is still separate.

Kernel replays and the permitted-axiom audit passed with Lean 4.36.0.
Exact square checks passed on two short three-strand examples and
the positive two-strand trefoil. The positive three-strand example
has a nonzero individual two-step correction path, so it exercises
cancellation of signed terms.

## Exactness of the polynomial specialization on homology

The [homology sequence](../Proofs/KhovanovRationalBarNatanExact.lean)
applies the short exact sequences for multiplication by \(H\) and
\(H^2\) to the concrete signed braid complexes. The
[exactness proof](../Proofs/KhovanovRationalHomologyExact.lean)
constructs the connecting class by differentiating a cochain lift
and dividing by the indicated multiplication map. It proves
independence of the lift, rational linearity, and exactness at each
of the three homology groups. In particular, the cokernel of
multiplication on polynomial homology injects into the homology
of the quotient, which surjects onto the kernel of that same
multiplication on polynomial homology.

For the reduced quotient, a constant lift shows that the
connecting class is represented by the constant lift of the signed
first correction of the cycle. Reducing the connecting class again
at \(H=0\) gives the rational first correction on ordinary reduced
homology. For the unreduced quotient, the connecting class is
represented by the constant lift of the correction applied to the
linear H coefficient in the checked marked basis. The connecting
maps have bidegrees \((1,2)\) and \((1,3)\) respectively, with the
latter using the unreduced normalization.

Lean 4.36.0 kernel replays and the permitted-axiom audit passed. A
small two-coordinate complex checks that the connecting class can
be nonzero and agrees with the class read from an explicit lift.
These exact sequences give the homological comparison needed to
apply cyclic summand calculations once a decomposition of
polynomial homology is supplied.

## Rational ranks of the concrete specializations

[Finite coordinates for the homology sequence](../Proofs/KhovanovRationalHomologySplit.lean)
splits the short exact sequence by choosing lifts of a basis for its
kernel term. Lean verifies the section, the inverse coordinates, and
linearity. The choice gives ungraded coordinates.

[The comparison with cyclic summands](../Proofs/KhovanovRationalBarNatanRank.lean)
assumes a rational linear identification of polynomial homology with
one free `ℚ[H]` summand and cyclic summands `ℚ[H]/(H^aᵢ)`. The
identification must commute with multiplication by H. The proof
transports the cyclic module calculation to the inclusion on
polynomial homology in each concrete specialization. The low
coefficients describe its cokernel, and the top coefficients of
each cyclic summand describe its kernel. The splitting gives
linear coordinates on the actual reduced and unreduced rational
braid homologies. With positive exponents, the reduced rank is
`1 + 2m` and the unreduced rank is `2 + 2∑ᵢ min(2, aᵢ)`, where
`m` is the number of cyclic summands. In particular,
`unreducedRank + 2 * count(aᵢ = 1) = 2 * reducedRank`.

Reducing the H connecting class again at H = 0 leaves only its
constant coefficients on the exponent-one summands. The
connecting map surjects onto the kernel of multiplication by H,
so the resulting signed first correction vanishes on all reduced
rational homology exactly when no exponent is one.

These statements still require a cyclic comparison for the chosen
braid. They do not construct the polynomial homology decomposition
or a tangle replacement map. Lean 4.36.0 replayed the new modules
and the public rank and vanishing theorems use only `propext`,
`Classical.choice`, and `Quot.sound`. A small Lean instantiation
with exponents one and three checks ranks five and eight and a
nonzero first correction under the same comparison hypothesis.

## Finite filtered decomposition of the polynomial complex

The [filtration-slice presentation](../Proofs/KhovanovRationalBarNatanSlices.lean)
rewrites the polynomial complex as a finite family of slices of the
signed differential at H = 1. The weight of a state is its quantum
degree divided by two with integer division. In the slice at weight
p, the coordinate at a state of weight w records its coefficient
of H^(w − p). The ordinary differential preserves state weight and
the H correction raises it by one. Lean proves that the reindexing
and its inverse are chain maps, and that multiplication by H shifts
the slices. The induced homology comparison is an H-equivariant
rational linear bijection. [Chain equivalence](../Proofs/KhovanovRationalSliceComplex.lean)

For a nonzero differential choose an entry with least weight gap
g. The rational pivot homotopy lowers the filtration by g and the
differential raises it by at least g. Each projection, inclusion,
and retraction in the split therefore preserves the filtration.
The complement retains the homological grading and removes two
basis coordinates. Lean proves termination of the iteration on
the concrete finite braid basis. [Filtered split](../Proofs/KhovanovRationalFilteredPivot.lean) ·
[Termination](../Proofs/KhovanovRationalFilteredDecomposition.lean)

For the removed pair the polynomial differential is the pivot
coefficient times H^g from the source to the target. Its homology
is read from the g target coefficients below order g, where H
acts by the truncated shift. This includes gap zero, for which
the pair is acyclic. The remaining assembly is to combine the
pair homologies with the polynomial free summands at termination
and identify the number of free summands for knot closures. [Cyclic homology of a pivot pair](../Proofs/KhovanovRationalPivotPairHomology.lean)

Targeted Lean 4.36.0 builds and kernel replays passed. The axiom
audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
A Lean example with a pivot of gap two checks that H sends a
nonzero constant coordinate to the linear coordinate.

## The cyclic decomposition for knot closures

[The assembly proof](../Proofs/KhovanovRationalDecomposedHomology.lean)
combines the verified homology splittings at each pivot. It discards
unit pairs and records a cyclic summand at every positive gap. The
zero differential at termination leaves a free polynomial summand
for each surviving basis coordinate. The induced coordinates preserve
rational combinations and multiplication by H. The proof also gives
independent rational classes at H = 1 indexed by the free summands
and shows that their number has the parity of the original chain rank.

[The free-rank proof](../Proofs/KhovanovRationalBarNatanFreeRank.lean)
uses the signed integral differential at H = 1. Its mod-two reduction
is the monomial Bar–Natan differential, and its rationalization is
the signed specialization used in the pivot decomposition. For a
knot the verified mod-two contraction leaves one coordinate. The
normal-form boundaries lift to independent integral boundaries.
The integral dimension inequality bounds the rational free count
by one, and parity shows that it is one. This supplies the cyclic
comparison and concrete rational rank formulas for every knot
closure.

Lean 4.36.0 kernel replays passed, and the assembly, existence,
and rank statements use only `propext`, `Classical.choice`, and
`Quot.sound`. Lean also checked applications to the one-strand
unknot and the one-crossing positive two-braid.

## The concrete rank-five obstruction

[Finite rational rank](../Proofs/KhovanovRationalHomologyDimension.lean)
is intrinsic to the homology quotient. A change of coordinates
gives linear injections in both directions. Clearing denominators
and using the checked bound on independent integral vectors proves
equality of the two coordinate counts.
[The scalar comparison](../Proofs/KhovanovRationalRankComparison.lean)
recovers the concrete reduced rank from matching rational cycle and
mod-two rank witnesses. It also gives saturation at two for
unreduced rank ten when the computed reduced mod-two rank is five.

[The rational basepoint sequence](../Proofs/KhovanovRationalBasepointExact.lean)
uses the marked-X subcomplex and marked-1 quotient of the signed
unreduced cube. Its connecting class is twice the first rational
Bar–Natan correction under the unscaled marked-X inclusion. The
factor of two comes from the checked change of basis to the first
two polynomial coefficients.

[The rank-five theorem](../Proofs/KhovanovRankFiveConcreteTangle.lean)
uses the rank-five Alexander inputs to obtain genus at least two
and ranks two, one, and two at Alexander degrees (-g,0,g).
Next-to-top nonvanishing gives unreduced instanton rank at least
ten. Together with the unreduced spectral-sequence rank balance
and the concrete polynomial formulas, this forces both unreduced
ranks to be ten, all page differential ranks to vanish, and the
basepoint connecting map to vanish. The two polynomial torsion
summands have exponent at least two. The theorem transports the
two tangle replacement maps on concrete polynomial homology to
the cyclic models, so the two H-factorizations force the target
reduced rational rank to be at least five.

The Alexander and instanton inputs and the two geometric replacement
maps with their factorizations remain explicit hypotheses. The
algebraic argument uses the proved decomposition for both knot
closures. Lean 4.36.0 kernel replays passed, and the rank-five and
basepoint theorems use only `propext`, `Classical.choice`, and
`Quot.sound`. Small checks cover the zero-dimensional rank bound
and the basepoint inclusion followed by projection on the unknot.

## Signed degrees of the rational rank-five pairs

The [graded pivot records](../Proofs/KhovanovRationalPivotEuler.lean)
retain the degrees of the free generators and the source of each
positive-gap pivot. A pivot of exponent (a) has target one
homological degree higher and (2a) quantum degrees higher. The
degree record has the original signed Euler coefficients because
the discarded unit pairs cancel within a quantum degree. For a
knot the even quantum grading identifies twice the slice weight
with the actual quantum degree. [Knot grading comparison](../Proofs/KhovanovRationalBarNatanFreeRank.lean)

For a unit-Jones knot with concrete rational ranks five and ten,
the [two-pair theorem](../Proofs/KhovanovRankFiveRationalDegrees.lean)
gives two exponents (a_0,a_1 ge 2). The free pivot survivor has
even homological degree, and its quantum degree is
(s = 2(epsilon_0 a_0+epsilon_1 a_1)), where the signs are
the Euler signs at the two sources. If (s=0), the two pairs have
equal exponents, the same quantum endpoints, and opposite
homological parity. Otherwise the two signed pairs form a directed
path from quantum degree zero to (s). The directed edges start
at the positive Euler endpoints and end at the negative ones.
This uses the concrete rank hypotheses and the unit Jones condition.

The theorem records the Euler coefficients and the polynomial
summands from the same pivot decomposition. Targeted Lean 4.36.0 kernel replays,
the permitted-axiom audit, and the five-entry example with
quantum path (0) to (4) to (8) passed.

## Homogeneous rational bases and width two

[Leading specialization](../Proofs/KhovanovRationalLeadingPivot.lean)
takes the weight-preserving part of the filtered maps. It respects
composition. A gap-zero pivot contracts in the leading complex by
the projected homotopy. Once a positive-gap pivot is reached, the
leading differential is zero, and the remaining basis is
partitioned into the positive-gap pairs and the free generators.
The same pivot sequence therefore gives the polynomial cyclic
summands and the degree table of ordinary rational homology.

[Homogeneous homology coordinates](../Proofs/KhovanovRationalHomogeneousBasis.lean)
include homogeneous representatives for each basis vector and read
every homogeneous class in its own coordinates. Membership in the
table is equivalent to existence of a nonzero class in that
bidegree. The leading differential in the concrete cube is the
signed ordinary reduced differential. For a knot, the already
verified even quantum grading identifies the half-degree
construction with the original quantum degree.

At H = 1, every pivot pair contracts. The mod-two canonical class
has homological degree zero. The integral differential at H = 1
has boundary lattice saturated at two, by the mod-two independent
boundaries and the rational rank bound. A lift of the canonical
class followed by projection to degree zero gives a nonzero class
over the rationals. The single free polynomial summand thus has
homological degree zero. [Free summand comparison](../Proofs/KhovanovRationalBarNatanFreeRank.lean)

[The rational width-two theorem](../Proofs/KhovanovRankFiveRationalDegrees.lean)
assumes unit Jones and rational reduced and unreduced ranks five
and ten. If the ordinary rational support lies in a diagonal
interval of length two, both torsion exponents are two. The
homogeneous rational basis is one of the same two reflected tables
used in the mod-two argument, with free quantum degree eight or
minus eight. The proof uses the actual rational support in place
of a comparison with the mod-two degree table. Rational parity
purity also suffices for rank one when the Jones polynomial is one.

Targeted Lean 4.36.0 builds, kernel replays, and an audit using
only the permitted axioms passed. The audit checks homogeneous
support and its absence on a one-coordinate zero differential
and applies the concrete homogeneous basis theorem to the unknot.

## Rational filtration and a braid bound

At H = 1 the inclusion and retraction for each rational pivot preserve
the quantum filtration. Their homotopy identities give inverse maps on
homology. Induction over the pivots identifies the filtration levels
that carry nonzero classes with the levels reached by the surviving free
generators. For a knot the only survivor has bidegree (0,s). A nonzero
class at H = 1 has a representative in quantum filtration at least p
exactly when p ≤ s. The same degree (0,s) occurs in ordinary reduced
rational homology and is realized by a reduced state of the input braid.
[Filtered pivot comparison](../Proofs/KhovanovRationalFilteredHomology.lean)
[Identification for a knot](../Proofs/KhovanovRationalBarNatanFreeRank.lean)

For rational ranks five and ten and unit Jones, two neighboring rational
diagonals force s = 8 for the positive narrow table and s = −8 for the
negative narrow table. Write g for the number of strand gaps, w for the
writhe, and c₊ and c₋ for the positive and negative crossing counts.
A state in homological degree zero has at most 2 min(c₊,c₋) cap-and-cup
smoothings. Each such row changes the circle count by one from the
all-vertical resolution. The marked circle's label is fixed, so the
quantum degree of the state differs from the writhe by at most
R = g + 2 min(c₊,c₋). Thus w − R ≤ s ≤ w + R, and the rank-five,
rank-ten case is excluded if that interval lies strictly between −8 and 8.
These are statements for the given braid presentation. Invariance of the
rational filtration level under Markov moves remains to be proved here.
[Width-two filtration](../Proofs/KhovanovRankFiveRationalDegrees.lean)
[Braid presentation bound](../Proofs/KhovanovRationalBraidFiltrationBounds.lean)

Targeted Lean 4.36.0 builds and kernel replays passed. The axiom audit
uses only the permitted axioms. Small examples check the filtration at
quantum degrees zero and one for the one-strand unknot and the interval
bound for a braid with both crossing signs.

## Signed canonical cycle and sharper writhe bound

The signed reduced differential at H = 1 agrees with the integer local
Bar–Natan coefficients, including the negative split correction. The
change from the idempotents 1 − X and X to monomials uses a negative
coefficient where the inverse uses a positive one. On an uphill merge,
the terms for mixed idempotents cancel by toggling the monomial label on
the circle carrying 1 − X. The coefficient of a split into two different
idempotents also cancels. If the X output circle is marked, the X input
splits only to two X labels and the mixed coefficient vanishes directly.
[Signed local coefficients](../Proofs/KhovanovIntegralIdempotentEdges.lean)
[Cancellation on the braid cube](../Proofs/KhovanovIntegralMixedSaddles.lean)

These cancellations produce an integral cycle and a functional that
annihilates integral boundaries. Both are supported on the oriented
resolution, and their pairing is one. Clearing denominators extends the
functional to rational homology. The rational homology at H = 1 has rank
one for knots, so the functional detects every nonzero class. The degree
interval of the oriented resolution now gives w − g ≤ s ≤ w + g for all
crossing signs. The narrow rank-five and rank-ten exclusion therefore
only needs this smaller interval to lie strictly between −8 and 8.
[Canonical cycle and pairing](../Proofs/KhovanovIntegralCanonicalClass.lean)
[Rational writhe bound and exclusion](../Proofs/KhovanovRationalCanonicalBounds.lean)

The new results passed targeted Lean 4.36.0 builds, kernel replay, and
the permitted-axiom audit. Small kernel checks cover the one-strand
unknot, both stabilization signs, and a braid with both crossing signs.

## Rational endpoints and comparison with characteristic two

On a positive knot braid, the rational level is the writhe minus the
number of gaps. Its all-X oriented state has a nonzero coefficient in
the canonical cycle, and degree-zero coordinates receive no boundaries.
On a negative knot braid, the level is the writhe plus the number of
gaps. The oriented state with every free label equal to 1 is closed and
has nonzero canonical coordinate.
[Rational endpoint formulas](../Proofs/KhovanovRationalCanonicalBounds.lean)

Reduction modulo two commutes with the integral canonical cycle and
cocycle. At a quantum cutoff, saturation at two of the upper boundary
lattice lifts a characteristic-two canonical representative to an
integral cycle of odd canonical coordinate. Saturation at two of the
boundary lattice in the quotient by the upper complex gives the reverse
comparison. A rational representative gives an integral multiple of
the canonical cycle that is a boundary in the quotient. Removing the
even factors produces an odd multiple and a characteristic-two
representative at the same cutoff.
[Filtered scalar comparison](../Proofs/KhovanovRationalFiltrationScalarComparison.lean)

Equal ordinary reduced ranks and a unique quantum degree in homological
degree zero also suffice for agreement at every cutoff. At mod-two
reduced rank five, unreduced rational rank ten forces reduced rational
rank five and a vanishing first mod-two Bar–Natan differential. With
unit Jones and two neighboring diagonals, the two fields therefore have
the same canonical threshold, either 8 or −8.
[Rank-five scalar comparison](../Proofs/KhovanovRankFiveFiltrationComparison.lean)

Targeted Lean 4.36.0 builds, kernel replays, and a permitted-axiom audit
passed. The small checks include both trefoil signs and the two
saturation conditions on the one-strand unknot.

## Rational rank five in diagonal width four

For unit Jones, reduced rational rank five, and unreduced rational rank
ten, a diagonal interval of width four allows two torsion exponents.
They are 2 and 2 at filtration levels 0 and ±8, or 2 and 3 at levels
±2 and ±10. At level zero the two exponent-two pairs have the same
quantum endpoints and their source homological degrees differ by one.
At a nonzero level the signed path conditions give twelve ordered
bidegree tables. The Lean proof derives each entry from the bounds on the
diagonals, the two quantum rises, and the source parities.
[Rational width-four theorem](../Proofs/KhovanovRankFiveRationalWidthFour.lean)
[Ordered degree tables](../Proofs/KhovanovRankFiveWidthFourTables.lean)

With mod-two reduced rank five and rational unreduced rank ten, the
ordinary reduced ranks agree and the first mod-two differential vanishes.
If the two canonical levels differ in width four, their values and the
common ordinary degree table must be one of the following.

| Levels | Ordinary bidegrees `(h,q)` |
| --- | --- |
| 0 and 2 | `(0,0), (0,2), (1,2), (1,6), (2,6)` |
| 0 and −2 | `(-2,-6), (-1,-6), (-1,-2), (0,-2), (0,0)` |

The degree-table comparison by itself allows either field to have the
zero level in these tables. If the writhe interval excludes either value
of each exceptional pair, the filtration tests agree at every cutoff.
[Width-four scalar comparison](../Proofs/KhovanovRankFiveFiltrationComparison.lean)

Targeted Lean 4.36.0 builds, kernel replays, and a permitted-axiom audit
passed. The small checks verify the two exceptional tables with a
zero-survivor pairing and check the positive nonzero path explicitly.

## Acyclic cuts in the width-four exceptions

For the positive exceptional table, a zero mod-two level places both
selected cancellation pairs in quantum degrees at least 2. The upper
subcomplex at cutoff 2 is therefore acyclic over characteristic two.
For the negative exceptional table, a zero mod-two level places both
pairs in quantum degrees strictly below zero. The quotient below cutoff
0 is acyclic. These statements lift through the ordinary pivot sequence
because its homotopies preserve both cuts.
[Filtered cancellation](../Proofs/KhovanovFilteredAcyclicity.lean)
[Application to the two cuts](../Proofs/KhovanovRankFiveAcyclicCuts.lean)

For either cut, the binary-independent boundaries lift to independent
integer boundaries. Their rank leaves no room for an additional rational
homology class. An acyclic upper cut at 2 therefore excludes rational
level 2. An acyclic quotient below 0 lets a rational boundary remove
the lower part of the canonical cycle and forces rational level at
least zero. The remaining discrepancy at width four has rational level
zero and mod-two level 2 or −2 on the corresponding exceptional table.
[Finite rank comparison](../Proofs/KhovanovBinaryAcyclicityRank.lean)
[Rational cut comparison](../Proofs/KhovanovRationalAcyclicCut.lean)
[One-sided width-four result](../Proofs/KhovanovRankFiveFiltrationComparison.lean)

Targeted Lean 4.36.0 builds, kernel replays, and a permitted-axiom audit
passed. The small checks exercise both cut comparisons on the one-strand
unknot.

## Integral torsion in a remaining discrepancy

The same rank-five width-four hypotheses now locate an integral class
of order two at Bar–Natan specialization (H=1) if the fields disagree.

- In the positive table with mod-two level (2), the double of the
  degree-one witness is the differential of an integral lift of the
  binary representative projected to degree zero. Both cochains have
  quantum filtration at least (2). If the witness were a boundary in
  that upper subcomplex, correcting the lift by twice a preimage would
  produce a rational class at level at least (2). The witness is a
  boundary in the full integral reduced knot complex, whose boundary
  lattice is saturated at two.
- In the negative table with mod-two level (-2), the canonical
  integral cycle projects to degree zero of the quotient strictly
  below quantum degree (0). Its projection is a rational boundary.
  Clearing denominators and removing factors of two gives a nonzero
  order-two multiple of this projected class. An odd boundary multiple
  would give a binary representative at level at least (0). The
  doubled class has an integral preimage in homological degree (-1).

Saturation at two of the upper boundary lattice at (2) for the
positive table, or of the lower boundary lattice below (0) for the
negative table, excludes the corresponding discrepancy. The theorem
leaves existence of either exceptional case open.
[Integral witness construction](../Proofs/KhovanovRationalFiltrationScalarComparison.lean)
[Width-four consequence](../Proofs/KhovanovRankFiveFiltrationComparison.lean)

Targeted Lean 4.36.0 builds and kernel replays passed. The six new
public theorems use only the permitted axioms. The earlier filtration
audits and the application of full-complex saturation to the
one-strand unknot also passed.

## Filtered complexes with the exceptional torsion

The degree table and saturation of the full complex do not force
saturation at the exceptional cut. A filtered complex on the positive
table can have generators (a,b,c,d,e) in degrees ((0,0),(0,2),
(1,2),(1,6),(2,6)), with differential
[
  D_H a=H^3d,qquad D_H b=mH^2d,qquad D_H c=H^2e.
]
At (H=0) the differential vanishes and the signed Euler coefficient
is (1) at quantum degree zero. At (H=1) the boundary lattice in
the full integral complex is the span of (d,e), with unit
coefficients supplied by (a,c). Its primitive canonical cycle is
(b-ma). For even nonzero (m), the binary homology generator is (b)
at level (2). The rational generator has level (0) because its
coefficient on (a) is nonzero. In the subcomplex at quantum cutoff
(2), the integral class of (d) has exact order (|m|), since its
boundary multiples are precisely the multiples of (m). Lean checks
this for all (m=2^k) with (k>0).
[Five-generator complex](../Proofs/KhovanovRankFiveFilteredExample.lean)

For (m=2), the same obstruction has a first-order presentation.
Five ordinary contractible pairs give a differential (D_0+HD_1).
Every nonzero coefficient in (D_0) is (1), and every nonzero
coefficient in (D_1) is (1) or (-1). Lean checks the grading of
each entry and the filtered inclusion, projection, and chain homotopy
that cancel the five pairs. It also checks saturation at two of the
full specialized boundary lattice and exact order two of the class in
the upper cut of that presentation.
[First-order presentation](../Proofs/KhovanovRankFiveFirstOrderExample.lean)

These abstract examples leave braid realization open. They exclude an
argument for scalar agreement based solely on the degree table, the
two full field ranks in the reduced specialization, full integral
saturation, and the first-order form with unit entries. Further
restrictions would need to use the braid cube or extra relations
between its maps.

Both new modules built and passed kernel replay in Lean 4.36.0.
The declaration audit used only permitted axioms. The small checks
include exact order (16) in the five-generator complex and exact
order (2) in the first-order presentation.

## Ordinary mirror pairing in the reduced braid cube

The ordinary reduced cube pairs an enhanced state with the state
at the complementary resolution of the sign-reversed word. The
pairing exchanges the labels (1) and (X) on every unmarked
circle and keeps the marked (X). Both the homological and the
quantum degrees change sign. The connected components of a cut
saddle show that dualizing all passive labels preserves their
agreement. The labels at the incident components satisfy the dual
merge and split identities, including when either fine component
contains the mark.
[Ordinary mirror pairing](../Proofs/KhovanovMirrorOrdinary.lean)

For the signed cube, the prefix heights of a source and the reversed
mirror source add to the zero-based crossing index. Multiplying a
state by the product of (-1) over its odd active indices absorbs
the difference between the two edge signs. The resulting integer
pairing makes the actual signed ordinary reduced differential
adjoint to that of the mirror.
[Signed ordinary mirror pairing](../Proofs/KhovanovMirrorSigns.lean)

In characteristic two, the packed boundary separator of a
homogeneous non-boundary cycle gives an additive functional in its
bidegree that vanishes on all boundaries. The dual cochain in the
mirror is closed by adjointness and has nonzero pairing with the
original cycle. This proves reflection of the ordinary reduced
homology support. In particular, the positive and negative width-four
exceptional supports are exchanged.
[Reflection of ordinary support](../Proofs/KhovanovMirrorHomology.lean)

The three new modules passed targeted builds and kernel replay with
Lean 4.36.0. The axiom audit verified the permitted set. The small
checks included the one-strand unknot, the reflected trefoil
bidegree condition, and the orientation sign on a three-bit state.

## Integral mirror pairing for the Bar–Natan specialization

At (H=1), the Frobenius trace takes (1) to (0) and (X) to
(1). On an unmarked circle its matrix in the basis (1,X) has
rows ((0,1)) and ((1,1)). On the marked circle it pairs the
fixed copy of (X) with itself. Lean checks the merge and split
adjunction for these forms in both the unmarked and marked cases.
For an actual braid saddle, fixing the passive colors leaves a list
of admissible labels on the incident circles with multiplicity one.
This reduces the full matrix adjunction to the local trace identity.
[Local pairing](../Proofs/KhovanovMirrorTrace.lean)
[Incident label enumeration](../Proofs/KhovanovMirrorTraceSaddle.lean)
[Saddle adjunction](../Proofs/KhovanovMirrorTraceEdge.lean)

The previous cube orientation gauge makes these forms adjoint for
the signed integral differential at (H=1). The trace pairs only
states whose quantum degrees sum to at most zero after mirroring.
The inverse trace form on an unmarked circle has rows ((-1,1)) and
((1,0)). Tensor contraction over the actual reduced state lists
gives both inverse identities over (mathbb Z). The support bound
for the inverse has the opposite inequality, so a coordinate
functional supported in degrees at most (q) becomes a mirror
cochain of filtration at least (-q).
[Signed chain pairing](../Proofs/KhovanovMirrorDeformedPairing.lean)
[Filtered inverse pairing](../Proofs/KhovanovMirrorTraceInverse.lean)

This supplies the chain-level duality for the rational comparison
below. The targeted builds and kernel replays passed in Lean 4.36.0,
and the audited statements use only permitted axioms. The small
checks cover a marked merge and split and evaluate the inverse
pairing on the one-strand unknot.

## Rational mirror level and orientation of the width-four discrepancy

Least-gap cancellation produces a functional on the specialized
rational cochains. It vanishes on boundaries and on cochains supported
strictly above the highest filtration level of nonzero homology. It
also detects a cycle. The construction pulls an evaluation of a
surviving basis vector back through the filtration-preserving pivot
retractions.
[Filtered evaluation](../Proofs/KhovanovRationalFilteredEvaluation.lean)

The rational extension of the integral trace pairing is still
adjoint and invertible. Applying its inverse to the filtered
functional gives a non-boundary mirror cycle of filtration at least
the negative of the original level. Over \(\mathbb Q\), every
cycle class is a multiple of the canonical class. The detected
pairing therefore implies that the canonical classes on the two
sides pair nontrivially. If the two maximal filtration levels had
positive sum, their representatives would pair to zero. The two
bounds give exact negation of the rational level under mirroring.
[Rational pairing](../Proofs/KhovanovRationalMirrorPairing.lean)
[Mirror filtration](../Proofs/KhovanovRationalMirrorFiltration.lean)

For a unit-Jones knot of reduced mod-two rank five, unreduced rational
rank ten, and diagonal width at most four, a scalar discrepancy can
now be oriented so that the binary level is \(2\) and the rational
level is \(0\). In that orientation the ordinary support is the
positive exceptional support. The upper subcomplex at quantum
degree \(2\) has a class of order two, and there is a packed
positive-filtration certificate at cutoff \(1\) that would certify a
counterexample. This leaves existence of the discrepancy in a braid
cube open.
[Positive orientation](../Proofs/KhovanovRankFiveMirrorComparison.lean)

Targeted Lean 4.36.0 builds and kernel replay passed. The axiom audit
found only permitted axioms. The checks include exact mirror levels
for the trefoil and the one-strand unknot.

## Ordinary mirror multiplicities

The characteristic-two pairing descends to homology because
adjointness makes every boundary pair trivially with cycles in the
other argument. The degree separator detects every nonzero homogeneous
class by a class in the opposite mirror bidegree. Evaluating on the
surviving mirror basis in that degree therefore injects the original
degree's bit vectors into the mirror's bit vectors. Counting those
vectors on both sides and using mirror involutivity proves equality
of bidegree multiplicities. This preserves the complete ordinary rank
table under reflection.
[Homology pairing and multiplicities](../Proofs/KhovanovMirrorHomology.lean)

In the positively oriented width-four discrepancy theorem, the
ordinary homology degree list is now a permutation of the exact
positive exceptional table.
[Exact positive table](../Proofs/KhovanovRankFiveMirrorComparison.lean)

The two modules passed targeted builds and kernel replay in Lean
4.36.0. The axiom audit found only the permitted axioms. The small
checks included the rank-one unknot and a direct kernel comparison
of the positive and negative trefoil degree lists.

## Unreduced rational mirror rank

For the ordinary unreduced cube, the mirror exchanges the labels
on every circle, including the marked one. The local merge and
split coefficients agree under reversal and label exchange, and
the cut graph identifies the same passive circles on both sides.
Lean verifies that the orientation gauge transposes the signed
matrix in these dual bases. The duality also reverses both
bidegrees on generators.
[Signed unreduced mirror](../Proofs/KhovanovMirrorUnreduced.lean)

Over the rationals the pairing descends to cycle classes. A
contraction projects any non-boundary cycle onto a nonzero
representative, and a coordinate of that projection yields a
functional that kills boundaries. Its dual mirror cochain gives
a cycle detecting the original class. Evaluating the pairing on
a finite basis of mirror classes bounds the original rank by
the mirror rank. For knots both ranks exist by the polynomial
homology decomposition, and mirror involutivity gives equality.
[Rational unreduced rank](../Proofs/KhovanovRationalMirrorUnreduced.lean)

The width-four discrepancy is equivalent to the existence of the
positive orientation with the exact five-generator table, unreduced
rational rank ten, rational level zero, binary level two, and
the upper-cut torsion and packed certificate. The rank-ten
hypothesis therefore holds for the same orientation as the
certificate. Realizing this configuration in a unit-Jones braid
remains open.
[Positive orientation equivalence](../Proofs/KhovanovRankFiveMirrorComparison.lean)

The affected modules and the declaration audit passed in Lean
4.36.0, including kernel replay. The audit found only permitted
axioms. The small checks compare every signed matrix entry of a
single-crossing word, evaluate the unknot pairing, and instantiate
rational rank invariance on the two trefoil orientations.

## Rational cohomology in the upper cuts

Least-gap cancellation now gives an acyclicity criterion for the
rational upper subcomplex. A pivot with both generators on the
same side of a cutoff contracts without leaving the cut. For a
pivot crossing the cutoff, the differential of its source is a
cycle in the cut. Its target coordinate cannot be hit by a
cochain already in the cut, by the minimum-gap bound. The cut is
therefore acyclic exactly when every unpaired generator is below
the cutoff and every pivot stays on one side.
[Upper-cut cancellation](../Proofs/KhovanovRationalFilteredHomology.lean)
[Cut criterion for the pivot decomposition](../Proofs/KhovanovRationalDecomposedHomology.lean)

In the positive exceptional table at rational level zero, the
quantum-zero Euler coefficient is exhausted by the free generator.
Both rational pivot pairs consequently go from quantum degree
(2) to (6). The rational upper cut is acyclic precisely at
cutoffs (1), (2), and above (6). In the rank-five width-four
setting, a scalar discrepancy is equivalent to an orientation
whose upper cut at (2) is rationally acyclic and contains the
binary canonical class.
[Exact rational cut profile](../Proofs/KhovanovRankFiveRationalCutProfile.lean)

Clearing denominators inside an acyclic rational cut gives a
nonzero integral boundary multiple of every integral cycle in
that cut. In particular, all integral cohomology in the
exceptional upper cut is torsion. The previously constructed
order-two class still distinguishes it from an acyclic integral
cut.
[Integral boundary multiples](../Proofs/KhovanovRationalFiltrationScalarComparison.lean)

Targeted Lean 4.36.0 builds and kernel replay passed, and the
audit found only permitted axioms. The small checks confirm
acyclicity at cutoff (2) and a non-boundary at cutoff (3) in
the five-generator example with coefficient (2).

## Binary upper homology and classes killed by two

In the positive exceptional table at binary level 2, the
first two least-gap pairs are \( (1,2) \) to \( (2,6) \) and
\( (0,0) \) to \( (1,6) \). The first contracts within the upper
cut at 2. The second crosses the cutoff and leaves its
target in the upper cut along with the degree-zero survivor.
The filtered braid model lifts both cycles and detects the
boundaries within the cut. This gives one binary upper homology
generator each in homological degrees zero and one.
[Binary upper basis](../Proofs/KhovanovRankFiveBinaryUpperCut.lean)

An integral upper cochain reduces to a binary boundary exactly
when it is divisible by two modulo upper integral boundaries.
For a nonzero class killed by two in degree one, the reduction
of a doubled preimage must be the unique nonzero binary upper
class in degree zero. Subtracting two such preimages gives a
binary boundary, so their two integral classes agree. The
positive discrepancy therefore has exactly one nonzero class
killed by two in degree one. The binary basis also excludes
classes killed by two outside degrees one and two.
[Integral upper-cut torsion](../Proofs/KhovanovRankFiveUpperCutTorsion.lean)

The affected modules passed targeted builds and kernel replay in
Lean 4.36.0, using only the permitted axioms. The small checks
include cancellation on the unknot and an upper-cut class of
exact order four in the five-generator example.

## Two-primary upper cohomology

A rational contraction of an acyclic upper cut gives a linear
preimage map for all cycles in that cut. Clearing its matrix
denominators yields one nonzero integer that annihilates the
entire integral upper cohomology.
[Linear preimages](../Proofs/KhovanovRationalAcyclicCut.lean)
[Uniform annihilator](../Proofs/KhovanovRationalFiltrationScalarComparison.lean)

If every integral cocycle in a homological degree reduces to a
binary boundary, every class in that degree is divisible by two.
Any even annihilator can then be halved, eventually giving an
odd annihilator. The nonzero degree-one class killed by two
precludes an odd annihilator. Hence the degree-one binary
generator lifts to an integral upper cocycle. This rules out
a nonzero class killed by two in degree two, and iteration
rules out all two-primary torsion outside degree one.
[Integral lift and degree restriction](../Proofs/KhovanovRankFiveUpperCutTorsion.lean)

The uniform annihilator bounds the powers of two needed to
kill the two-primary classes. Choose a degree-one class of
maximal such order. Uniqueness of the class killed by two
reduces the exponent of any other class after subtracting
a suitable multiple of this generator. Lean proves that every
two-primary class is a multiple of the generator and that
the coefficients giving boundaries are precisely the multiples
of its order. Thus the two-primary cohomology of the positive
exceptional upper cut is cyclic in degree one, of order
\(2^{k+1}\) for some \(k\ge0\). The value of \(k\) and the existence
of a unit-Jones braid realizing the discrepancy remain open.
[Cyclic group and its period](../Proofs/KhovanovRankFiveTwoPrimaryUpperCut.lean)

The affected modules passed targeted builds, kernel replay,
and the permitted-axiom audit in Lean 4.36.0. The small checks
instantiate the uniform annihilator on the unknot and verify
the class of order eight in the five-generator example.

## Canonical congruences and the cyclic order

A canonical cochain above a rationally excluded cutoff with
differential divisible by a positive power of two gives an
upper torsion class of that exact order. If a smaller power
were an upper boundary, subtracting an even correction would
give an integral upper cocycle with odd canonical coefficient.
In the positive exceptional cut, a highest-order generator
gives the reverse implication. Its doubled preimage has the
unique nonzero binary upper class in degree zero and so has odd
canonical coefficient. The largest modulus admitting a canonical
upper cochain is exactly the order of the cyclic two-primary
group.
[Canonical congruence profile](../Proofs/KhovanovRankFiveUpperCongruence.lean)

Full-complex saturation lifts a canonical cochain modulo a
power of two to an integral cocycle with the same lower
congruence. Its difference from its canonical multiple is
killed by an odd integer in full homology. Inverting the
resulting odd coefficient modulo the power of two shows that
one can use the fixed integral canonical vector as the right
hand side of the lower boundary equation.
[Odd boundary multiple](../Proofs/KhovanovRationalFiltrationScalarComparison.lean)
[Fixed lower congruence](../Proofs/KhovanovRankFiveUpperCongruence.lean)

The executable certificate checks an integral coefficient list
on the degree-minus-one states below the cutoff. Lean verifies
soundness and completeness for this form of boundary witness.
There is also a sound obstruction certificate using a row of
weights that annihilates the boundary columns and detects the
canonical vector. In the exceptional case, an accepted mod-four
obstruction fixes the cyclic order at two.
[Boundary and obstruction checkers](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Targeted Lean 4.36.0 builds, kernel replay, and the permitted-axiom
audit passed. A single negative stabilization exercises both
checkers modulo four. Its coefficient list [-1] certifies the
boundary at cutoff zero, and its weight list [1,0] certifies
failure at cutoff one. The unknot checks confirm both cutoff
outcomes as well.

## Computing lower congruence certificates

The Lean solver eliminates an odd pivot modulo the current power
of two. When the remaining matrix and right-hand side are even,
it halves the equations and lowers the exponent. If the matrix
is even and the right-hand side has an odd coordinate, a weight
supported on that row gives an obstruction. The proof reconstructs
either a solution of the original equations or separating weights
and verifies the result. The solver uses dense arrays and reduces
pivot updates modulo the current power of two.
[Modular elimination](../Proofs/TwoPowerCongruenceSolver.lean)

For a braid, the matrix consists of the signed integral
differential from the degree-minus-one states below the cutoff
to the degree-zero states below it. The Lean bridge proves that
the solver's output passes the corresponding independent checker.
At cutoff two in the positive exceptional case, the two-primary
order is the largest modulus for which the solver returns a
boundary. This gives a finite computation for a given braid and
exponent. The existence of an exceptional unit-Jones braid and
its order remain open.
[Computed braid certificates](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Lean 4.36.0 builds and kernel replay checked both modules. Small
examples exercise odd pivots, division by two, empty dimensions,
and both certificate outcomes. Modulo four, the solver gives
coefficients [-1] at cutoff zero and weights [2,0] at cutoff one
on the negative stabilization. On the unknot, the solver also
gives a boundary at cutoff zero and an obstruction at cutoff one.

## Exact congruence threshold

One elimination computes the greatest soluble exponent or determines
that every exponent is soluble. An odd pivot clears its column by
integer row operations. The exact algorithm divides an eliminated
row by its common content when that content is odd. Each pivot
removes a row. When all matrix entries and targets are even,
halving the data preserves solvability with the exponent shifted
by one. An odd target in an even matrix gives threshold zero.
[Exact elimination](../Proofs/TwoPowerCongruenceSolver.lean)

Lean proves that the uncapped result is equivalent to an exact
solution with a common odd denominator. For the canonical braid
matrix, this is equivalent to an integral cycle above the cutoff
with odd canonical coordinate. In particular any rationally excluded
cutoff of a knot braid has a finite threshold. In the positive
width-four discrepancy, the computed threshold is the exponent of
the cyclic two-primary upper cohomology. The independent boundary
and obstruction checkers can certify a finite output at adjacent
exponents.
[Braid threshold and order](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Lean 4.36.0 compiled and kernel-replayed both modules. The bounded
evaluator examples covered empty matrices, even obstructions,
halving, and odd pivots with and without a finite threshold. The
unknot and its negative stabilization both gave an uncapped
threshold at cutoff zero and threshold zero at cutoff one.

## Mirror interpretation of congruence failure

The lower obstruction checker gives a coordinate functional
supported strictly below the cutoff. Homological grading and
quantum filtration show that the functional annihilates every
column of the full signed differential modulo the chosen power
of two. The inverse integral trace matrix sends it to a modular
cocycle above the complementary mirror cutoff. The signed
adjunction gives the converse.
[Functional certificate](../Proofs/KhovanovLowerCongruenceCertificate.lean)
[Mirror obstruction](../Proofs/KhovanovMirrorCongruenceObstruction.lean)

The two integral canonical generators have unit trace pairing.
Full-complex saturation lifts a modular mirror cocycle to an
integral cocycle congruent to it in the full complex. The pairing
and the mirror canonical coordinate therefore have the same
divisibility by the modulus. At a finite threshold e, every
mirror cocycle modulo 2^e in the complementary filtration has
coordinate divisible by 2^e. A homological degree-zero cocycle
modulo 2^(e+1) has coordinate of exact valuation e. Its reduction
modulo two is nonzero in upper-cut homology. A binary boundary
would make the cocycle divisible by two up to an upper boundary
and contradict the divisibility at exponent e.

In the positive exceptional width-four case, this coefficient
valuation recovers the cyclic two-primary upper order from
quantum cutoff zero of the mirror. The witness is a modular
cocycle in that upper filtration. An integral cocycle with the
same support and exact valuation would require a lift inside
the upper filtration.

Targeted Lean 4.36.0 builds, kernel replay, and the permitted-axiom
audit passed. Kernel-checked examples transfer the negative
stabilization's obstruction at cutoff one to the mirror and
exclude the reflected witness at cutoff one from the soluble
test at cutoff zero. The unknot gives a modular witness with
nonzero binary upper class at cutoff zero.

## Integral lift of the mirror witness

A rational right inverse on the upper boundary space gives a
common nonzero denominator for all integral upper torsion.
If the binary upper homology vanishes in a homological degree,
every integral class in that degree is twice another class.
Dividing a class killed by a power of two in this way keeps it
two-primary. Each division removes a factor of two from the
common annihilator. The resulting odd annihilator and a power
of two together force a two-primary class to vanish.
[Common denominator](../Proofs/KhovanovRationalFiltrationScalarComparison.lean)
[Two-primary saturation in a degree](../Proofs/KhovanovRankFiveTwoPrimaryUpperCut.lean)

A homogeneous upper cocycle modulo 2^j can therefore lift inside
the upper cut if the binary upper homology vanishes one degree
higher. The transferred binary model shows this vanishing when
ordinary support in the next degree is absent from the cut.
In the mirror of the positive width-four discrepancy, ordinary
homological degree one is absent. Odd integral degree-zero
cocycles therefore realize the binary canonical level at
quantum cutoff minus two. The modular degree-zero mirror
witness at cutoff zero also lifts at that cutoff. Its integral
canonical coordinate has exact valuation e, where 2^e is the
cyclic two-primary upper order in the original orientation.
Its binary upper class is nonzero, and every integral mirror
cocycle above cutoff zero has coordinate divisible by 2^e.
[Integral mirror witness](../Proofs/KhovanovMirrorUpperIntegralLift.lean)

The affected Lean 4.36.0 modules were rebuilt and kernel-replayed.
The new declarations use only the permitted axioms. A small
kernel-checked example lifts the negative stabilization's mirror
obstruction at cutoff zero and preserves its odd coordinate.

## Localized integral homology of the mirror upper cut

Under the positive exceptional hypotheses, the primal upper
cut at quantum two is rationally acyclic. The rational adjoint
trace pairing then lets any upper mirror cycle that bounds in
the full rational complex bound within the mirror's upper cut.
The proof corrects a full primitive by a boundary using the
linear preimage map in the primal cut. For a mirror cycle with
canonical coordinate zero, this gives a rational upper
preimage at cutoff zero.

The mirror's ordinary degree table has a single basis element
above or at zero. The filtered binary model shows that the
previous integral mirror witness generates its binary upper
homology. An integral upper cycle with canonical coordinate
zero reduces to a binary boundary. Otherwise it differs from
the witness by an upper boundary and twice an integral upper
cycle. This would make the witness coordinate divisible by
2^(e+1), contradicting its exact valuation e. Thus the
zero-coordinate classes are divisible by two among themselves.
Clearing one rational preimage map gives a uniform nonzero
boundary multiplier, and repeated division by two makes the
multiplier odd.

After inverting odd integers, the mirror upper cohomology is
free of rank one in degree zero. The canonical coordinate is
injective, and its image in the localized integers is the
ideal generated by 2^e. This is the order of the cyclic
two-primary group in the original upper cut. An explicit
uniform odd denominator gives a multiple of the degree-zero
generator for each integral upper cycle.
[Localized mirror homology](../Proofs/KhovanovMirrorUpperLocalHomology.lean)

Targeted Lean 4.36.0 builds and kernel replay checked the
modified modules. The audit found only permitted axioms. The
unknot checks the complementary filtration of a rational
annihilator, and a one-crossing stabilization checks that
rational mirror boundaries have upper preimages.

## Coefficient restrictions on the exceptional order

A pair of braid-cube states has at most one enabled crossing
change between their resolutions. The local signed integral
rule at that crossing takes values in {-1, 0, 1}. The canonical
vector has the same coefficient bound because its entries are
products of local idempotent coefficients.
[Unit entries](../Proofs/KhovanovIntegralUnitEntries.lean)

For a lower matrix with c source columns and unit-bounded data,
every finite congruence exponent e satisfies e+1 <= 2^c. More
generally a magnitude bound of 2^b gives e+1 <= 2^c (b+1).
An odd pivot removes a column and raises the bit bound from b
to at most 2b+1. Halving all the data consumes one unit of the
bit bound. This is a coarse upper bound on the exponent.
[Exponent bound](../Proofs/TwoPowerCongruenceSolver.lean)

If each lower target receives a nonzero coefficient from at
most one source, a mod-four solution lifts to an exact integer
solution. The lift chooses the centered residue for each
source coordinate. Thus an exceptional order of at least four
requires a target below cutoff two with two distinct sources.
The executable row-support check certifies order two when every
target has at most one source and the exceptional hypotheses
hold.
[Order restriction](../Proofs/KhovanovLowerCongruenceCertificate.lean)

The affected Lean 4.36.0 modules were rebuilt and kernel-replayed.
The sparse check and a finite-threshold bound were exercised on
a negative stabilization. Bounded evaluator examples include
an abstract two-column unit-entry system of exponent two and
single-column systems with exponent one or an unbounded
threshold.

## Lower support components

The bipartite graph of the lower boundary matrix joins each target
row to the source columns with nonzero entries. The system modulo
2^j is soluble exactly when its restriction to each component
meeting a nonzero canonical coordinate is soluble. Components
with zero target admit the zero solution, and column coordinates
from different components can be chosen independently. The
executable component threshold takes the minimum of the finite
thresholds of the relevant blocks. The graph still uses entries
of the full lower matrix.
[Component decomposition](../Proofs/TwoPowerCongruenceComponents.lean)

With unit entries the bound on a finite exponent becomes
e+1 <= 2^d, where d is the largest number of sources among
components meeting the canonical vector. An exceptional order
of at least four requires an overlapping target connected to a
nonzero canonical coordinate. If each component meeting that
vector has at most one source, the positive exceptional order
is two.
[Braid certificates](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Targeted Lean 4.36.0 builds and kernel replay checked the changes
and their mirror dependents. The new theorems use only permitted
axioms. Bounded evaluations cover a system with two nonzero
target blocks of different thresholds, an overlap confined
to a zero-target block, empty row and column sets, and a negative
stabilization. The decomposed evaluator returned the expected
threshold one on the mixed system. The dense evaluator timed out
in a bounded check on that system, so its agreement there is
covered by the general kernel-checked equality.

## Unit leaf pruning

A column with a single nonzero entry equal to 1 or -1 lets
that variable satisfy its sole equation for any assignment to
the other variables. A zero-target row with a single such
entry forces its variable to be zero modulo the modulus. Each
rule deletes the corresponding row and column without changing
the remaining entries or target. Both equivalences hold for
arbitrary integer moduli, including modulus zero for exact
equations. After pruning a unit matrix, every source incident
to an edge has at least two incident edges, as does each
zero-target row incident to an edge.
[Pruning and residual support](../Proofs/TwoPowerCongruencePruning.lean)

The pruned evaluator preserves the original lower threshold.
In the unit-entry bound e+1 <= 2^d, d can count the largest
surviving component with a nonzero canonical coordinate. The
positive exceptional order is two if that count is at most one.
The existing dense and component evaluators remain available.
[Braid exponent bound](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Targeted Lean 4.36.0 builds and kernel replay checked the
pruning and braid results. Bounded evaluations cover a leaf
source whose equation joins two active blocks, a zero-target
leaf that removes a source, a nonunit entry that must be kept,
empty row and column sets, and a negative stabilization. In
the two leaf examples the largest active component shrank
from three or two sources to one and the threshold was one.

## Two-source components and signs into the canonical resolution

For two unit-bounded source columns, choose both residues
modulo four in `{-1,0,1,2}`. If both are small, every
congruence already holds as an integer equality. If both are
even, the target vanishes. The remaining case, after exchanging
columns and changing one sign, has residues two and one. A
singleton row fixes the second variable and the paired rows
require lifts of the first variable to two or minus two. If
both lifts are required, the system is insoluble modulo eight.
The obstruction includes a pair of rows with opposite relative
signs on the same pair of columns and a third row containing
only one of those columns. All three target coordinates are
nonzero. Thus a finite exponent above one is exactly two in a
unit system on two sources. Reindexing carries the obstruction
from an active pruned block back to original rows and columns.
[Two-source obstruction](../Proofs/TwoPowerCongruenceTwoColumns.lean)

Every target supporting the canonical vector lies in the
oriented resolution. An incoming saddle to that resolution
is a split. The two affected circles have opposite canonical
colors, so one is forced to carry X on any monomial with
nonzero canonical coefficient. This excludes the split
correction, which has both output labels equal to 1. Hence
each source has a fixed cube sign on all its nonzero entries
into canonical-supported targets. The two paired rows of the
abstract obstruction cannot have opposite relative signs in
this matrix.
[Incoming signs](../Proofs/KhovanovCanonicalIncomingSigns.lean)

A finite braid threshold is at most one if every active block
left by leaf pruning has at most two sources. In that case the
positive exceptional two-primary group has order exactly two.
Thus order at least four requires an active pruned component
with at least three source states.
[Braid order restriction](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Targeted Lean 4.36.0 builds and kernel replay checked the proof
and its mirror dependents. Bounded evaluations cover the
abstract exponent-two obstruction, its signed permutation,
and two-source systems with exponent one or an unbounded
threshold. The braid pruning checks on a negative stabilization
still pass.

## Canonical target uniqueness and the surviving overlap

Each integral source state contributes to at most one row
supported by the canonical vector. Such a target has the
oriented resolution, so the source determines the crossing.
The canonical X label on one of the two arcs forces the
other output label in the ordinary split. The saddle
preserves every passive color, so the full target is unique.
[Uniqueness of the canonical-supported target](../Proofs/KhovanovCanonicalIncomingSigns.lean)

A finite threshold leaves a nonzero target after pruning.
Solubility modulo two gives that target a surviving source.
The pruning fixed point gives the same source another
incident row, which has zero canonical coordinate by the
uniqueness theorem. That row has at least two surviving
sources. Thus a positive finite threshold forces a
zero-target overlap joined to a nonzero canonical coordinate
through a shared source.
[Surviving overlap](../Proofs/TwoPowerCongruencePruning.lean)

The executable zero-target check certifies that a binary
canonical class above a given cutoff also lies above that
cutoff rationally. In rank five within diagonal width four,
the check at quantum two in both mirror orientations
certifies filtration agreement.
[Filtration certificates](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Targeted Lean 4.36.0 builds and kernel replay checked the
modified modules and their mirror dependents. The axiom
audit found only permitted axioms. A three-row unit system
with target `(1,1,0)` gives threshold one and exhibits the
surviving overlap. The cutoff check was also exercised on
a negative stabilization and its mirror.

## Separated zero-target pair relations

A zero-target row with two unit entries relates two source
variables up to sign. Map mod-four residues zero and two to
zero, one to one, and three to minus one. This rounding
commutes with sign changes, preserves parity, and satisfies
each homogeneous equation with at most two source entries
exactly.

Suppose each component linked by zero-target equations meets
at most one nonzero row. Retain the rounded variables in the
regions touching a chosen nonzero row and set all others to
zero. This preserves the homogeneous equations and makes the
other nonzero rows vanish. The chosen row evaluates to an
odd integer because its target is odd. Rescaling and summing
these separate solutions gives an exact solution with common
odd denominator.
[Separated pair lifting](../Proofs/TwoPowerCongruenceZeroRelations.lean)

The executable check applies this criterion to the matrix
after leaf pruning. It lifts a mod-four canonical class to
the rational filtration at the same cutoff. Under the
positive rank-five width-four exceptional hypotheses, passing
the check forces the two-primary order to be two, with no
bound on the number of sources.
[Braid applications](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Targeted Lean 4.36.0 builds, kernel replay, and axiom audits
passed. A separated three-source system has a checked lift
with odd denominator three. A four-source example coupling
two nonzero targets has threshold two. A signed cycle with
inconsistent signs passes the support check and has threshold
one, illustrating the role of solvability modulo four.

## Balanced zero-target pair relations

The sign graph uses two copies of each source. A pair
relation joins equal sign copies for opposite coefficients
and opposite sign copies for equal coefficients. If no
component contains both copies of a source, ordering the
components gives a consistent choice of source signs.
[Signed relation checker](../Proofs/TwoPowerCongruenceBalancedRelations.lean)

A mod-two solution has equal parities across each unit pair.
Multiplying each parity by its chosen source sign gives an
exact solution on the homogeneous rows. The separation
argument assembles these vectors with an odd denominator
and lifts the binary canonical class to the rational
filtration. In narrow rank five within diagonal width four,
passing the balanced pair check at cutoff two in both
orientations certifies filtration agreement.
[Braid filtration certificate](../Proofs/KhovanovLowerCongruenceCertificate.lean)

The braid checker evaluates each matrix entry directly from
the saddles between the given source and target. Lean checks
this value against integral specialization on the source
basis vector. The direct evaluator completed four cutoff
checks in under two seconds in a bounded probe including
the negative trefoil, a stabilized cancellation, and the
figure-eight knot.
[Direct matrix entries](../Proofs/KhovanovIntegralUnitEntries.lean)

Targeted Lean 4.36.0 builds and kernel replay checked the
affected modules and mirror dependents. Bounded cases cover
a balanced three-source system with odd denominator three,
an inconsistent pair cycle, and a zero leaf removed by
pruning. The new theorems use only permitted axioms.

## Exact collapse of signed pair relations

After unit-leaf pruning, a zero-target equation with two
sources gives a relation between signed copies of those
sources. Pick the earlier of the two signed components in
the component order for each source and use one variable
for each selected component. The two sources of each pair
use the same reduced variable. The sign of the selected
copy determines each original source's contribution to its
reduced column.

Any modular solution has a constant signed value on each
component, so choosing the value of one source copy in each
selected component recovers the original source values
modulo the modulus. In the reverse direction, substitution
gives the aggregated row coefficients exactly. Every row
is included in the reduced matrix. In particular,
components may meet several nonzero targets, larger
zero-target rows still impose equations, and an inconsistent
sign cycle can leave an equation with coefficient two.
[Exact signed-pair reduction](../Proofs/TwoPowerCongruenceBalancedRelations.lean)

The braid evaluator uses direct signed saddle entries,
unit-leaf pruning, this collapse, and the support component
solver. Lean verifies equality with the original canonical
lower threshold.
[Braid evaluator](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Targeted Lean 4.36.0 builds, kernel replay, and permitted
axiom audits passed. The bounded matrix examples include a
balanced three-source component, an inconsistent cycle with
threshold one, and four sources coupling two nonzero rows
with threshold two. The last two examples each reduce to
one variable. A multi-braid exact-threshold probe reached
its nine-second limit.

## Order bound for one variable per active block

Suppose each support component meeting a nonzero canonical
target has at most one variable after pruning and signed pair
collapse. In a component attaining a finite positive threshold
`e`, a row with nonzero target has odd coefficient because the
system is soluble modulo two. Inverting that coefficient modulo
`2^j` shows that solvability at exponent `j` is equivalent to
divisibility of every cross difference by `2^j`. One cross
difference is therefore divisible by `2^e` and fails divisibility
by `2^(e+1)`.
[One-column obstruction](../Proofs/TwoPowerCongruenceSolver.lean)

Each surviving source contributes at most one in absolute
value to this cross difference. This uses the unit bounds
and the fact that a source meets at most one nonzero canonical
target. The signed pair class supporting the cross difference
therefore has at least `2^e` surviving source states. In the
positive width-four discrepancy, the exceptional order is two
if each active component reduces to one variable and every
class has size at most three.
[Braid order bound](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Lean 4.36.0 checked the affected modules and mirror dependents.
Kernel replay and axiom checks passed. Bounded Lean evaluations
checked class sizes two, three, and four, and the direct braid
counts on a negative stabilization. For the four-source example,
a Lean proof gives a solution modulo four and a contradiction
modulo eight. Its only reduced variable represents all four
surviving sources, attaining the bound.

## Order bound for two variables per active block

For a finite positive threshold, choose a row with nonzero
target and an odd entry. Eliminate that column and keep the
cross products with the pivot row. The remaining scalar
system gives a nonzero target entry or cross difference
divisible by the full order. The latter factors as the odd
pivot times a determinant of the original two coefficient
columns and the target column. Its divisibility therefore
passes to the determinant. The scalar argument also covers
the case where all remaining coefficients are even.
[Two-column obstruction](../Proofs/TwoPowerCongruenceSolver.lean)

A cross difference has absolute value at most the size of one
signed pair class. For the determinant, expand along the
second reduced column and consider one surviving source at
a time. Each of the three contributions is bounded by the
first class size, and at least one vanishes. If the source
meets all three rows, only one of those rows can have nonzero
canonical target, so the third cross difference is zero.
This gives twice the product of the two distinct class sizes.
Taking the largest of the single and paired bounds gives an
executable order bound for the positive width-four discrepancy.
[Braid order bound](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Targeted Lean 4.36.0 builds, kernel replay, and axiom checks
passed. Lean proofs give threshold two for both a three-source
example and a four-source example with even eliminated
coefficients. The class bound evaluates to four for the
three-source example, attaining the bound, and eight for the
four-source example. A bounded run of the existing exact
threshold evaluator timed out on the three-source example.

## Materialized threshold evaluation

The generated Lean code showed that each lookup through
`tabulate` rebuilt the array. Chaining these lookups through
successive elimination stages repeatedly evaluated entire
earlier systems. The exact solver now materializes the input,
each odd pivot step, and each halving step as arrays shared by
the coefficient and target lookups.
[Materialized system](../Proofs/TwoPowerCongruenceSolver.lean)

The signed pair evaluator also materializes the input before
pruning and the sources' signed classes before constructing
the reduced rows. The support graph and the component solver
then share the materialized reduced rows. Lean verifies the
projection equations and the original threshold specifications.
[Signed pair evaluation](../Proofs/TwoPowerCongruenceBalancedRelations.lean)

The previous three-source example returns threshold two in
the dense, pruned, and signed pair evaluators. The two
width-two examples return their Lean-proved thresholds, and
the combined audit took about 0.6 seconds with Lean 4.36.0.
The previously timed-out four-case braid probe completed in
about 1.7 seconds. It returned threshold zero for the negative
trefoil at cutoff zero, no finite threshold for the stabilized
cancellation and figure-eight at cutoff zero, and threshold
zero for the figure-eight at cutoff two. Targeted builds,
kernel replay, permitted-axiom checks, and task lint passed.

## Incidence bounds from nonzero canonical coordinates

Suppose each surviving source in an active support component
reaches at most two target states. A modular left annihilator
then satisfies at most two-term homogeneous equations. At
modulus at least four, rounding its odd residues to signed
units and its even residues to zero gives an exact integral
left annihilator. Subtracting that integral vector and
dividing by two gives a modular annihilator at the preceding
exponent. Iterating reduces the problem to mod-two
solvability and the pairings with integral annihilators whose
entries are zero or signed units.
[Incidence criterion](../Proofs/TwoPowerCongruenceZeroRelations.lean)

A finite positive threshold `e` therefore has an exact
annihilator detecting failure at exponent `e+1`. Its target
pairing is a nonzero multiple of `2^e`. Unit canonical
coordinates bound the absolute pairing by their nonzero
count in the component attaining the threshold. This bounds
the order regardless of the component's number of sources.
At most three such coordinates force order two in the
positive width-four discrepancy. A congruence lift with
modulus greater than the target count lifts rationally.
In particular, at most one nonzero canonical coordinate per
active component suffices for binary-to-rational agreement
in the narrow rank-five setting when the checks hold at
cutoff two in both orientations.
[Braid applications](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Lean proves threshold two for a six-source path with four
nonzero target rows, which attains the bound. Bounded
evaluations check that two disconnected paths have two
nonzero targets per component, and that a wider zero-target
component does not enter the incidence check. The four-case
braid probe completed. The figure-eight at cutoff two has
active column support four, so it lies outside the incidence
hypothesis there. Builds with Lean 4.36.0, kernel replay,
permitted-axiom checks, and task lint passed.

## Incidence after signed pair collapse

At starting exponent `h ≥ 1`, the reduced incidence check
permits singleton coefficients with two-adic valuation at most
`h`, and pairs of equal absolute coefficients with valuation
less than `h`. For a dual solution modulo `2^(h+1)`, the
singleton condition forces an even residue. The paired
condition gives a signed relation modulo four after cancelling
the common coefficient. The parity-preserving rounding
therefore gives an exact annihilator in both cases. The
decomposition into this integral vector and twice a modular
annihilator works down to the starting exponent.
[Checked incidence and rounding](../Proofs/TwoPowerCongruenceZeroRelations.lean)

For a finite threshold `e ≥ h`, the order is bounded by the
number of nonzero targets in an attaining reduced component.
The signed pair reduction preserves the threshold, so this
bounds the braid obstruction using the collapsed matrix.
The mod-two check admits singleton coefficients of absolute value
two, and the mod-four check admits pairs with coefficients of absolute
value two. In the positive width-four discrepancy, the
mod-four check with at most three targets in each active
component forces order two.
[Braid applications](../Proofs/KhovanovLowerCongruenceCertificate.lean)

In the checked path example, identifying two source columns
produces a doubled edge. The original columns have support
three, and the collapsed mod-four profile has four target
coordinates and threshold two. A second example with
oppositely signed doubled edges passes the column check for a
mod-four start and has threshold one. Lean proves both
thresholds from modular solutions and annihilators. The
figure-eight at cutoff two still fails the collapsed check.
Targeted Lean 4.36.0 builds, kernel replay, the incidence
audits, the permitted-axiom audit, and task lint passed.

## Signed row collapse and weighted incidence

The homogeneous transpose system imposes a signed relation
on the two rows met by each two-entry unit column. Every
modular left annihilator is congruent to a vector pulled back
from one variable per signed row class. Combining the primal
coefficients and targets with the same signs preserves the
annihilator pairing. Lean uses this pairing to prove that
the resulting system has the same threshold at every power
of two. An inconsistent signed cycle can retain a coefficient
of absolute value two after its rows are combined.
[Signed row reduction](../Proofs/TwoPowerCongruenceBalancedRelations.lean)

The combined target can have coefficients larger than one.
For the incidence bound, the sum of their absolute values
in the component attaining the threshold replaces the count
of nonzero coordinates. A congruence with modulus exceeding
the maximum such weight lifts rationally when the incidence
check passes. The braid evaluator implements the signed row
reduction after unit-leaf pruning.
[Braid evaluator and lift](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Lean proves threshold one for a unit example with an active
column of support three. The signed row reduction passes the
incidence check. The obstructing component has one nonzero
target coordinate of absolute value two, attaining the
weighted order bound. The bounded audits also cover the
signed cycle, the six-source path, and empty dimensions.
The four braid thresholds agree with the signed pair
evaluator. The figure-eight at cutoff two still fails the
incidence check after signed row collapse. Targeted Lean
4.36.0 builds, kernel replay, the axiom audit, and task lint
passed.

## Combined signed row and column reduction

The signed relation graph now uses zero-target pairs whose
coefficients have equal odd absolute values. Cancelling the
common odd coefficient modulo a power of two gives the
signed equality needed for reduction. Even pairs remain as
equations, since their common coefficient can affect the
last soluble exponent. The same rule on the transpose
governs signed row reduction.
[Odd pair reduction](../Proofs/TwoPowerCongruenceBalancedRelations.lean)

After unit-leaf pruning, one pass combines signed rows and
then uses signed relations in the resulting zero-target
equations to identify columns. Lean proves equality with the
original threshold and bounds the obstruction by the absolute
target weight when the combined incidence check passes. A
congruence lift whose modulus exceeds that weight lifts
rationally.
[Combined braid evaluator and lift](../Proofs/KhovanovLowerCongruenceCertificate.lean)

In the checked example, row reduction cancels a column with
four entries, and column reduction identifies the duplicated
edge. Each separate incidence test fails. The combined
mod-four test passes and gives target weight four. Lean
proves that the original system is soluble modulo four and
fails modulo eight, attaining the bound. Examples with a
common coefficient of three or two verify the distinction
between an odd relation and an even equation. The four braid
probes retained their exact thresholds. Targeted builds with
Lean 4.36.0, kernel replay, the axiom audit, and task lint
passed.

## Repeated sparse reduction

Signed row and column reduction can expose new unit leaves.
The saturating evaluator repeats all three reductions and
accepts a pass only when the sum of the row and column
counts decreases. Lean proves that the terminal system has
no unit leaf, no odd two-entry column, and no odd two-entry
row with zero target. The threshold is preserved and a
second saturation returns the same system.
[Termination and exactness](../Proofs/TwoPowerCongruenceSaturation.lean)

The braid evaluator applies weighted incidence to the
terminal system. When the check passes, a modular lift with
modulus larger than the largest component target weight
lifts rationally.
[Saturated braid evaluator and lift](../Proofs/KhovanovLowerCongruenceCertificate.lean)

A five-row, four-column example fails the one-pass incidence
check. After column reduction exposes an additional unit
leaf, saturation leaves a three-row, one-column system
that passes the check. The terminal target weight is two.
Lean proves solubility modulo two and failure modulo four.
The four braid probes retained their thresholds. The
figure-eight still fails the incidence check at cutoff two.
The focused Lean 4.36.0 builds, mirror-lift kernel replay,
axiom audit, and task lint passed.

## Rational lifts from the saturated system

Multiplication of the target by a nonzero integer preserves
its zero pattern. Unit-leaf pruning and signed column
identification therefore make the same choices. Signed row
combination is linear in the target. Lean proves that an
entire saturation run commutes with the multiplication.
A rational solution has a common nonzero denominator, so
saturation preserves rational solvability by applying the
exact threshold theorem to the scaled target.
[Sparse reduction and rational solvability](../Proofs/TwoPowerCongruenceSaturation.lean)

For a knot braid and any cutoff, Lean proves equivalence
between a rational canonical lift and rational solvability
of the saturated lower system. A solution with denominator
`m` lifts to an integral cycle with canonical coordinate
`m`. In the other direction, a rational canonical lift
supplies an integral boundary below the cutoff after
clearing a common denominator. A functional that kills
every column and pairs nontrivially with the target
certifies rational exclusion.
[Rational canonical lift criterion](../Proofs/KhovanovLowerCongruenceCertificate.lean)

The checked examples include `2x = 1`, which is rationally
soluble with exact congruence threshold zero, and a
contradictory pair of equations separated by an integral
functional. A two-by-two example retains an even-denominator
solution after signed row reduction. The bounded figure-eight
evaluation leaves no rows at cutoff zero. At cutoff two,
the sixth row of its eight-row terminal system has zero
coefficients and target one. The direct kernel reduction
of that concrete braid computation exceeded the audit limit.
The focused Lean 4.36.0 builds, mirror-lift kernel replay,
axiom audit, and task lint passed.

## Exact rational elimination

The solver eliminates any nonzero pivot with integer row
operations. For a pivot coefficient `p` and an entry `f`
in its column, it divides both by `gcd(p,f)` before taking
the cross difference. Each step removes a pivot row.
Back substitution returns a common nonzero denominator and
integer numerators. In the inconsistent case, pulling a
functional back through the row operations gives an integer
functional that annihilates every column and detects the
target. Lean checks the returned certificate for every
integer matrix and target, including empty dimensions.
[Exact rational solver](../Proofs/TwoPowerCongruenceSolver.lean)

Applied to the saturated lower system of a knot braid,
the solver decides the rational canonical lift at any
cutoff. Two consecutive cutoff tests certify the rational
canonical filtration level when the lower cutoff passes
and the higher cutoff fails.
[Certified cutoff and level tests](../Proofs/KhovanovLowerRationalCertificate.lean)

Lean reduces the solver to denominator two and numerator
one for `2x = 1`, and to the one-row obstruction for a
nonzero target with no columns. The bounded audit also
checks returned witnesses against their original matrices,
including cases with multiple pivots. Executable braid
checks give level zero for the unknot and figure-eight and
level minus two for the negative trefoil. At cutoff two,
the figure-eight solver returns the negative of the sixth
coordinate functional of its terminal system. The braid
values are from bounded evaluation. Direct kernel reduction
of the concrete cutoff checks exceeded the audit limit.
The focused Lean 4.36.0 builds, kernel replay, permitted-axiom
checks, and task lint passed.

## Direct replay of rational and mod-two witnesses

The lower system now selects resolutions of homological
degrees minus one and zero before enumerating their labels.
Lean proves equality with the previous filtered state lists
in the same order. The direct checker evaluates matrix
entries only at nonzero witness coordinates. It checks a
common-denominator solution or a separating functional
without running elimination or sparse reduction.
[Direct certificate checker](../Proofs/KhovanovLowerRationalCertificate.lean)

An odd denominator gives a binary canonical lift. An
integer functional that annihilates the columns modulo two
and detects the target gives a binary obstruction. At a
positive cutoff a lift certifies nontriviality, and at a
nonpositive cutoff an obstruction certifies nontriviality.
Both deductions use the proved mod-two Markov invariance.

The explicit witnesses now reduce in the kernel. Lean
proves rational canonical level zero for the unknot and
figure-eight, and level minus two for the negative trefoil.
The same negative trefoil obstruction and a positive trefoil
lift also prove that both trefoil closures are nontrivial.
Focused builds, kernel replay, the permitted-axiom audit,
and task lint passed.
[Checked braid examples](../Proofs/KhovanovLowerRationalExamples.lean)

## Fixed-degree enumeration and witness generation

Compiled evaluation now uses the existing fixed-height
resolution generator, then sorts just its output by the
binary key for the reference cube order. Lean proves that
the entire ordered list equals the reference filter. The
compiler uses that equality to replace the reference
implementation. The direct proofs still reduce against
the original state order and their integer witnesses carry
the same coordinates.
[Enumeration order and compiler equality](../Proofs/KhovanovStatesAtDegree.lean)

The solver can now return its solution or separating
functional in the original state order. Lean proves that
each returned list passes the corresponding direct checker.
This connects generation and replay without an index
translation from the saturated system.
[Witness generation and replay](../Proofs/KhovanovLowerRationalCertificate.lean)

The bounded audit compared ordered lists at seven degrees
of the figure-eight and replayed the solver outputs at two
cutoffs on it and the unknot. For two stored four-strand
unit-Jones fixtures with checked Markov reductions, both
the rational replay and the packed counterexample check
agreed with level zero. Compiled evaluation selected the
single degree-zero resolution of a positive twenty-crossing
word and found no resolutions in degree minus one of a
positive sixty-five-crossing word. The nonempty
sixty-five-crossing smoke test exceeded its time cap.
Focused builds, kernel replay, the permitted-axiom audit,
and task lint passed.

## Constant-time access to a resolution prefix

The long smoke test isolated the cost to the nested bit
functions generated by prefixing a resolution. Directly
supplying the bits made circle construction and labeling
quick on the same braid. `Fin.cases` uses induction on the
index, so compiled reads repeatedly evaluated smaller
tail indices along the prefix chain.

The fixed-height generator now uses a prefix with a checked
compiler replacement. It tests for index zero and otherwise
reads the tail once. Lean proves equality with the original
`Fin.cases` prefix, so the generated resolutions and their
reference order are preserved.
[Verified prefix](../Proofs/KhovanovStatesAtDegree.lean)

The nonempty degree-zero case on the positive two-strand
65-crossing word now returns two enhanced states. It took
about seven milliseconds in the focused compiled probe.
The direct replay accepted its solution at cutoff 64 and
its separating functional at cutoff 65. The proof of the
positive-braid level independently gives rational level 64
for that word. The short witness replays, kernel checks,
axiom audit, and task lint passed.

## Substitution at a unit row with nonzero target

A unit row with a single source forces that source to equal
the target times the unit coefficient, modulo every power
of two. Substituting that value shifts the other targets
and removes the row and source without changing the
surviving matrix entries. For a unit leaf column, those
target shifts vanish on the surviving rows. Lean proves
that repeated substitution preserves the exact threshold
and commutes with scaling the target. It therefore also
preserves rational solvability.
[Affine pruning](../Proofs/TwoPowerCongruencePruning.lean) ·
[Exactness and the incidence bound](../Proofs/TwoPowerCongruenceSaturation.lean)

Applying the weighted incidence test after these
substitutions gives a rational lift whenever a congruence
solves at a modulus larger than the maximum active target
weight. At cutoff two, passing the mod-two incidence test
with weight below two in both orientations certifies
binary and rational filtration agreement for the rank-five
unit-Jones case of diagonal width at most four and
unreduced rational rank ten.
[Braid lift and rank-five criterion](../Proofs/KhovanovLowerCongruenceCertificate.lean)

The checked four-row example has one column with every
coefficient one and target entries `1, 1, -1, -1`.
The earlier incidence test fails. Substitution leaves no
columns and target entries `0, -2, -2`. The new check
passes with maximum active weight two, and Lean proves
the exact threshold is one. With all targets one, the same
shape has a rational solution and no finite threshold.
The figure-eight probe still fails the affine incidence
test at cutoff two. Focused builds, kernel replay, the
axiom audit, and task lint passed.

## Alternating substitution and signed reduction

Substitution can turn a two-entry equation into a
zero-target signed relation. Identifying that pair can
then expose new unit rows. The new saturation alternates
these operations while the sum of the row and column
counts decreases. Lean proves that it preserves the exact
threshold and rational solvability. The terminal system
admits neither unit leaf substitution nor either signed
pair reduction.
[Alternating reduction](../Proofs/TwoPowerCongruenceSaturation.lean)

The affine incidence checker compares the first-pass and
terminal profiles. It keeps a successful first-pass check
unless the terminal check passes with a smaller absolute
target weight. Lean proves preservation of the first-pass
bound. The rank-five filtration criterion uses this
improved checker in both orientations.

In the seven-row check, substituting `x = 1` makes the
relations `y - z = 0` and `y + z = 0` available. The first
pass leaves a six-row, three-column system whose mod-two
incidence test fails. The later passes expose unit rows,
remove all columns, and leave target weight zero. Lean
also checks the original integer solution `x = u = 1`
and `y = z = 0`. In a four-row example, the new mod-four
check passes with target weight two. A related inconsistent
system retains exact threshold one.

Focused builds, kernel replay, the permitted-axiom audit,
and task lint passed. The previous braid replays and the
long positive-braid probe also passed.

## Removing common column factors

After the exact sparse reductions, divide each nonzero column by the
GCD of its entries. Lean proves that the rational column span stays
the same, and that multiplying each unknown by its column factor
carries any original modular solution to a normalized solution at the
same modulus. The largest soluble exponent can increase. If the
target is rationally excluded, the normalized exponent is finite,
and its checked incidence weight bounds the original obstruction
order. The lower congruence lift and the rank-five filtration
criterion also apply to this normalized check.
[Normalization and bound](../Proofs/TwoPowerCongruenceSaturation.lean) ·
[Rank-five criterion](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Lean checks that the original incidence test fails on `[-8]x = [2]`
at modulus two. The normalized test passes with weight zero, yielding
a rational solution. For the column `[4, 4]` and target `[4, -4]`,
normalization gives weight eight, equal to the original obstruction
order. Changing the target to `[2, -2]` raises the largest soluble
exponent from one to two under normalization. Both figure-eight
orientations still fail at cutoff two. The trefoil probes retain
weights one in the negative orientation and zero in the positive
orientation. Focused builds, kernel replay, the permitted-axiom audit,
and task lint passed.

## Removing duplicate columns

Identical columns contribute through the sum of their unknowns. A
solution for the system with one copy of each column extends by
assigning each retained unknown to one original representative and
zero to its other copies. Lean proves that this preserves all
congruence thresholds. Alternating duplicate removal with affine
saturation preserves rational solvability as well.
[Duplicate removal](../Proofs/TwoPowerCongruencePruning.lean) ·
[Exact saturation](../Proofs/TwoPowerCongruenceSaturation.lean)

The normalized incidence checker compares the profiles before and
after this pass. It preserves any successful earlier weight bound
and can stop immediately when that weight is zero. In the checked
three-row system with two identical columns of ones, the previous
incidence test fails. The new pass exposes a unit leaf. The target
`[1, 1, 1]` then gives weight zero and a rational lift, and target
`[1, 1, -1]` gives weight two and exact threshold one.

At cutoff two, the residual system in each figure-eight orientation
falls from seven columns to four. Both profiles still fail incidence.
The negative and positive trefoil probes give weights one and zero,
respectively. The focused builds, kernel replay, permitted-axiom
audit, and task lint passed.

### Grouping columns up to sign

Before deduplication, orient each nonzero column to make its first
nonzero coefficient positive. The unknown for a group is now the
signed sum of the original unknowns. Lean proves that the weighted
column map works in both directions, so all congruence thresholds
and the rational solvability test are preserved.

Equal-column reduction leaves a pair of opposite columns in each
figure-eight orientation at cutoff two. Grouping by sign exposes
additional signed relations and leaves one zero column. Both
normalized incidence probes pass at modulus two with weight one.
Evaluating explicit separating functionals on the packed input
also detects the obstruction modulo two in both orientations,
so the lift theorem’s modular hypothesis fails for these probes.

## Repeating column normalization

A signed reduction can create a column whose entries have a new
common factor. Alternate normalization and exact sparse reduction
while the combined dimensions decrease, and normalize once more at
the end. Lean proves that the result preserves rational solvability,
that every original modular solution carries over at its original
exponent, and that another exact sparse pass leaves the result fixed.
The rank-five incidence checker retains any successful earlier
weight bound when it tries the repeated pass.
[Repeated normalization and weight bound](../Proofs/TwoPowerCongruenceSaturation.lean)

In the five-row audit, each of four variables starts with two copies.
The first three rows equate the sums of consecutive pairs, and the
last two rows sum all eight unknowns. Deduplication and signed
reduction leave one column with entries `0, 0, 0, 4, 4`. The
mod-two incidence check fails at that stage. Normalizing again and
substituting a unit leaf gives weight zero when both final targets
are `2`, and Lean proves the rational lift from the mod-two solution.
The original threshold is one. With final targets `2` and `-2`,
Lean proves rational exclusion and the same original threshold.
The repeated incidence check gives weight four, which bounds the
original obstruction order of two.

Focused builds, kernel replay, the permitted-axiom audit, and task
lint passed. The previous figure-eight incidence and modular
witness checks also passed.

## Unequal coefficients in two-entry columns

Set `v = 2^e`. Use the columns `(1, -v, 0)`, `(0, v + 1, -1)`, and
`(v + 1, 0, -v)` with target `(1, 0, 0)`. Every column has two
nonzero entries and content one. The first column solves the system
at exponent `e`. The integral annihilator `(v, 1, v + 1)` pairs with
the target to give `v`, so the system is rationally insoluble and
fails at exponent `e + 1`. Lean proves these claims for every `e`.
The total target weight stays one while the obstruction order grows
as `2^e`. A weight bound for unequal pairs would need to account for
the coefficients of a separating functional.
[Verified family](../Proofs/TwoPowerCongruenceUnequalIncidence.lean)

## Contracting columns with unequal coefficients

Choose a column with one or two nonzero entries. Eliminate a pivot
row by combining it with the other affected row, when present. The
integer multipliers are the two coefficients divided by their GCD.
All other surviving equations stay as they were. Lean proves that
each contraction preserves rational solvability, carries modular
solutions forward at the same modulus, and never increases any
column's support. If every column starts with at most two nonzero
entries, the process leaves only zero-coefficient equations.

When the residual matrix is zero, every residual target is divisible
by each originally soluble modulus. For a rationally insoluble
system at least one such target is nonzero, so the maximum absolute
residual target bounds the original obstruction order. A modulus
strictly larger than this maximum therefore certifies a rational
lift. The lower congruence and rank-five filtration criteria use
this check after repeated column normalization.
[Contraction and weight bound](../Proofs/TwoPowerCongruenceSolver.lean) ·
[Rank-five criterion](../Proofs/KhovanovLowerCongruenceCertificate.lean)

For the three-row family above, Lean probes at exponents one, five,
and twelve give residual weights two, 32, and 4096. With `v = 2` and
target `(1, -2, 0)`, the earlier normalized incidence test fails and
the contraction gives residual weight zero. Lean verifies the
rational lift from a mod-two solution in that example. The cutoff-two
checks pass in both figure-eight orientations and for both trefoils.
The existing mod-two obstructions for the figure-eight still apply.
Focused builds, kernel replay, the permitted-axiom audit, and task
lint passed.

## Localizing a contraction obstruction

The rational span test decomposes over the support components that
meet the canonical target. Local denominators can be cleared with
one common nonzero multiple. The contraction checker can therefore
ignore a dense component with zero target when the full-system
check fails. In the six-row audit, a separate dense block survives
normalization. The active block passes the mod-two contraction
check, and Lean proves the rational lift for the complete system.
[Active component criterion](../Proofs/TwoPowerCongruenceSaturation.lean)

A rank-five width-four filtration discrepancy yields an orientation
with exceptional order `2^e` and an active lower-system component
whose target lies outside the rational column span. After
contracting that component, either a column has at least three
surviving entries or a nonzero residual target is divisible by
`2^e`. Each residual row is an integer linear combination of the
original block equations. In the zero-matrix case, its row weights
annihilate the block matrix and pair with the target to give that
residual. Passing the cutoff-two contraction check at modulus four
forces order two in the positive discrepancy.
[Residual row functional](../Proofs/TwoPowerCongruenceSolver.lean) ·
[Rank-five obstruction and exact order](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Focused builds, kernel replay, the permitted-axiom audit, task lint,
and the earlier sparse-reduction checks passed.

## Exact thresholds from odd column contractions

An odd pivot has an inverse modulo every power of two. A solution
of the residual equations lifts by correcting the pivot variable
with that inverse. Lean proves equivalence at each modulus and
hence equality of thresholds. The executable lower evaluator first
exhausts duplicate-column reductions, then takes odd sparse pivots
inside each active component and runs the existing exact solver on
its remaining equations.

When odd contraction clears a block's matrix and its threshold is
`e`, some residual target is divisible by `2^e` and fails the next
power of two. Its integral row functional annihilates the original
block columns and has that same target pairing. A rank-five
width-four discrepancy has an active block attaining the exact
exceptional exponent. It yields this residual witness or leaves a
nonzero column whose support has size at least three or whose
entries are all even.
[Exact residual witness](../Proofs/TwoPowerCongruenceSolver.lean) ·
[Rank-five statement](../Proofs/KhovanovLowerCongruenceCertificate.lean)

Lean checks the exact witness for the unequal three-row example at
exponent one. The evaluator gives exponent twelve on the same
family with `v = 4096`. The even singleton `2x = 1` is left in the
system and has exponent zero. At cutoff two the figure-eight and
its mirror, and the negative trefoil, give exponent zero. The
positive trefoil has unbounded threshold at that cut. Focused builds,
kernel replay, the permitted-axiom audit, and task lint passed.
