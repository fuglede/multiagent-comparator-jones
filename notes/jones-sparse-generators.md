# Jones detection with few occurrences of each braid generator

The [four-run argument](jones-four-run-reduction.md) now extends
this to multiple exceptional indices. It uses a bracket bound
for chains of rational tangle additions.

**Theorem (paper proof).** Suppose a braid closes to a knot with Jones
polynomial one. Count occurrences of each generator, ignoring signs. In
each of the following cases the closure is the unknot, with no bound on
the number of strands.

1. Every generator occurs at most twice.
2. All but one occur at most twice, and the exception occurs at most
   four times.
3. All but one occur at most twice, and the exception is the first
   or last generator. Its multiplicity is arbitrary.

These tests can be applied **separately after splitting into factors**
as below. The proof gives a somewhat more general criterion with an
arbitrary exceptional generator. It uses only the positions of its two
neighbors and the signed sums of the intervening twist blocks.

In particular, for a counterexample of minimum crossing number among
braid representatives of all counterexamples, either at least two
indices occur three or more times, or a single interior index occurs
at least five times. In the latter case there are extra restrictions
[on its four neighboring occurrences](#the-interior-index).

The argument converts the braid diagram to a connected sum of rational
or Montesinos knots. We use [Stoimenow, Theorem 4.1 and §4.2,
Corollary 4.1](https://arxiv.org/pdf/math/0606255#page=16) for Jones
detection of nontrivial Montesinos knots. For the rational case there
is also a short determinant test. The [Lean result below](#an-exact-integer-test-for-two-passes)
proves both directions of the coefficient test directly on the two-pass
words, without topology. The passage from diagrams to Markov equivalence
in this note uses [Markov's theorem](https://arxiv.org/abs/math/0202186)
as in [the statement](../Statement.lean).

## Splitting and the annular diagram

An unused index separates nonempty sets of strands, contradicting
knothood. With just one strand the claim is immediate. At a singleton
index, split off the two interval factors by the
[singleton cut](jones-singleton-cut-product.md). Also split between
indices \(i,i+1\) if their cyclic projection has just two runs, i.e.
all occurrences of \(i\) together and all occurrences of \(i+1\)
together. Indeed we can cut the cyclic word so that every \(i\)
precedes every \(i+1\), then commute the lower interval to the front.
The two subbraids share one strand. This is the
[overlap reduction](jones-doubled-overlap-obstruction.md), which
works here with arbitrary multiplicities.

In either split the closure is a connected sum, and knothood and
unit Jones pass to both factors. For the latter, the Laurent product
is one, hence both factors are monomials, and value and first derivative
at one fix them. The repository gives the [factor argument](jones-singleton-cut-unit-factors.md)
and [Markov recombination](jones-singleton-cut-markov.md).
Each factor is smaller, and its generator counts are inherited.
This proves the assertion about minimal counterexamples as well, once
the unsplit case is proved.

Draw an unsplit factor on an annulus in the projection sphere. Braid
time runs around the annulus. Each strand position is a circle, interrupted
at each crossing incident with that position. At every such interruption
there is an incoming and an outgoing arc. We call an index occurring
twice a doubled index. Two adjacent doubled indices must alternate in
their cyclic projection by the splitting rule.

**Rational tangle observation.** A nonempty terminal interval of doubled
indices, all consecutive pairs alternating, is a rational tangle at its
interface with the rest of the diagram, provided both occurrences at
the interface are separated on both sides by the next index. Cut the
four arcs immediately before and after the two interruptions it makes
on the shared strand position. All more peripheral strand positions
on its side belong to the tangle.

To check the observation, start at the outer end of this interval.
The two crossings there are joined by the two arcs of the terminal
strand position. They form a rational tangle, obtained by attaching
one crossing to another along two adjacent ends. At each subsequent
doubled index, alternation on the common circle gives four connecting
arcs, one from each old interruption to each new one. The two new
crossings each twist a disjoint adjacent pair of the four ends.
This preserves rationality for *every* choice of signs. Adjacency can
also be seen by thickening the old part to a disk. Its four free ends
come out in the circular order of the four cuts, and the next two
crossings occupy the two intervening gaps. This is precisely generation
of rational tangles by boundary twists, allowing the disk to be turned
over or rotated.

If all indices are doubled, apply this construction through the last
index. Closing the remaining two pairs by the last strand position gives
a rational link. Equivalently, in this case start with the two arcs
at the first end, add the two twists at each index, and cap at the
other end. This also covers a single doubled index.

## One exceptional index

Place the two strand positions of this index in the middle of the
annulus. Think of them as two vertical tracks with time cyclic from
top to bottom. If present, the two terminal intervals are rational
tangles \(L,R\) by the observation. Each tangle interrupts its own
track in exactly two slots between successive exceptional crossings.
The slots on the same side are distinct since otherwise we could
split at the interface. An occupied slot thus has type \(L,R\) or
\(LR\), the last meaning that both tracks are interrupted. The two
interruptions in an \(LR\) slot may be at different heights. There
is no exceptional crossing between them and their order is immaterial.

Between successive occupied slots collect the exceptional crossings
into one two-strand twist box. Its signed exponent is the sum of those
signs. This regrouping is local to the two tracks. It does not move a
crossing past an interruption. Every twist box is rational, including
an exponent-zero box with straight arcs. A box of exponent \(\pm1\)
can be treated as a single crossing.

The following rules keep track of the **four ends** of each box,
independently of its internal connectivity.

* At an occupied slot, an interrupted track joins each of the two
  neighboring boxes to the indicated side tangle by one arc each.
  An uninterrupted track joins the two boxes directly by one arc.
* A single crossing joined to a rational tangle by two adjacent arcs
  can be absorbed as a boundary twist. The result is rational.
  There is no such rule here for two general rational tangles.
* A cycle of rational tangles with two parallel arcs between each
  consecutive pair is a Montesinos diagram. Draw the cycle as a
  circle, with tangles turned to put their two pairs on opposite
  sides. This is the numerator closure of their horizontal sum.
  An infinity tangle in this description separates the remaining
  boxes into connected summands given by denominator closures of
  individual rational tangles. Treat those by the rational case.

In the diagrams below double edges bound empty bigons. For an explicit
planarity check, collapse each tangle disk to a vertex. In each double
edge used for absorption the remaining graph after deleting the two
vertices is connected and nonempty. The graph has no loops or further
edges between the two vertices. Thus all the remaining graph lies on
one side of the two-edge circle. The same check applies to each double
edge on a final cycle of length at least three. In particular these
reductions do not require a tangle mutation.

If neither side is present we have a two-strand torus link. If only
\(L\) is present, there are two twist boxes. There are two arcs from
each box to \(L\) and two between the boxes on the uninterrupted track.
This is the three-vertex cycle, proving the arbitrary boundary case.
The other side works identically.

### The interior index

Both sides are present. There are at most four occupied slots.
The following list gives sufficient tests even for an index with more
than four crossings. Names in a cycle below denote boxes or tangles,
with **two** arcs on each edge of the cycle.

* **Two slots.** They are both \(LR\). For twist boxes \(A,B\)
  we have the cycle \(L,A,R,B\). Both exponents are arbitrary.
* **Three slots.** Up to interchanging sides they occur in cyclic
  order \(LR,L,R\). Name the boxes following the slots \(A,B,C\)
  respectively. It suffices that at least two boxes be single
  crossings after cancellation. There are double edges \(LA,RC\),
  and single edges \(LB,LC,RA,RB,AB,BC\). If \(A,C\) are single
  crossings, absorb them into \(L,R\), respectively. The result
  is a triangle with \(B\). If \(B,C\) are single crossings, first
  absorb \(C\) into \(R\), then \(B\) into this enlarged tangle via
  the two edges formerly \(BR,BC\). This leaves a triangle with
  \(L,A\). Reflecting the latter argument covers \(A,B\).
* **Four slots, grouped.** Write their order as \(L,L,R,R\), with
  boxes \(A,B,C,D\) following them. It suffices that \(A,C\) are
  single crossings. Absorb \(A\) into \(L\) and \(C\) into \(R\).
  The remaining cycle is the enlarged \(L\), then \(B\), the
  enlarged \(R\), and \(D\). Another sufficient condition is that
  \(B,D\) and at least one of \(A,C\) are single crossings. For
  instance absorb \(C\) into \(R\). Now \(B,D\) each have two arcs
  to that tangle. Absorb both, leaving a triangle with \(L,A\).
* **Four slots, alternating.** If the order is \(L,R,L,R\) and all
  four twist exponents are odd, the diagram is **not a knot**.
  Start on the uninterrupted right track in the first slot. The
  next box exchanges the two positions, so one arrives on the
  uninterrupted left track in the next slot. Continue through all
  four boxes to obtain a whole component missing both side tangles.
  The interrupted arcs belong to at least one other component.

Every twist box contains at least one original crossing. For at most
four exceptional crossings the three-slot case thus has at least two
single crossings, and the four-slot case has four single crossings.
This exhausts the promised cases. The alternating four-slot argument
is important because its six-vertex graph has no double edge to start
an absorption.

## An exact integer test for two passes

Write a braid on \(n+1\) strands as two increasing passes, with signs
\(f_i,g_i\in\{1,-1\}\) at index \(i\). Define
\[
 D_{-1}=0,\qquad D_0=1,\qquad
 D_i=(f_i+g_i)D_{i-1}-D_{i-2}\quad(1\le i\le n).
\]
**Lean theorem.** Jones polynomial one is equivalent to \(|D_n|=1\).
See [TwoPassContinuant](../Proofs/TwoPassContinuant.lean),
`Jones.TwoPassTrace.unit_iff_continuant`. This equivalence has no
knot assumption. For a knot, the paper argument above also identifies
these cases with unknot closures.

On paper the same recurrence works for any unsplit doubled factor,
using the sum of the two signs at each index. Indeed
[interleaved_two_passes](../Proofs/DoubledPasses.lean) gives two
passes in a common order. Orient the path of generator indices by
that order, earlier to later. If some edge points left, take the
right endpoint of the **rightmost** such edge. It is a source.
In both passes its crossing commutes to the front. Cycling the very
first crossing to the end now moves the source to the back of both
passes, exchanging its two signs. This turns the offending edge
rightward and at most creates a leftward edge one place farther
right. The sum of \(n-i\) over leftward edges \((i,i+1)\), with
one-based indexing, strictly decreases. At zero the order is
increasing, with every pair sum preserved.

Here is the algebra behind the equivalence. Write \(F\) for the full
bracket and \(G\) for the trimmed bracket times the previous inner
factor, as in the [two-pass recurrence](jones-two-pass-exact-trace.md).
At width one start with \((1,\delta)\), where
\(\delta=-A^2-A^{-2}\). A mixed pair exchanges the two values.
A pair of equal signs \(s\) acts by
\[
 (F,G)\longmapsto ((1-A^{4s})F + A^{-2s}G,\ A^{6s}F).
\]
This follows from the smoothing weights and is checked in
`pair_step`. Work modulo \(A^4+1\). Inductively the two entries
are \(A^k D_i,A^{k-2}D_{i-1}\), where \(k\) starts at zero and
is incremented by \(0,-4,2\) for positive, negative, mixed pairs
respectively. The proof tests this congruence with all translates
of the sign function which takes value one on residues 0 through
3 modulo eight and minus one on the rest. The bracket of a unit
Jones word is a signed monomial, so these tests give
\(|D_n|=1\).

For the converse, divide **both** bracket entries by \(A^{3w}\),
where \(w\) is the writhe so far, always even. Track simultaneously
the integer pair \((x,y)=(D_i,D_{i-1})\) and the normalized bracket
pair \((p,q)\). A mixed step is
\[
 (x,y)\mapsto(-y,x),\qquad (p,q)\mapsto(q,p).
\]
For an equal pair, follow this step by
\[
 (x,y)\mapsto(x+2sy,y),\qquad
 (p,q)\mapsto(U_s(p,q),q),\qquad
 U_s(p,q)=A^{-8s}p+A^{-6s}(1-A^{4s})q.
\]
The two rational shears are inverses and fix \((1,\delta)\).

The Lean proof constructs the orbit using rotations and only those
shears for which the new absolute first coordinate strictly exceeds
**both** old absolute coordinates. This restricted orbit is already
closed under all shears. Indeed the starting pair is fixed. A rotation
exchanges horizontal and vertical shears with sign reversed. After
an increasing horizontal shear the inverse undoes it, repeating the
same shear grows again, and either vertical shear grows because
the first coordinate now dominates. The vertical rational maps use
the opposite sign, as required by the rotation. These assertions are
proved together in `shears`.

In this orbit any integer coordinate of absolute value one has
corresponding rational coordinate exactly one. This holds initially,
rotation preserves it, and an increasing shear cannot create an
absolute one. Thus \(|D_n|=1\) forces the normalized first entry
to be one at every nonzero rational parameter. Laurent separation
finishes the proof.

For identical passes the two terms in each diagonal sum have the
same sign. The reverse triangle inequality gives
\(|D_i|\ge 2|D_{i-1}|-|D_{i-2}|\), so the absolute value grows
by at least one per step. The Lean results `identical_growth` and
`unit_has_mixed` give \(|D_n|\ge n+1\) in that case and require a
pair of opposite signs in every nonempty unit example.

For example, the [seven-strand profile](jones-seven-strand-markov-certificate.md)
has diagonal \((2,-2,2,0,-2,2)\), so the successive determinants
starting at \(D_0\) are \(1,2,-5,-12,5,2,-1\). The recurrence
covers all widths and arbitrary signs without separate profile checks.
The theorem concerns Jones coefficients. The topological part of
this note has not been formalized in Lean.
