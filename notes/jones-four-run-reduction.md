# From neighboring generator projections to chains of tangles

**Theorem (paper proof).** For a braid word, ignore signs and project
cyclically to each pair of neighboring indices \(i,i+1\). Suppose
each such projection has at most **four cyclic runs**. Suppose also
that each index occurs at most four times. Then a knot closure with
Jones polynomial one is the unknot, at arbitrary width.

In fact the multiplicity assumption can be dropped under the
[slot test](#which-words-are-covered) below. Both boundary generators
can have arbitrary multiplicity. For example, any number of pairwise
nonadjacent generators may occur three or four times with every other
generator occurring at most twice. This includes two separated tripled
generators. For two adjacent tripled generators the only projection
not covered is the six-letter cyclic alternation.

The proof uses the [chain detection theorem](jones-tangle-tree.md).
Its extra flexibility is that joining a whole rational twist box to
an existing tangle along two adjacent ends is allowed, even when the
resulting tangle is no longer rational.

## Which words are covered?

First take the [singleton and two-run splits](jones-sparse-generators.md#splitting-and-the-annular-diagram).
They preserve the hypotheses on the remaining indices, and one may
check the test separately on the resulting factors. A factor on one
or two strands is already covered. All remaining neighboring projections
now have exactly four runs. For an interior index \(i\) place its
occurrences around a circle in braid order. In each slot between
successive occurrences mark \(L\) if there is at least one \(i-1\)
there, and \(R\) if there is at least one \(i+1\). A slot may be
marked on both sides. Four runs on each interface mean **two marked
slots per side**, regardless of how many letters produce a mark.

The stronger test asks for the following at each interior index.

* If the marks occupy at most three slots, or four slots of cyclic
  order \(L,L,R,R\), there is no restriction on the multiplicity or
  signs at \(i\).
* In the remaining order \(L,R,L,R\), count the occurrences of \(i\)
  in each of the four blocks between consecutive marked slots. If
  all counts are odd, the factor cannot close to a knot. Otherwise
  this test makes no conclusion.

Indeed, in the alternating case with odd counts, start on the right
strand position in the first \(L\) slot. That track has no interruption
by the right neighbor there. The next block swaps the two positions,
putting us on the uninterrupted left track in the next \(R\) slot.
After four blocks we have traversed a separate closed component
avoiding all the interruptions. They belong to at least one other
component. In particular with at most four occurrences the alternating
case would have all four counts one, which proves that the stronger
test covers the theorem's hypotheses.

## Constructing the chain

Use the annular projection of the closed braid. A strand position
shared between two indices runs around a circle interrupted by the
crossings at those indices. Cut the four arcs where one index gives
way to the other in the cyclic projection. There is a separating
circle through those four points: run it along the common strand
position, detouring to the appropriate side of each crossing and
crossing the strand once at each change of side. These circles can
be drawn in disjoint narrow neighborhoods of the different strand
positions. Build the diagram one index at a time from the inside out.

At a given index, the already processed disk is a tangle \(L\).
Temporarily denote the unprocessed disk by \(R\). Each \(L\) mark
means that two ends go into the disk \(L\), one from the preceding
block and one from the following block. The same holds for \(R\).
On a side with no mark in a given occupied slot, the two blocks
are joined directly by one arc. Indeed all occurrences of that
neighbor within a marked slot belong to a single run in the
two-index projection, with only the first and last incident arcs
cut. The portions of a left run and a right run inside the same
slot are on different tracks, so their relative timing has no effect.

Between occupied slots collect the crossings at the current index
into two-strand twist boxes. Each is rational. Cancellation inside
a box is harmless, including a zero net exponent. No crossings have
to be moved across a mark.

We use the following elementary disk operation. If two disks are
joined by two arcs bounding an empty bigon after collapsing the
disks to vertices, combine them into one four-ended disk. With the
two incident ends consecutive on both boundaries, this is a horizontal
tangle sum up to turning the input disks and the output disk. In
particular when one disk is rational it is an allowed chain operation.
The planarity checks here are local. At every such double edge in
the following lists there are exactly two edges between the vertices,
and the rest of the graph after deleting them is connected and nonempty.
It must lie on one side of the two-edge circle. This verifies the
empty bigon condition, also at the penultimate stage when the rest
is just \(R\). Our operations never absorb the placeholder \(R\).

1. **First index.** There are just two twist boxes, joined by two
   arcs of the terminal strand position, with two arcs from each
   box to \(R\). Combine the two boxes to begin a chain.
2. **Two occupied slots.** Both have marks \(LR\). The graph is the
   cycle \(L,A,R,B\), each edge doubled, where \(A,B\) are the twist
   boxes. Combine \(L\) successively with \(A,B\).
3. **Three occupied slots.** Take cyclic order \(LR,L,R\) and boxes
   \(A,B,C\) immediately following those slots. The double edges are
   \(LA,RC\). The single edges are \(LB,LC,RA,RB,AB,BC\).
   Combine \(L\) first with \(A\). The edges to \(B\) from \(L,A\)
   now give the required pair for the next operation. After combining
   \(B\), the two edges to \(C\) from \(L,B\) give the final pair.
   In the reversed order read this construction backwards around
   the time circle, still beginning at the double edge incident to
   \(L\). This only names the boxes, and changes no crossing.
4. **Four grouped slots.** Use cyclic order \(L,L,R,R\) with boxes
   \(A,B,C,D\) following them. There are double edges \(LA,RC\),
   the four single edges \(LB,LD,RB,RD\), and the single cycle
   \(A,B,C,D\). Combine \(L\) with \(A\), then with \(B\) and \(D\),
   each of which has two incident arcs to the combined disk. Finally
   combine \(C\) along the arcs from \(B,D\).
5. **Last index.** Its two twist boxes have two arcs between them and
   two arcs each to \(L\). Add the first box to \(L\) and close by
   the remaining rational box.

Every step adds a rational tangle to the current disk or closes it.
The chain theorem and connected-sum reduction give the conclusion.
As in [the challenge statement](../Statement.lean), we use
[Markov's theorem](https://arxiv.org/abs/math/0202186) to translate
isotopy of the oriented closure to the stated equivalence.

## What remains

In a crossing-minimal braid counterexample, after the two splitting
obstructions there must therefore be at least one of the following.

* A neighboring pair with at least six cyclic runs.
* An interior generator of multiplicity at least five with four
  alternating occupied slots and at least one even intervening
  block, assuming all neighboring projections have four runs.

The alternating four-slot graph has six vertices with no double
edge to begin the construction. Six runs at an interface require
a cut meeting six arcs, which lies outside the two-dimensional
bracket calculation. These are limitations of this proof.
