# An affine classification in diagram genus two

**Result (paper argument and finite symbolic check).** In a knot
diagram whose Seifert surface has genus two, Jones one implies
the unknot whenever there are at most **seven** distinct nonzero
interlacement rows. More generally the only remaining projections
after the reductions below have a checkerboard graph obtained
from the four-spoke wheel or \(K_5\) minus an edge by replacing
edges with parallel bundles. For those two shapes we give **all**
Jones-one signed lengths in [44 affine families](jones-genus-two-families.txt),
allowing arbitrary integers of specified parities.

The full table contains 69 rows, including the 25 used to prove
detection for projections with a degree-two vertex. Every row has
a free parameter. In particular there are **no isolated Jones-one
points** with every label nonzero in these seven graph types.
The [branched cover argument](jones-genus-two-cover.md) proves
that all 44 remaining families consist of unknots. Together
these results give detection in canonical genus at most two.

The approach uses the [binary formula](jones-seifert-flow.md) and
the planar dual. For comparison, [Stoimenow's classification](https://arxiv.org/abs/math/0303012)
uses generators for canonical genus two. We derive the short list
of graphs needed here directly.

## The seven types

Use the [block theorem and its notation](jones-genus-two-blocks.md#what-remains-in-genus-two).
Erase zero rows and opposite-sign copies of equal rows. A rank
drop, at most six labels, or multiple cyclic blocks is already
covered. In the remaining single block let \(P\) be the simple
plane dual obtained by merging parallel edges. Its five vertices
are the faces of the Seifert graph. Each edge represents one
label. Its copies all have the same writhe and its length \(m_e\)
is their signed count. All oriented smoothings select the same
checkerboard color, since the block alone gives a planar ribbon
graph. In particular all Tait signs agree with the writhe signs
up to a simultaneous reversal.

The odd edges are a pentagon or two triangles with a common
vertex. Use vertices \(0,\ldots,4\). The columns in the table
are the following ordered lists, first the odd edges and then
the even edges chosen by the digits after the type letter.
Digits start at zero.

| Type | Odd edges | Available even edges in order |
| --- | --- | --- |
| p | 01, 12, 23, 34, 40 | 24, 30, 41, 02, 13 |
| b | 01, 02, 03, 04, 12, 34 | 13, 14, 23, 24 |

There are seven to nine edges. In type p the chords form
another five-cycle in cyclic order 0, 2, 4, 1, 3. Two
chords either share a vertex or are disjoint, and the same
dichotomy applies to the two missing chords for eight edges.
In type b the available edges form a four-cycle. A single
edge, two meeting, two disjoint and three give the four
possibilities.

Two types reduce at once to arborescent closures. For p02
the two chords meet, giving a triangulated pentagon with a
fan from one vertex. For b0 there are two triangles joined
by one additional edge between their outer vertices. In each
case remove the two degree-two vertices by series reduction
and merge the resulting parallels, leaving a triangle.

Here are details on using these reductions in the presence
of parallel copies. In the plane multigraph, consecutive
parallel edges with an empty strip between them merge as
tangles along a bigon of the medial projection. At an ear
\(u,v,w\) with \(v\) of degree two in the simple graph,
first merge copies of \(uv,vw\). They group consecutively
because deleting the two ends of either edge leaves a connected
graph in the cases above. Then combine along the degree-two
vertex by a bigon of the opposite color. This gives another
tangle from \(u\) to \(w\). The same procedure applies to
the new parallels, keeping all intermediate tangles arborescent.
For b0 the ears are at 2 and 4, and for p02 they are at 0
and 3. The [arborescent theorem](jones-arborescent-curvature.md)
finishes both.

The remaining graph types and row counts are as follows.

| Code | Shape of \(P\) | Families |
| --- | --- | ---: |
| p01 | \(K_4\) with edge 02 subdivided at 1 | 4 |
| p013 | \(K_4\) with extra path 012 | 4 |
| b01 | \(K_4\) with extra path 021 | 17 |
| p012 | Wheel, center 4 | 9 |
| b03 | Wheel, center 0 | 6 |
| p0123 | \(K_5\) missing 13 | 7 |
| b012 | \(K_5\) missing 24 | 22 |

## Reading the classification

A row gives **inverse exponents** \(n_e=-m_e\). Letters
\(a,b,\ldots,i\) denote free coordinates in positions
\(1,2,\ldots,9\) of that row. Thus the row

~~~text
p012 1 -g+1 -1 1 e 2 g -2
~~~

has \(n_{30}=g\) even, \(n_{40}=e\) odd and \(n_{12}=1-g\).
Keep all entries nonzero. Allow permutations induced by
automorphisms of the graph preserving the odd subgraph, and
allow negation of the whole row. The union of the rows under
these operations is exactly the Jones-one locus of these
diagrams. The union need not be disjoint.

## A pair of small Laurent identities

Write \(X=-t,\ Y=X+X^{-1},\ D=2-Y,\ M=\prod_e X^{m_e}\).
Let \(R_j\) be a sum over partitions of the five vertices into
\(j\) nonempty unordered parts. For each partition use the
monomial
\[
           \prod_{e\ \text{internal to a part}} X^{n_e}.
\]
Thus \(R_5=1\). With the same fixed-color argument as in
[the block calculation](jones-genus-two-blocks.md#eliminating-the-extra-length),
the state sum gives
\[
   \frac{D^2(V-1)}{(D-1)M}
     = R_2-YR_3+Y(Y+1)R_4-Y(Y+1)(Y+2)-(3-Y)M^{-1}.            \tag{1}
\]
Indeed each partition of size \(j\) contributes
\((D-1)\cdots(D-j+1)\) times its **crossing** edge product
before the division by \(M\). The partition of size one
contributes one. A cut meets evenly many odd edges. Therefore
\(R_2\) has the parity of \(M\), and the opposite parity
part of (1) is termwise divisible by \(Y\), grouping powers
of \(Y\) before expansion.

We equate this opposite part divided by \(Y\) to zero first,
then the other part. As an example, in type p write \(A_i\)
for the five odd inverse weights and \(B_i\) for the corresponding
even ones, using 1 for a missing edge. Indices run cyclically.
The first equation is
\[
 \sum_i A_i(B_i+B_{i-1}B_{i+1})+3Y
     =\prod_i A_i B_i+\sum_i A_i+Y\sum_i B_i.
\]
The two terms for \(A_i\) come from an internal disjoint
edge pair or a triangle in a three-part partition. Using
partitions in the checker handles absent edges automatically.

## Why the affine calculation is exhaustive

[Run the driver](../scripts/jones-genus-two.py) with Python 3
and a C++17 compiler.

~~~sh
python3 -S scripts/jones-genus-two.py
~~~

The [elimination code](../scripts/jones-genus-two-affine.cpp)
solves the two monomial cancellations by the following rule.
Each term has an integer coefficient and an affine exponent.
At any stage collect equal affine exponents. A term with
coefficient \(c\ne0\) must meet opposite terms of total mass
at least \(|c|\). Otherwise its coefficient cannot vanish at
the proposed lengths. If impossible, discard the branch.
Otherwise **choose just one term** and branch over one
equality to each possible opposite term. All solutions survive
in at least one branch. The code prefers a short list of
choices. Distinct affine exponents either cannot meet or
their equality eliminates one free variable. This terminates
at depth at most nine.

The following details specify all restrictions in the check.

1. For each odd length split into \(+1,-1\), or neither,
   up to the symmetries above. No size is assumed in the
   third case or on the even lengths.
2. Maintain the original coordinates and the constant one
   as rows of a matrix \(S\) of affine forms in the remaining
   coordinates with common denominator \(d>0\). To impose
   \(v=0\) on a difference of substituted numerators with
   pivot \(v_p\ne0\), replace row \(s\) by
   \[
        (|v_p|s-\operatorname{sign}(v_p)s_p v)/d
   \]
   and take denominator \(|v_p|\). The code checks every
   exact division. A constant nonzero difference cannot match.
3. Reject a fixed zero edge or a forbidden fixed unit. For
   row \(r\) of denominator \(d\) at edge \(i\), let
   \(\epsilon_j\) indicate odd coordinates. A necessary
   condition is
   \[
     r_{\rm const}+\sum_j r_j\epsilon_j-d\epsilon_i
                 \equiv 0\pmod {2\gcd(d,r_1,\ldots,r_n)}.
   \]
   This follows by writing each coordinate as its parity
   plus twice an integer. Sufficiency is unnecessary.
4. Substitution uses signed 64-bit integers. Each stored
   entry is checked to have magnitude at most \(10^5\).
   Each equation uses at most 200 terms, coefficients of
   magnitude at most 100, and exponent entries of magnitude
   at most three. Hence differences have magnitude at most
   \(6\cdot10^6\) and pivot products and differences fit
   with room to spare. All bounds are on symbolic coefficients.
5. On a zero residual for both equations return the whole
   affine space. Remove leaves contained in earlier ones
   up to symmetry by substituting their rational parameterizations.
   Relaxing the initial unit restrictions in a returned
   identity preserves the identity. The driver also checks
   each retained row independently, before the parity split,
   by evaluating the full subset formula with free parameters
   as Laurent variables. This uses a subset difference
   transform of \(D^{k-1}\), with \(k\) the number of
   components on omitted edges. Finally compare the resulting
   list with the committed table.

## Finishing the degree-two cases

For p01 and p013 the first two exponents are \(1,-1\)
throughout the table. These two edges meet at the degree-two
vertex 1. Both are actual singleton crossings, so the
opposite writhe signs give an ordinary Reidemeister II move
on the bigon. In the checkerboard graph this removes vertex
1 and identifies 0 with 2. There are now at most three
vertices, giving an arborescent diagram. Equivalently combine
the remaining parallel edges and possible loops as rational
tangles or connected summands.

For b01 either the same cancellation holds at vertex 2
(columns 2 and 5), or columns 3, 4 and 6 contain both \(+1\)
and \(-1\), by inspection of its 17 rows. In this second
case suppress the ear 021 as a tangle and join it with
the remaining parallel edges at 01 as above. We have the
tetrahedral checkerboard with one arborescent tangle and
five twist boxes. The two opposite unit edges are among
03, 04 and 34. They are adjacent on the octahedron and have
the same smoothing color. The [triangle slide](jones-six-labels.md#why-only-the-octahedron-needs-a-new-argument)
finishes this case. These alternatives are invariant under
the indicated symmetries.

Only the wheel and \(K_5\) minus one edge remain. In each
case deleting the ends of any edge leaves a connected graph.
Thus every bundle is consecutive even before any moves, and
the table specifies actual twist strings in the medial projection.
