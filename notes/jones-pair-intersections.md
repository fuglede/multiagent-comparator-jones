# Repeated pairs and intersecting chords

Work on a single permutation residue from
[several repeated pieces](jones-repeated-pieces.md), so the family is
\(a_1^z\cdots a_s^z b_0\) with all \(a_i\) pure and \(b_0\) inducing
a cycle \(C\). Suppose the nonzero linking numbers of **each**
\(a_i\) have disjoint endpoints within that piece. For example each
piece could be an arbitrary conjugate of a power of a generator
square, times an arbitrary pure braid with zero pairwise linkings.
Pieces can share endpoints with one another.

**Theorem (paper proof).** Form a weighted chord diagram as follows.

* Traverse the strands in cyclic order \(C\). At each strand record
  the incident nonzero pairs in **decreasing** order of piece index.
  Each occurrence of a pair in a piece defines a separate chord
  with weight its signed linking number.
* Join two chords in a graph when their endpoints alternate in
  this cyclic list. In particular two uses of the same pair are
  joined.

If the Jones polynomial is one for infinitely many \(z\), then

1. in **each connected component** of the graph the weights sum
   to zero, and
2. if a component has no nonempty proper subset of weight sum zero,
   its graph must be complete.

The second conclusion also holds for a union of chords making up
a part of the following kind. Partition a component into nonempty
parts so that the subsets of weight sum zero are **exactly** all
unions of parts. Then every part induces a complete graph. More
generally the adjacency matrix over \(\mathbb F_2\) of every induced
subgraph meeting each part in an even number of vertices is
invertible. For instance the matrix of adjacencies between two
different parts has rank at most one.

These are obstructions using **only the permutation and linkings**.
They apply equally if the finite interpolation threshold in the
repeated pieces theorem is reached. The conclusion about complete
graphs in case 2 is sharp for the entire leading-derivative test.
When the graph is a disjoint union of complete graphs of total
weight zero each, all the leading derivatives vanish. This does
not imply Jones one.

## The Laurent polynomial on the graph

Let \(E\) be the chord set, \(l_i\ne0\) the weights, \(L=\sum l_i\),
\(A_T\) the adjacency matrix on a subset \(T\), and
\(f(T)=2^{\dim_{\mathbb F_2}\ker A_T}\), with \(f(\varnothing)=1\).
Define
\[
  \Phi(Y)=\frac{Y^L}{2^{|E|}}\sum_{T\subseteq E} f(T)
     \prod_{i\in T}(1-Y^{2l_i})\prod_{i\notin T}(1+Y^{2l_i}).       \tag{1}
\]
Then \(\Phi(e^x)=G(x)\) for the
[leading derivative formula](jones-repeated-pieces.md#the-limiting-trace-on-subsets).
Thus if every exponent works, \(\Phi=1\). If its first nonconstant
Taylor term at \(Y=1\) has order \(h\), there are at most \(h\)
unit-Jones exponents on the residue, by the nonzero degree-\(h\)
derivative polynomial in \(z\). This last assertion also holds for
any \(h>0\) with \((Y\,d/dY)^h\Phi(1)\ne0\).

To prove (1), split each \(H_i\) into the commuting contributions
of the individual pairs in the piece. For a swap \(P\) the
exponential is
\[
                e^{x l(I-P)}
                  =\tfrac12((1+Y^{2l})I+(1-Y^{2l})P).
\]
The term indexed by \(T\) uses the swaps on \(T\). The trace divided
by two is two to the number of cycles minus one. The order of the
list above ensures that the cycles are exactly those obtained by
cutting the circle at the selected endpoints and swapping the two
outgoing arcs at each selected chord. Indeed on a circuit one
applies \(C\), then the selected swaps from the last piece to the
first, then \(C\) again. At every swap the two strands are at the
same piece index, so after taking the other outgoing arc one
continues with strictly smaller indices until the next \(C\) step.
Contracting the intervening arcs leaves precisely the permutation
of the trace.

Here is a short count of these cycles. Assign a bit to each arc
between successive selected endpoints, constant along the resulting
circuits. The change across either end of chord \(i\) is the same
bit \(v_i\), since the outgoing colors are interchanged. Conversely
choose a starting bit and these changes. They give a consistent
coloring around the original circle, each change occurring twice.
The swap at \(i\) works exactly when the sum of changes **strictly
between** its two ends is zero. This sum is \((A_T v)_i\), since
chords with both ends between them contribute twice. Thus the
number of bit assignments is \(2 f(T)\). The empty set gives one
circuit as well. This proves (1).

## Two reductions

The polynomial factors over graph components, since nullities
add on block sums. Each factor is one at \(Y=1\) and has derivative
zero there. In fact in (1) only the empty set and singletons can
contribute to the first derivative, with \(f(\{i\})=2\). If the
product is one, each factor is a Laurent unit over the rationals,
hence a monomial, and the two evaluations force it to be one.

Work now in one component. The binary adjacency matrix is alternating,
hence has even rank (split off nonsingular two-dimensional planes
until the form vanishes). Consequently
\[
             f(T)\equiv(-1)^{|T|}\pmod 3,\qquad
             \Phi(Y)\equiv Y^{3L}\pmod 3 .                          \tag{2}
\]
Indeed the sum in (1) then factors, giving \(2Y^{2l_i}\) per chord.
The coefficients have only powers of two in their denominators.
Equality with one forces \(L=0\) **as an integer**, proving the
first assertion. Even without factoring, if the total \(L\ne0\),
(2) bounds the number of unit exponents by \(3^{1+v_3(L)}\).
This is the order of \(Y^{3L}-1\) at 1 in characteristic three,
so the order over the rationals can be no larger.

For the second assertion expand (1) in the other order. Its
coefficient at exponent \(L+2\sum_{i\in S}l_i\), before combining
equal exponents, is
\[
                  2^{-|E|}\sum_T f(T)(-1)^{|S\cap T|}.             \tag{3}
\]
Take the stated partition with \(p\) parts. Since \(L=0\), the
constant coefficient is the sum of (3) over all unions of parts.
Summing signs first gives
\[
       2^{p-|E|}\sum_{T:\ |T\cap B|\ {\rm even\ for\ every\ part}\ B} f(T).
\]
This is the **average** of positive integers. It can be one only
if each summand is one. Sets of two in the same part give the
required edges. Taking two vertices from each of two parts gives
a determinant equal in \(\mathbb F_2\) to \(1+\det Q\), where \(Q\)
is their two-by-two cross matrix. Thus every such minor of the
cross matrix vanishes. A single part gives assertion 2.

Conversely for a complete graph \(f(T)\) is 1 on even subsets and
2 on odd ones, by solving \((I+\mathbf1\mathbf1^t)v=0\). Hence
\[
                        \Phi(Y)=(3Y^L-Y^{3L})/2.                    \tag{4}
\]
This proves the sharpness assertion and also lets one combine any
set of pairwise adjacent vertices with identical neighbors outside
the set into a single vertex of the summed weight. For this last
claim eliminate two such vertices at a time from the binary form.
Their two-by-two block is invertible, and the two identical rows
to the other vertices make the Schur correction zero. Thus only
the parity of the number selected from the set matters, and the
even and odd products in (1) combine by the same calculation as
(4). A vertex of weight zero can be dropped.

## A fourth-order obstruction

Read the cyclic endpoint word \(A B A C B D C D\) with weights
\((1,1,-4,2)\). This can be done in a **single** pure piece on
eight strands with nonzero linkings on pairs \(13,25,47,68\)
and final permutation \((1\,2\,3\,4\,5\,6\,7\,8)\).
The intersection graph is the path \(A-B-C-D\).
The total is zero and the quadratic integer of the repeated pieces
theorem is also zero, since
\[
                 1+1+16+4+2(1-4-8)=0.
\]
There is no proper nonempty zero sum, yet the graph is incomplete.
In fact (1) gives
\[
   16\Phi(Y)=34-12(Y^4+Y^{-4})+3(Y^8+Y^{-8}).
\]
The first three derivatives in \(x\) vanish and the fourth is
1152. At most **four** exponents can give Jones one, independent
of the choice of braids realizing these linkings and permutation.

The same example uses only four strands if we take four pieces
in the order \(D,C,B,A\), on \(34,24,13,12\), respectively, with
\(C\) here a chord label. The closing permutation is \((1\,2\,3\,4)\).
The two occurrences recorded at each strand then give the same
endpoint word.

Run the [checker](../scripts/jones-pair-intersections.py) on one
diagram, or verify its fixed examples, with

```sh
python3 -S scripts/jones-pair-intersections.py 1 2 1 3 2 4 3 4 --weights 1 1 -4 2
python3 -S scripts/jones-pair-intersections.py --self-test
```

It uses binary elimination and a Walsh transform for (3), exponential
in the number of chords. The self-test independently computes small
Jones polynomials with the Temperley–Lieb state matrices and takes
finite differences of the derivatives. This includes the four-strand
realization above and a pair of examples reversing the order at a
shared endpoint. These checks are illustrations, independent of the
paper proof.
