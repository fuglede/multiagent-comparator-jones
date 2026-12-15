# An all-terminal reliability obstruction to constant Jones lines

**Theorem (paper).** Consider antiparallel full twists at the
crossings of a knot diagram. Vary the signed totals on its
distinct nonzero binary labels along an integer affine line,
using the [Seifert graph convention](jones-seifert-flow.md).
If the moving labels span all \(2g>0\) dimensions, **no fixed
Jones polynomial occurs infinitely often** in either case below.

1. The diagram is a closed braid in its usual annular projection,
   with any word on any number of strands.
2. The diagram has Seifert genus at most two, with no restriction
   on projection.

The added twists need not themselves be braid crossings.
This excludes the [spanning-line construction of
counterexamples](jones-parallel-circles.md) in both cases.
It places no such restriction on isolated solutions or on
arbitrary lines with fixed labels cutting out a nonzero cycle
space. For the latter we give a conditional version using
a smoothing. For braid diagrams [one dimension short](jones-braid-defect-one.md),
a further coefficient forces a pair of opposite rates with
identical polynomial columns when the genus is at least two.
If the opposite state has one circle, the [two-part
factorization](jones-near-dimension.md#the-opposite-smoothing)
extends the exclusion of spanning lines through genus four.
In several parameters the [cycle space theorem](jones-cycle-directions.md)
excludes all spanning families whose rates are independent
outside every spanning tree of the moving graph.
The [hyperplane extension](jones-cycle-hyperplane.md)
also applies whenever the possible vectors of rate parities
miss at most one dimension of the cycle space.

## The graph of active labels

The Seifert graph is planar as an abstract graph. Join the
smoothed arcs at each former crossing by a small edge, contract
each of the disjoint Seifert circles in the plane graph and
remove the leftover circle loops. Take a plane dual. Its
binary cut space is the cycle space \(H\) of the Seifert
graph. Thus the binary crossing labels are the columns of a
reduced incidence matrix of the dual in suitable coordinates.
Zero labels are loops and equal nonzero labels are parallel
edges. Keep one edge per distinct moving label, giving a
**simple** graph \(P\), possibly disconnected. Write \(d>0\)
for its binary incidence rank and \(a_e\ne0\) for the rates,
so the signed totals change by \(2s a_e\).

For a connected graph write
\[
  R_P(y)=\sum_{S\subseteq E:\,(V,S)\ {\rm connected}}
                  \prod_{e\in S}(1-y^{a_e})
                  \prod_{e\notin S} y^{a_e}.
\]
For a disconnected graph take the product on its components.
Thus the sum is over sets spanning the column space, and an
isolated vertex contributes one. This is the all-terminal
reliability expression with formal edge failure weights
\(y^{a_e}\), which may have negative exponents.

Let \(B\) be any basis of the moving labels and \(K_B\) the
oriented smoothing of one actual crossing per basis label.
If a fixed Jones polynomial occurs infinitely often then
\[
                       R_P(y)\,\det K_B=0.                       \tag{1}
\]
Indeed use the [odd-rate coefficient calculation](jones-odd-rates.md#the-leading-coefficient)
with \(y\) indeterminate. Now omitted **fixed** labels cost
at least one order in \(X-1\). Order \(2g-d\) requires the
omitted moving labels to span all \(d\) dimensions. Exactly
as there, the coefficient factors into the sum over their
spanning sets, now \(R_P(y)\), and a constant of modulus
\(\det K_B\). Independence of \(y\) forces the coefficient
to vanish, by setting \(y=1\). If \(d=2g\) the determinant
factor is one.

We prove \(R_P\ne0\) for two large classes. The argument
also gives the determinant obstruction (1) without requiring
full rank. This is useful even if all the rates have
different powers of two dividing them.

## Series and parallel operations

Suppose \(P\) is built from edges by series and parallel
connections and by joining graphs at one vertex. The last
operation simply multiplies the expressions, so work in one
two-terminal network at a time. This uses the reduction
identities of [Royle and Sokal, §3](https://arxiv.org/pdf/math/0301199#page=8)
on the unit circle. The general multivariate Brown–Colbourn
nonvanishing statement fails beyond series-parallel graphs.
Our second argument below uses the special one-variable form.

Choose \(y\) of modulus one with all \(y^{a_e}\ne1\).
Factor out \(\prod y^{a_e}\) and give a present edge weight
\(v_e=y^{-a_e}-1\), an absent edge weight 1. For a network,
sum the weights of spanning subgraphs with the two terminals
connected and no other components to get \(C\). Sum those
with two components separating the terminals to get \(F\).
Put \(z=1+C/F\). A single edge has \(F=1\) and
\(z=y^{-a_e}\). Gluing gives
\[
\begin{array}{c|c|c}
  & F & z\\ \hline
 \text{parallel}&F_1F_2&z_1z_2\\
 \text{series}&F_1F_2(z_1+z_2-2)&
                         (z_1 z_2-1)/(z_1+z_2-2).
\end{array}
\]
For example, the series gluing can separate the terminals
in exactly one child, while both children must connect to
give \(C\).

Throughout, \(F\ne0\), \(|z|\le1\) and \(z\ne1\).
In series the denominator is nonzero by real parts, and the
result has modulus strictly less than one. Indeed
\(\operatorname{Re}(1/(z_j-1))\le-1/2\) by the unit disk
condition. These reciprocals add under series connection,
giving a strict inequality for the output. In parallel,
the result stays strictly inside if either child is strictly
inside. Otherwise both children must be single edges, which
would be parallel edges in the original simple graph. This
proves \(C\ne0\) and hence \(R_P(y)\ne0\).

For a braid diagram there is also a direct proof. Its Seifert
graph consists of a path with a bundle of \(k_i\) edges
at index \(i\). Binary cycles are independent even subsets
of each bundle. A singleton index is irrelevant, two crossings
give a single label, and for \(k_i\ge3\) the \(k_i\) columns
have only the one dependence that their sum is zero.
A proper subset of these columns gives just the product of
the corresponding \(1-y^{a_e}\) in the spanning sum. A whole
bundle of size \(k_i\ge3\) gives that product times
\[
                  1+\sum_{e}\frac{y^{a_e}}{1-y^{a_e}} .
\]
This last rational function and its value at \(y^{-1}\)
sum to \(2-k_i\ne0\). Multiplying over all indices proves
the first case, also giving (1) for any smaller active set.

## Nonvanishing through rank four

We show that \(R_P\ne0\) on **every simple connected graph
with at most five vertices**, for arbitrary nonzero integral
edge rates. A connected component of a graph of rank at most
four has at most five vertices, so this suffices.

Write \(m=\sum_e a_e\). For any partition \(\pi\) of the
vertices into blocks that induce connected subgraphs let
\(w(\pi)\) be the total weight of edges internal to the blocks.
Contract the blocks, discarding loops, to form \(P/\pi\).
Write \(\mu(Q)\) for the coefficient of \(q\) in the chromatic
polynomial of a connected graph \(Q\). Then
\[
                 R_P(y)=\sum_{\pi}\mu(P/\pi)y^{m-w(\pi)}.         \tag{2}
\]
Indeed expand the defining products. For the edges absent
from a monomial (before substituting powers), say \(A\),
the coefficient is the alternating sum over additional
edges that connect the components of \((V,A)\). Any further
internal edge cancels this sum by toggling. Thus \(A\) contains
all the edges internal to a connected partition, and the
remaining sum is the chromatic coefficient by inclusion-exclusion.
For a connected graph on \(k\) vertices this coefficient has
sign \((-1)^{k-1}\), by deletion-contraction starting with
trees and ignoring repeated edges.

Compare the coefficient of \(y^m\) in (2). The discrete
partition contributes \(\mu(P)\). **No partition obtained
by a single merge contributes**, since it would require an
edge of zero weight. For \(K_4\), the only possible cancellation
of the discrete contribution \(-6\) is the one-block term of
size 1. On five vertices, only connected bipartitions can
oppose the positive discrete contribution, each with coefficient
\(-1\), and only when its internal weight vanishes.

Here are all the cases beyond series and parallel operations.
For a leaf factor off its edge. At a degree-two vertex suppress
it and combine parallel edges in the resulting graph. These
operations reverse the constructions in the previous section.
On at most four vertices only \(K_4\) can be left with minimum
degree three. Thus on five vertices we need only consider a
graph with minimum degree three, one with a \(K_4\) and a leaf,
or the two ways of undoing a suppression on \(K_4\). The leaf
case already follows by multiplication.

* With minimum degree three, the missing edges are a matching
  of size \(j=0,1,2\) in \(K_5\). The discrete coefficients
  are \(24,18,14\), respectively. Indeed a proper coloring
  can identify any subset of the \(j\) missing pairs, with
  all remaining colors distinct. There are at most \(15-j\)
  connected bipartitions since a missing pair cannot form a
  block. In each case the discrete coefficient dominates.
* Add a degree-two vertex adjacent to \(a,b\) of \(K_4\),
  retaining the edge \(ab\). The chromatic polynomial is
  \((q-2)\chi_{K_4}(q)\), giving coefficient 12. There are
  five singleton bipartitions and seven connected pair
  bipartitions (the pair \(ab\) has disconnected complement).
  Cancellation would require every one of these internal
  sums to vanish. The singleton sums add to \(3m\), forcing
  \(m=0\) and every weighted degree zero. Each connected
  pair sum then equals twice its edge weight, impossible.
* Subdivide \(ab\) of \(K_4\) by a vertex \(x\), deleting
  the original edge. Distinguishing whether \(a,b\) have
  the same color gives
  \[
                 \chi_P=(q-2)\chi_{K_4}+(q-1)\chi_{K_3},
  \]
  with coefficient 10. All five singletons and all seven
  edges give connected bipartitions. We check the extra
  room for cancellation below.

For the subdivision put \(q_i=m-s_i\) for each vertex of
weighted degree \(s_i\), and \(r_{ij}=m-s_i-s_j+2a_{ij}\)
for each edge. These are precisely the twelve internal sums.
If the coefficient of \(y^m\) were zero, at most **two**
of them could be nonzero. We have
\[
    \sum_i q_i=3m,\qquad
    (\deg i-2)(m-q_i)=\sum_{j\sim i}(q_j-r_{ij}).                \tag{3}
\]
The second equation follows by summing
\(2a_{ij}=m-q_i-q_j+r_{ij}\).

If \(m=0\), the one-block term also contributes \(+1\), so
at most one sum could be nonzero. The first equation makes
all \(q_i=0\), and then every \(r_{ij}=2a_{ij}\ne0\).

If \(m\ne0\), write \(c,d\) for the other two original
vertices. Subtract (3) at \(c,d\), use it at \(x\), then
sum it at \(a,b\) to obtain
\[
 t=r_{ac}+r_{bc}=r_{ad}+r_{bd},\quad
 q_a+q_b=r_{ax}+r_{bx}=2m-t,\quad q_c+q_d+q_x=m+t .
\]
If \(t\ne0\) each of the first two pairs has a nonzero
entry, and at least one singleton sum is nonzero. If \(t=0\)
the last three sums \(q_a+q_b,r_{ax}+r_{bx},q_c+q_d+q_x\)
are nonzero on disjoint groups. Both alternatives contradict
the allowance of only two. This finishes the proof.

[Lean](../Proofs/JonesReliability.lean) checks this last
contradiction for arbitrary integers, and the cleared algebra
of the reciprocal and series formulas. The graph reduction
and chromatic coefficients are on paper.

## What remains

In any spanning line still capable of a constant polynomial,
the active graph must have a component of rank at least five
outside the series-parallel class. In particular \(g\ge3\).
The [expansion at the sign character](jones-odd-components.md)
and the [three-component proof](jones-three-odd-components.md)
further force at least four components on the odd rates after
dividing out the gcd.
The [tree formula](jones-odd-tree.md) excludes arbitrarily
many odd components when their adjacency graph is a tree
and for each zero-total pair at most two vertices on
each side have nonzero sums toward the other side.
The [cactus extension](jones-odd-cactus.md) allows cycles
meeting at vertices under a square condition on their edges.
The [network formula](jones-odd-networks.md) allows arbitrary
overlaps for two-terminal attachments with one signed tree
test on the first-order weights.
For a nonspanning line the same conclusion applies if the
basis smoothing has nonzero determinant. The obstruction
uses the coefficient at the determinant evaluation and so
does not by itself decide the full line identity or the
Jones polynomial at an isolated parameter.
