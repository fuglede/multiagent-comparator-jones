# Expanding a Jones twist obstruction at the sign character

Take a line of antiparallel full twists in an arbitrary knot
diagram of positive diagram genus \(g\). Use one signed total
\(m_i^0+2s a_i\) per distinct nonzero
[binary label](jones-seifert-flow.md). Suppose the moving
labels span the full \(2g\) dimensions. Divide the rates by
their common gcd before taking parities.

**Theorem (paper).** No fixed Jones polynomial occurs at
infinitely many parameters if the odd rates span at least
\(2g-1\) dimensions. If their rank is \(2g-2\), the same
conclusion holds unless **all three sums of rates between
odd components are zero**.

This applies at arbitrary rank, including when both signs
occur and the first spanning tree test vanishes. It strengthens
the [odd-rate obstruction](jones-odd-rates.md) for spanning
lines. It does not exclude isolated Jones-one knots.

## The graph calculation

Use the [reliability reduction](jones-reliability.md#the-graph-of-active-labels).
The moving labels are the edges of a connected simple graph
\(P\) on \(2g+1\) vertices. Write \(O\) for the spanning
subgraph of odd-rate edges. Its number of components, counting
isolated vertices, is \(2g+1-\operatorname{rank} O\).
For two components sum the signed rates of all edges between
them, with missing edges contributing zero.

It suffices to show that the all-terminal reliability polynomial
\(R_P(y)\) of the reduction is nonzero. We prove this purely
graphical assertion for any connected simple graph in the
stated cases, including nonplanar graphs and graphs of odd
rank. Dividing rates by a gcd preserves nonvanishing by
injectivity of power substitution. The proof also gives
the [basis smoothing test](jones-reliability.md#the-graph-of-active-labels)
for moving sets of smaller rank whenever the connected factors
pass the graph test.

Set \(y=-e^{-h}\) and divide \(R_P(y)\) by the unit
\(y^{\sum a_e}\). The result is the connected sum of weights
\[
  C_P(h)=\sum_{S\ {\rm spanning,\ connected}}
              \prod_{e\in S}\big((-1)^{a_e}e^{h a_e}-1\big).
\]
Work over rational formal power series. For any nonempty
induced graph on a vertex set \(U\), its connected sum at
zero is
\[
 C_U(0)=(-2)^{|U|-1}c_U,\qquad
 c_U>0\ \text{if }O[U]\text{ is connected},\quad
 c_U=0\ \text{otherwise}.                                      \tag{1}
\]
Indeed only odd edges survive. Apply the
[binary positivity lemma](jones-odd-rates.md#a-positive-integer-for-a-binary-configuration)
to their distinct incidence columns. A singleton has \(c_U=1\).

We use a partition identity repeatedly. Divide the vertices
into sides with only even rates across sides. First choose
internal edges separately on each side. Group by their exact
component partitions. Each part \(U\) contributes \(C_U(h)\).
On the parts take the connected sum \(K\) of the cross edges
alone. Its edge between two parts on different sides has
weight
\[
             e^{h m}-1,\qquad m=\sum_{\rm between\ parts} a_e .
\]
This follows by summing over nonempty subsets of the parallel
edges after contraction. There are no edges between parts
on the same side in \(K\). Summing \(K\prod_U C_U\) over
the partitions gives \(C_P\) exactly. With \(l\) parts, \(K\)
has order at least \(l-1\) and its coefficient there is the
weighted tree sum with weights \(m\).

## Two sides and the fourth powers

A single odd component is settled by (1). Suppose there are
two, \(L,R\). The coefficient of \(h\) is
\(C_L(0) C_R(0)\) times the total across the cut. Assume this
total is zero, so that the two-part term vanishes identically.
Splitting \(L\) into \(U,U'\) gives two weights \(m,-m\)
toward \(R\). Its contribution in degree two is
\[
                -m^2 C_U(0) C_{U'}(0) C_R(0).
\]
There are also the splits of \(R\), and nothing else.
All nonzero contributions have the same sign by (1).
If the coefficient vanishes, each vertex of \(L\) sends
total zero to \(R\), and conversely. Indeed the splits
obtained by cutting the edges of an odd spanning tree are
allowed. Root that tree. All descendant subtree sums and
the total vanish, hence so does each vertex sum.

Here is the useful calculation for **any** two sides with
zero vertex sums across the cut. For every choice of internal
partitions the matrix \(M\) of rates between the \(p\) left
and \(q\) right parts has zero row and column sums.

* If \(p=1\) or \(q=1\), then \(K=0\).
* The tree sum on these parts is zero. Its weighted Laplacian
  has zero diagonal and off-diagonal blocks \(-M,-M^t\).
  The two side indicators are in its kernel. Thus \(K\)
  has order at least \(p+q\) by the matrix-tree theorem.
* For \(p=2\) each column is \(x_j,-x_j\).
  Set \(u_j=e^{h x_j}-1,\ v_j=e^{-h x_j}-1\).
  A connected choice must attach every right part and must
  attach at least one of them to both left parts. Hence
  \[
    K=\prod_j(u_j+v_j+u_jv_j)-\prod_j(u_j+v_j)
      =-\prod_j(e^{h x_j}+e^{-h x_j}-2).
  \]
  This has order at least \(2q\). Likewise for \(q=2\).

Thus through degree five only \(p=q=2\) matters. The matrix
is a checkerboard of \(x,-x\), and
\[
                         K=-x^4 h^4+O(h^6).                     \tag{2}
\]
For our two odd components the coefficient of degree four
is now a sum of \(-x^4\prod_U C_U(0)\), again all of one
sign. If it vanishes then the sum between any two descendant
subtrees of odd spanning trees on the two sides is zero.
This includes the full trees by the previous vertex sums.
Subtract child subtrees in both arguments. Every individual
entry is zero, impossible since the graph is connected and
simple. This proves the two-component assertion.

## Three components and a nonzero aggregate

Write \(A,B,C\) for the odd components, and \(a,b,c\) for
the sums between \(AB,AC,BC\), respectively. Use three sides.
The coefficient of degree two is \(C_A(0) C_B(0) C_C(0)\)
times
\[
                      \tau=ab+bc+ca.
\]
Assume \(\tau=0\). Exactly two nonzero aggregates would
give a nonzero product, so this case is impossible.

First suppose \(abc\ne0\). On the unsplit triangle the
coefficient of degree three of \(K\) is
\[
             \big((a+b+c)\tau-abc\big)/2=-abc/2.
\]
In fact the three two-edge products contribute
\(((a+b+c)\tau-3abc)/2\) and the three-edge product adds
\(abc\). For a split of \(A\), let one part send \(x,y\)
to \(B,C\) and the other \(a-x,b-y\). Its tree sum is
\[
 \begin{aligned}
 T &= c(x+y)(a+b-x-y)+b x(a-x)+a y(b-y)\\
   &= -(b x-a y)^2/(a+b).
 \end{aligned}                                                  \tag{3}
\]
The first term uses the edge \(BC\). The other two come
from the four-cycle. The second equality uses \(\tau=0\).
Since \(abc=-a^2 b^2/(a+b)\), any nonzero \(T\) has sign
that of \(abc\). By (1) the internal factors for four parts
have the opposite sign from those for three parts when
nonzero. Thus these splits and the other two kinds of split
can only reinforce the unsplit cubic coefficient. More
parts cannot contribute.

## One nonzero aggregate

Suppose \(a\ne0,\ b=c=0\). The unsplit triangle contributes
zero identically. At degree three (3), using its first line,
gives \(-a y^2\) for a split of \(A\), and the analogous
square for \(B\). For a split of \(C\) the result is
\(-a(x+y)^2\), with \(x,y\) the totals from one part to
\(A,B\). All signs agree as before. If this coefficient is
zero then every vertex has zero total across the cut
\(L=A\cup B,\ R=C\), by the rooted tree argument.

Switch to the **two-side** expansion on this cut.
By (2) only two parts on each side matter through degree
five. At degree four the only possible partition of \(L\)
with nonzero internal factors at zero is \(A,B\). If the
coefficient vanishes, every vertex of \(C\) sends zero to
\(A\) and zero to \(B\) separately, by (2) and the tree
argument on \(C\). In particular that partition of \(L\)
can now be discarded identically.

For degree five the internal factors in \(L\) have to
supply one order. A part meeting both \(A\) and \(B\)
needs at least one even edge. Thus exactly one part is
mixed. We have split \(A\) into \(U,U'\) and joined \(B\)
to one part, or split \(B\) and joined \(A\) to one part.
For the former choice the coefficient of \(h\) in
\(C_{U\cup B}\) is
\[
                  C_U(0)C_B(0) \sum_{U,B}a_e .
\]
Indeed exactly one edge between the two sets is available
at this order. Fix also a split \(W,W'\) of \(C\).
Joining \(B\) to either part gives the **same fourth power**
in (2), since \(W\) sends zero to \(B\). Adding the two
contributions gives
\[
     -a\,\left(\sum_{U,W}a_e\right)^4
               C_U(0)C_{U'}(0)C_B(0)C_W(0)C_{W'}(0).
\]
The analogous terms for a split of \(B\) have the same sign.
Vanishing would force every edge from \(A\) or \(B\) to \(C\)
to have weight zero, by subtracting child subtrees as before.
This contradicts connectivity and simplicity.

The argument so far leaves three odd components with all
three aggregates zero, and four or more odd components.
It places no bound on the rates or the sizes of the components.
For the planar graphs arising from Jones twists the
[degree-eight argument](jones-three-odd-components.md)
settles the remaining three-component case.

[Lean](../Proofs/JonesOddComponents.lean) checks the local
polynomial identities for the reciprocal weights, four-cycle,
triangle, vertex split and two choices of mixed part. The
partitions, orders of vanishing and sign arguments are on paper.
