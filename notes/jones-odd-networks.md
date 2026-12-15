# Arbitrary networks of two-terminal attachments

Here is a different way of allowing overlapping cycles in the
[reliability obstruction](jones-reliability.md). The graph
connecting the pieces can be **any connected multigraph**.
The hypothesis is on the attachment of each piece. There is
a single signed spanning tree test at the first positive
order. At the two higher orders the leading signs are forced.
No planarity assumption is needed.

## Statement

Take a connected graph \(Q\), allowing parallel edges. For
each edge keep a single edge of nonzero integer rate or
replace it by a connected simple graph \(N_e\) with two
distinct terminals identified with its endpoints. All other
vertices of a replacement are private to it. Different
replacements can share terminals. Use no loops and require
the resulting graph \(P\) to be simple.

In each replacement the subgraph of odd-rate edges has
exactly two components, including isolated vertices, with
one terminal in each. The two components can have arbitrary
size. A single even edge is an example of a replacement.
Form the matrix of rates between those two components,
with missing entries zero. Use the same costs as in the
[tree formula](jones-odd-tree.md), here with **no restriction
on the support of the margins**.

| Level of an edge of \(Q\) | Test |
| ---: | --- |
| 0 | A single odd edge |
| 1 | Nonzero total \(a_e\) between the two odd components |
| 2 | Zero total, some row or column sum nonzero |
| 4 | All row and column sums zero |

Let \(c_j\) be the number of components on all vertices of
\(Q\) using levels at most \(j\). Thus \(c_4=1\).
Contract the level-zero components. On the resulting graph
of level-one edges, ignoring loops, compute the product
\(S\) of the signed tree sums on its connected components.
Here a tree has weight the product of its \(a_e\)'s.
Singleton factors are one. Equivalently take one reduced
weighted Laplacian determinant per component.

**Theorem (paper).** The order of \(R_P(y)\) at \(y=-1\)
is at least
\[
           D=(c_0-c_1)+2(c_1-c_2)+4(c_2-1).                   \tag{1}
\]
It equals \(D\) **if and only if \(S\ne0\)**. In particular
this proves nonvanishing whenever there are no level-one
edges, or when those edges form a forest after contraction,
or have common sign within each connected component.

For a spanning line of twists at the distinct binary labels
of a diagram, a decomposition with \(S\ne0\) rules out any
fixed Jones polynomial occurring infinitely often by the
[reliability reduction](jones-reliability.md#the-graph-of-active-labels).
Division of rates by the gcd is allowed before choosing
the pieces. The conclusion about order is for those rates.

## Why levels two and four have fixed signs

Use \(y=-e^{-h}\) and divide \(R_P\) by the unit \(y^{\sum a}\),
with the sum over original edge rates. The connected spanning
sum \(C_P\) uses edge weights \((-1)^a e^{h a}-1\).
For a replacement let \(C_e\) be its connected spanning sum
and let \(F_e\) be its spanning sum for precisely two
components separating the terminals. At zero,
\[
                     F_e(0)=C_L(0)C_R(0)\ne0
\]
for the odd components \(L,R\). Only odd edges survive,
so both sides must be internally connected. Apply the
[binary positivity lemma](jones-odd-components.md#the-graph-calculation).
In particular its sign is \((-1)^{|N_e|-2}\), counting
vertices.

Factor out \(F_e\) from this piece. For a connected global
choice every local component must meet a terminal. The
connected option joins the endpoints and the separating
option leaves them apart. Hence the effective edge on
\(Q\) has weight
\[
                         v_e=C_e/F_e .
\]
This is the two-terminal reduction used in the
[series and parallel argument](jones-reliability.md#series-and-parallel-operations).
A single edge has \(F_e=1\).

Write \(v_e=b_e h^j+O(h^{j+1})\) at positive level \(j\).
The [two-component proof](jones-odd-components.md#two-sides-and-the-fourth-powers)
gives the following precise signs.

* At level one, \(b_e=a_e\).
* At level two, split one odd component into two and keep the
  other whole. The multiplier is minus the square of a cut
  sum. The three internal factors at zero have opposite sign
  to \(F_e(0)\) when nonzero. Hence \(b_e>0\).
* At level four, split each into two. Now the multiplier is
  minus a fourth power and the four internal factors have the
  same sign as \(F_e(0)\) when nonzero. Hence \(b_e<0\).

Strictness in the last two cases follows by cutting odd
spanning trees. Level two detects a nonzero margin, and
level four detects a nonzero entry by differencing subtree
sums in both coordinates. This step uses simplicity of each
replacement.

## The leading coefficient

For \(j=1,2,4\) contract all edges of lower level, and on
the resulting vertices keep just the level-\(j\) edges.
Discard loops and retain parallel edges. Write \(T_j\) for
the product of the spanning tree sums over components,
using the weights \(b_e\). Thus \(T_1=S\).

Write \(C_0\) for the product of the connected sums at
zero on the level-zero components of \(Q\). These are
simple since \(P\) is simple. They are nonzero by the
same binary positivity lemma. We claim
\[
          [h^D] C_P = C_0 \left(\prod_e F_e(0)\right)
                                     T_1 T_2 T_4 .              \tag{2}
\]
Indeed, for any connected edge choice in \(Q\), let
\(b_{>j}\) count its edges strictly above level \(j\).
Its cost, the sum of the levels of its edges, is
\[
             b_{>0}+b_{>1}+2b_{>2}\ \ge\
                 (c_0-1)+(c_1-1)+2(c_2-1)=D.
\]
At each threshold at least \(c_j-1\) edges are needed even
with every lower edge available. Equality requires the
chosen edges up to each threshold to connect all components
available at that threshold. Otherwise the remaining
number of edges would be insufficient. It also specifies
the number chosen at each positive level. Consequently
at level zero we can choose any connected spanning subgraph
in each component, and thereafter precisely a spanning
tree in each newly formed component after contracting the
preceding level. These choices combine independently.
Taking the leading weights proves (2). All factors except
\(T_1\) are nonzero, proving the theorem.

For example, replace **every edge of any connected simple
graph** by a tetrahedron with two opposite edges odd of
rate one and the other four a square of alternating rates
\(2,-2\). Use one terminal from each odd edge. Then each
effective leading coefficient is \(-4\), since the
connected sum starts with \(-16 h^4\) and \(F_e(0)=4\).
The order is \(4(|V(Q)|-1)\) and the tree factor is
\((-4)^{|V(Q)|-1}\) times the number of spanning trees.
The cycles of \(Q\) can overlap arbitrarily.

The test at level one cannot be dropped from the order
formula. On a triangle with single rates \(4,4,-2\)
the tree sum is zero. Its connected sum starts with
\(16 h^3\) by the [triangle coefficient](jones-odd-components.md#three-components-and-a-nonzero-aggregate),
whereas (1) gives two. The theorem makes no claim of
vanishing of the polynomial when \(S=0\). Nor does it
apply to arbitrary interactions meeting the exterior in
three or more vertices.

The [independent edge calculation](../scripts/jones-odd-cactus.py)
checks the exact coefficients for the tetrahedron construction
over \(K_4\), a network with all four levels and the triangle
with signed tree sum zero. It processes the original edges
without using the two-terminal reduction. The theorem is
a paper proof.

~~~sh
python3 -S scripts/jones-odd-cactus.py
~~~
