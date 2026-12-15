# Jones detection with arbitrarily many edge-disjoint triangles

Use the graph on pairs from the [two-derivative calculation](jones-sparse-negative.md).
Every negative crossing interlaces exactly two crossings,
both positive. Its neighborhood is one of the disjoint
pairs \(H_i\). Join pairs whose members interlace to obtain
\(G\). Write \(J\) for the graph induced on positive
crossings outside the pairs, and \(S_z\) for the indices
of pairs meeting \(z\in J\).

**Theorem (paper).** Work on a connected interlacement
graph with no opposite-sign equal rows. Suppose

* \(G\) has at least one triangle and no two triangles
  share an edge,
* each component of \(J\) having an edge has at most
  four vertices and meets just one pair,
* \(G\) is connected, or every \(S_z\) has size at most two.

Then **\(V_K\ne1\)**. In fact the coefficients through
degree five at one together with the determinant suffice.
The connected case includes arbitrary independent \(J\)
and a connected graph on pairs with arbitrarily many
triangles through one vertex.
The [component argument](jones-pair-components.md)
removes the restriction on disconnected graphs and
includes a square in \(J\) meeting two pairs at disjoint
subsets of its vertices.

Use this on [reduced summands](jones-sparse-negative.md#the-remaining-graphs).
The [triangle-free theorem](jones-sparse-cycles.md) detects
the unknot on the remaining triangle-free summands. For
exactly one triangle the [earlier proof](jones-sparse-triangle.md)
allows arbitrary \(J\) and disconnected \(G\).

The [sharp fourteen-triangle bound](jones-triangle-tree.md)
shows where the first five coefficients alone stop working.
The new step is to cut at a pair and use the determinant
to control which branches can occur there. This rules
out the local configurations that made the earlier bound
grow with the number of triangles.

## The remaining problem

Write \(V_K(e^h)=1+\sum_{j\ge2} c_jh^j\).
Assume \(c_2=c_3=0\). By the
[tree of triangles theorem](jones-triangle-tree.md),
including its [disconnected version](jones-triangle-tree.md#disconnected-graphs),
we can assume the following or we already have
\(c_5-6c_4<0\).

* After adding the formal vertices in that proof, the
  graph is connected and its blocks are triangles and
  bridges. Denote the number of triangles by \(t\).
* At a vertex \(i\), let \(b_i\) be the signed negative
  length, \(\chi_i\) its pair's internal edge bit and
  \(l_i\) the number of remaining outside labels using
  that pair. Put
  \[
               x_i=(2\deg(i)+l_i+\chi_i-b_i)/2,\qquad
               r_i=x_i-1 .
  \]
  One vertex \(o\) has \(r_o=2\), exactly \(t-3\) other
  vertices have \(r_i=1\) and the rest have \(r_i=0\).
  Call \(o\) the root, and values one and zero marked
  and unmarked, respectively.
* Each remaining outside label uses an edge or a
  triangle. The length \(a_e\) counts all labels using
  both ends of \(e\), including triples. It is zero or
  positive odd, with evenly many zeros in each triangle.
  The effective length of a triangle is
  \(b=\sum_{e\subset\Delta}a_e-2k\) for \(k\) triple
  labels there. It is odd and positive. Call a triangle
  **short** if \(b=1\), and a bridge short if its length
  is zero or one.

In this remaining case we prove
\[
           |V_K(-1)|=1\quad\Longrightarrow\quad
               \mathcal E=c_5-\tfrac{19}3 c_4\le -66 .            \tag{1}
\]
The root for evaluating a polynomial may be any vertex,
even though we use \(o\) to organize the bounds.

## Cutting at a vertex

Use the [exact two-entry recursion](jones-triangle-tree.md#the-full-polynomial-of-a-tree-of-triangles).
Put \(X=-t_{\rm Jones}\), \(q=2-X-X^{-1}\),
\(C=(1-X^2)/q\), \(H=C+X^2\), \(B=(q-1)C=1-H\).
At vertex \(i\), split the incident blocks and their
descendants into any groups. Each group contributes a
pair of functions \(U,V\), according as the color at
\(i\) is zero or nonzero. Include in \(V\) the incident
power \(X^{-2d-l}\) for the \(d\) edges and \(l\) outside
labels at \(i\) in the group. Thus
\[
                V_K(-X)=H\prod_j U_j+B X^{2x_i}\prod_j V_j .      \tag{2}
\]
All branch functions are Laurent polynomials over the
integers with \(U(1)=V(1)\). Here is a proof covering
the formal vertices too.

The recursion gives rational functions with at most powers
of \(X-1\) in their Laurent denominators. The function
\(U\), or the sum \(H U+B V\) with the boundary vertex
included at \(x_i=0\), is itself an integral Laurent
polynomial. Indeed use the [binary sum](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
on the group alone. For \(U\) fix the boundary color
to zero and omit its site. For the other sum retain
that site. In either version each site is obtained by
summing a coordinate \(\alpha\) with weight \(X^2\)
off zero and a character against the site color
\(\beta\), then dividing by \(q\). This gives \(H,C\).
The remaining site powers are just integer weights on
the \(\beta\)'s. The bipartition restricts to the group,
and any \(\alpha\) may be put opposite its \(\beta\).

With \(n\) sites, selecting \(j\) zero tests in the
binary expansion contributes \(j\) factors \(1-X^m\).
Its subspace \(L\) on the \(2n\) coordinates has
dimension at least \(2n-j\). The power of \(q\) is
\(\dim L-\tfrac12\operatorname{rank}(\Omega|_L)-n\ge-j/2\),
by the character sum. Since \(q=-(X-1)^2/X\), each
term is Laurent integral. Finally
\[
                  HU+BV=U+B(V-U)
\]
and \(B\) has a simple pole at one. Thus \(V-U\)
vanishes there. Division by monic powers of \(X-1\)
preserves integrality, proving the assertion.

Attach to a group the two integers
\[
                   p=U(1),\qquad d=(V-U)'(1).
\]
Since \((X-1)B\) tends to \(-2\), (2) gives
\[
 V_K(-1)=(1-4x_i)\prod_j p_j
               -2\sum_j d_j\prod_{k\ne j}p_k .                  \tag{3}
\]
In particular a common divisor of \(p,d\) in one
branch divides the determinant. So does a common
divisor of \(p_j,p_k\) in two different branches at
the same vertex. This uses all other branches as an
arbitrary exterior.

## Four small calculations at the cut

Root the incidence tree of vertices and blocks at \(o\).
For a vertex, say that its descendants are **plain**
if all are unmarked and all blocks below it are short
bridges. This allows no descendants, and places no
condition on the vertex itself. A plain descendant
tree contributes \((U,V)=(1,1)\) by the
[leaf identity](jones-sparse-cycles.md#leaf-and-cycle-matrices).

1. A short bridge to an unmarked vertex with incoming
   pair \(p,d\) from its descendants sends
   \((p-2d,4d)\). Indeed the bridge acts on \(U,V-U\)
   by the triangular matrix with first row \(1,B\)
   and second row \(0,H(1-X^{-2})\), whose last entry
   tends to four. A mark at the child first multiplies
   \(V\) by \(X^2\), adding \(2p\) to \(d\).
2. In particular a short bridge to a mark with plain
   descendants contributes \((-3,8)\).
3. For a short triangle with two unmarked children,
   let the groups below those children supply
   \((p,d),(p',d')\). Its pair at the parent is
   \[
     \left(21pp'-10(dp'+pd')+4dd',
       -56pp'+36(dp'+pd')-16dd'\right).                          \tag{4}
   \]
4. In (4) allow at each child just plain descendants
   or one additional short bridge as in step 2.
   Let \(j\) count those additional bridges. Denote by
   \(A_j\) this triangle branch and by \(U_j\) a short
   bridge to an unmarked vertex supporting \(A_j\)
   and otherwise plain descendants. Equations (3)–(4)
   give the following values.

| \(j\) | \(A_j\) pair | \(U_j\) pair | Common divisor in each pair |
|---:|---:|---:|---:|
| 0 | \((21,-56)\) | \((133,-224)\) | 7 |
| 1 | \((-143,456)\) | \((-1055,1824)\) | 1 |
| 2 | \((925,-3256)\) | \((7437,-13024)\) | 37 |

Here are details for checking (4). A pair of functions
can be written \(U(1,1)+((V-U)/(X-1))(0,X-1)\).
The operation is bilinear over Laurent polynomials.
On the two displayed basis elements indexed 0 and 1
the output pairs \(p,d\), in order \(00,01,10,11\),
are \((21,-56),(-10,36),(-10,36),(4,-16)\).
To reproduce these four entries put \(w=X-1\).
For lengths \(a,b',c\) from the parent to each child
and across the children, with \(k\) triples, the inputs
to the triangle recursion after clearing one \(w\)
at each site are
\[
  ((X+X^3)U,\ (X+X^2)X^{-2-a-c+k}V)
\]
and the same with \(b'\) in place of \(a\).
Use \((a,b',c;k)=(0,0,1;0)\) and its permutations,
or \((1,1,1;1)\). Multiply the second output by
\(X^{-4-a-b'+k}\). For each choice the two outputs
both vanish to order at least two in \(w\). Read \(p\)
from the quadratic term of the first and \(d\) from
the cubic term of the second minus the first.
For instance on \(00\) with \(a=b'=0\) the first
output before division is
\[
 X(F_0+(q-1)F_1)^2+(1-X)(F_0^2+(q-1)F_1^2)
\]
for \(F_0=X+X^3,\ F_1=(X+X^2)X^{-3}\).
In the second output replace the first squared
parenthesis by \((F_0-F_1)^2\) and multiply by
\(X^{-4}\). These give \(21,-56\) as stated.
The [checker](../scripts/jones-triangle-determinant.py)
performs the same identities with exact Laurent arithmetic.

Assume henceforth the determinant is one. By (3)
**neither \(A_0\) nor \(A_2\) can occur anywhere**.
Also at any one vertex at most one \(A_1\) and one
\(U_1\) can occur, since the absolute first entries
143 and 1055 exceed one.

## Distributing the fifth coefficient

We give the accounting explicitly to track the losses
in the [bound for a root with \(x=3\)](jones-triangle-tree.md#rooting-at-three-and-changing-the-coefficient).
For each block \(Q\) incident with \(i\) put
\[
             h_i(Q)={\bf1}_{Q\text{ triangle}}-
                                  \sum_{j\in Q-\{i\}}r_j .
\]
At a nonroot vertex let \(h\) be this value for the
parent block, and let \(a,b\) now count child blocks
of values \(1,-1\). The others have value zero.
The interaction at that vertex in \(\mathcal E\) is
\[
                  I=12(h^2+a+b-(h+a-b)^2).
\]
Charge the parent block \(P\) and the child blocks
a total of \(R\), leaving the nonnegative difference
\(\lambda=P+R-I\) to be subtracted at the vertex.

| Vertex | \(P\) | \(R\) |
|---|---:|---:|
| Unmarked | 0 | \(48a+24b\) |
| Marked | \(12h^2-3h\) for \(h\ge-1\), 20 for \(h=-2\) | \(28a+15b\) |

Subtract 24 at every block for each marked child.
Restoring \(24(t-3)\) together with the scalar change
\(-26\) gives \(-98+24t\). Give 24 to each triangle.
At the root put \(\delta=\sum_Q h_o(Q)\), and give
each incident block \(12h_o(Q)^2-28h_o(Q)\) in place
of the parent vertex charge. This leaves
\(28\delta-12\delta^2\) from the interaction at the root.

The result is a number \(s_Q\) at each block. Here are
the upper bounds with columns indexed by the number
of marked children. A dash means no such block.

| Block | 0 | 1 | 2 |
|---|---:|---:|---:|
| Triangle, unmarked parent | 8 | −35 | −32 |
| Triangle, marked parent | 8 | −32 | −7 |
| Triangle at root | 8 | −5 | 8 |
| Bridge, unmarked parent | 0 | 0 | — |
| Bridge, marked parent | 0 | −2 | — |
| Bridge at root | 0 | −4 | — |

For example a triangle with marked parent and two
unmarked children gives \(-44+28+24=8\).
A root triangle with two marks gives
\(-48+40-48+24+12+28=8\). The table includes all
the terms except length corrections. For a triangle
that is not short subtract at least 26 more, by
[the effective length bound](jones-triangle-tree.md#a-congruence-and-the-sharp-threshold).
For a bridge that is not short subtract at least eight,
since \(Q_a\ge6\) and the fifth contribution is at
most \(5Q_a\). Between two unmarked vertices such a
bridge loses at least 44 since its fifth contribution
is at most \(-Q_a\).

In summary
\[
     \mathcal E\ \le\ -98+28\delta-12\delta^2+
                \sum_Q s_Q-\sum_{i\ne o}\lambda_i .              \tag{5}
\]
Use the table entries reduced by the stated losses
as \(s_Q\). For a vertex \(i\ne o\) let \(T_i\) sum
these block bounds over all blocks below it, minus
all the corresponding vertex differences including
\(\lambda_i\). Equivalently a child block contributes
\(s_Q+\sum_{j\text{ child of }Q} T_j\) to \(T_i\)
before subtracting \(\lambda_i\).

## The branch bound

We claim the following estimates.

* For \(h\ge-1\), \(T_i\le0\). At an unmarked vertex
  with descendants that are not plain, the bound is
  \(-24\) for \(h=0\) and \(-16\) for \(h=-1\).
  At a marked vertex the bound is \(-15\) for \(h=-1\)
  and \(-8\) for \(h=0\) with descendants that are
  not plain.
* At an unmarked vertex with \(h=1\), if \(T_i>-8\)
  then the descendants are plain except possibly for
  one short bridge to a mark with plain descendants.
* For \(h=-2\), a marked vertex has \(T_i\le-16\).
  An unmarked vertex has \(T_i\le8\). If positive,
  it supports just \(A_1\) and otherwise plain descendants.

Prove the claims by induction from the leaves.
Below \(i\) all child vertices have incoming values
between \(-1\) and 1, since only \(o\) has value two.
The only positive entries in the ordinary block table
are for triangles with both children unmarked. They
have value \(+1\) at their parent, so
\[
                            T_i\le8a-\lambda_i .                 \tag{6}
\]

**Unmarked vertices.** Here
\[
 \lambda_i-8a=28a+12b-12h^2+12(h+a-b)^2 .
\]
For \(h=0,-1\) this is nonnegative, and if \(a+b>0\)
it is at least 24 or 16 respectively. For \(h=1\)
it is at least eight except for \((a,b)=(0,0),(0,1)\),
where it is zero. For \(h=-2\) it is nonnegative
except for \((1,0)\), where it is \(-8\).
These follow by separating \(a=0,1,\ge2\) and
using the square for the small cases.

A zero-value child block here is a triangle with
one mark, costing at least 35, or a bridge to an
unmarked vertex with \(h=0\). This last branch is
plain or costs at least 24 by induction and the
length correction. Thus the bounds at \(h=0,-1\)
hold also when \(a=b=0\). For \(h=1,\ b=1,\ a=0\),
the one negative child block must be a short bridge
to a mark if \(T_i>-8\). The alternatives cost at
least eight. This mark has \(h=0\) so its descendants
must be plain by induction. This proves the \(h=1\)
description.

If \(h=-2\) and \(T_i>0\), the single positive
child block must be a short triangle and all other
branches plain. Its two unmarked children have
\(h=1\) with \(T_j>-8\). Thus it is one of
\(A_0,A_1,A_2\). The determinant rules leave just \(A_1\).

**Marked vertices.** Every positive-value child block
here is a triangle with two unmarked children of
incoming value zero. If short with both descendant
trees plain, it would be \(A_0\), which is impossible.
Consequently such a block with its descendants contributes
at most \(8-24=-16\), allowing also for long triangles.
This improves (6) to
\[
                           T_i\le-16a-\lambda_i .
\]
For \(h=-2\) this suffices, since when \(a=0\)
the difference \(\lambda_i\) is at least 20.
For \(h=-1\) the same reasoning gives at least 15
when \(a=0\). For \(h=0,\ b>0,\ a=0\),
\(\lambda_i=3b+12b^2\ge15\).
Finally if \(h=0,\ a=b=0\), the only zero-value child
blocks are triangles with one mark, costing at least 32,
and bridges to unmarked vertices with \(h=-1\).
Unless plain, such a bridge with its descendants costs
at least eight by induction or the length correction.
This completes the proof of all the estimates.

## Finishing at the root

A root triangle with two marks gives at most
\(8-2\cdot16\), since both marked children have \(h=-2\).
A triangle with one mark gives at most \(-5-15+8\).
A bridge to a mark gives at most \(-4-16\).

A root triangle with two unmarked children contributes
at most eight. To contribute positively it must be short
and both children must have \(T_j>-8\) at \(h=1\).
Again this leaves only \(A_1\). A root bridge to an
unmarked vertex contributes at most eight, and to
contribute positively it must be short with a child
supporting \(A_1\), exactly the branch \(U_1\).

At most one of each can occur at \(o\), by (3).
Thus the sum over whole branches in (5) is at most 16,
regardless of the number of triangles. Using
\(28\delta-12\delta^2\le16\) for integral \(\delta\)
now gives \(\mathcal E\le-98+16+16=-66\).
This proves (1) and the theorem.

## Checks and boundaries

The [checker](../scripts/jones-triangle-determinant.py)
verifies (4) on a Laurent basis, checks (3) against full
Jones evaluations on fixed examples, and applies the
branch bounds to the fifteen-triangle example. The
[diagram command](../scripts/jones-sparse-cycles.py)
reports a divisor for diagrams that pass the order-five
test under these hypotheses.

~~~sh
python3 -S scripts/jones-triangle-determinant.py
python3 -S scripts/jones-fifteen-triangles.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~

[Lean](../Proofs/JonesTriangleDeterminant.lean) checks the
integer cut identities, the small pair values, the block
bounds, the vertex estimates and the final inequality.
The color expansion and the induction on diagrams are
paper proofs. This argument leaves open triangles sharing
edges and more general outside positive components.
