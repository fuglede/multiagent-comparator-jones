# Reducing a tree of triangles to one exceptional length

Let every negative crossing interlace exactly two crossings,
both positive. As in the [many-triangle calculation](jones-many-triangles.md)
use the distinct negative neighborhoods as vertices of the
graph \(G\). Each is a pair \(H_i\). Join pairs whose members
interlace. Write \(J\) for the positive crossings outside
the pairs, with their induced interlacements. For \(z\in J\)
write \(S_z\) for the indices of pairs it meets. Put
\[
           x_i=(2\deg(i)+l_i+\chi_i-b_i)/2 ,
\]
where \(l_i\) counts the \(z\)'s meeting \(H_i\),
\(\chi_i\) records its internal edge and \(b_i\) is the
multiplicity of negatives with this neighborhood.

**Theorem (paper).** Work on a connected interlacement
graph with no opposite-sign equal rows. Suppose

* \(G\) is connected and has \(t\ge1\) triangles, no two
  sharing an edge,
* each component of \(J\) with edges has size at most
  four and meets just one pair.

The second hypothesis holds in particular if \(J\) has
no edges. Write \(V(e^h)=1+\sum_{j\ge2} c_j h^j\).
If \(c_2=c_3=0\), then **\(c_5-6c_4<0\)** except possibly
when all the following hold.

1. The only simple cycles of \(G\) are the triangles.
2. Every \(S_z\) is a clique.
3. Exactly one vertex has \(x_i=3\). All others have
   \(x_i=1,2\). The number with \(x_i=2\), plus the
   number of components with edges in \(J\), is \(t-3\).

Even in this exception we prove
\(c_5-\tfrac{19}3 c_4\le8t-82\). A congruence sharpens
the conclusion. **The first five coefficients detect
nontriviality for one through fourteen
edge-disjoint triangles** under these hypotheses, and for
arbitrarily many such triangles if \(x_i\ne3\) for every
\(i\). The number fourteen is sharp. A
[fifteen-triangle diagram](#fifteen-triangles-suffice-for-cancellation)
first differs at order six. Surviving this test requires
\(b_i=2\deg(i)+l_i+\chi_i-6\) at one distinguished pair.
Adding the [determinant test](jones-triangle-determinant.md)
settles this last case for arbitrarily many triangles.
The [one-triangle theorem](jones-sparse-triangle.md) allows
arbitrary \(J\) and disconnected \(G\).

There is also a [disconnected version](#disconnected-graphs)
if every \(S_z\) has size at most two.

## Three possibilities at the lower cycle rank

Use the [cycle rank bound](jones-positive-comparison.md#a-cycle-rank-obstruction).
The rank \(\rho\) of the binary cycle space lies in
\(\{t,t+1\}\). The [upper rank](jones-many-triangles.md)
is settled. At \(\rho=t\) the triangles form a basis.
Their edge disjointness implies that every simple cycle
is a triangle. Thus all other edges are bridges.

As in the upper rank proof, absorb each component with
edges in \(J\) as a [new leaf](jones-sparse-triangle.md#a-new-leaf-in-the-binary-calculation)
with \(x_p=2\). The hypotheses on size and attachment are
enough for this construction. The old \(x_i\)'s stay
fixed. Continue to write \(G\) for the enlarged graph,
with \(n\) vertices and \(m\) edges. Write \(N\) for
the total number of nonedges within the remaining \(S_z\),
counted with multiplicity. We have
\[
       \sum_i x_i=m,\qquad
       \sum_i x_i(x_i-1)+N=2t.                                  \tag{1}
\]
For clarity, these are [the two counts](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs)
after absorbing the leaves. The variation check below
explains this step for formal lengths.

Put \(r_i=x_i-1\). Since \(m-n=t-1\),
\[
             \sum_i r_i=t-1,\qquad
             \sum_i r_i(r_i-1)+N=2.                             \tag{2}
\]
Each summand in the second sum is even and nonnegative.
We have exactly three possibilities.

* One \(r_i=2\), with \(t-3\) entries one and the rest
  zero, \(N=0\). This is the exception in the theorem.
* One \(r_i=-1\), with \(t\) entries one and the rest
  zero, \(N=0\). We root the tree of triangles at this
  vertex.
* All \(r_i\) are zero or one, with \(t-1\) ones,
  \(N=2\). A new marked vertex will raise the cycle rank.

### Checking (1) with the added leaves

Here is a derivation avoiding any geometric assumption
about negative lengths at the new leaves. Before adding
the leaves each component with edges in \(J\) sees just
one pair. It is a triangle or square by even degrees.
Its \(v_2\) is one and \(v_3\) is four. Its variation
in the [missed triple count](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs)
is exactly four. To see the last statement, the two
or three attached vertices have opposite marks across
a two-edge cut as in that proof. In a triangle this
gives four, as also when all three vertices are attached
and both signs occur. In a square, two opposite attached
vertices give four cut edges. With three attached vertices
the two ends of their path have opposite marks, so there
is one sign change. The full square attachment is excluded
by the checkerboard bits.

Thus each added leaf replaces one unit of \(v_2(J)\)
by an increase of one in \(\sum x_i-m\), and four units
of variation by \(2x_p(x_p-1)=4\). This gives (1) directly
without changing either count.

## Rooting at the zero of x

Suppose \(r_o=-1\), and call a vertex with \(r_i=1\)
marked. Let \(\mathcal D=c_5-6c_4\). Use the expansion
of [the two coefficients](jones-many-triangles.md#the-two-coefficients).
We describe its dependence on the \(r_i\) explicitly.
The scalar still equals \((Z_2/Z^2)^t\), since a vertex
of value \(x\) supplies
\((H+BX^{2x})/Z^x\), equal to one for \(x=0,1\).
The insertion uses \(g_i=X^{2r_i}-1\), so
\(g_i/(1+Pg_i)=2r_i h+2r_i^2 h^2+O(h^3)\).

For a triangle write \(w=\sum_{i\in\Delta}r_i\).
Its contribution before paths is still (3) in the linked
proof. Indeed the quadratic term \(12w^2\) comes from
\(12\sum r_i^2\) and \(24\sum_{i<j}r_i r_j\). Therefore
its contribution to \(\mathcal D\) is at most
\[
                        -66+12w^2+12w .                         \tag{3}
\]
This is the value at effective length \(b=1\) and the
same estimate on larger \(b\) applies since \(w\le3\).
The long edge corrections remain nonpositive. Each edge
\(ij\) contributes the path term
\[
                    -12r_i r_j(r_i+r_j-1)                       \tag{4}
\]
to \(\mathcal D\), by expanding
\(P(1-P)Lg_i g_j/((1+Pg_i)(1+Pg_j))\).
A two-edge path with ends \(i,j\) contributes
\(-24r_i r_j\).

Take each triangle and each bridge as a block. Count
(4) in its own block, along with two-edge paths contained
in the block. The resulting upper bounds are

| Block | Number of marks | Contribution to \(\mathcal D\) |
|---|---|---:|
| Triangle away from \(o\) | \(0,1,2,3\) | \(-66,-42,-30,-30\) |
| Triangle at \(o\) | \(0,1,2\) | \(-66,-54,-54\) |
| Bridge | both \(r_i,r_j\ne0\) | \(-12\) |
| Bridge | otherwise | \(0\) |

All remaining interactions occur between two blocks
at a vertex \(i\). Give an incident block \(Q\) the value
\[
          h_i(Q)={\bf1}_{Q\text{ triangle}}-
                         \sum_{j\in Q\setminus\{i\}}r_j .
\]
Then the total at that vertex is
\[
 I_i=-24\sum_{\{Q,Q'\}}h_i(Q)h_i(Q')
       =12\left(\sum_Q h_i(Q)^2-\left(\sum_Q h_i(Q)\right)^2\right).
                                                                    \tag{5}
\]
Indeed expanding the product counts two triangles meeting
at \(i\), an insertion one step from a triangle, and a
two-edge path crossing between blocks, with exactly the
signs in the expansion. Thus (5) handles arbitrary valence.

### Distributing the interaction at a vertex

The incidence graph of vertices and blocks is a tree.
It is connected, and with \(d\) bridges we have
\(m=3t+d,\ n=2t+d+1\), giving one fewer incidence
edge than nodes. Root it at \(o\). At \(i\ne o\) let
\(h\) be the value of the parent block at \(i\), and let
\(a,b\) count child blocks of values \(+1,-1\). These
are the only nonzero child values. Thus
\[
                 I_i=12\big(h^2+a+b-(h+a-b)^2\big).              \tag{6}
\]
Usually \(-1\le h\le1\). Only a triangle through \(o\)
can give \(h=2\).

* At an unmarked vertex \(i\ne o\), use \(I_i\le24(a+b)\),
  with an extra 24 allowed if \(h=2\) and \(b>0\).
  Indeed for \(a+b=0\) the interaction vanishes.
  For \(h=2\) the extra is enough since
  \(a+b+(2+a-b)^2\ge2\) when \(b>0\).
* At a mark, use
  \[
               I_i\le 9a+15b+12h^2-3h .
  \]
  This follows from \(4s^2\ge s\) for integral
  \(s=h+a-b\).

Assign the multiples of \(a,b\) to their child blocks.
Assign the rest to the parent block. For each block also
subtract 24 per marked child vertex, adding \(24t\)
back at the end. Each mark has just one parent block.

An ordinary bridge, one away from \(o\), now has bound
at most zero. If its child is unmarked there is no
charge. If marked with unmarked parent the bound is
\(24-24=0\). With both marked it is
\(-12+15+15-24=-6\).

For an ordinary triangle the upper bounds after this
distribution are as follows. Its two child vertices have
parent values one minus the sum of the other two labels.

| Parent vertex | No child marks | One child mark | Two child marks |
|---|---:|---:|---:|
| Unmarked | \(-66+24\) | \(-42+9-24\) | \(-30+24-48\) |
| Marked | \(-42+9\) | \(-30-24\) | \(-30+15+30-48\) |

Thus we may use **\(-33\)** for each ordinary triangle.

### At the root

Let \(A,N_1,B\) count root triangles having zero, one,
two marked children respectively, and \(M\) the number
of marked children on root bridges. At the root itself
(5) gives exactly
\[
               12(A+B+M-(A-B-M)^2).
\]
Before this interaction the bounds at the root blocks are

* \(-66A+24U\), where \(U\le 2A\) counts the child
  vertices on those \(A\) triangles with \(b>0\) in (6),
* \((-54+42-24)N_1\), since the marked child's parent
  value is two and the unmarked child's is one,
* \((-54+18-48)B\), since both marked children have
  parent value one,
* \((-12+9-24)M\) for the bridges, since each marked
  child has parent value one. Unmarked children contribute
  zero here.

Each of the \(U\) vertices needs a child block of negative
value. Such a block has at least one marked child vertex.
They are distinct blocks, so \(U\le t\). Summing the
bounds and restoring \(24t\), write \(\delta=A-B-M\).
Then
\[
\begin{split}
 \mathcal D &\le -9t-21A-3N_1-39B-15M+24U-12\delta^2\\
 &\le -21A-3N_1-39B-15M+15U-12\delta^2\\
 &\le 9\delta-12\delta^2-3N_1-30B-6M .                            \tag{7}
\end{split}
\]
This is strictly negative unless \(\delta=M=N_1=B=0\).
Then \(A=U=0\) and the first line gives \(-9t<0\).

## Replacing the missing edge

In the last case of (2) exactly one nonedge \(uv\)
occurs twice among the \(S_z\). Indeed every nonedge
occurs evenly often by the plane test. There is at most
one common neighbor \(w\) of \(u,v\) in \(G\), since a
second would yield a square. Thus the two sets are \(uv\)
or \(uvw\). Let \(k\in\{0,1,2\}\) count copies of \(uvw\),
using zero when \(w\) is absent.

Temporarily replace each \(uvw\) by its three edges
using the divided weights as in the
[centered color sum](jones-sparse-triangle.md#a-centered-form-of-the-color-sum).
Keep the \(x_i\)'s fixed. The resulting two copies
of \(uv\) can be replaced exactly by a new vertex \(p\)
and two **zero-length** edges \(up,pv\) with \(x_p=2\).
In fact the two copies have divided weight
\[
           X^{-2I(y_u)-2I(y_v)}
                     X^{2{\bf1}_{y_u\ne y_v}}.
\]
The end factors are exactly the changes of site weights
when the degrees at \(u,v\) increase by one. Summing out
the new vertex, with site weights \(H,C\), gives
\(H+(q-1)C=1\) if the two colors agree and
\(H-C=X^2\) otherwise, by the character sum. The two
endpoints are on the same side of the binary bipartition,
so \(p\) can be put on the opposite side.

Thus the new rank is \(t+1\), there are \(t\) marks,
and no new triangle is created. All calculations of the
[upper rank proof](jones-many-triangles.md) apply, including
the restorations of triples on genuine triangles.
For \(k=0\) this suffices.

### Restoring the triple with a missing edge

Suppose \(k>0\). The shortest nontriangle cycle in
the enlarged graph is the square \(u,w,v,p\).
Let \(a,b\) be the lengths on \(uw,wv\), both positive
and odd, and \(A=a+b+2\). We claim the change from
restoring the \(k\) copies of \(uvw\) is
\[
                         (\Delta c_4,\Delta c_5)=(0,6).           \tag{8}
\]
Work before introducing \(p\), so the remaining edge
\(uv\) has just its divided weight, without the kernel
normalization. In the [three-color correction](jones-sparse-triangle.md#restoring-three-element-sets)
use lengths \(a,b,2\). The prefactor of the square
bracket in (9) there is now \(P^3Z^2 X^{-8}/(q-1)^2\),
starting with \(-3h^3/8\). The bracket is
\[
 X^{-2A}(X^{4k}-1)
 +(q-2)(X^{-A-a}+X^{-A-b}+X^{-A-2})(X^{2k}-1)
 +(q-2)(q-4)X^{-A}(X^k-1).
\]
The first order cancels. Its second coefficient is
\(4k^2-16k-4(k\bmod2)=-16\) for both \(k=1,2\).
This gives (8) on the three vertices, including with
marks there since all three colors are active.

For completeness an outside vertex could meet two of the
three, along the side \(uw\) or \(wv\) of a genuine
triangle. At degree five both external \(R\)'s would
then be evaluated at leading order. After summing the
outside color this multiplier depends only on whether
the colors on that side agree, by the
[three-color rule](jones-many-triangles.md#other-cycles-and-their-intersections).
The first order in the bracket cancels **separately**
for agreement and disagreement on that side. For agreement
the all-equal term \(4k\) is cancelled by \(-4k\)
for just that pair equal. The remaining two choices
of equal pair give \(-4k\) and \(4k\). A single additional
edge integrates to zero by centering. Simultaneous triple
corrections involve at least four active vertices and at
least two extra orders. Even if both corrections select
distinct nonsumming colors, the vanishing at \(q=4\)
still gives those two orders. This proves (8).

In [the upper bound (8) for a square](jones-many-triangles.md#bounding-the-interactions)
the term \(-3(a+b)\le-6\) absorbs this entire correction.
The short-cycle proof there only needs the remaining
bound \(-84+36W_4-6f\). This proves strict negativity
also in the last case.

## Rooting at three and changing the coefficient

It remains to examine the length \(x_o=3\), so \(r_o=2\)
and there are \(t-3\) other marks. Here a bridge from \(o\)
to an unmarked vertex can give \(h=-2\) in (6). A single
child triangle of value one already gives 48 there.
We use
\[
           \mathcal E=c_5-\tfrac{19}{3}c_4
                          =\mathcal D-\tfrac13 c_4 .
\]
This choice makes the bounds for root triangles with
zero and two marks cancel when paired. We will prove
\[
                             \mathcal E\le 8t-82.                \tag{9}
\]

First correct the scalar in the expansion. Instead of
three factors \(Z_2/Z^2\) we have one factor
\((H+BX^6)/Z^3\). Subtracting the cube from this expression
gives
\[
                          -12h^4-102h^5+O(h^6).
\]
Thus we add \(-26\) to \(\mathcal E\). All the insertion
and path formulas still apply. In (3) we can have
\(w=4\), but for \(b\ge3\) the upper bound on the increase
in \(\mathcal D\) is still negative, namely
\(-27(b-1)-9(b^2-1)/4+3b^2/2+24(b-1)\).
The fourth coefficient only increases with \(b\),
and the long edge terms contribute nonpositively to
\(\mathcal E\) since \(r_i+r_j\le3\).

For each triangle, start from (3) including (4) and
the internal two-edge paths, then subtract one third
of its fourth term at \(b=1\), which is
\[
                    -6+12w-12\sum_{i<j\text{ in }\Delta} r_i r_j .
\]
For a bridge add \(4r_i r_j\) to (4). We obtain

| Block | Number of ordinary marks | Upper bound in \(\mathcal E\) |
|---|---|---:|
| Ordinary triangle | \(0,1,2,3\) | \(-64,-44,-32,-28\) |
| Triangle at \(o\) | \(0,1,2\) | \(0,-20,-48\) |
| Ordinary bridge | \(2\) | \(-8\) |
| Bridge at \(o\) | \(1\) | \(-40\) |

All other bridges contribute zero. The interactions (5)
are unchanged since they only occur in degree five.

Use the same rooting, with a different distribution
of (6). At every vertex other than \(o\) the parent
value is in \(\{-2,-1,0,1\}\).

* If unmarked, use \(I_i\le48a+24b\). Only \(h=-2\)
  needs a new check, where \(3a+b+(a-b-2)^2\ge4\).
  Indeed \(a=0,1\) give the bound directly and \(a\ge2\)
  suffices by itself.
* If marked, use \(I_i\le28a+15b+12h^2-3h\) for
  \(h\ge-1\), by the previous estimate. For \(h=-2\) use
  \(I_i\le28a+15b+20\), since
  \(16a+3b+12(a-b-2)^2\ge28\) by the same cases.

Again subtract 24 per marked child. An ordinary bridge
then gives at most zero, since with two marks it gives
\(-8+15+15-24=-2\). The ordinary triangle table becomes

| Parent vertex | No child marks | One child mark | Two child marks |
|---|---:|---:|---:|
| Unmarked | \(-64+48\) | \(-44+9-24\) | \(-32+24-48\) |
| Marked | \(-44+28\) | \(-32-24\) | \(-28+15+30-48\) |

Thus each gives at most \(-16\). Use \(A,N_1,B,M\)
as in (7). The three root triangle bounds are now
\(0,-20+15-24=-29,-48+40-48=-56\), and each root
bridge to a mark gives \(-40+20-24=-44\). Adding the
root interaction and writing \(\delta=A-B-M\) again gives
\[
\begin{split}
 \mathcal E
 &\le -26+24(t-3)-16(t-A-N_1-B)-29N_1-56B-44M\\
 &\qquad +12(A+B+M-\delta^2)\\
 &= -98+8t+28\delta-12\delta^2-13N_1-4M \\
 &\le 8t-82 ,
\end{split}
\]
since \(28\delta-12\delta^2\le16\) for integer \(\delta\).
This proves (9). In particular \(c_4=c_5=0\) forces
\(t\ge11\).

## A congruence and the sharp threshold

Still suppose \(x_o=3\). A congruence forces a loss in
(9). Call \(b=\sum a_e-2k\) the effective length of a
triangle as in the [upper rank calculation](jones-many-triangles.md#the-reduced-color-sum).
If **every \(b=1\)**, then
\[
                        c_5-c_4\equiv6\pmod{12}.                 \tag{10}
\]
Indeed the change of scalar contributes \(-102+12=-90\).
Each triangle contributes \(-102+6=-96\) before insertions,
and its insertions contribute multiples of twelve.
All the path and interaction terms are multiples of
twelve as well. A triangle of effective length one has
no edge longer than one. Off the triangles a positive
length \(a\) contributes
\((1-a+2r_i+2r_j)Q_a\) to this difference, a multiple
of twelve since \(a\) is odd and \(6\mid Q_a\).
This proves (10).

Thus simultaneous vanishing requires \(b\ge3\) somewhere.
For that triangle the loss from the bound in (9),
before the long edge terms, is at least
\[
             4(b-1)+\tfrac94(b^2-1)-\tfrac32(k^2-(k\bmod2)).
\]
This follows from (2) in the upper rank proof by using
\(w\le4\) and \(\sum\max(1,a_e)^2\ge3\). Every edge of
length at least three costs at least eight more, since
its fifth coefficient is at most \(5Q_a\) and \(Q_a\ge6\).

* For \(b\ge5\), even using \(k\le b\) the loss exceeds 30.
* For \(b=3,\ k\le1\) the loss is at least 26.
* For \(b=3,\ k\ge2\) all three lengths are at least
  three. Since \(k\le3\), the loss is at least
  \(26-12+3\cdot8>30\).

Consequently \(\mathcal E\le8t-108\) whenever (10)
does not hold. If \(c_4=c_5=0\) then \(t\ge14\).
At \(t=14\) we can afford only 30 units of loss from
(9). Thus exactly one triangle has \(b=3\), all the
others have \(b=1\), and every edge length is zero
or one. The fourth term then satisfies
\[
                          c_4\equiv -12-6t+6\pmod{12},
\]
by the scalar change and the triangle terms \(3b-9\).
This is nonzero for \(t=14\), proving **\(t\ge15\)**.

### Fifteen triangles suffice for cancellation

There is a classical example with 325 crossings and
fifteen triangles for which
\[
                        V(e^h)=1+2226h^6+O(h^7).                 \tag{11}
\]
Thus the threshold is sharp for detection by these
five coefficients. Here is a construction. Use \(x_o=3\)
and \(x=2\) at ordinary marks, \(x=1\) elsewhere.
Use zero edge lengths except as specified. In an ordinary
new triangle on a parent the edge between its two new
vertices has length one and there are no other outside
labels on that triangle.

1. Begin with a triangle on \(o,1,2\), with one outside
   crossing on **each** edge. Mark 1 and 2. Add four
   ordinary triangles at \(o\), one at 1 and one at 2.
2. Join \(o\) by a bridge to a new mark and give it
   an ordinary triangle.
3. Join \(o\) by bridges to seven more unmarked vertices.
   Give each an ordinary triangle. At nine of the fourteen
   new corners attach a path of length two, marking its
   middle vertex. For definiteness take one corner of each
   triangle and the second corner on the first two.

This gives 12 ordinary marks. There are 57 pair vertices.
Take \(b_i-\chi_i=2\deg(i)+l_i-2x_i\), choosing \(\chi_i=1\)
if this difference is zero and zero otherwise. All
\(b_i\) are positive. In the notation at the root we
have \(A=4,N_1=0,B=1,M=1,\delta=2\). The fourth
coefficient is
\(-12+4\cdot18-18+6-24+3\cdot6-7\cdot6=0\).
The ordinary triangles and bridges attain their bounds,
as do the interaction estimates. Indeed the three marked
children of \(o\) have \(h=-2,a=1,b=0\) in (6), and so
do the seven children on the other bridges. Each of the
nine chosen corners has \(h=1,a=0,b=1\). All remaining
nonroot interactions vanish. In (9) the last expression
before bounding the quadratic is 26. The initial triangle
has \(b=3,k=0,w=4\), giving exactly the loss 26.
Thus \(c_5=0\) too.

For the word begin with
\(z_1,o,1,z_1,z_2,2,o,z_2,z_3,1,2,z_3\), where the \(z\)'s
are the three outside crossings. At each step replace
one occurrence of a parent \(i\) by \(j,i,j\) for a
bridge to \(j\), or by \(u,v,i,z,u,v,z\) for a triangle
with new corners \(u,v\) and outside crossing \(z\).
Perform the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on).
To verify the plane test assign bits \(s_i\) on the
graph with \(s_i+s_j=1+a_{ij}\) modulo two. This is
consistent on each triangle. Use \(s_i+\chi_i\) on
the members of \(H_i\), \(1+s_i\) on their negatives
and on outside crossings incident with \(i\).
The verification is the same [common neighbor count](jones-many-triangles.md#examples-needing-degree-five)
as before. The [example script](../scripts/jones-fifteen-triangles.py)
also checks the plane equations on the full word. It
computes (11) by the exact polynomial recursion below,
starting both from that word and from the list of blocks.

## Disconnected graphs

Allow \(G\) to be disconnected, retain the other hypotheses
and suppose every \(S_z\) has size at most two. The same
coefficient bounds hold. If the conclusion
\(\mathcal D<0\) fails with \(c_2=c_3=0\),
conditions 1 and 3 of the theorem still hold. Replace
condition 2 by the following rule. The components of \(G\)
are joined in a tree by the distinct nonedges used by
the \(S_z\), each occurring twice. In condition 3 count
each such joining nonedge as one more vertex of value two.

Indeed after the leaf reductions pair off the copies
of each nonedge and introduce a vertex of value two
for each two copies, by the exact replacement above.
The enlarged graph is connected, still has the same
edge-disjoint triangles, and now has no missing pairs
in the remaining labels. The bipartition extends to
every new vertex. Each replacement increases \(\sum x_i\)
and \(m\) by two, increases \(\sum x_i(x_i-1)\) by two
and decreases \(N\) by two. Thus (1) holds. The new
rank is at least \(t\), and at most \(t+1\) by
\(\sum r_i(r_i-1)\ge0\). The two proofs apply verbatim.
In the exception the enlarged graph has no cycles
apart from its old triangles, so all new edges are
bridges, proving the rule.

## The full polynomial of a tree of triangles

The remaining possibility admits an exact recursion
with only two entries per vertex, for arbitrary lengths.
Here the graph is a tree of bridges and triangles and the
outside labels are cliques of size two or three. Take
\(X=-t_{\rm Jones}\) and \(q=2-X-X^{-1}\). Use the
[undivided color weights](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair).
At each vertex start with the two values
\[
                       H,\qquad C X^{2x_i-2\deg(i)-l_i}
\]
according as its color is zero or nonzero. Multiply
these pointwise by each child block's message. At the
root take the first entry plus \(q-1\) times the second.
The following rules show inductively that the messages
only depend on those two classes. They apply first to
binary colors at \(q=2^d\), hence as rational identities.

Write \(F=(F_0,F_1)\) for the function at a child and
\(y\) for the parent color. A bridge of length zero gives
\(F_0+d_y F_1\) where \(d_0=q-1\) and \(d_y=-1\)
otherwise. For positive length \(a\) it gives
\[
           P_a(F,y)=X^a(F_0+(q-1)F_1)+(1-X^a)F(y).
\]
Write \(W_a(y,z)=X^{a{\bf1}_{y\ne z}}\), allowing
\(a=0\) in this definition when a pair label is absent.

For a triangle let \(F,G\) be the child functions, \(a,b\)
the lengths to the parent and \(c\) the length between
the children. Let \(k\) count triple labels.

* If \(a=b=0\), use
  \[
     X^c(F_0+d_yF_1)(G_0+d_yG_1)
       +(1-X^c)(F_0G_0+(q-1)F_1G_1).
  \]
  The two characters cancel on equal child colors.
* If \(a=c=0\), sum the first child color against the
  character of the sum of the other two colors. This gives
  \[
                 (F_0-F_1)P_b(G,y)+qF_1G(y).
  \]
  Exchange children for \(b=c=0\).
* Otherwise all three lengths are positive. Put
  \(U(z)=F(z)W_{a-k}(y,z)\),
  \(T(z)=G(z)W_{b-k}(y,z)\), and let sums run over
  all colors \(z\). The message is
  \[
  \begin{split}
    X^k\left(X^{c-k}\sum U\sum T+
                (1-X^{c-k})\sum U(z)T(z)\right)\\
       +(1-X^k) W_{c-k}(y,0)\sum U(z)T(z+y).
  \end{split}
  \]
  Indeed the last term corrects the triple weight on
  zero total color. Sum over zero, \(y\) if nonzero,
  and the remaining nonzero colors. Addition of \(y\)
  swaps the first two classes when \(y\ne0\) and
  preserves the last class.

These are a constant number of Laurent polynomial
operations per block. Clear \(X-1\) once at each site
using \((X-1)H=X+X^3,\ (X-1)C=X+X^2\), then divide
out the accumulated factors at the root. The
[implementation](../scripts/jones-triangle-tree.py)
does this for the diagrams passing the coefficient test
and verifies the predicted divisors of the determinant.

## Checks and boundaries

The [checker](../scripts/jones-triangle-tree.py) verifies
the scalar, path and triple changes by rational series and
checks the assembled coefficients against full binary sums.
The [diagram command](../scripts/jones-sparse-cycles.py)
handles erasures, connected summands and the earlier tests.

~~~sh
python3 -S scripts/jones-triangle-tree.py
python3 -S scripts/jones-fifteen-triangles.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~

[Lean](../Proofs/JonesTriangleTree.lean) checks the length
alternatives, the local interaction inequalities, the
block bounds, and the arithmetic of the congruence and
the threshold. The diagram arguments and the coefficient
calculation are on paper.

For \(t\ge15\) the [determinant cut](jones-triangle-determinant.md)
uses the same recursion at \(X=1\) to prove detection.
Components of \(J\) with edges meeting several pairs
or having more than four vertices and
triangles sharing edges require additional arguments.
