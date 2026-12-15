# Jones detection with overlapping attachments

**Theorem (paper).** Suppose every negative crossing of
a classical knot diagram interlaces exactly two crossings,
both positive. Form \(G\) on their distinct neighborhoods
\(H_i\), joining two pairs when their members interlace.
Let \(J\) be the interlacement graph on the positive
crossings outside the pairs. Assume

1. no two triangles of \(G\) share an edge,
2. each component of \(J\) has at most four vertices.

Then \(V_K=1\) implies \(K\) is the unknot. Neither graph
has to be connected. The conditions apply to the original
diagram, before erasing opposite-sign twists. In particular
there is **no restriction on how many pairs an outside
positive crossing interlaces**.
The [twin reduction](jones-pair-twins.md) now removes
the size bound in condition 2.

The [component argument](jones-pair-components.md)
proves this with the additional hypothesis that every
nonisolated vertex of \(J\) meets at most one pair.
Here we show that a violation of that hypothesis on
a connected summand already forces a difference from
one by degree five of \(V_K(e^h)\). We use a local
substitution in the binary sum. It can produce two
triangles with a common edge, called a diamond. We give
the additional Taylor terms for a diamond explicitly.

## There is only one overlap

Work on a connected component of the full interlacement
graph with an overlap. Thus some component \(B\) of
\(J\) with edges has a vertex meeting two distinct
pairs \(i,j\). All components of \(J\) with edges are
triangles or squares. For such a component \(B\), let
\(T_i\) be the set of its vertices meeting \(H_i\).
As in the [attachment test](jones-pair-components.md#erasures-and-pairs-without-negatives),
a nonempty \(T_i\) consists of two or three vertices,
with two opposite in a square. We call \(B,i,j\)
an overlap if \(T_i\cap T_j\ne\varnothing\).
Multiple vertices in this intersection count just once.

Write \(V_K(e^h)=1+\sum_{j\ge2} c_jh^j\), and assume
\(c_2=c_3=0\). In the
[cycle rank identity](jones-positive-comparison.md#a-cycle-rank-obstruction)
let \(g\) count components of \(G\), \(\rho\) its cycle
rank, \(t_0\) its triangle count, and \(N\) the total
number of nonedges in the supports of vertices of \(J\),
counting multiplicity. For each pair let
\[
 x_i=(2\deg(i)+l_i+\chi_i-b_i)/2 ,
\]
where \(l_i\) is the number of incident outside positives,
\(\chi_i\) the internal edge bit of \(H_i\) and \(b_i\)
its negative multiplicity. Put
\[
 d=\sum_B(\#\{i:T_i\ne\varnothing\}-1)+N/2-g+1
\]
over components with edges. The identity gives
\[
         (\rho-t_0)+d+\sum_i (x_i-1)(x_i-2)/2\le1 .              \tag{1}
\]
The first term is nonnegative by edge disjointness.

Here is a useful interpretation of \(d\). Start with
the \(g\) components of \(G\). For each \(B\), take
a tree on the indices incident with it, adding one
link between the corresponding components per tree
edge. Add a further link per two occurrences of each
nonedge counted in \(N\). Each such count is even by
plane parity. Keep loops and parallel edges. These
links connect the components by connectivity of the
full graph. Their cycle rank is \(d\).

Choose the tree for \(B\) to contain the edge \(ij\)
of an overlap. This link can be dropped, since \(ij\)
is an edge of \(G\) or has its own nonedge link.
Even two distinct overlaps could both be chosen and
dropped, since two distinct edges on one set of indices
extend to a tree. Thus by (1) **there is just one
overlap**, and deleting its tree link leaves a tree.
Also \(\rho=t_0\), so the only simple cycles of \(G\)
are triangles, and all old \(x_i\) are one or two.

Let \(c=|T_i\cap T_j|\) at this overlap. There are two
possibilities.

* If \(i,j\) are in one component of \(G\), they must
  be adjacent. A nonedge link would give a loop.
* Otherwise there is just one nonedge link between
  them. Thus \(c\le2\). For \(c=1\) there is one
  additional isolated outside vertex of support
  \(\{i,j\}\).

Indeed any isolated outside vertex whose support
contains a nonedge has support of size two. A larger
support would give a loop, parallel edges or a triangle
of nonedge links in the remaining tree. Any further
pair meeting \(B\) must do so disjointly from \(T_i\)
and \(T_j\). This is possible only for a square with
\(T_i=T_j\) one opposite pair and the third attachment
the other opposite pair.

## Replacing the overlapping component

Use the [formal pair coordinates](jones-pair-components.md#why-the-enlarged-color-sum-is-valid).
Absorb isolated outside vertices of singleton support
into the signed lengths. Replace the other components
with edges by leaves or paths as in that proof. Use
a path of length two for every nonedge link except
the one between \(i,j\), which we handle here.
These replacements preserve the old \(x\)'s and
introduce only vertices of \(x=2\). All the remaining
outside labels away from \(B\) use edges or triangles,
apart from the possible extra copy of \(ij\) above.

We will add a vertex \(p\) of \(x_p=3\) and edges
\(ip,jp\). There may be one further bridge from \(p\)
to a vertex of \(x=2\). In each case keep the old
\(x\)'s. A label \(uv\) means a positive crossing
with support \(\{u,v\}\), and likewise for triples.

**Common twins.** If the intersection contains two
vertices which are opposite in a square, or any two
in a triangle, take these as \(H_p\). Both meet
\(H_i,H_j\), and the rest of \(B\) sees both members
of \(H_p\). If there is a third attachment at \(k\)
take the other opposite pair as \(H_q\), with edges
\(pq,qk\) and \(x_q=2\). Otherwise the remaining
vertices of \(B\) become labels involving \(p\) and
the old pairs they see, with singletons absorbed as
usual. In a triangle this gives
\(2x_p=4+1+1\) from degree, internal edge and one
outside crossing. In a square it is \(4+2\) or \(6\).
The label pairings and the bits of the new twins
give the binary formula as for an ordinary new leaf.

**One common vertex.** Add labels \(ip,jp\) and
**subtract one label \(ij\)**. In the nonadjacent
case this cancels precisely the extra copy of \(ij\).
In the adjacent case we allow a signed multiplicity
\(-1\) on the pair label even when other labels use
these two endpoints.

**Two adjacent common vertices in a square.** The
two attachments each have size three, with different
omissions in opposite parts of the bipartite graph
of the square. Add just the label \(ip\).

Here are the graph and length checks. The checkerboard
bits \(\sigma_i=\delta_{u_i}+\chi_i\) at a member
\(u_i\in H_i\) satisfy, for \(z\in T_i\),
\[
             \sigma_i+\delta_z=1+|N_B(z)\cap T_i|\pmod2 .
\]
This follows by counting common neighbors, as other
pairs contribute evenly. In the one-common-vertex
case the two intersection counts have the same parity
(both one for a triangle, zero and two for a square).
Thus \(\sigma_i=\sigma_j\). On an edge \(ij\) the
old isolated labels using both endpoints have even
total by plane parity including the common vertex.
Subtracting one makes it odd. In the last case the
two counts at a common vertex are one and two, so
\(\sigma_i\ne\sigma_j\), and no isolated label can
use both endpoints. In both cases place \(p\) on
side \(\sigma_i\). All positive or negative nonzero
edge lengths are odd, with evenly many zero lengths
on each cycle.

## The two color identities

We prove the two substitutions without common twins,
keeping both boundary colors fixed. Use the
[color formula](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
with \(q=2-X-X^{-1}\), \(I(u)={\bf1}_{u\ne0}\),
\(\lambda(u)=X^{I(u)}\), \(\psi(u,v)=(-1)^{u\cdot v}\).
Write
\[
 C=(1-X^2)/q,\quad H=C+X^2,\quad
 Z=H+(q-1)CX^2,\quad \mu(0)=H,\quad \mu(z)=C\ (z\ne0).
\]
Use \(u,v\) for the colors of \(\beta_i,\beta_j\).
Include in the local weight the factor
\(X^{-|T_i|I(u)-|T_j|I(v)}\), so the parts of the
site powers depending on \(x_i,x_j\) are unchanged.
Factor out the ordinary edge character for \(ij\)
if adjacent, and all outside contributions, including
the characters due to their labels. The following
table gives the remaining weight. Sum the displayed
numerator over \(e,f\), and divide by \(q\) and the
power in the last column. Write \(L_e=\lambda(e)\).

| Component and overlap | Numerator | Power |
|---|---|---|
| Triangle, one common | \(L_e L_f L_{e+f}\psi(e,v)\psi(f,u)\) | \(X^{2I(u)+2I(v)}\) |
| Square, one common | \(L_e L_{e+v}L_f^2\psi(e+u,f)\) | \(X^{2I(u)+3I(v)}\) |
| Square, two adjacent common | \(L_e L_{e+v}L_f L_{f+u}\psi(e,f)\psi(u,v)\) | \(X^{3I(u)+3I(v)}\) |

For the first square take \(i\) to have the smaller
attachment. Choose \(e,f\) to be the coordinates of
crossings meeting just \(i\) and just \(j\) in \(B\).
They interlace. The remaining labels in \(B\) are
as displayed, by their pairings. To check the
characters, the matrix on the labels
\(\alpha,\beta,(e,f)\) has blocks
\[
     \begin{pmatrix}G&1&D\\1&0&0\\D^t&0&R\end{pmatrix},
 \qquad R=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\]
where the off-diagonal ones stand for identities
and \(D\) selects \(i,j\) respectively. Its inverse
has blocks \(G+DRD^t,DR,R\) at \(\beta\beta\),
\(\beta(e,f)\), \((e,f)(e,f)\). Add the label outer
products. In the first two rows the result has an
additional \(uv\) character from \(DRD^t\), **which
is precisely the character for the subtracted label**
on the replacement side. We cancel this factor on
both sides of the comparison. In the last row it
is retained, as shown. The remaining characters are
exactly those in the table. These coordinates respect
the bipartition. For the triangle put \(e,f\) opposite
\(u,v\). For either square put \(e\) on the side of
\(v\) and \(f\) on the other side. The characters and
labels then have the required types after combining
all contributions at \(uv\).

For the first two rows the proposed replacement has
remaining weight
\[
 X^{-2I(u)-2I(v)}\lambda(u+v)^{-1}
                  \sum_z\mu(z)\lambda(z+u)\lambda(z+v).          \tag{2}
\]
Indeed at \(p\) the exponent \(2x_p-2\deg(p)-l_p\)
is zero. At each end the new degree costs two,
and the two changes in label count cancel. In the
last row the replacement gives
\[
 X^{-3I(u)-2I(v)}
           \sum_z\mu(z)\lambda(z)\lambda(z+u)\psi(z,v).          \tag{3}
\]
This time the exponent at \(p\) is one.

For details of the sums put \(F=-X-X^2-X^3\).
For (2) and the first two rows the common values
according to \(u,v\) are
\[
 \begin{array}{c|cccc}
 &0,0&\text{one active}&u=v\ne0&0\ne u\ne v\ne0\\ \hline
 & Z & X^{-2}F & X^{-4}F & X^{-4}(-X-2X^2).
 \end{array}
\]
For the triangle expand the three weights together as
\[
 X^3+(X^2-X^3)({\bf1}_{e=0}+{\bf1}_{f=0}+{\bf1}_{e=f})
                  +(1-3X^2+2X^3){\bf1}_{e=f=0}.
\]
For the first square sum \(f\) to obtain \(\mu(e+u)\),
including \(1/q\). For either square and for the
replacements use
\[
 \sum_e\lambda(e)\lambda(e+v)=
        \begin{cases}qH&v=0,\\qXC&v\ne0.\end{cases}
\]
For the last row and (3) the first two values remain
\(Z,X^{-2}F\), and for both active the result is
\[
               -X^{-3}\big(1+(1+X)\psi(u,v)\big).
\]
Indeed for \(v\ne0\) the character sum over \(e\)
in that row, before division by \(q\), gives
\(qX^2{\bf1}_{f=0}+X(1-X)(1+\psi(v,f))\).
This proves all the identities.

## The reduced graph

The new graph is connected. If \(ij\) was missing,
the path \(i,p,j\) replaces the corresponding tree
link. Otherwise we have added a triangle \(ijp\).
In both cases all other links join separate components
as a tree. Thus the blocks are bridges and triangles,
with just one possible exception. When \(ij\) was
already in a triangle \(ijk\) we get a diamond with
common edge \(ij\) and tips \(p,k\). Every other block
meets this one in at most one vertex. Write \(m,n,t\)
for the new numbers of edges, vertices and triangles.
Then \(m-n+1=t\).

We have \(\sum x_i=m\). Before promotion the difference
\(m-\sum x_i\) is the number of nonsingleton components
of \(J\), by the [second coefficient](jones-sparse-triangle.md#interlacing-positives-outside-the-pairs).
Each leaf or path for such a component adds one more
to \(\sum x_i\) than to \(m\). So does the replacement
of \(B\), which adds three to the sum and two edges,
or five and four if there is another attachment. The
paths representing pairs of isolated outside crossings
add two to both. Thus with \(r_i=x_i-1\), we have
\(r_p=2\), exactly \(t-3\) marks \(r_i=1\), and all
other values zero. In particular \(t\ge3\).

## The extra terms of a diamond

Write \(a_e\) for the signed number of labels containing
edge \(e\), including triples, and for each triangle put
\[
             b=\sum_{e\subset\Delta} a_e-2k_\Delta
\]
where \(k_\Delta\) counts its triple labels. The
[centered expansion](jones-many-triangles.md#the-two-coefficients)
applies with the vertex powers and the scalar change
for [one \(x=3\)](jones-triangle-tree.md#rooting-at-three-and-changing-the-coefficient).
It also works for \(a_{ij}=-1\). In the formulas for
nonzero odd length simply substitute \(-1\), so the row
correction \(Q_a=3(a^2-1)/4\) is again zero. Separating a
triple into its three divided pair weights is valid even
when a signed label has been subtracted on one side.

To use those formulas for a diamond do the following.

* Count each actual edge and each path once. Count
  a triangle with a marked leaf once for **each** edge
  from the triangle to that marked vertex. For the
  \(Q_a\) correction on the shared edge count both
  two-edge returns, contributing \(-16Q_a/3\) in
  degree five.
* Use the term \(-24\) for two triangles sharing
  **only** a vertex. Omit it for the two triangles of
  the diamond.
* For a diamond with triangle lengths \(b_1,b_2\)
  and \(W=\sum_{u\in\{i,j,k,p\}} r_u\) include
  \[
                 (6,\ -96-9(b_1+b_2)+12W)                       \tag{4}
  \]
  in degrees four and five respectively.

Here is the calculation of (4). A connected selection
of centered edges with minimum degree two uses at most
five vertices through degree five. Inside the diamond
the extra possibilities are the square and the full
diamond. Outside it the only further possibility
involving the diamond is two triangles meeting at one
vertex, by the block tree. A selected path to a marked
leaf or one or two insertions on a triangle are already
included by the ordinary rules.

Write \(a=a_{ij}\), and \(s\) for the sum of the four
outer lengths. The pure square contributes
\((18,24-3s)\). The five-edge product contributes
\[
                         (-12,-120-18a-6s).                      \tag{5}
\]
To see this use the
[three-color rule](jones-many-triangles.md#other-cycles-and-their-intersections).
Since \(q=4+O(h^2)\), the constant and linear terms in
the color counts can be computed at four colors. Indeed
the tests and the character sums give polynomials in
\(q\) after clearing denominators that are units here.
Permute the three active colors on one side as in that
rule. At two active colors the centered kernel \(R_e\)
and the mass at each active color have expansions
\[
 \begin{split}
 R_e&=\begin{cases}
           -2+(4+a_e)h+O(h^2)&\text{different},\\
           -(4+2a_e)h+O(h^2)&\text{equal},
          \end{cases}\\
 \pi(y)&=-\tfrac12 h(1+3h)+O(h^3).
 \end{split}
\]
This holds also for character edges with \(a_e=0\).
At one zero end \(R_e=-2h+O(h^2)\), and at two
zero ends \(R_e=O(h^2)\).

* There are six proper colorings with all colors
  active. They give \(-12\) in degree four and
  \(-12(12-10-(a+s)/2)\) in degree five.
* If only the central edge has equal colors, there
  are twelve choices, contributing \(-48-24a\) to
  degree five. For a prescribed outer edge alone
  there are six choices giving \(-24-12a_e\).
* Only a tip can be zero at order five. Each choice
  of tip leaves six proper colorings of the other
  triangle, contributing \(24\) in all per tip.

This gives (5). Inserting one vertex factor in either
of the two products adds \(2W\) times the leading
coefficient to the fifth term.

Finally each correction restoring triples on one
triangle can pick up the two centered edges to the
opposite tip. The multiplier after the sum at that
tip is \(-2h(1+{\bf1}_{y_i=y_j})\) at first order.
Indeed one color is possible for different colors
at \(i,j\), two for equal, with factor
\((-h/2)(-2)^2\) per choice. For \(l\) copies of the
triple the [correction bracket](jones-many-triangles.md#triangles-and-marks)
has linear coefficient \(16l\), of which \(8l\)
comes from agreement on \(ij\). These are \(4l\)
for all equal and \(4l\) for each of the three choices
of equal pair. The nonsumming distinct case has a
factor \(q-4\), also after weighting by agreement.
With prefactor \(-3h^3/8\) this gives
\((-3/8)(-2)(16l+8l)=18l\) at order five.
Two corrections together need four active vertices
and two extra powers, since the nonsumming exceptions
vanish at \(q=4\). A single extra centered edge to
a leaf integrates to zero. This accounts for every
new correction. Adding the terms gives (4), since
\(b_1+b_2=2a+s-2(k_{ijp}+k_{ijk})\).

## The bound at the new vertex

Use \(\mathcal D=c_5-6c_4\). The scalar change at
\(p\) gives \(-102+6\cdot12=-30\). All \(Q_a\) terms
have nonpositive contribution since \(r_u+r_v\le3\)
and any nonzero cost has \(a\ge3\).

For each triangle, count its own terms including the
one-edge and two-edge paths inside it. Write \(w\)
for its sum of \(r\)'s. At \(b=1\) the upper bound is
\[
 T(u,v,z)=-66+12w^2+12w+
       \sum_{\{d,e\}\subset\{u,v,z\}}
               \big(-12de(d+e-1)-24de\big),                    \tag{6}
\]
where \(u,v,z\) are the values at the three corners
and the sum uses positions, including repeated values.
This follows from [the block calculation](jones-triangle-tree.md#rooting-at-the-zero-of-x).
It remains an upper bound for \(b\ge3\), since the
increase is at most
\[
      -27(b-1)-9(b^2-1)/4+3b^2/2+24(b-1)<0
\]
for \(w\le4\) and \(k_\Delta\le b\).

Here are the length checks in the signed case. The
triangle \(ijp\) then has outer lengths one and no
triple, so \(b\ge1\). For \(ijk\) if \(l=k_{ijk}>0\)
then both outer lengths are odd and at least \(l\),
and \(a_{ij}\ge l-1\). If \(a_{ij}=l-1\) then \(l\)
is even so both outer lengths are at least \(l+1\).
Thus \(b\ge l\) as required. With no triple the
only possible negative \(b\) is \(-1\), from lengths
\((-1,0,0)\) on \(ijk\). Substituting in
[the triangle formula](jones-many-triangles.md#triangles-and-marks)
adds \(54-12w\) to (6).

### Root charges

Root the incidence tree at \(p\), treating any diamond
as a single block. At a vertex \(u\) use the value
\[
 h_u(Q)=\#\{\text{triangles of }Q\text{ through }u\}
                -\sum_{v\sim u,\ uv\in Q}r_v
\]
for an incident block \(Q\). The interaction between
two blocks here is \(-24h_u(Q)h_u(Q')\), just as for
[ordinary blocks](jones-triangle-tree.md#distributing-the-interaction-at-a-vertex).
Indeed this counts the pairs of triangles, marked
leaves and two-edge paths crossing between blocks.
Only the triangle terms and single edges matter in
this interaction. The extra term (4) starts in degree
four, so a marked leaf or second cycle attached to
it would cost at least six orders.

At a nonroot vertex let \(h\) be the value for its
parent block, and let \(a',b'\) count child blocks of
values \(1,-1\). Child blocks are ordinary triangles
or bridges with all \(r\)'s zero or one. We have
\(-2\le h\le1\), including in a diamond, where
\[
     h_i=-r_j-r_k,\qquad h_j=-r_i-r_k,\qquad
                  h_k=h_p=1-r_i-r_j .
\]
The total interaction is
\(12(h^2+a'+b'-(h+a'-b')^2)\). At an unmarked vertex
it is at most \(24(a'+b')+24{\bf1}_{h=-2}\), by the
[unmarked estimate](jones-triangle-tree.md#distributing-the-interaction-at-a-vertex)
with signs reversed. At a mark it is at most
\(9a'+15b'+12h^2-3h\).

Charge the multiples of \(a',b'\) to the child
blocks, and the rest to the parent block. Also subtract
24 per marked child, restoring \(24(t-3)\) in the
total. Thus every block below the root blocks costs
at most \(-33\) per triangle and zero per bridge, by
the ordinary block table in the same estimate.
The charge at a child of a root block, including
the subtraction, is at most 30, and nonpositive
for \(h\ge-1\). Indeed at \(h=-2\) it is 24 without
a mark or \(48+6-24=30\) with one.

A root bridge to an unmarked child therefore gives
at most 24, and to a marked child at most
\(-48+30=-18\). If there is a root triangle or
diamond the only possible further root block is a
bridge to a mark from the third attachment. Its
interaction adds at most 24, giving at most six
in total from this bridge.

### Three possibilities

* If the root meets only bridges there are at most
  three and their mutual interactions are nonpositive.
  Therefore
  \[
               \mathcal D\le-30+24(t-3)-33t+72<0.
  \]
* For a root triangle \(T(2,r_i,r_j)\) has values
  \(6,-18,-54\) for \(r_i+r_j=0,1,2\). Thus
  \[
         \mathcal D\le-30+24(t-3)-33(t-1)+6+60+6<0.
  \]
* For a diamond start with the two triangle bounds.
  The bound at \(ijk\) is nonpositive even with the
  possible \(54-12w\) correction, by (6) at the four
  mark counts. Put \(u=r_i+r_j\), \(v=r_k\). In
  addition to (4) undo the duplicate one-edge path
  on \(ij\), add the two paths from \(p\) to \(k\)
  and include the four attachments of a tip to the
  opposite triangle. Since \(b_1+b_2\ge0\), these
  extras in \(\mathcal D\) are at most
  \[
   -96+12(2+u+v)-36+12r_i r_j-96v+48(2+v)
              =-12+12u-36v+12r_i r_j .
  \]
  Adding \(T(2,r_i,r_j)\) gives at most \(-6\)
  in all three cases for \(u\). Only \(i,j\) may
  have positive child charges. Therefore
  \[
         \mathcal D\le-30+24(t-3)-33(t-2)-6+60+6<0 .
  \]

All three inequalities use \(t\ge3\). Consequently
an overlap forces \(\mathcal D<0\) when the second
and third coefficients vanish. This proves the
theorem by [multiplicativity on summands](jones-sparse-negative.md#the-remaining-graphs)
and the [case without overlaps](jones-pair-components.md).

## Example and checks

The fifth order is needed even in the overlapping
case. Take the word
\[
  0\,3\,4\,2\,9\,3\,4\,9\,7\,5\,6\,7\,8\,1\,0\,8\,5\,6\,2\,1 .
\]
Expand \(0,1,2,3,4\) by the
[pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
with internal bits all zero and negative lengths
\(5,5,6,3,3\) respectively. Keep the others positive.
The two triangles on pairs are \(012,234\).
The outside triangle \(567\) meets both 0 and 1
at 5 and 6. The [checker](../scripts/jones-overlapping-pairs.py)
verifies the plane word test and evaluates the entire
binary sum for this 37-crossing example, giving
\[
                         V(e^h)=1-210h^5+O(h^6).
\]

The checker also tests both color identities on
binary color spaces, and compares the diamond
calculation with exact binary sums at six fixed
length and mark choices, including signed lengths
and triples on both triangles. The
[diagram command](../scripts/jones-sparse-cycles.py)
includes the overlap substitutions.

~~~sh
python3 -S scripts/jones-overlapping-pairs.py
python3 -S scripts/jones-sparse-cycles.py --self-test
~~~

[Lean](../Proofs/JonesOverlappingPairs.lean) checks
the local arithmetic, the charge bounds and the last
inequalities. The graph reductions, the color identities
and the derivation of the Taylor terms remain on paper.
For larger components of \(J\) see the
[directed cut argument](jones-pair-twins.md#a-sharper-variation-bound).
