# Three odd components suffice for nonvanishing

**Theorem (paper).** Let \(P\) be a connected simple planar
graph with nonzero integer edge rates. If the subgraph of
odd rates has at most three components, including isolated
vertices, its [all-terminal reliability polynomial](jones-reliability.md)
is nonzero. More precisely, the order at \(y=-1\) is at most
**eight**.

Consequently, on a spanning line of twists at the distinct
binary labels of a knot diagram of genus \(g>0\), no fixed
Jones polynomial occurs infinitely often if the odd rates
have rank at least \(2g-2\). Divide out the common gcd of
the rates first. Indeed the graph of moving labels from
the [reliability reduction](jones-reliability.md#the-graph-of-active-labels)
is a simple planar graph on \(2g+1\) vertices. The number of
odd components equals \(2g+1\) minus the odd rank. The bound
on order applies to the graph **after** division.

We finish the [sign character argument](jones-odd-components.md),
which proves the result through degree five unless there
are exactly three odd components \(A,B,C\) with all three
totals between components zero. In that case degree four
restricts the possible vertex sums, degree six forces them
all to vanish, and degree eight gives a contradiction.
Only the last two steps use planarity.

## Conventions and signs

Write \(n=|V(P)|\), put \(y=-e^{-h}\) and divide by the unit
\(y^{\sum a_e}\) as [before](jones-odd-components.md#the-graph-calculation).
Partition each of \(A,B,C\) into parts. For parts \(U,W\)
in different components write \(m(U,W)\) for the total rate
between them, allowing zero. The same notation applies to
arbitrary subsets on different sides.

For each choice of partitions take the sum \(K\) of products
over connected spanning subgraphs on the parts, with edges
**only between different original components** and weight
\(e^{h m(U,W)}-1\). Multiply by \(\prod_U C_U(h)\), the
connected sums within the parts. Adding over partitions
gives \(C_P(h)\) by the partition identity. Recall that

* with \(l\) parts, \(K\) starts in degree at least \(l-1\)
  with the weighted tree sum in the rates,
* \(\prod_U C_U(0)\) has sign \((-1)^{n-l}\) if each part
  is connected by odd edges, and vanishes otherwise.

We can discard any term with a part disconnected in the
underlying graph. Thus we can contract each part in the
plane. The resulting simple planar graph includes every
edge of nonzero aggregate between components. It also has
at least \(l-3\) edges within the three components, since
each was connected by odd edges. For \(l\ge3\) this leaves
at most \(2l-3\) edges **between** them. This bound applies
even if some rates cancel in the contraction.

A **margin** from \(A\) to \(B\) is the function
\(v\mapsto m(\{v\},B)\) on \(A\). Call a pair balanced if
the margins in both directions vanish. For a balanced pair
all matrices of rates on parts have zero row and column sums.

We will detect nonzero functions of total zero by cuts of
a fixed spanning tree of odd edges in each component. The
sums on the two sides of a cut are opposite. If every cut
sum vanishes then the function vanishes, by subtracting
child subtrees from parent subtrees. In particular a nonzero
balanced matrix has a nonzero sum across some pair of tree
cuts. If two distinct edges of one tree are cut together,
the three parts can be numbered with parts 1 and 2 at the
two ends of the resulting path. Their sums are among the
two choices of side at the original cuts.

## Degree four leaves at most one pair with nonzero margins

The original three-part term is zero. For four parts, split
\(A\) in two, with one part sending \(r,u\) to \(B,C\).
The other sends \(-r,-u\). The connected sum begins with
\(-r^2u^2 h^4\) by the
[two-row formula](jones-odd-components.md#two-sides-and-the-fourth-powers).
Permutations of \(A,B,C\) are understood throughout.

For five parts the tree sum is a square. Use the weighted
Laplacian and ground at the unsplit \(C\). In its quadratic
form use one common potential per component \(A,B\) and
two deviations, one for each part beyond the first in its
component. In each component choose one reference part
with zero deviation. This is a unimodular change of basis.
The common-potential block vanishes by the three zero totals,
so the cofactor is
\[
           \det\begin{pmatrix}0&D\\D^t&*\end{pmatrix}=\det(D)^2.
\]
Here are the two possibilities.

* For a split of \(A\) into three, let parts 1 and 2 send
  \(r_i,u_i\) to \(B,C\). Column \(i\) of \(D\) is
  \((r_i+u_i,-r_i)^t\).
* For splits of \(A,B\) in two each, use one part of \(A\)
  sending \(r,u\) to \(B,C\) and one part of \(B\) sending
  \(s,v\) to \(A,C\). The columns are \((r+u,-r)^t\)
  and \((-s,s+v)^t\). The determinant is \(rv+us+uv\).

These terms all have sign \((-1)^{n-5}\) after including
the internal factors, or vanish. More parts cannot contribute.
Suppose the coefficient vanishes. No component can send
nonzero margins to two others. Indeed choose a tree cut
witnessing each. If they coincide the four-part term is
nonzero. Otherwise cut both edges. At the two end parts
we have \(r_1u_2\ne0\) and \(u_1=r_2=0\) by the four-part
test, giving a nonzero determinant. Also two distinct source
components cannot send nonzero margins on distinct unordered
pairs. In the second bullet \(ru=sv=0\), so exactly one of
\(rv,us,uv\) would be nonzero on witnessing cuts.

We can therefore name the components so that **\(AC\) and
\(BC\) are balanced**. It remains to examine \(AB\).

## Degree six forces the last pair to be balanced

First select the edges between the parts of \(A\) and \(B\).
Suppose there were \(d\) parts on this side and they now
form \(w\) connected groups, at a cost of at least \(d-w\)
orders in \(h\). Write \(t\) for the number of parts of
\(C\). The remaining connected sum between these groups
and \(C\) has zero margins. It vanishes for \(w=1\) or
\(t=1\), has order at least \(w+t\), and for a side of
size two has order at least twice the other size, by the
[two-side calculation](jones-odd-components.md#two-sides-and-the-fourth-powers).

Through degree six only \(w=t=2\) matters. Indeed every
other possibility requires at least six orders just for
the remaining sum. With no \(AB\) edges selected it would
then have \(w=d\le3\), leaving at least one of \(A,B\)
unsplit and isolated from \(C\).

For \(w=t=2\) the remaining sum begins with
\(-x^4 h^4+O(h^6)\), where \(x\) is the rate from one
group to a chosen part of \(C\). It is identically zero for
\(d=2\). We need only \(d=3,4\).

**Three parts on the first side.** Split \(A\) into two
parts sending \(r,-r\) to \(B\) and \(x,-x\) to the chosen
part of \(C\). Either way of joining one part to \(B\)
gives the same remaining sum. The two edge weights add to
\(e^{hr}+e^{-hr}-2\), so \(K\) starts in degree at least
six with coefficient \(-r^2 x^4\).

**Four parts, split \(3+1\).** Let the three parts of \(A\)
send \(r_i\) to \(B\) and \(x_i\) to the chosen part of
\(C\). Both triples sum to zero. Two edges to \(B\) must
be selected at this order, leaving part \(i\) alone. The
coefficient in degree six is
\[
                    -\sum_i x_i^4 r_j r_k ,
       \qquad \{j,k\}=\{1,2,3\}\setminus\{i\}.                  \tag{1}
\]
If all six entries were nonzero the three parts would all
be adjacent to \(B\) and both parts of \(C\), giving
\(K_{3,3}\) in a planar graph. If \(x_i=0\), (1) is
\(x_j^4 r_i^2\). If \(r_i=0\), it is \(x_i^4 r_j^2\).
In both cases it is nonnegative.

**Four parts, split \(2+2\).** Let the two parts of \(A\)
send \(x,-x\) to the chosen part of \(C\) and the two
parts of \(B\) send \(z,-z\). If \(xz\ne0\), eight of the
at most nine edges between components are already used.
There cannot be a single nonzero \(AB\) entry since their
sum is zero. Thus no term contributes. If \(z=0\) and
\(x\ne0\), the two parts of \(A\) must remain separate
to contribute. Each part of \(B\) then attaches to one part
of \(A\). If their totals toward \(A\) are \(s,-s\), the
sum of the two-edge products in the rates is \(-s^2\).
The coefficient is \(x^4 s^2\). Exchange \(A,B\) if needed.
When \(x=z=0\) the remaining sum is zero.

In particular each \(K\) here starts in degree at least six,
so no derivatives of the internal factors are needed.
After multiplication all contributions have sign
\((-1)^{n-6}\) or vanish.

Suppose a margin from \(A\) to \(B\) is nonzero. By
connectivity, \(C\) has an edge to \(A\) or \(B\).
If it has an edge to \(B\), cut the trees on \(B,C\) to
witness the nonzero balanced matrix, and the tree on \(A\)
to witness its margin. The \(2+2\) case with roles exchanged
is strictly positive before the internal factors. Otherwise
witness the \(AC\) matrix and the margin by tree cuts.
If the two cuts on \(A\) coincide, the three-part calculation
on that side is strict. If any single cut on \(A\) witnesses
both, use it instead. In the remaining case cut both edges.
One end has \(r_i\ne0,\ x_i=0\) and the other \(x_j\ne0\).
Then (1) is strictly positive. All chosen parts are connected
by odd edges. This proves that vanishing through degree six
forces **all three pairs to be balanced**.

## Degree eight when all pairs are balanced

Now a singleton part comprising an entire component would
be isolated. Thus \(l\ge6\). The three component indicators
lie in the kernel of the weighted Laplacian in the rates,
by the zero margins. The tree sum is zero, so \(K\) has
order at least \(l\). Only \(6\le l\le8\) needs consideration.

Each nonempty pair of components in the support of the
contracted rates uses at least four edges, since each
non-isolated vertex there has degree at least two. Exactly
five edges are impossible, since they would allow at most
two vertices on either side. Four edges give a four-cycle
with alternating opposite rates.

### When all three pairs occur

The bound \(2l-3\) forces \(l=8\) and three four-cycles.
Every part must occur in them, so the part counts are
\(4,2,2\) or \(3,3,2\). In the first case the four parts
of \(A\) divide into two seeing only \(B\) and two seeing
only \(C\). In the second, one part of \(A\) and one part
of \(B\) see only \(C\). Thus in either case two degree-two
vertices have the same neighbors, the two parts of \(C\).

For each such vertex, choosing both incident edges joins
the two parts of \(C\). After contraction all their remaining
edges to any given outside vertex sum to zero in the rates,
so the resulting connected sum is zero. There are other
vertices outside this contraction. Choosing exactly one
incident edge attaches a leaf and contributes the factor
\(e^{h x}+e^{-h x}-2=O(h^2)\). Remove that vertex and repeat
with the other one. The remaining six vertices cost at least
five more orders. Thus \(K=O(h^9)\).

### When only two pairs occur

Name them \(AB,AC\), with \(p,q,r\) parts respectively in
\(A,B,C\). For any partition \(\pi\) of the \(p\) parts of
\(A\), let
\(\mu(\pi)=(-1)^{|\pi|-1}(|\pi|-1)!\).
Then
\[
  K=\sum_\pi\mu(\pi)
       \prod_{W\ \text{part of }B\ \text{or }C}
       \left(\sum_{U\in\pi}(e^{h m(U,W)}-1)\right).             \tag{2}
\]
A block \(U\) stands for the union of its parts. To see the
identity, attach each \(W\) to a nonempty selection within
just one block of \(\pi\). For a fixed edge choice this
requires that \(\pi\) coarsen the induced connectivity on
the \(A\) parts. The sum of \(\mu\) over such coarsenings
is one for connected choices and zero otherwise. Indeed it
is the linear coefficient of \(z^k\) for \(k\) connectivity
classes, by grouping colorings into equal-color blocks and
taking the linear coefficient of the falling factorials.

Each factor is \(O(h^2)\) because \(m(A,W)=0\), so we need
only \(q=r=2\). Let \(x_i,y_i\) be the rates from part \(i\)
of \(A\) to the first parts of \(B,C\), respectively.
The rates to their second parts are \(-x_i,-y_i\).
Each vector sums to zero. Set
\[
              Q_\pi(x)=\tfrac12\sum_{U\in\pi}
                              \left(\sum_{i\in U}x_i\right)^2 .
\]
By (2) the coefficient of degree eight in \(K\) is
\[
             L_p=\sum_\pi\mu(\pi)Q_\pi(x)^2 Q_\pi(y)^2 .
\]

* For \(p=2\) this is \(-x_1^4 y_1^4\).
* For \(p=3\) it is
  \[
       \tfrac12\left(\sum_i x_i^4\right)\left(\sum_i y_i^4\right)
                    -\sum_i x_i^4 y_i^4 .
  \]
  Indeed \((\sum_i x_i^2)^2=2\sum_i x_i^4\) for a triple
  of sum zero. At least one entry of \(x\) or \(y\) vanishes,
  since otherwise we have twelve edges between components
  and at most eleven are possible. If \(x_i=0\) the expression
  reduces to \(x_j^4 y_i^4\) for either \(j\ne i\). Thus
  \(L_3\ge0\).
* For \(p=4\) we claim \(L_4=0\). There are at most thirteen
  edges between components, so the sizes of the supports of
  \(x,y\) add to at most six. Here are the details.

Write \(d_{ij}(\pi)\) for the indicator that \(i,j\) are
separated by \(\pi\). The sum against \(\mu\) of a product
of these indicators equals the linear coefficient of the
chromatic polynomial of the graph of those pairs, including
isolated vertices. This follows by the same grouping of
colorings as in (2). In particular the sum is zero on a
disconnected graph, and is \(-1\) for a tree on four vertices.

If \(x\) is supported on at most three indices, \(Q_\pi(x)^2\)
is a linear combination of separation indicators. Restrict
to a triple containing the support. The coefficient of
\(d_{ij}\), with third index \(k\), is
\((x_i^4+x_j^4-x_k^4)/2\). Check by separating none, one
or all three indices, using the triple identity above.
When both supports have size at most three, the product
therefore uses at most two edges and gives zero.

Otherwise one support has size four and the other at most
two. Say \(x\) is supported on \(1,2\), giving
\(Q_\pi(x)^2=x_1^4 d_{12}\). Now
\[
                       Q_\pi(y)=-\sum_{i<j}y_i y_j d_{ij}.
\]
In the product only trees containing \(12\) can contribute.
Contract \(12\). The other two edges, in either order,
give twice the tree sum on three vertices with pair weights
\(z_i z_j\) for \(z=(y_1+y_2,y_3,y_4)\), up to the common
factor \(-x_1^4\). This is zero since that tree sum is
\(z_1 z_2 z_3(z_1+z_2+z_3)\). This proves the claim.

### Strictness

All contributions in degree eight have sign \((-1)^{n-7}\)
or vanish. To find a strict one, choose two nonempty pairs
\(AB,AC\) of the original graph, possible by connectivity.
Choose cuts in fixed odd spanning trees witnessing both
balanced matrices. If one cut on \(A\) works for both
chosen cuts on \(B,C\), the \(p=2\) term is strict. Otherwise
cut the two different edges on \(A\). One end part \(i\)
has \(x_i=0,\ y_i\ne0\) and the other end \(j\) has
\(x_j\ne0\). The \(p=3\) term is strict. In either construction
the \(BC\) rates between parts must all vanish, since three
nonempty pairs would require eight parts. The internal
factors at zero are nonzero by construction. This proves
the theorem.

The order bound is sharp. Take three disjoint odd edges of
rate one as \(A,B,C\), join \(A\) to \(B\) and \(A\) to
\(C\) by four-cycles of alternating rates \(2,-2\), and
add no other edges. This is two copies of \(K_4\) glued
along the edge \(A\), hence planar. Only the partition into
single vertices contributes. Formula (2) gives exactly
\(-(e^{2h}+e^{-2h}-2)^4\).

## Checks and scope

[Lean](../Proofs/JonesOddComponents.lean) checks local identities
including the two cases of (1), the triple fourth powers,
the sign calculation for \(L_3\) and the contracted triangle
for \(L_4\). An [independent calculation](../scripts/jones-odd-components.py)
checks nine symbolic expansions and two signed examples,
including the full Laurent sum for the sharp example.

~~~sh
python3 -S scripts/jones-odd-components.py
~~~

It uses the sum over all vertex partitions, weighting each
by its Möbius coefficient and the exponential of its internal
rate sum, with the corresponding sign for odd edges.
The planar reductions and the proof that a strict contribution
always occurs are on paper. For arbitrarily many odd
components the [tree formula](jones-odd-tree.md) gives
an exact order in a different class. The question of
isolated Jones-one knots is separate.
