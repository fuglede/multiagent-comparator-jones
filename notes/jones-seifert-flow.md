# A binary formula and exact support for all crossing twists

A diagram of Seifert genus \(g\) gives a binary vector space of
dimension \(2g\). The data needed for its **entire ordinary
Jones polynomial** are an alternating form on this space and
one signed integer for each distinct nonzero crossing label.
There are at most \(6g-3\) such labels when \(g>0\).
[At most seven distinct labels](jones-seven-labels.md) suffice
for actual unknot detection regardless of their multiplicities.
For independent labels with nonzero totals, the
[local sign argument](jones-independent-six.md) excludes Jones
one in genera one through six. A
[sharp determinant bound](jones-independent-squares.md)
applies in every genus under a local degree condition.
The [canonical genus theorem](jones-genus-two-cover.md) also
gives detection at binary rank at most four. The same
formula evaluates arbitrary antiparallel full twists at every
crossing just by changing the integers.

More precisely, as a polynomial in the crossing weights,
the support consists **exactly of the bridgeless edge sets
of the Seifert graph**, including the empty set. All coefficient
polynomials have degree at most \(2g\) in the squared loop
value. Their constant terms have a prescribed sign and a
combinatorial interpretation. This gives another way to approach
[the twist loci](jones-twist-loci.md), including individual
Jones-one points. A [second formula](jones-subspace.md) gives
explicit coefficients by summing over binary subspaces.
An [integral lift](jones-checkerboard-lift.md) recovers the
signed evaluation at \(-1\) from a \(2g\)-row determinant
directly from the crossing word, even for dependent labels.
[Common divisors of the totals](jones-common-divisor.md) give
further trace and rank obstructions for individual knots.
The [two lowest Laurent orders](jones-signed-flats.md) give
detection results when the negative labels support an
isotropic space, or when one side of the tree graph has a
single sign and the other has disjoint circuits.
[One negative class](jones-one-negative-class.md) gives an
exact lowest degree and coefficient by shortest paths, with
no rank or parity hypothesis. [Removing leaf blocks](jones-block-contraction.md)
computes the full state sum with small tables when the blocks
have low cycle rank and few remain after successive removals.

The use of a signed interlacement graph for the Jones polynomial
has precedent in [Traldi and Zulli](https://arxiv.org/abs/0808.3392)
and [Traldi's weighted version](https://arxiv.org/abs/0905.4879).
Here we use the Seifert surface to identify the small space,
derive the support rule and give a reduction of the **unknot
question**. The arguments are on paper.

## The space and the two forms

Use an oriented knot diagram. Its Seifert graph \(G\) has
one vertex per Seifert circle and one edge per crossing. The
Seifert surface retracts onto this connected graph. Put
\[
  H=H_1(G;\mathbb F_2),\qquad \dim H=c-s+1=2g,
             \qquad \lambda_e:H\to\mathbb F_2
\]
where \(c,s\) count crossings and Seifert circles and
\(\lambda_e\) reads the coordinate at edge \(e\).
The surface with one boundary component gives a nondegenerate
alternating intersection form \(J\). Define
\[
               \Omega=J+\sum_e\lambda_e\lambda_e^t              \tag{1}
\]
in column notation for covectors. This second form is also
alternating. The graph is bipartite, so every binary cycle has
even length. For example color each Seifert circle by its
orientation in the plane times the parity sign of its nesting
depth. At the two coherently parallel smoothed arcs the colors
are opposite, whether the circles are nested or disjoint.

To see (1) geometrically, remove the half twist of every
crossing band to obtain a ribbon surface on the same disks.
The two long edges of an altered band now give the smoothing
**other** than the oriented smoothing. Changing a band's twist
parity changes the mod-two intersection of two cycles by one
exactly when both use that band. Indeed keep the representative
arcs fixed in the vertex disks and compare the order of the
two tracks at the ends of the band. This proves (1), including
self-intersection by using a pushoff.

For \(T\subseteq E(G)\) write \(H_T\) for the cycles supported
in \(T\). The spanning ribbon subgraph using just these bands
has intersection form \(\Omega|_{H_T}\). Its boundary count
\(b(T)\) is precisely the number of circles in the state using
the other smoothing on \(T\) and the Seifert smoothing elsewhere.
If it has \(k\) connected components, its Euler characteristic
is \(s-|T|\), and the radical of the intersection form has
dimension \(b(T)-k\) by capping the boundary circles. Thus
\[
  h(T)=\frac{|T|-s+b(T)}2
       =\dim H_T-\tfrac12\operatorname{rank}(\Omega|_{H_T}).
                                                                    \tag{2}
\]
In particular \(0\le h(T)\le2g\), and \(h(T)=0\) holds
**exactly for forests**. This last assertion uses
\(\operatorname{rank}(\Omega|_{H_T})\le\dim H_T\).

## The formula

Put \(X=-t,\ D=\delta^2=2-X-X^{-1}\), with
\(\delta=-A^2-A^{-2},\ t=A^{-4}\). In the
[antiparallel crossing coordinates](jones-crossing-rank.md),
\(E\) denotes the oriented smoothing and \(I\) the other one.
At a crossing of writhe \(\epsilon_e=\pm1\), the normalized
bracket is
\[
            E/\delta + X^{\epsilon_e}(I-E/\delta).
\]
Indeed the coefficients of \(I,E\) are
\(-t^{\epsilon_e},-t^{\epsilon_e/2}\).
The two idempotents are orthogonal. Adding antiparallel
full twists therefore changes just the exponent to an odd
integer \(m_e\), its new signed crossing count. In this note
the sign of an added twist counts **oriented writhe**.
Set \(x_e=X^{m_e}\), temporarily treating the \(x_e\)'s as
independent in the right hand side. State expansion gives
\[
 \boxed{\quad D^g V(t)
       =\sum_{T\subseteq E(G)}
               D^{h(T)}\prod_{e\in T} x_e
                         \prod_{e\notin T}(1-x_e).\quad}          \tag{3}
\]
There are \(c-|T|\) loop denominators from the oriented
smoothings and \(b(T)-1\) loops from the state. Multiplying
by \(\delta^{2g}\) gives (2) exactly. No unknown phase remains.

A label is zero exactly on a bridge. Group the nonzero labels
and set \(M_\lambda=\sum_{\lambda_e=\lambda}m_e\).
Since \(H_T\) is cut out by the labels of omitted edges, it
does not matter **which** edges of a label are omitted, only
whether any are. Thus (3) holds unchanged over the distinct
nonzero labels, replacing each \(x_e\) by \(X^{M_\lambda}\)
and \(H_T\) by the common kernel of the omitted labels.
The all-present weight is \(X^{M_\lambda}\), the sum of all
other weights \(1-X^{M_\lambda}\). Labels of total zero are
always included in this smaller calculation.

To see the size bound discard bridges and suppress degree-two
vertices. The two labels at such a vertex agree. A cycle
component of rank one has one label. A remaining component
of rank \(b\ge2\) and minimum degree three has at most
\(3b-3\) edges by degree counting, also for multiple edges
and loops. The ranks sum to \(2g\), proving the claim
(including the case of only cycle components).

## Exact support

The coefficient of \(\prod_{e\in S}x_e\) is
\[
          F_S(D)=\sum_{T\subseteq S}(-1)^{|S|-|T|}D^{h(T)}.
\]
If there is a bridge in the graph on \(S\), toggle it in
\(T\). The cycle space stays unchanged so the coefficient
vanishes identically. Otherwise (2) gives
\[
    F_S(0)=\sum_{T\subseteq S\ {\rm forest}}(-1)^{|S|-|T|}
       =(-1)^{\dim H_S}\,\mathcal T_{G|S}(0,1)\ne0,
\]
where \(\mathcal T\) is the Tutte polynomial. The equality
is its subset formula. For positivity at \((0,1)\), loops
can be removed, a bridge gives zero and an ordinary edge gives
the sum for deletion and contraction. These rules follow by
splitting subsets on the edge. All values are nonnegative,
and contracting an edge of a bridgeless graph leaves every
remaining edge on a cycle, possibly a loop. Induct to the
edgeless value 1.

In particular the support rule is exact even when the form
is degenerate. A bridgeless edge set contains either all or
none of each nonzero label, since a cycle using one such edge
has to use them all. For example, on a twist line with all
rates nonzero, if the positive-rate edges form a nonempty
bridgeless set, they give the **unique** maximal rate with
nonzero coefficient. No infinite Jones-one line is possible,
by taking the highest \(X\)-degree for large positive parameter.
The same applies to the negative-rate set by reversing the
line. A gap of more than \(4g\) between one nonempty positive
extreme exponent and all other subset exponents (including
zero) suffices even at a single point, since each \(F_S(D)\)
has \(X\)-support in \([-2g,2g]\) and the target \(D^g\)
has support in \([-g,g]\).

## Reading the data directly from the knot

Record the crossing names on one trip around the oriented knot.
Make the zero-diagonal matrix \(A_0\) over \(\mathbb F_2\)
whose entries record whether the occurrences of two names
alternate. If \(C\) has columns \(\lambda_e\), then
\[
                          A_0=C^t J^{-1} C .                    \tag{4}
\]
Indeed cap off the Seifert surface by a disk. The transverse
co-core of a crossing band, joined up across that disk, is
dual to reading the band coordinate. The distinct co-cores
are disjoint, and the paths in the disk intersect modulo two
exactly for alternating ends. The cyclic order of co-core
ends is the recorded word. This proves (4).

The labels span \(H^*\) since the cycle space is a subspace
of the edge space. Thus \(A_0\) has rank \(2g\). Take any
independent set of rows of full rank indexed by \(B\).
Then \(C=(A_0)_{B,*}\) and \(J=(A_0)_{B,B}\) work. Indeed
the selected labels are a basis, and the indicated principal
matrix is their nondegenerate pairing. Formula (4) follows
also by factoring the matrix through these independent rows
and columns. This determines \(\Omega\) by (1).

## Simplifying the actual knot

There are two useful erasures on this signed word.

1. An isolated name (zero row) can be removed. Its crossing
   is nugatory. The two intervals between its occurrences
   have no crossings between them, so the two lobes in
   projection meet only there. Rotating one lobe untwists
   the crossing.
2. Two equal nonzero rows with opposite crossing signs can
   be removed together. Here are details of the geometry.
   The two names do not alternate, so write the cyclic word
   as \(aP aQ bR bS\). Every other name occurs entirely
   within \(P,R\) or entirely within \(Q,S\), by equality
   of the rows. There is at least one crossing between \(P\)
   and \(R\). In projection take the connected part consisting
   of \(P,R\) and their endpoints at \(a,b\). At each endpoint
   the two incident branches of this part are adjacent in
   cyclic order, since they are on different visits to a
   crossing. The two remaining paths \(Q,S\) from \(a\)
   to \(b\) lie in one complementary face of this connected
   part. Indeed they start in the same exterior sector at
   \(a\) and cannot cross the part en route. Take a thin
   regular neighborhood and fill the other faces to see a
   two-tangle with a crossing just above and just below it.

   Slide the upper crossing to the bottom by rotating the
   tangle through a half turn about its top-to-bottom axis.
   This is the ordinary braid slide across a two-tangle,
   realized by rotating successive horizontal slices of a
   cylinder. It also works when the two top ends join each
   other. The strands at either box have opposite orientations,
   since \(P\) returns to \(a\) and \(R\) to \(b\). Thus
   opposite crossing signs mean opposite braid powers, which
   cancel. The rotation reverses both the plane picture and
   the over/under information inside, preserving the crossing
   signs. Following the arcs deletes just \(a,b\) from the
   signed word.

In either case recompute rows on the remaining names. One
can also erase all cancelling pairs of each initial label
first, since restrictions of equal rows remain equal. If
they become isolated the first erasure applies. The erasures
are for the actual diagram, **before** treating the crossing
weights as variables.

## An exact test at rank two

After any such erasures, rank zero means the unknot by the
first erasure. At rank two there are three possible nonzero
labels, with signed counts \(a,b,c\), using zero for an absent
label. They have the same parity since their sum as binary
covectors is zero. In (1), \(J\) is the standard two-dimensional
symplectic form. The sum of the three distinct outer products
is \(J\), hence \(\Omega\) is zero for odd counts and \(J\)
for even counts.

For an included pair of labels the exponent in (2) is one.
For all three it is two in the odd case and one in the even
case. Thus putting \(m=a+b+c\), (3) becomes
\[
 DV=1+(D-1)\left(X^{a+b}+X^{b+c}+X^{c+a}
                       -X^m\begin{cases}
                              X+X^{-1}&\text{odd},\\
                              2&\text{even}.
                            \end{cases}\right)
\]
Treating an absent label as present with weight one gives
the same expression. Cancel \(D-1\) for the condition \(V=1\)
and compare Laurent monomials with multiplicity. We obtain
\[
  \{a,b,c\}=
     \begin{cases}
       \{m,1,-1\}&\text{odd},\\
       \{m,0,0\}&\text{even}.
     \end{cases}
\]
After the erasures have been exhausted, the even case is
impossible since at least two labels are needed for rank two.
In the odd case two crossing names are singletons of opposite
sign. They alternate, and each remaining name crosses both
in the word, but no two remaining names alternate. Write the
word \(aP bQ aR bS\) using the two singleton names. Each
other name joins \(P,R\) or \(Q,S\). Both types cannot occur
since they would alternate. Thus two opposite intervals are
empty. These give an empty bigon on the sphere. Indeed the
two arcs form a simple closed curve and both remaining paths
are on the same side, as they intersect one another at the
remaining crossings. Cancel by Reidemeister II using the
opposite signs. The remaining names are isolated.

This proves detection whenever the rank after erasures is at
most two, including all genus-one diagrams. The formal support
test above still applies at every rank. It does not show that
every Jones-one word admits enough geometric erasures.

## Small checks

~~~sh
python3 -S scripts/jones-seifert-flow.py --self-test
python3 -S scripts/jones-seifert-flow.py 3 1 -2 1 -2
python3 -S scripts/jones-seifert-flow.py --simplify 3 1 2 -1 2
~~~

The [script](../scripts/jones-seifert-flow.py) computes the
binary data from a closed braid and uses (3), with cost
exponential in the number of active labels. The second example
is the figure-eight, giving counts \(2,-2,0\). The checks
compare to crossing-by-crossing Temperley–Lieb contraction
on eight fixed diagrams and exercise both multiset rules.
The third example removes crossings 1 and 3 together and then
2 and 4 individually, leaving rank zero.

[Lean](../Proofs/JonesSeifertFlow.lean) checks the loop exponent
arithmetic, the label merge, the two rank-two factorizations
and the reflection of exponents. The topological arguments,
including the interpretation of the signed word, are on paper.
