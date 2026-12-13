# Jones detection from ribbon disks and the order of the bands

The [cycle calculation](jones-annular-cycles.md) extends to general
ribbon presentations. In particular it allows knotted bands and
arbitrary passages of one band over another. We obtain a test for
an individual knot and a stronger result if we can vary the cyclic
order of band attachments. These are paper proofs. The
[Lean congruence](../Proofs/JonesCycleWeight.lean) applies unchanged
to the resulting signed sums.

## Relation to the full problem

Jones detection for all knots is equivalent to Jones detection for
**ribbon knots**. Indeed double a knotted arc across a plane to
get the connected sum of a knot with its mirror. The doubled knot
is ribbon and has Jones polynomial \(V(t)V(t^{-1})\). If it is
trivial each summand is trivial by prime decomposition. To see the
ribbon presentation, take the knotted arc in one half-space with
endpoints on the plane. Sweep each point along the normal segment
to its reflection. At each transverse crossing of the projection
the shorter segment meets the longer in a ribbon singularity.
Round the endpoints and perturb as needed. This is the usual
[symmetric double](https://arxiv.org/pdf/2408.11618#page=5).

Use a disk-band presentation of a ribbon knot, with disjoint disk
bases and disjoint bands. A passage through the interior of a
disk is a transverse strip, called a piercing here. The incidence
tree of **attachments** can always be made a star. Choose a root
disk \(D_0\). At a disk adjacent to the root, slide the nearest
child foot beside the parent foot back along the parent band onto
the root. Indeed after the parent band is attached this is just
sliding an attaching interval along the resulting boundary, with
no other foot in the way. Take a thin parallel strip following
that route, allowing its interior to pierce disks along the way.
It can be kept disjoint from all bands, and the knot after the
remaining attachments is isotopic. Repeat until all bands meet
the root. Equivalently each such slide decreases total depth
in the tree. The number of piercings can increase.

Label the remaining disks \(D_1,\ldots,D_r\) in cyclic order of
attachment around the root, following the oriented knot. Band
\(j\) joins the root to \(D_j\), and is read from root to leaf.
We use a **different graph** on the \(r\) leaves. Every piercing
of \(D_a,\ a\ne0\), by band \(j\) gives an arrow \(j\to a\).
Keep self-loops. Record root piercings along the bands as well,
without giving them arrows.

### Local coordinates and multiplicities

Use a box where the two sides of the band and a short arc of
\(\partial D_a\) run as a three-strand braid. A piercing can be
represented by a full twist of these three ends. In detail,
take a thin path in the disk from the piercing to the free rim.
Use disjoint paths for the different piercings, avoiding all
feet. Such paths exist by taking narrow corridors from disjoint
small interior disks to the boundary. Clearing a piercing across
the rim changes the band core by one meridian about the rim arc.
In a neighborhood of the path this is one full twist of the core
and arc, since the pierced and cleared routes pass on opposite
sides of a single straight strand. Thicken the core back to the
band. A full twist on the triple makes exactly this move, up to
a twist of the band itself. Put the compensating band framing in
the cleared diagram. Thus each insertion can be taken to be a
literal full twist on three strands. Alternatively, in braid
coordinates, pulling one strand once around a parallel pair is
the full twist on the three times an inverse full twist on the
pair. The latter is part of the background.

Allow a box with any signed power \(k_e\ne0\) realizing
\(|k_e|\) successive piercings in the same sense. For an arbitrary
presentation one can just use powers \(1,-1\). Choose forward
along the band core toward the leaf, and let \(\delta_e=\pm1\)
according as the rim arc is traversed forward or backward in the
box. Write
\[
                            m_e=\delta_e k_e.
\]
This is signed intersection multiplicity of the core with the
oriented disk, choosing the convention in which a positive full
twist of parallel strands adds one to linking. Indeed the arc
and the core gain two crossings per full twist. The sign of
the **power** and the sign of the **intersection** need to be
distinguished. Root piercings may be left in the background.

## Two tests for a fixed order

If the arrow graph is acyclic the knot is trivial. Otherwise let
\(s\) be the shortest cycle length and \(g\) the gcd of the absolute
powers on the arrows. Then
\[
                ((t^{3g}-1)/(1+t+t^2))^s \mid V_K-1.             \tag{1}
\]
For \(s\ge2\) there is the formula
\[
          [x^s](V_K(e^x)-1)=
          \sum_{\gamma}W(\gamma)\prod_{e\in\gamma}(-m_e),         \tag{2}
\]
summing over the simple directed cycles of length \(s\) without
base point. Use the same weight as in the
[Pauli calculation](jones-annular-cycles.md#contracting-one-cycle).
In particular \(W(\gamma)\equiv6\bmod12\). We can sum the \(m_e\)
on parallel arrows when computing (2), keeping the original
length \(s\). A unique shortest cycle with nonzero edge sums
suffices. More generally the odd-count test there applies.

**Proof.** With no incoming arrows at \(j\) the whole disk \(D_j\)
is clear. The two sides of band \(j\) and its leaf rim can be
retracted to the foot at the root across the embedded band and
the disk. The band interior may pierce other disks, but is
disjoint from the other boundary strands. This deletes the band
regardless of its outgoing arrows. Induct for the acyclic claim.

Expand the normalized twist differences on the arrows as in
[the diagram proof](jones-annular-cycles.md#why-a-cycle-is-necessary).
If a selected source has no selected incoming edge, the retraction
is possible for every subchoice of the selected boxes. The two
terms differing at any chosen outgoing box thus cancel. Every
nonempty surviving selection contains a cycle, proving (1).
At order \(s\) only the simple cycles of that length contribute.

For clarity, at \(t=e^x\) each selected box inserts to first order
\[
       -\frac{k_e}{2}\big(3I+\sigma_b\cdot\sigma_c+
                                      (\sigma_b+\sigma_c)\cdot\sigma_d\big),
\]
where \(b,c\) are the outgoing and returning sides of the band,
and \(d\) is the rim arc. The rest of the knot is traced at 1.
Crossings then act up to scalar by swaps. Relative to the
empty insertion, a Pauli matrix is transported unchanged along
a forward strand, with a minus sign on a reversed strand by
alternating duality. There is just one trace divided by two.

If the preceding box has no insertion on a leaf, then at its
outgoing box the untouched turn is annihilated separately by
both \(3I+\sigma_b\cdot\sigma_c\) and the coupling term.
There are no other selected boxes on this band or leaf.
Hence only couplings survive around the cycle. The rim insertion
gets sign \(\delta_e\). The two possible band insertions occur
before and after the leaf with opposite signs, giving precisely
\([\sigma_u,\sigma_v]\) for incoming and outgoing colors \(u,v\)
in composition order. The weight (3) of the diagram proof now
gives (2). The explicit minus in (2) uses forward along the
band core, with the rim sign included in \(m_e\).

**Second test.** If the powers \(k_e\) at all arrow boxes are even
and the products of the \(k_e\) around shortest cycles have the
same sign, then for \(s\ge2\)
\[
                     \operatorname{ord}_{t=-1}(V_K-1)=s.          \tag{3}
\]
Root piercings are unrestricted. This is a geometric condition
on the twist boxes. Merely seeing an even number of piercings of
one disk does not combine them into one box.

## A matrix with one row per band

Here is the determinant input for (3), including a check at
generic \(t\). Start a row \(P=0\) for band \(j\). Read its
piercings in order from root to leaf, including the root
piercings. For a box with target \(a\), set
\[
             P\ \longleftarrow\
                     t^{-m_e}P+(1-t^{-m_e})e_a,\qquad e_0=0,     \tag{4}
\]
where the other \(e_a\)'s are coordinate rows. Place the result
in row \(j\) of \(E(t)\). Then
\[
   f(t)=\det(I-E(t)),\qquad \Delta_K(t)=f(t)f(t^{-1}),\qquad
                   V_K(-1)=\det(I-E(-1))^2.                      \tag{5}
\]
Use the symmetric normalization of the Alexander polynomial.
Inverting the convention for all intersection signs only
interchanges the two factors in (5).

For a derivation use [Friedl, Misev and Zupan, Proposition 4.3](https://arxiv.org/pdf/2408.11618#page=12).
The following elimination converts their matrix on **piercings**
to (4). Expand each box into single piercings. For a mark \(\ell\)
on band \(j\) pointing to disk \(a\) in our description, let
\(d_\ell=1\) if \(a=j\), and \(-1\) otherwise. This is the
direction of their local arrow relative to travel along the
band. Write \(s_\ell\) for their label sign, so
\(\mu_\ell=d_\ell s_\ell\) is the intersection sign along
the band.

Their block Seifert matrix has zero upper left block and off-diagonal
blocks \(X,Y\). Hence the two reciprocal determinants from
\(tX-Y^t\) give the Alexander polynomial up to units.
Use the transpose of this matrix, replacing unknown \(z_\ell\)
by \(y_\ell=d_\ell s_\ell z_\ell\). In row \(\ell\), write \(P\)
for the sum of earlier \(y\)'s on the same band, and \(Z_a\)
for the sum on band \(a\), setting \(Z_0=0\). The equation is
\[
 \mu_\ell\,t^{(1+\mu_\ell)/2} y_\ell
                    +(t-1)(P-Z_a)=0.                            \tag{6}
\]
Indeed the diagonal before the change of variables is 1 for
\(s_\ell=1\) and \(t\) for \(s_\ell=-1\). For \(a\ne j\)
the off-diagonal path runs back along band \(a\) if present
and forward up to \(\ell\) on band \(j\), giving \(P-Z_a\)
after the variable change. For \(a=j\) it runs back along
the suffix of the same band, giving \(P+y_\ell-Z_a\).
The extra diagonal \(t-1\) gives (6) also in that case.

Adjoin \(Z_j\) with the defining sum equations, then eliminate
the \(y\)'s in band order. All pivots in (6) are units. The new
partial sum \(P+y_\ell\) is
\(t^{-\mu_\ell} P+(1-t^{-\mu_\ell})Z_a\). Grouping equal
consecutive marks gives (4), leaving \((I-E)Z=0\). This proves
the first two assertions in (5), since the symmetric product
takes value 1 at one. The last follows by the knot determinant
identity and \(V_K(-1)\equiv1\bmod4\).

**Proof of (3).** At \(-1\) an even box does nothing in (4),
and an odd one sends \(P\) to \(2e_a-P\). In particular a
root piercing just negates the row. At \(t=-e^x\) each even
arrow difference therefore contributes to the bracket at first
order as \(3k_e/2\) times the difference between using a single
positive twist and omitting the box, by the
[linearization](jones-cycle-determinant.md#mixed-odd-and-even-powers).
Only a shortest cycle can contribute at order \(s\).
Retaining one positive twist at each of its boxes and omitting
all other arrow boxes leaves one entry \(2\) or \(-2\) per
cycle row by (4), with sign given by the subsequent root
piercings. Hence the coefficient of \(x^s\) in \(V_K(-e^x)-1\)
is
\[
           \sum_{\gamma}
            \left(\prod_{e\in\gamma}\frac{3k_e}{2}\right)
                      ((1-\epsilon_\gamma 2^s)^2-1),             \tag{7}
\]
where \(\epsilon_\gamma=\pm1\) is the product of those row
signs. Every proper subchoice of the cycle gives the unknot.
Each square exceeds one when \(s\ge2\), proving (3).
The [minimum number of even boxes argument](jones-cycle-determinant.md#mixed-odd-and-even-powers)
works here too, with (4) at \(-1\) supplying its determinants.

## Recovering individual cycles by changing attachment order

Fix the signed piercing lists, and suppose \(s\ge3\). We may
arrange the leaf bands in any cyclic order on the root without
changing the lists. For instance reroute their roots in a collar
of the disk boundary, letting narrow bands pass over one another,
preserving their framings and avoiding all piercing sites.
**This can change the knot.** All these knots have the same
Alexander polynomial by (5).

Let \(c(\pi)=[x^s](V_{K_\pi}(e^x)-1)\), where \(\pi\) is
**reverse** cyclic attachment order, the order in the trace.
After summing parallel arrows write \(M_{ja}=-\sum_{e:j\to a}m_e\).

**Isolation for \(s\ge4\).** Select one shortest cycle with
vertices \(1,\ldots,s\) in directed order, relabeling as needed.
Expand the formal expression
\[
           [1,2]\,[\cdots[[3,4],5],\ldots,s]                     \tag{8}
\]
by \([u,v]=uv-vu\), using \([1,2][3,4]\) at length four.
Append all other vertices in any one fixed order to each word,
using that same order each time. Then
\[
           \sum_{\pi}\operatorname{sign}(\pi)c(\pi)
                    = 6\cdot 2^{s-2} M_{12}M_{23}\cdots M_{s1},    \tag{9}
\]
where the sign is the coefficient in (8).

Indeed use (2), inserting identity for every absent vertex in
the trace for any one competing cycle. If any of the selected
\(s\) vertices is missing, **one of the two commutators** in (8)
vanishes. A shortest cycle has no chord between its vertices,
since the chord and part of the cycle would make a shorter
directed cycle. Hence only our selected cycle survives, up to
parallel arrows.

Put \(X_{ij}=[\sigma_i,\sigma_j]/2\) for the matrix at a vertex
with incoming and outgoing colors \(i,j\). The Pauli relations
give
\[
 \sum_j[X_{ij},X_{jk}]=2X_{ik},\qquad
                   \tfrac12\sum_{i,j}\operatorname{tr}X_{ij}X_{ji}=6.
\]
For the first identity equal outer colors give zero, and otherwise
only the third color contributes, giving twice the ordered Pauli
product. Apply the first identity at every bracket in (8), then
the second at the two remaining factors. This proves (9).

In particular, for \(s\ge4\), the order-\(s\) coefficient vanishes
for **every** cyclic arrangement of the same signed lists if and
only if **each** shortest cycle has a zero edge sum. One nonzero
cycle product forces some arrangement with absolute coefficient
at least six times the absolute product, since (8) has
\(2^{s-2}\) terms.

**Triangles.** For \(s=3\) the exact criterion for vanishing
for every arrangement is instead
\[
                     M_{ij}(M^2)_{ji}=0
                       \quad\text{for every }i,j.                \tag{10}
\]
Cut the reverse cyclic order at any point, and let \(h_{ij}=1\)
if \(i\) precedes \(j\), and \(-1\) if it follows. On a
directed triangle the weight in (2) is six times the sum of
the three \(h\)'s along the arrows. Indeed the sum is \(1\)
in directed order and \(-1\) in the reverse, and the same
two signs occur in the Pauli formula divided by six. Thus
\[
                 c(\pi)=6\sum_{i\ne j}h_{ij}M_{ij}(M^2)_{ji}.
\]
There are no reciprocal arrows at shortest length three. An
adjacent interchange isolates twice the term for that pair,
proving necessity. Sufficiency follows directly. With length
two all weights are six, so the coefficient is independent
of the order and equals \(3\operatorname{tr}(M^2)\).

## Alexander polynomial one with prescribed first Jones order

For every \(s\ge3\) and \(N\ge1\) take two length-\(s\) cycles
\[
          1\to a\to 3\to 4\to\cdots\to s\to 1,\qquad
          1\to b\to 3\to 4\to\cdots\to s\to 1,
\]
sharing the indicated return path. On band 1 put the boxes for
\(a,b\) in that order with signed intersections \(N,-N\).
On every other band put the single indicated box with signed
intersection \(N\). Use no root piercings. These data are realized
by taking disjoint disks and routing a narrow band from each
root foot through the prescribed boxes to its leaf. Connect the
boxes by disjoint paths outside the disks, possible by general
position for arcs in three dimensions. Choose the framings to
respect the disk orientations. Use a single full-twist power
of magnitude \(N\) per box.

In (4) the two entries of row 1 are \(t^N-1,1-t^N\).
Every other indicated entry is \(1-t^{-N}\). The two cycle
products cancel, and the cycles cannot occur disjointly in
the determinant. Hence \(f=\Delta_K=1\).

Arrange the bands in **knot order** \(1,a,3,b,4,\ldots,s\).
The first cycle has coincident orders, while in the second
cycle two neighbors are exchanged. In the reverse trace order
the difference of the two weights collapses the adjacent
bracket with multiplier \(-2\), by the first Pauli identity
above with reversed order. The collapsed cycle has coincident
orders of length \(s-1\). Consequently
\[
 \left|[x^s](V_K(e^x)-1)\right|
                  =2\,|2+(-2)^{s-1}|\,N^s>0.                    \tag{11}
\]
Thus these ribbon knots have trivial Alexander polynomial and
first Jones difference **exactly** at the prescribed order.
For even \(N\), (1) simultaneously forces vanishing through
order \(s-1\) at \(-1\) and the primitive sixth roots. Taking
\(N\) divisible by any additional specified orders forces the
same contact at those roots except for primitive third roots,
where the denominator in (1) matters.

The ability to change cyclic order does not give detection
for the original knot. A hypothetical counterexample fixes
one order, potentially with cancellation in (2). Also the
presence of a self-piercing gives \(s=1\), where the linear
coefficient is always zero. Neither difficulty is excluded
by the reduction to ribbon knots.

The [loopless cut version](jones-ribbon-cuts.md) deals with
individual piercings in place of leaves. It has a new exceptional
case, two cuts whose chosen sides cover the disk.

## Small checks

~~~sh
python3 -S scripts/jones-ribbon-cycles.py --self-test
python3 -S scripts/jones-ribbon-cycles.py --example 4 2
~~~

The [script](../scripts/jones-ribbon-cycles.py) checks (4) against
the full matrix of Proposition 4.3 on fixed examples. In fact
multiplying the small determinant by \(t\) to the total positive
multiplicity gives the full determinant exactly. The signs in the
column changes and the pivots of (6) cancel. Both sides are
polynomials of degree at most the number of piercings, so evaluation
at one more than that many distinct positive integers suffices.
The cases include both signs, root and self-piercings, and (11)
for \(3\le s\le7,\ N=2\). The weight differences and the factor
in (9) are checked separately by signed colorings. These checks
do not assume any particular embedding of the connecting bands.
