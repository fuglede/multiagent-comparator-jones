# A counterexample criterion on spatial handcuff graphs

A handcuff graph consists of two disjoint loops and an edge
joining them. Embed it in \(S^3\) and call it \(G\). Call it
split if a sphere meets it transversely in a single interior point
of the joining edge and nowhere else. This is stronger than
asking that the two loops form a split link.

Use the generic bracket with \(\delta=-A^2-A^{-2}\) and
\(t=A^{-4}\). Define \(H(G)\) by the following fixed evaluation.

* Double each edge with a framing and insert the two-strand
  projector \(f_2=I-E/\delta\) on it.
* At every vertex join the three pairs by the planar triangle,
  one strand between each two pairs.
* Evaluate by the usual bracket with one circle worth one.

We only use vanishing, so the unit from framing conventions
does not matter. One may work with a specified thickened graph
throughout. In particular crossing changes and knotting of the
graph are **not** being quotiented out. Cutting a split graph
at the sphere leaves a two-ended skein on either side. Each is
a scalar times a cap, so \(H=0\).

**Theorem (paper proof).** A nonsplit spatial handcuff graph
with \(H=0\) would give nontrivial knots with Jones polynomial
one. More precisely, tie a local trefoil in the interior of
**each of the three edges**, in separate balls, then apply
the two-box construction below with any two nonzero powers.
The output is a nontrivial ribbon knot with Alexander polynomial
one, and
\[
                        V_K=1\quad\text{if }H(G)=0.
\]
Without any local knot insertions the same nontriviality
conclusion holds if the exterior of a regular neighborhood
has incompressible boundary.

Thus a positive solution to Jones detection would imply that
this **single fixed coloring detects splitting of handcuff
graphs**. The implication proved here runs from a nonsplit zero
to a counterexample. No such zero is claimed. In fact a
necessary condition is that the two loops have linking number
zero. The [Gaussian test](jones-handcuff-gaussian.md) excludes
all arborescent exteriors, even with local knots added.
For an [arbitrary two-string tangle](jones-handcuff-unique.md)
at most one rational test can vanish. A single nonsplit zero
would suffice for a counterexample.

## A pattern in the graph neighborhood

Take a narrow band along each edge. At a vertex use a box
with three strands, numbered \(A,B,D\) from left to right on
both faces. Use \(k_i\ne0\) full twists at vertex \(i\).
The three ports, each of two adjacent ends in boundary order,
are as follows.

* Inputs \(A,B\) connect along the joining band.
* Outputs \(A,B\) start the band around the loop.
* Output \(D\) and input \(D\) receive that band. Connect the
  side starting at output \(A\) to input \(D\), and the side
  starting at output \(B\) to output \(D\), for the reference
  choice of framing. One can choose the opposite port order
  at the other vertex as needed to follow the knot orientation.

There is one boundary curve. The joining band can be widened
to a root disk. At the end of each returning loop band the arc
through \(D\) closes a small leaf disk. In untwisted coordinates
this is just a cap for the band. The full twist amounts to
winding the outgoing strip about that rim arc, with an additional
twist of the strip. This is precisely a
[covering pair](jones-ribbon-cuts.md#what-remains-of-a-covering-pair),
each band piercing its own leaf. It is an immersed ribbon disk
inside the genus-two graph neighborhood. Conversely the two
loop cores of a covering pair run from the boxes along the
bands to the leaves and close via the leaves back to the boxes.
Collapsing the middle disk to a connecting strip gives this
model. Extra band twists are allowed.

In particular the Alexander polynomial is one. Indeed (4) of
[the ribbon calculation](jones-ribbon-cycles.md#a-matrix-with-one-row-per-band)
gives a diagonal matrix with entries \(1-t^{-m_i}\) for the
signed intersection multiplicities \(m_i\). Also the knot is
trivial if either box is omitted. Retract the band with clear
leaf, then use the clear root to retract the other band from
the opposite direction.

## Exact factorization

With \(q=A^{-2}\) write \(D_3=\delta^2-1=1+t+t^{-1}\).
Let \(K\) be the pattern in the given embedding, prior to any
optional tying of local knots. Then
\[
       V_K-1 \ \doteq\
        (t^{-3k_1}-1)(t^{-3k_2}-1)\,
                             \frac{\delta^2}{D_3^2}\, H(G).        \tag{1}
\]
Here \(\doteq\) allows a signed monomial in \(A\). In particular
vanishing of \(H\) is **equivalent** to Jones one for this
pattern in the given embedding.

Both twists have mixed orientations. By the
[three-strand formula](jones-triple-twist.md#two-channels-and-two-evaluations)
the normalized difference at box \(i\) is
\((t^{-3k_i}-1)f_3\), where
\[
           f_3= I+
            (E_1E_2+E_2E_1-\delta(E_1+E_2))/D_3.
\]
Since either proper subchoice gives the unknot, only the double
difference contributes. Each \(f_3\) absorbs \(f_2\) at both
\(A,B\) ports. Slide a copy around the loop band to the \(D\)
port. This is legitimate on a framed cable: the identity and
the turnback diagram both transport along the band by isotopy.
Now with all three ports projected, the \(I\) term dies at the
\(D\) port and all terms involving \(E_1\) die at one of the
other two ports. The \(E_2\) term is the planar triangle with
coefficient \(-\delta/D_3\). This proves (1), with the writhe
normalization of the fixed background accounting for a unit.

Tying any local knot in an edge multiplies \(H\) by a scalar.
Indeed a two-strand skein between two \(f_2\)'s is a scalar
times \(f_2\), by the two planar matchings. Thus the local
knot insertions in the theorem preserve any zero.

## The cubic term is a linking number

Orient each loop from the outgoing pair toward the returning
pair and let \(L\) be their linking number. Then
\[
          V_K(e^x)=1-24m_1 m_2 L x^3+O(x^4),                    \tag{2}
\]
where \(m_i=k_i\eta_i\) and \(\eta_i\) is the rim orientation
relative to forward along the outgoing band. Use the crossing
sign convention in which the positive braid full twist of two
parallel strands adds one to linking. Only the magnitude will
be used in the topological argument.

Let \(F(x)\) be the background contraction with \(f_3\) in
both boxes including the background phase. The preceding
calculation before projecting the ports gives exactly
\[
                 V_K(e^x)-1=(e^{-3k_1x}-1)(e^{-3k_2x}-1)F(x).
\]
At zero we have \(F(0)=0\) by the consecutive triple calculation
for a covering pair. We will compute the change of \(F'(0)\)
under a crossing change of the core edges.

At zero the rest of the knot is followed in ordinary trace order,
with negative signs on traceless insertions on backward strands,
as in [the binary calculation](jones-annular-linking.md#only-crossings-between-the-two-kinds-of-arcs).
Divide by the empty trace. In one lobe, traverse the outgoing
side, the rim and the returning side. Let \(X,Y\) be insertions
on the outward and return routes respectively, expressed in
the direction of traversal. The effect of the projector on
this part of the trace is the matrix \(T(X,Y)\) given by
\[
 \begin{split}
  6T(X,Y)&=3YX+\eta Y\sum_p\sigma_p X\sigma_p
          -\sum_p\sigma_p YX\sigma_p-\eta\sum_p\sigma_p Y\sigma_p X\\
         &=4YX-2\operatorname{tr}(YX)I+
                2\eta\big(\operatorname{tr}(X)Y-\operatorname{tr}(Y)X\big).
 \end{split}
\]
Here \(\eta\) is the sign on this rim and the second line uses
\(\sum_p\sigma_p Z\sigma_p=2\operatorname{tr}(Z)I-Z\).
In particular \(T(I,I)=0\), and a Pauli insertion summed over
the two parallel strands of a band gives
\[
       T(\sigma_p,I)-T(I,\sigma_p)=-\tfrac43\eta\,\sigma_p.        \tag{3}
\]
The minus comes from following the second strand backward.

Change a negative core crossing to a positive one, using local
forward directions along the cores. This changes four ordinary
crossings. At zero each crossing is a swap up to scalar. In
the difference of the derivatives all differentiations away
from the changed crossings cancel. For one crossing the relative
change, ignoring a scalar multiple of identity, is
\(-\frac12\sum_p\sigma_p\otimes\sigma_p\)
by the [crossing derivative](jones-annular-linking.md#only-crossings-between-the-two-kinds-of-arcs).
Scalar terms give zero since \(F(0)=0\). The calculation can
be made with both local core directions forward, rotating the
strands at the boundary of the crossing neighborhood. The two
sides of each cable then contribute with opposite signs in the
trace as in (3).

Unless the crossing is between the two distinct loops, at least
one lobe still gives \(T(I,I)=0\). Between the loops, summing
the four choices by (3) and taking half the trace gives change
\[
          -\tfrac12\cdot\tfrac{16}{9}\eta_1\eta_2\cdot3
                         =-\tfrac83\eta_1\eta_2
\]
in \(F'(0)\). This crossing change increases \(L\) by one.
One can reach a split embedding by crossing changes off the
vertex balls. For example take a generic homotopy of the edge
arcs rel ends to the standard embedding in the complement of
the balls, which is simply connected. Double points give crossing
changes, and the final band framings may be arbitrary. The
split embedding has \(F=0\) by (1). Multiplication by \(9k_1k_2\)
now gives (2).

## No compression inside the neighborhood

Write \(N\) for the abstract genus-two regular neighborhood and
\(P\subset\operatorname{int}N\) for the knot pattern. We claim:

**Every compressing disk of \(N\) meets \(P\).**

If there were a disjoint one, there would be a nonseparating
one. Indeed cutting a genus-two handlebody at a separating
essential disk gives two solid tori. In the one missing \(P\)
choose a meridian disk avoiding the cut face. Here we use
the elementary handlebody disk fact that cutting along essential
disks gives handlebodies. One proof starts with a complete
meridian system, removes circles of intersection by innermost
disks, and cuts first along the system. The extra disk is cut
into disks in balls. Cutting along them gives balls again, and
gluing back the pieces of the meridian faces attaches 1-handles.

Cut at the nonseparating disk. We get a solid torus \(U\)
containing \(P\), with \(N\) recovered by adding a single handle.
Choose a homology basis \((a,b)\), where \(a\) goes once through
the added handle and \(b\) is the core of \(U\). Write the two
oriented lobe classes as \(p_i a+q_i b\). Their coordinate
matrix is unimodular since these lobes are a spine basis.

Embed \(U\) in \(S^3\) and vary the added handle keeping \(U\)
fixed. In particular we can perform the following changes.

1. Insert a full twist in the handle framing, changing the linking
   of the lobes by \(p_1p_2\) up to sign. Indeed the signed numbers
   of their strands through a cross section are \(p_1,p_2\).
2. Route a short part of the handle once meridionally about a
   small cross section of \(U\). This changes the linking by
   \(p_1q_2+p_2q_1\) up to sign, possibly plus a multiple of
   \(p_1p_2\) from a framing change. To see the counts choose a
   meridian disk of \(U\) missing the feet, take the return of
   \(a\) inside the cut-open ball, and use that disk to measure
   \(q_i\). Take an unknotted model of \(U\) with the added
   handle passing beside the cross section, so the change is
   an ordinary full twist between two bundles with the \(U\)
   bundle fixed. Only crossings between the bundles affect the
   stated mixed term.

If \(p_1p_2=0\), unimodularity gives
\(p_1q_2+p_2q_1=\pm1\). Thus in every case the linking number
can be varied, even made unbounded, with the **embedded knot
\(P\) fixed**. This contradicts (2) for the images of the same
two-box pattern. This argument uses the coefficient under
different embeddings to prove a fact about the pattern in the
abstract handlebody, even when the given embedding has \(L=0\).

It follows that in any embedding with exterior boundary
incompressible, the pattern knot is nontrivial. Otherwise take
a spanning disk transverse to \(\partial N\), with as few
intersection circles as possible. Circles inessential on the
surface can be removed by surgery using an innermost such
surface disk. An innermost remaining circle on the spanning
disk gives a compression on one side or the other. With no
intersection the knot bounds a disk in \(N\), so is trivial
in every embedding, also contradicted by (2).

## Making the exterior boundary incompressible

Take a nonsplit \(G\). For each edge choose a small ball meeting
it in a short unknotted subarc. In these balls replace the arcs
by knotted arcs with nontrivial closures, for instance trefoils.
The new graph exterior has the following decomposition.

* The main piece is the old exterior \(E\), up to collars. On
  its boundary there is an annulus \(A_e\) at each edge, running
  around a meridian. The remainder is two pairs of pants, one
  at each vertex.
* At \(A_e\) attach a knot exterior \(X_e\), using a meridional
  annulus on its torus boundary. Call the complementary annulus
  \(B_e\). Indeed the piece for an unknotted arc is an annulus
  times an interval, and restoring a short trivial subarc to
  the knotted arc just adds such a collar.

No core of \(A_e\) bounds a disk in \(E\). On a loop this
follows by linking with that loop. On the connector a disk
would cap the meridian cross section to give a splitting sphere.
Conversely a splitting sphere gives such a disk by choosing the
neighborhood thin enough. Also \(\partial X_e\) is incompressible
since the knot is nontrivial. For the latter fact, a compressing
disk would have boundary a primitive slope of linking zero,
hence a longitude which cobounds an annulus with the knot.
Both assertions about essential simple curves also exclude
nullhomotopy of the relevant slopes by the
[Loop Theorem](https://www.maths.gla.ac.uk/~mpowell/Aschenbrenner-Friedl-Wilton-3-manifold-groups-final-version-031115.pdf#page=13).

Suppose there is a compressing disk for the new exterior.
Choose one minimizing intersection arcs with the gluing
annuli, then circles. An inessential circle on an annulus
can be removed by disk surgery, and an innermost remaining
circle on the disk is impossible by the preceding paragraph.
All arcs on the \(A_e\)'s span their annuli. Otherwise an
outermost boundary-parallel arc on an annulus gives surgery
splitting the disk into two disks with fewer arcs. At least
one boundary is essential, since the original boundary is
their band sum. All portions of the disk boundary in a \(B_e\)
likewise span that annulus, by removing boundary bigons.

If there is any arc of intersection, some disk face lies in
\(X_e\). Its boundary alternates spanning arcs of \(A_e\) and
\(B_e\). Traversing this circle crosses the two annuli coherently
around the torus, so it has nonzero intersection with a meridian.
It cannot bound a disk in \(X_e\). If there are no intersections,
the boundary lies in one pair of pants or one \(B_e\). An
essential simple circle there is parallel to a cuff, again an
impossible meridian disk. This proves exterior incompressibility
and completes the counterexample criterion.

## Small independent checks

The [eight-strand script](../scripts/jones-handcuff.py) uses a
pure four-strand braid between the vertex boxes and the two
loop closures, doubling each of the four strands. Each box
uses the forward rim convention above. The two integers before
the braid are the twist powers.

~~~sh
python3 -S scripts/jones-handcuff.py --self-test
python3 -S scripts/jones-handcuff.py 1 1 2 2
python3 -S scripts/jones-handcuff.py 1 1 2 2 1 1 -2 -2 -1 -1
~~~

It evaluates the ordinary knot by crossings, and separately
the projected triangles by three copies of \(\delta I-E\).
It checks the full Laurent identity (1), with unit one in the
given conventions, as well as (2) and the determinant. The
second command has \(L=-1\) and cubic coefficient \(24\).
The last has \(L=0\) but nonzero graph evaluation, with leading
power \(q^{15}\) of \(\delta^3 H\). These diagram checks do
not verify the general topology, which is a paper argument.
