# The second Jones coefficient and the LMO invariant of the double cover

The [working paper](../output/pdf/jones-arborescent.pdf) combines this
argument with the crossing estimate. Section 8 constructs prime knots
realizing every positive value of the invariant on irreducible graph
homology spheres.

Write \(Y_K=\Sigma_2(K)\) and let
\[
 L(Y)=2\lambda_2(Y),
\]
where \(\lambda_2\) is the connected internal-degree-four coefficient
of the LMO invariant in
[Massuyeau and Moussard, (4.1)](https://arxiv.org/pdf/2001.03358#page=12).
This normalization matters. The quadratic term in the Casson invariant
in (4.1) is separate. Both \(L\) and
\(\kappa(K)=[\theta^2]|V_K(-e^{-i\theta})|^2\) are independent of
orientation reversal of the cover and mirroring of the knot, respectively.

**Theorems (paper proofs).**

1. For determinant-one knots the difference
   \(\kappa(K)-288L(Y_K)\) is additive across any Conway sphere
   using the rational caps specified below. In particular the
   correction for the Jones coefficient is determined by the two
   unmarked covering manifolds of the tangles.
2. For every determinant-one **arborescent** knot,
   \[
             \boxed{48L(Y_K)\le\kappa(K)\le288L(Y_K).}
   \]
   Both constants are attained by nontrivial knots.
3. On **graph manifold integral homology spheres**, \(L\) is a
   nonnegative integer with finite sublevel sets up to homeomorphism.
   Its zero set is \(S^3\). Value one occurs exactly on the Poincaré
   sphere up to orientation and on the standard splices of two trefoils,
   allowing either handedness at each end.

In particular a single connected coefficient of the LMO invariant
bounds the complexity of this class of three-manifolds. The proof
gives an arborescent branch presentation with at most \(63L/2\) crossings.
The assertions concern all the indicated **manifolds** but only
arborescent **branch presentations** in the comparison theorem.

## The covering knot of a tangle

Use the [bracket coordinates and parity rule](jones-rational-fillings.md)
for a general two-string tangle \(X\) whose column at zero is primitive.
Let \(M_X\) be its double branched cover. A rational filling of
determinant one gives an integral homology sphere \(Y\) and a knot
\(J\subset Y\), the core of the filling torus, with exterior \(M_X\).
Write
\[
 a_2(M_X)=\Delta_J''(1)/2,\qquad
          \Delta_J(1)=1,\quad \Delta_J(t^{-1})=\Delta_J(t).
\]
This is independent of the chosen filling. The Alexander polynomial
comes from the infinite cyclic cover of \(M_X\) for the abelianization
\(H_1(M_X)=\mathbb Z\), whose generator is unique up to sign.

The [boundary invariant](jones-arborescent-curvature.md#a-boundary-invariant-and-its-sign)
has the topological interpretation
\[
                         m_X=(f(X)+1)/2=12a_2(M_X).           \tag{1}
\]

**Proof.** By boundary moves arrange \(x_0=(1,0)^t\). This only
changes the boundary marking of the double cover. Put
\(t=-e^{-h}\), \(s=2\sinh(h/2)\) and
\[
           a=1+a_1s+O(s^2),\qquad b=m_Xs+O(s^2).
\]
Let \(K_n\) use the rational partner of slope \(1/n\), with \(n=0\)
denoting infinity. All these are determinant-one knots. The ratio
of its bracket to that for the same filling of the horizontal tangle is
\[
 G_n=a+sb+(1+s^2)b\,\frac{e^{nh}-1}{s}
                     =1+(a_1+n m_X)h+O(h^2).
\]
Here the comparison closure is an unknot. For fixed parity of \(n\),
the writhe correction in the ratio is independent of \(n\). The
horizontal tangle and \(X\) have the same actual endpoint pairing by
the parity rule, so orientations agree throughout the filling and all
its writhe cancels. Thus \(dt/dh=1\) at zero gives
\[
              V'_{K_n}(-1)/V_{K_n}(-1)= n m_X+O(1).
\]
Also \(\sigma(K_n)=O(1)\). The two strands in the vertical twist box
are oppositely oriented, because the top ends pair in the outside
horizontal matching, as do the bottom ends. Oriented smoothing gives
at least \(|n|-1\) small Seifert circles in the box for \(|n|\ge1\).
The Seifert surface genus is therefore bounded, which bounds signature.

By the [Montesinos trick and the slope convention in §5](https://arxiv.org/pdf/1406.7198#page=11)
the filling meridians upstairs are \(\mu+n\eta\) in a fixed basis,
up to the uniform choice of twist sign. Here \(\mu\) is the meridian
for infinity, and \(\eta\) is the meridian for the horizontal tangle.
All these slopes generate \(H_1(M_X)\) after inclusion, since every
filled manifold is an integral homology sphere. Hence \(\eta\)
maps to zero and is the preferred longitude. The covers are
\(1/(\pm n)\) surgeries on the filling core in \(Y_{K_0}\).

By [Mullins's formula, as given in Eisermann (1)](https://msp.org/gt/2009/13-2/gt-v13-n2-p01-p.pdf#page=3)
the Casson invariant of the covers is a fixed nonzero multiple of
\(n m_X\) plus a bounded term. By the
[Casson surgery formula, Lidman and Sivek (2.1)](https://arxiv.org/pdf/1507.04705#page=4)
it is the Casson invariant of \(Y_{K_0}\) plus \(\pm n a_2(M_X)\).
The conversion of Walker to Casson normalization, the direction of
the vertical twists relative to the oriented boundary, and any
inversion of the Jones variable are universal. Indeed the oriented
marking of the filling ball fixes the ordered pair of slopes and its
intersection sign before \(X\) is specified. We obtain
\(m_X=C a_2(M_X)\) for one universal constant \(C\).

Calibrate on the horizontal sum of slopes \(-1/2,1/3\).
The sum formula for \(f\) gives \(m_X=12\). The double cover consists
of two solid tori meeting in an annulus. Its core wraps respectively
two and three times, since the seam is the lift of the side pair of
endpoints, of slope infinity, at distance \(q\) from a meridian of
slope \(p/q\). Thus the group has presentation
\(\langle x,y\mid x^2=y^3\rangle\). Abelianizing by
\(x\mapsto t^3,y\mapsto t^2\) gives Alexander polynomial
\((1+t^3)(t-1)/(t^2-1)\) up to units, by the Fox derivative in \(x\).
The symmetric polynomial is \(t-1+t^{-1}\), giving \(a_2=1\).
This fixes \(C=12\), including the sign. \(\square\)

## Cutting a determinant-one knot

A Conway sphere lifts to a torus, splitting \(Y_K\) into \(M_X,M_Y\).
The two columns at zero are primitive since the pairing is a unit.
On each side replace the opposite tangle by the rational tangle of
the same column at zero. Denote the two resulting knots by \(K_X,K_Y\).
These are the determinant-one knots of the
[cut identity](jones-arborescent-curvature.md#the-cut-identity).

In fact the cap on \(M_X\) has meridian the homological longitude of
\(M_Y\), and conversely. To see this in the common boundary, normalize
the replaced side to column \((1,0)^t\). Its rational substitute is
horizontal. The horizontal meridian was just identified with the
longitude for the replaced side. Undo the marking change. Equivalently
the rational substitute has the same absolute determinant against
every rational partner as the tangle, and the zero of this function
is the longitude. It follows that \(Y_K\) is the **standard splice**
of the filling cores in \(Y_{K_X}\) and \(Y_{K_Y}\), exchanging
meridians and longitudes. Signs may be adjusted by orienting the cores.

By the cut identity and (1), with \(a_X=a_2(M_X),a_Y=a_2(M_Y)\),
\[
 \kappa(K)=\kappa(K_X)+\kappa(K_Y)+288 a_X a_Y.                 \tag{2}
\]
On the other hand [Massuyeau and Moussard, Example 4.5](https://arxiv.org/pdf/2001.03358#page=13)
gives
\[
             L(Y_K)=L(Y_{K_X})+L(Y_{K_Y})+a_X a_Y.             \tag{3}
\]
This proves the additivity claim. Both formulas also allow connected
sums with zero correction, using the connected part of the LMO series.

## The Seifert normalization

For an integral homology sphere fibred over the sphere with three
exceptional multiplicities \(q_1,q_2,q_3\) we need
\[
           L=\frac{(q_1^2-1)(q_2^2-1)(q_3^2-1)}{576}.          \tag{4}
\]
We give the extraction and normalization because the constants in
(2) and (3) refer to different series. For related explicit perturbative
coefficients see [Mariño, §5](https://arxiv.org/pdf/hep-th/0207096#page=20).

For \(r\) fibres put \(Q=\prod_i q_i\), \(U=\sum_i q_i^{-2}\),
\(U_4=\sum_i q_i^{-4}\). Multiplicity one may be included.
[Bar-Natan and Lawrence (27), (29)](https://arxiv.org/pdf/math/0007045#page=21)
imply
\[
 L=C+Q^2\{\alpha(r-2-U)^2+\beta(r-2-U_4)\}                    \tag{5}
\]
for universal constants. Indeed the wheel input is
\(\Omega_x^{2-r}\prod_i\Omega_{x/q_i}\), and the logarithm of
\(\Omega\) is a series of even wheels. In internal degree four the
only possibilities are two 2-wheels or one 4-wheel. Contracting four
legs costs two inverse Euler numbers, giving \(Q^2\) by the homology
sphere condition. Passing to the connected part keeps just connected
contractions. The exponential in the theta graph contributes only
in internal degree two to the logarithm. The normalization involving
\(\langle\Omega,\Omega\rangle\) gives the universal constant \(C\).
This explains all the dependence in (5).

With \(r=2\) the homology sphere is \(S^3\). Varying the coprime
multiplicities gives
\[
   0=C+2\alpha+(\alpha-\beta)(q_1^2/q_2^2+q_2^2/q_1^2),
\]
so \(\beta=\alpha\), \(C=-2\alpha\). For \(r=3\) the resulting
expression is \(2\alpha\prod_i(q_i^2-1)\).

To fix \(\alpha\) take the Montesinos closure of
\[
                  -1/2,\quad 1/3,\quad 3/5,\quad -3/7 .
\]
Their sum is \(1/210\). The cover is Seifert with multiplicities
\(2,3,5,7\). Here and below we use the elementary Montesinos
description. The cover before inserting rational boxes is the
product of a punctured sphere with a circle, with fibre slope
infinity in each boundary chart. Gluing the solid tori for \(p_i/q_i\)
gives the multiplicities \(q_i\). Equivalently cut the cyclic diagram
along seams and glue the solid tori along the lifted side annuli.
Cutting between the first two and last two boxes and capping gives
triples of multiplicities \((2,3,35)\) and \((6,5,7)\), by the
denominator product rule for a sum. The two values of \(a_2\) are
\(1,48\) by (1) and the sum formula. Thus (3) gives
\[
 48=(194688-58752-80640)\alpha=55296\alpha.
\]
Hence \(\alpha=1/1152\) as required.

## Comparison

Use the [tree and path formula](jones-crossing-bound.md#the-path-formula).
Write \(C_*\) for the sum of its path terms. At each vertex set
\[
 L_v=\frac{\prod_i(q_i^2-1)}{576}.
\]
It vanishes if some \(q_i\le1\), since a zero forces both others
to be one. Such a capped vertex is an unknot. For all other vertices
apply (4). The cut proof of the path formula, now using (2) and (3),
gives the two exact expansions
\[
           \kappa=\sum_v\kappa_v+C_*,\qquad
           L=\sum_v L_v+C_*/288 .                              \tag{6}
\]
Every \(L_v\) is an integer. When all denominators are large at
least two are odd and at least two are prime to three, supplying
\(8^2\cdot3^2=576\). Similarly each pair of coprime denominators
supplies a factor \(8\cdot3=24\) in \((q_j^2-1)(q_k^2-1)\). Hence each path
weight is divisible by 288.

It suffices to show \(48 L_v\le\kappa_v\le288 L_v\) for the proper
triples. Suppress \(v\), and sort denominators increasingly.
For the upper bound [equation (7) and the rational estimates](jones-arborescent-curvature.md#the-cyclic-triple)
give
\[
 \frac{\kappa}{Q^2}\le\frac14+\sum_{j<k}\frac1{6q_jq_k}
 \le\frac{11}{36}<\frac8{25}
 \le\frac12\prod_i(1-q_i^{-2})=\frac{288 L}{Q^2}.
\]
For the lower bound first take triples other than \((2,3,q)\).
The same estimates bound \(\kappa/Q^2\) from below by
\[
 F(q_1,q_2,q_3)=
 \frac{(1-U)^2}{4}
 -\sum_{j<k}\left(\frac1{6q_jq_k}+\frac1{4q_j^2q_k^2}\right)
 -\frac5{2Q^2}.
\]
It increases in every variable. For \(q_1\ge3\),
\(F(3,4,5)>1/12\ge48L/Q^2\). For \(q_1=2\), \(q_2\ge5\),
\(F(2,5,7)>1/16\ge48L/Q^2\).

For the remaining triples take \(q=|6n+1|\) with nonzero integer
\(n\). Up to mirror and integral shifts of sum zero the slopes are
\[
              -1/2,\quad 1/3,\quad n/(6n+1).
\]
Indeed their sum is \(-1/(6(6n+1))\), and (1) of the tree note fixes
the numerator residues. Let \(u=(-1/2)+(1/3)\) denote the first
two boxes. The last slope is the image of
\(1/(-n)\) under \(ST^{-6}\), whose slope map is
\(t\mapsto 1/(6-t)\). Its adjoint \(T^{-6}S\) sends the column
\((6,-1)^t\) of \(u\) to \((-1,0)^t\). Thus these are the
\(1/(-n)\) fillings of a normalized tangle.
The [filling quadratic](jones-rational-fillings.md#the-quadratic-and-the-exception)
has leading coefficient \(m(m-1)=132\), since \(m=12\).
The \(n=0\) closure is the numerator closure of \(u\), an unknot,
and \(n=1\) gives \(\kappa=216\). Therefore
\[
       \kappa=132n^2+84n,\qquad
       L=(3n^2+n)/2,\qquad
       \kappa-48 L=60n(n+1)\ge0.                               \tag{7}
\]
This completes the comparison.

The lower equality holds precisely on connected sums of \(T(3,5)\)
and its mirror. Indeed (7) requires \(n=-1\), and any internal
edge contributes strictly to the lower inequality in (6). Upper
equality holds exactly when every vertex term vanishes. For example
the two-tree gluing with \(\kappa=288\) in the
[raw bracket checks](jones-arborescent-curvature.md#checks-and-scope)
has \(L=1\).

The additive difference in the first theorem remembers branching.
For example \(T(3,7)\) and \(P(2,-3,-7)\) have the
[same oriented double branched cover](https://link.springer.com/article/10.1007/s00208-020-01992-9).
The torus Jones polynomial is \(t^6(1+t^2-t^8)\) up to inversion,
giving \(\kappa=96\). The pretzel gives \(216\). Thus the difference
does not descend to an invariant of the underlying manifold.

## Graph homology spheres

Every graph manifold integral homology sphere is a double branched
cover of an arborescent knot. See the discussion of Corollary 1.6
in [Lidman, Pinzón-Caicedo and Zentner](https://www.maths.dur.ac.uk/users/raphael.zentner/toroidal_su2.pdf#page=4).
One can see the required direction directly. Work prime by prime.
Every cutting torus separates, so the graph is a tree. The base
surface of a Seifert piece has genus zero and is orientable. Otherwise
a nonzero mod-two cohomology class on the surface capped along its
boundary pulls back nontrivially to the piece and vanishes on the
boundary tori. It extends by zero to the closed manifold, a contradiction.
Here the projection surjects on the fundamental group of the underlying
surface, by lifting loops away from exceptional points and closing up
along fibres.

Remove neighbourhoods of the exceptional fibres, leaving products of
planar surfaces with a circle, with solid tori to glue back. Decompose
the surfaces into pairs of pants, allowing disks and annuli for the
small cases. A pair of pants times a circle is the cover of the
three-slot connector of the cyclic sum. For instance reflect the
pair of pants across a line meeting all three boundary circles and
conjugate the circle coordinate. The quotient is a sphere with three
open balls removed, with a pair of arcs between each two boundary
spheres. A disk gives a rational box, and an annulus can be absorbed
in an edge map. After fixing the basic orientation-reversing gluing,
all remaining torus matrices lift from quarter turns and twists on
the four-pointed sphere, since these give the generators of
\(SL_2(\mathbb Z)\). Torus gluings are determined up to isotopy
by their homology actions. The quotient along a tree therefore gives
an arborescent link in \(S^3\), and determinant one makes it a knot.
Connected sums downstairs realize the connected sums upstairs.

By (6) and the [crossing number theorem](jones-crossing-bound.md)
this presentation has
\[
                        c(K)\le5\kappa(K)/24\le60 L(Y_K).
\]
In fact the estimate just before the equality discussion in the
crossing number proof improves the last constant. Each proper
vertex contributes at most \(10 L_v\) for the term \(\sum_i q_i\)
in (6) of that proof. Indeed \(L_v\ge Q^2/900\) and
\(\sum_i q_i\le Q/3\), with \(Q\ge30\). The path terms cost at most
\(7C_*/64\). Thus
\[
                    c(K)\le 10\sum_v L_v+\tfrac7{64}C_*
                                  \le \tfrac{63}{2} L(Y_K).
\]
This proves finiteness of the sublevel sets. It also proves \(L>0\)
away from \(S^3\).

Finally suppose \(L=1\). Discard trivial connected summands. If there
is a single vertex, (4) forces the triple \((2,3,5)\), whose cover is
the Poincaré sphere up to orientation. Otherwise exactly one path has
positive weight, equal to 288, and every vertex term is zero. Every
edge must lie on that path since its cut correction is positive.
An interior vertex of the path would have a rational leaf off it,
multiplying its weight by at least four. Thus there are just two
vertices, each with \(B=12\) toward the other. The leaf denominators
are necessarily \(2,3\) on each side. The two incoming denominators
on the middle edge are one since \(L_v=0\). Both capped knots are
unknots, so the two covering knots lie in \(S^3\). Each exterior
consists of solid tori meeting in an annulus of winding numbers
two and three. The core of the filling is a trefoil. Indeed the
filling has distance one from the fibre and extends the fibration
over a regular fibre. A regular fibre lies on the splitting torus
with those winding numbers. Conversely any standard splice of two
trefoils gives \(L=1\) by (3), and (4) gives the same value for
the Poincaré sphere.

The [exact calculations](../scripts/jones-conway-splice.py)
check the normalization, the two rational inequalities, the
signed filling family and the splice correction. The covering,
signature, surgery and LMO arguments are mathematical proofs
awaiting review.
