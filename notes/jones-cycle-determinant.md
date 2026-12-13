# A positive cycle weight at the determinant evaluation

Use the [directed twist diagrams](jones-annular-cycles.md#diagrams)
with any number of layers. Here is a second detection theorem. It
works even when different shortest cycles cancel in the expansion
at \(+1\).

The [ribbon version](jones-ribbon-cycles.md) allows arbitrary band
knotting. It derives another determinant formula from a Seifert
matrix and gives examples with Alexander polynomial one.

**Theorem (paper proof).** Suppose every twist power is even,
there is a directed cycle, and the shortest cycle length \(s\)
is at least two. If the products of twist powers on all shortest
cycles have the same sign, then
\[
 V_K(-1)=1,\qquad
              \operatorname{ord}_{t=-1}(V_K-1)=s .
\]
This includes **any loopless cyclic graph with all powers positive
and even**. Parallel edges count separately. For any one base
layer with nonzero even powers of the same sign and at least one
cycle, this detects **every proper cyclic repetition**. In the
lift there is a cycle and the length is at least the period.

In fact for each individual operation \(e\) an odd integer \(b_e\)
is read from its disk by one Fox coloring. Write \(B_\gamma\) for
the product of those integers along a cycle. Then for all even
powers, regardless of signs, the formula is
\[
 [x^s]\big(V_K(-e^x)-1\big)
   = \sum_{\gamma}
       \left(\prod_{e\in\gamma}\frac{3m_e}{2}\right)
                 \left((1-2^s B_\gamma)^2-1\right),              \tag{1}
\]
summing over shortest cycles without base point. Each parenthesis
on the right containing a square is strictly positive for \(s\ge2\).
It has 2-adic valuation \(s+1\). This gives a second odd-count
criterion, using individual edges. In particular with a single
shortest cycle, the leading coefficients in \(V_K(\pm e^x)-1\)
have **the same** 2-adic valuation \(1+\sum_{e\in\gamma}v_2(m_e)\).

The diagram class here consists of ribbon knots. At every seam
do the disjoint band surgeries replacing the two parallel seam
strands at each vertex by a short return arc on either side.
All operations now undo from outside in, since every source pair
is capped within its disk. The resulting planar diagram is the
unlink with one circle per vertex and one additional circle. Indeed
the output caps have been closed individually, and the input
turns and remaining seams make the last circle. Reversing the
bands on disks for this unlink gives a ribbon disk. This explains
why the square below is natural. The calculation determines the
square root up to sign.

## One integer per disk

Use Fox colors, with generator \((u,v)\mapsto(v,2v-u)\) in
clockwise boundary order (outputs increasing, then inputs decreasing).
On the boundary of the original ball start with color 1 at the two
output ends of \(A_a\) and 0 everywhere else. Apply the disk twist
**once**, independently of \(m_e\). The only change is that both
ends of \(C_j\) now have color \(2b_e\), in the gauge described
below. In particular both end colors must be measured relative to
the common alternating sum on either face. This prescription permits
arbitrary disk paths obeying the disjointness rules.

Here are details. On either face number positions in increasing
order and set the alternating sum \(x_1-x_2+\cdots+x_W\) to zero
by subtracting a constant. Before this normalization the two sums
are equal, since the total alternating sum around the boundary
is zero. They agree initially by the pairing and every boundary
braid preserves the total. The gauge is unique since the face
width is odd. Gluing all the layers makes these constants agree,
leaving just the usual constant coloring to remove.

On either normalized face the adjacent pair vectors
\(f_i=e_i+e_{i+1}\) form an integral basis, by elimination from
the left. Use the alternating form
\(\omega(f_i,x)=x_{i+1}-x_i\). It is unimodular since in the
odd-even splitting the cross matrix is triangular with diagonal
entries of magnitude one. On the whole boundary the form is
the output form minus the input form. Equivalently take the
adjacent pair rule on the full cyclic list with alternating
sum zero, modulo constants. The adjacent pairs span before
the quotient and the constant vector pairs to zero. Restricting
to our two face bases gives the stated difference. Each braid
generator is a transvection for this form.

Let \(U_j\) be \(f_{2j}\) on the input and \(V_a\) be \(f_{2a}\)
on the output. Together they span a Lagrangian \(H\).
For a consecutive triple the full twist acts by minus identity
on the symplectic plane spanned by its two adjacent pair vectors
and identity on the orthogonal complement. Indeed the two
transvections restrict to the elementary opposite shears there,
whose product cubed is minus identity. This also handles a
transported disk by conjugation. Write its action \(R=I-2\Pi\)
with \(\Pi\) the integral orthogonal projection onto that plane.

The plane contains \(U_j\) and is orthogonal to the other \(U\)'s
and to every \(V_c\) for \(c\ne a\). To see this, straighten the
disk and the segment \(C_j\) inside it. Half twists about arcs
inside the disk have transvection vectors in the plane and those
on disjoint arcs have vectors in its orthogonal complement.
This follows in the straightened coordinates by making the arc
consecutive inside or outside the triple. The transvection
determines its primitive vector up to sign by the image of its
difference from identity.

Now \(\Pi V_a\) pairs to zero with \(U_j\), so is an integral
multiple of \(U_j\) in that plane. Modulo two the coloring action
of a braid just permutes positions. In straightened coordinates
the plane consists modulo two of the even subsets of the three
points, represented by indicator vectors modulo constants.
\(V_a\) has exactly one of its two points inside the triple,
so pairs nontrivially with the pair vector joining that point to
one of the source ends. Indeed modulo two the alternating form
is the ordinary dot product on even subsets modulo constants.
Thus \(\Pi V_a\) is an **odd** multiple of \(U_j\), and
\[
                 R U_j=-U_j,\qquad R V_a=V_a+2b_e U_j
\]
with all other marked vectors fixed. This proves the color rule.

## A square determinant for arbitrary powers

Build a matrix \(E\) on the vertices, initially zero. Run the
operations in execution order in each layer. Ignore the even
powers. For an odd power on \(e:u\to v\), negate the entire row
\(u\), then add \(2b_e\) at column \(v\) of that row. Then
\[
                        V_K(-1)=\det(I-E)^2 .                     \tag{2}
\]
In particular a single directed cycle of operations used once,
with all other edges omitted, has value \((1-2^sB_\gamma)^2\).

To prove this choose coordinates on a face as follows. Use
\(p\) for the coefficients of the even pair vectors in the
adjacent pair basis and \(q_j=\omega(f_{2j},x)\) for the dual
coordinates. These coordinates are integral and unimodular.
The odd pair vectors span the complementary Lagrangian. For
the original matching the possible boundary colors are given
by
\[
                    p_{\rm in}=0,\qquad q_{\rm out}=0.
\]
Indeed each turned pair has equal colors, and the colors at
the two through ends vanish in this gauge. Thus \(p_{\rm out}\)
and \(q_{\rm in}\) are free.

On \(H\), in the order input then output, the operations of
a layer have product
\[
              \begin{pmatrix}D&L\\0&I\end{pmatrix}
\]
where \(D\) is diagonal with entries \(\pm1\), and \(L\) is
the row construction above with local source and target indices.
The action on the quotient by \(H\) is the inverse transpose in
the dual coordinates \((-q_{\rm in},q_{\rm out})\), by the
alternating form. Thus the transformed matching has equations
\[
       p_{\rm in}=L p_{\rm out}+N q_{\rm in},\qquad
       q_{\rm out}=L^t q_{\rm in}                                \tag{3}
\]
for some integral matrix \(N\). In detail the new \(q_{\rm in}\)
equals \(D^{-t}\) times the old one, and the new \(p_{\rm out}\)
is the old one plus an integral function of the old \(q_{\rm in}\).
So the new free variables still run over the whole lattice, and
the unknown upper block of the symplectic action can only affect
\(N\).

Identifying the two faces at each seam turns (3) into a triangular
presentation with diagonal blocks \(I-E\) and \(I-E^t\) for the
Fox color equations modulo constants. All eliminations are integral,
including propagation of colors through a braid and identification
of the alternating sums. Hence the absolute determinant is
\(\det(I-E)^2\), using the
[Fox determinant identity](temperley-lieb-zero-trace.md#principal-minors-and-the-bordered-fox-determinant)
as in the [bridge presentation](jones-torelli.md#coordinates-and-the-determinant-test).
Equivalently the presentation gives the same number of solutions
over every finite cyclic group as the reduced Fox equations, so
has the same elementary divisors apart from units. The sign of
\(V_K(-1)\) is positive because an odd square is \(1\bmod4\)
and \(V_K(-1)\equiv1\bmod4\) by the value and derivative at 1.
This proves (2).

## Mixed odd and even powers

For the more general rule let \(k\) be the smallest number of
even edges on a directed cycle. Take a cyclic graph. If \(k=0\),
start with (2) as the constant term. Otherwise the odd edges
alone are acyclic. Use subsets \(S\) of exactly \(k\) even edges
which, together with all the odd edges, contain a directed cycle.
Let \(E_S\) be built from those odd edges **and** the edges of
\(S\) used once, keeping the original order in each layer. Then
\[
 V_K(-e^x)-1=x^k
     \sum_S\left(\prod_{e\in S}\frac{3m_e}{2}\right)
              \left(\det(I-E_S)^2-1\right)+O(x^{k+1}).             \tag{4}
\]
In particular a common sign of the displayed products and one
determinant of magnitude greater than one certify exact order
\(k\), since all the determinants are odd.

To see this, leave the odd twists alone and expand only the even
ones into identity plus difference. A subset of even operations
giving an acyclic graph with the odd operations contributes zero
if nonempty, by the alternating sum of unknot polynomials. The
empty choice gives 1. At \(t=-e^x\) each even difference has
linear term \(-3m_e x P_e(-1)\), since the projection is regular
there. Write \(R_e(t)\) for the normalized single positive twist
on that disk in the bracket representation. Then
\(R_e(-1)-I=-2P_e(-1)\). Hence the coefficient for a minimal
subset evaluates each even difference as \(3m_e/2\) times the
difference between a single twist and identity at \(-1\).
Every proper subchoice gives 1 by acyclicity, so the resulting
alternating sum is just \(\det(I-E_S)^2-1\). This proves (4)
and specializes to (1).

## Checks

The [cycle script](../scripts/jones-annular-cycles.py) compares
(2) and (4) with full matching calculations on fixed examples.
Run it with `python3 -S scripts/jones-annular-cycles.py --self-test`.

* Take one layer with arrows \(1\to3, 3\to2, 2\to1, 3\to4, 4\to1\),
  all powers two, using the positive slides in the
  script. Both shortest cycles have length three. Their cubic
  coefficients at 1 are \(48,-48\) by the
  [coloring rule](jones-annular-cycles.md#the-parity-of-3). At
  \(-e^x\) both cycles have \(B=1\) and each gives
  \(27(49-1)=1296\), yielding **2592** in (1).
* In width three, use two identical layers with one edge of power
  two. Before the negative slide apply \(\sigma_1^2\) to the
  outputs and undo it after returning. Each \(b_e=3\). The
  quadratic coefficient in (1) is \(9(35^2-1)=11016\).
* With three layers of width three take powers \(1,2,1\) and
  respective \(b_e=1,1,3\). Formula (4) gives linear coefficient
  \(3(23^2-1)=1584\).

These are tests of the formulas. The general derivation uses
only the individual color responses, matrix operations and the
acyclic isotopy.
