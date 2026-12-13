# An obstruction at minus one for every period

Use a radial cut meeting an annular knot \(D\) in three points.
Let \(T\) be its cut tangle and let \(a,B\) be the one- and
two-dimensional normalized bracket matrices, \(b=\operatorname{tr} B\),
\(c=\det B\). Use \(t=A^{-4}\). As in the
[three-intersection argument](jones-periodic-three.md), \(D_n\)
denotes the cyclic lift, obtained by composing \(n\) copies.

**Theorem (paper proof).** For the closure of **any** such tangle
\[
                            c(-1)=a(-1)^2 .                         \tag{1}
\]
If **any** \(D_n\), \(n>1\), is a knot of Jones polynomial one, then
\[
      a(-1)=c(-1)=0,\qquad b(-1)=1,\qquad
                   (t+1)^n\mid b-1-c .                             \tag{2}
\]
In particular the quotient also has determinant one. The bound
on the multiplicity concerns the **single-copy** matrices and
does not require forming a lift. If \(b-1-c=0\) identically then
\(a=c=0,\ b=1\) identically. Thus outside the
[core trace case](jones-periodic-traces.md), every possible period
is bounded by the vanishing order on the base.

## A doubled tangle and its colorings

In the block with one through strand use the two states with
the arc in positions \(12,23\), with gluing matrix
\[
           G=\begin{pmatrix}\delta&1\\1&\delta\end{pmatrix},
                        \qquad \delta=-A^2-A^{-2}.
\]
Over the circle use \(B^\dagger=G^{-1}\bar B^{\,t}G\), where
the superscript indicates transpose. A vector of the three-strand
diagram algebra has coordinates
\[
                          x=(a,B),\qquad B=aI+X G ,
\]
where \(X_{ij}\) is the coefficient of a top arc of type \(i\)
and a bottom arc of type \(j\). The identity matching has
coefficient \(a\). Pairing two tangles by gluing all corresponding
ends after reflecting the first gives the Hermitian form
\[
   \langle x,y\rangle =
       (\delta^2-2)\bar a_x a_y+\operatorname{tr}(B_x^\dagger B_y).
                                                                         \tag{3}
\]
Indeed this is the ordinary closure trace with one circle worth
one, applied to the reflected first tangle times the second.
Reflection takes conjugate transpose with the gluing matrix, since
it swaps the two state indices and conjugates the coefficients.
The two weights follow from (3) in the
[annular trace calculation](jones-periodic-traces.md#the-annular-trace)
after division by \(\delta\). In particular (3) is regular near
\(A_0=e^{\pi i/4}\), where \(\delta=0\).

For a normalized tangle vector, \(a,X_{12},X_{21}\) are integral
Laurent in \(t\), and \(X_{11},X_{22}\) are \(A^2\) times such
Laurent polynomials. To check the phases, close each basis diagram.
The identity has three essential circles. The off-diagonal diagrams
have one essential circle. Each diagonal diagram has one essential
and one contractible circle. Thus counting the contractible circles
added on closure gives these residues modulo four in the
[annular degree rule](jones-periodic-annulus.md#the-annular-polynomial),
state by state. At \(A_0\), \(a\) is real and \(B\) has real
diagonal and purely imaginary off-diagonal, so
\[
              B^\dagger=\operatorname{adj} B,\qquad
                    \langle x,x\rangle=2(c-a^2).                   \tag{4}
\]

The doubled diagram has bracket zero at \(A_0\) with one circle
worth one. Here are details including the determinant argument.
A Fox coloring over the rationals assigns numbers to arcs split
at undercrossings, with the two under colors summing to twice
the over color. If \(T\) has \(j\) crossings, it has \(j+3\)
arcs for \(j\) equations, since it consists of three open strings.
In particular it admits a nonconstant coloring. Use the same
coloring on its planar reflection, preserving the overpasses,
to obtain a nonconstant coloring of the double.

For completeness a closed diagram with such a coloring has the
stated vanishing property. A disconnected projection already
has at least two state circles. For a connected projection, color
the regions black and white and form the planar graph on the black
regions, one edge per crossing. At \(\delta=0\) only one-circle
states survive. They correspond to spanning trees, selecting an
edge when its black regions are joined by the smoothing. Indeed
the state circles are boundaries of a thickening of the selected
spanning subgraph. One boundary component requires a single
component and no cycles, and conversely. Relative to not selecting
an edge the ratio of weights is \(i\) or \(-i\), depending on the
crossing. Since all trees have the same size, the surviving sum
is a common phase times the signed tree sum.

To see that the signed tree sum is zero, assign region values
so that across an arc the two values add to the Fox color.
Start with any value on one region and propagate. Consistency
around a crossing is exactly the Fox equation, which suffices
since these face boundaries generate the cycles of the dual cell
decomposition of the sphere. The signed differences of black
values across edges then telescope to zero around each black
region. For example, with black northwest and southeast and
horizontal overpass, the difference northwest minus southeast
equals northeast minus southwest. Switching the crossing reverses
this sign. Rotation gives the other configurations, so the signs
agree with the tree signs up to a common reversal. Thus the
black values are in the kernel of the signed graph Laplacian.
They are nonconstant, since otherwise the white values on the
connected dual graph would also be constant. Every cofactor
therefore vanishes, and the matrix-tree identity gives zero for
the signed tree sum. The identity follows as well by expanding
a reduced incidence matrix times the diagonal of signs times
its transpose by Cauchy–Binet, since the nonzero maximal minors
are the tree minors of value \(\pm1\).

The writhe phase cancels with its conjugate on the double.
Consequently (4) proves (1).

## Passing from a power to one copy

Assume \(V_{D_n}=1,\ n>1\) with connected lift. The
[winding theorem](jones-periodic-annulus.md) gives winding one,
so all lifts are knots. Choose a prime \(p\mid n\) and put
\(m=n/p\). By the same annular theorem the order-\(p\) quotient
has \(R_{D_m}\equiv1\bmod p\) since the cut has three points,
less than \(2p+1\). Its scalar block is \(a^m\), so
\(a\equiv0\bmod p\).

Set \(x=a(-1)^m,\ y=\operatorname{tr}(B(-1)^m)\), both integers.
Write \(P_j(y,z)\) for the trace of the \(j\)-th power of a
two-dimensional matrix of trace \(y\) and determinant \(z\).
Thus \(P_0=2,\ P_1=y,\ P_j=yP_{j-1}-zP_{j-2}\).
By (1) and the Jones equation at \(-1\)
\[
                     P_p(y,x^2)-2x^p=1,\qquad p\mid x.              \tag{5}
\]
At two this is \(y^2-4x^2=1\), so \(x=0\).
For odd \(p\), \(y-2x\) divides the left hand side by evaluating
at \(y=2x\). It must equal \(+1\), since modulo \(p\) we have
\(y^p=1\). Now
\[
       P_p(1+2x,x^2)-2x^p-1= p x(2+xQ(x))
\]
for an integer polynomial \(Q\). The constant coefficient vanishes
and the linear coefficient is \(2p\) by the recurrence. Every
coefficient is divisible by \(p\) since
\(P_p(y,z)\equiv y^p\bmod p\), by Frobenius on the two roots.
The last factor is nonzero modulo \(p\), so again \(x=0\).
This gives \(a(-1)=c(-1)=0\), hence \(b(-1)^n=1\).
Even for even \(n\) the sign is positive. In fact \(b(-1)=V_D(-1)\)
now, and every knot has \(V_D(-1)\equiv1\bmod4\) by
[the value and derivative at one](jones-first-order-at-one.md)
and integral coefficients.

Near \(-1\) choose analytic eigenvalues \(u,v\) with
\(u(-1)=1,\ v(-1)=0\), using the simple roots. Equation (1)
of the [three-intersection proof](jones-periodic-three.md#the-equation-over-the-jones-variable)
gives \(1-u^n=v^n+(t+t^{-1})a^n\) vanishing to order at least
\(n\). Hence \(1-u\) does also and
\(1-b+c=(1-u)(1-v)\) gives (2). Divisibility is integral by
monic division after a monomial shift.

Finally if \(1-b+c=0\), the eigenvalues are \(1,c\).
Then \(c^n=-(t+t^{-1})a^n\). The two simple zeros of
\(t+t^{-1}\) force \(a=c=0\) and thus \(b=1\).

## Lean verification

[Lean](../Proofs/JonesPeriodicDeterminant.lean) proves
`Jones.Periodic.scalar_zero` directly from the integer recurrence,
(5), and \(p\mid x\). Its proof even works for arbitrary \(p\ge2\).
After extracting \(y-2x=\pm1\), change the signs of both \(x,y\)
if needed, allowing either sign on the right. For \(p\ge3\) the
checked quadratic expansion is
\[
 P_p(1+2x,x^2)-2x^p =
                  1+2px+p(2p-3)x^2+O(x^3)
\]
with integral remainder. Substituting \(x=ph\) gives
\(1+p^2 h(2+ps)\) for an integer \(s\). The negative target is
impossible modulo \(p\), and the positive target forces \(h=0\).
The doubled-tangle identity and the derivation of the arithmetic
hypotheses are paper proofs.
