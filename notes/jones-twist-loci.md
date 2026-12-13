# Solving for all twist exponents at once

For twists along disjoint disks, the [unknot locus](jones-unknot-loci.md)
also has an effective affine description. The comparison decides
Jones detection on the whole parameter space.

Fix a knot diagram and finitely many places for full twists.
At each place one can surround an arbitrary number of strands,
in any orientations. The disks can also be given by boundary
conjugators on a bridge sphere, so the resulting operators need
not commute. Keep their order fixed. Write \(V_{\mathbf k}\)
for the normalized Jones polynomial with \(\mathbf k\in\mathbb Z^b\)
the **independent** numbers of full twists.

**Theorem (paper proof).** All solutions of \(V_{\mathbf k}=1\)
form a finite union of sets
\[
                        (\mathbf p+U)\cap\mathbb Z^b
\]
where \(\mathbf p\) is integral and \(U\) is a rational vector
subspace. The description is effective with no bound on
\(\mathbf k\) and no congruence conditions inside each affine space.
If \(s_i\) is the disk size and \(d_i=1+\lfloor s_i/2\rfloor\),
it suffices to know the orientation sums on the disks and the
polynomials on the interpolation grid \(0\le k_i<d_i\).

The theorem also works with any specified target polynomial.
For \(b\) triples and target one the equation has at most
\(2^b+1\) different exponent slopes. With [the Torelli form](jones-torelli.md)
the disks needed for a determinant-one knot have sizes three
and five, giving two and three interpolation nodes respectively.
The method is intended for a few variable disks. The number of
interpolation values is a product and the number of linear systems
can grow rapidly with the number of disks. No uniform bound on
the number or complexity of disks needed for the full knot problem
is claimed.

## Laurent interpolation

Use \(q=A^{-2}, t=q^2\). For \(s\) selected strands of total
orientation sum \(D\), put
\[
              \lambda_r=(3D^2-r(r+2))/4,\qquad
              r=s\bmod2,\ s\bmod2+2,\ldots,s .
\]
These integers are distinct. In the block with \(r\) through
strands the normalized full twist acts by \(t^{\lambda_r}\).
Indeed the writhe increase is \(D^2-s\), which is even,
the crossing phase is \(A^{s(s-1)}\), and the
[block scalar](jones-powers-blocks.md#generic-blocks-and-full-twist)
is \(q^{(s(s+2)-r(r+2))/2}\). Multiplying gives the claim.
Full twists are pure, so the orientation sums are independent
of the exponents. At a cut on a sphere with \(2m\) ends one
can drop \(r>2m-s\). Every diagram at this cut has at most
\(2m-s\) through strands and factors through that many points.

By the spectral expansion at each position and multilinearity,
the possible slopes are tuples of the \(\lambda_r\). To recover
their rational function coefficients, interpolate one axis at
a time. If the nodes on an axis are \(u_j=t^{\lambda_j}\), the
samples at \(k=0,\ldots,d-1\) have matrix \((u_j^k)_{kj}\).
For slope \(j\) use the row of ascending coefficients of
\[
                         \prod_{l\ne j}\frac{X-u_l}{u_j-u_l}.
\]
Applying it to a column \(u_i^k\) gives \([i=j]\).
Multiplying through by the product of the Vandermonde determinants
clears all denominators. Subtract the target times that product.
Collect equal slopes and remove zero coefficients. It remains
to solve
\[
                  \sum_\nu p_\nu(t)t^{v_\nu\cdot\mathbf k}=0       \tag{1}
\]
with distinct integral slopes and integral Laurent coefficients.
None of these operations require twisting by the unknown exponents.

## Solving the equation

Maintain a system of rational linear equations on \(\mathbf k\).
On its affine space reduce each \(v_\nu\cdot\mathbf k\) to a
linear form on the free coordinates plus a constant. Absorb
the constant into \(p_\nu\) as an exponent shift. Use rational
exponents here, or clear a common denominator in the variable.
Combine equal remaining slopes again.

* If the equations have no integral point, discard the branch.
* If all coefficients cancel, take every integer point on this
  affine space. One nonzero coefficient alone gives no solutions.
* Otherwise at the highest resulting degree there must be two
  terms with opposite leading signs. For every such pair \(i,j\)
  branch on the equality
  \[
               (v_i-v_j)\cdot\mathbf k=\deg p_j-\deg p_i
  \]
  in the reduced coordinates. No inequalities are needed, since
  every accepted space is checked for an identity in (1).

The slopes are distinct on the current space, so the dimension
decreases at each branch. This proves termination and completeness.
For integer points start with the standard lattice and insert
one equation at a time. In the current basis use two-column
Bézout operations to bring its coefficient row to
\((d,0,\ldots,0)\), with \(d\) a gcd up to sign. Check divisibility
of the adjusted constant and translate along the first basis
vector by the required quotient. The remaining basis vectors
parametrize exactly the new integer lattice. The script caches
rational row-reduced systems and removes contained components.

## A sharper result for two mixed triples

Assume the original knot has Jones polynomial one, and both
disks have three ends with mixed orientations. There are fixed
rational functions \(A,B,C\) with
\[
 V_{k,l}-1=A(X-1)+B(Y-1)+C(X-1)(Y-1),\qquad
                     X=t^{-3k},\quad Y=t^{-3l}.                    \tag{2}
\]
This follows from the [two-channel equation](jones-triple-twist.md#two-channels-and-two-evaluations)
at each disk separately. Suppose \(AB\ne0\), meaning each twist
alone changes Jones. Then the only possibilities are

* at most three solutions in addition to \((0,0)\),
* exactly the line \(l=-k\), when \(A=B=C\), or
* exactly the line \(l=k\), when \(A=-B,\ C=0\).

For twists on a three-bridge sphere the last option is impossible.
Indeed each transported three-through projection has rank one.
If \(A,B\ne0\), the two outer pairings in the matrix element of
the product of projections are nonzero. Its middle pairing is
also nonzero, since at \(q=1\) the through coefficient of the
transported through vector is one of \(1,-1,1/3,-1/3\), by the
[permutation calculation](jones-periodic-triple-twists.md#at-one-and-at-every-prime).
So \(C\ne0\).

For the bound, a nonzero solution has both entries nonzero.
Divide (2) by \((X-1)(Y-1)\) to obtain
\[
 f(l)=\alpha f(k)+\beta,\qquad
 f(k)=\frac{1}{t^{-3k}-1}+\frac12,\qquad
 \alpha=-B/A,\quad \beta=((A+B)/2-C)/A .
\]
Different solutions have distinct \(k\)'s and distinct \(l\)'s.
Set \(t=e^h\), so
\(f(k)=-1/(3kh)-kh/4+O(h^3)\).
If there are at least two nonzero solutions, subtraction shows
that \(\alpha\) is an even series with nonzero constant \(a\),
and \(\beta\) is odd with at most a simple pole. Comparing the
coefficients of \(h^{-1}\) and \(h\) yields constants \(b,c,d\)
independent of the solution with
\[
                       1/l=a/k+b,\qquad l=ak+c/k+d .
\]
Hence \(k^2=(a+bk)(ak^2+dk+c)\). Four distinct nonzero
solutions force this cubic to be an identity, so \(b=0\)
and \(a^2=1\). Thus \(l=k\) or \(l=-k\) uniformly, and two
such solutions already give the corresponding identity in
(2) by subtraction. This proves the alternatives.

If \(A=0\), (2) is simply \((Y-1)(B+C(X-1))\), giving the axis
\(l=0\) and at most one more line \(k=\mathrm{constant}\),
unless the whole plane works. The case \(B=0\) is symmetric.

## Running the solver

The [script](../scripts/jones-twist-loci.py) uses the adjacent
bridge matching \(M\), the complementary closing matching \(S\)
and an optional initial word. A disk is specified by its number
of points and a boundary braid read in execution order. Perform
the braid, twist the first specified number of points, then
undo the braid. The free integer parameters multiply the basis
vectors listed for each origin.

~~~sh
python3 -S scripts/jones-twist-loci.py '[[3,[2,-4,3,3]],[3,[4,-2,3,3]]]'
python3 -S scripts/jones-twist-loci.py '[[3,[2,4,3]],[3,[2,4,3]]]'
python3 -S scripts/jones-twist-loci.py --bridges 4 '[[4,[2,4,6,3]],[2,[2]]]'
python3 -S scripts/jones-twist-loci.py --self-test
~~~

The first gives just \((0,0)\), proving detection for all integer
powers in that family. The second gives exactly \(k+l=0\), where
the two twists cancel as braids. The third gives the four points
of \(\{0,1\}^2\). The solver decides Jones equality only. The
self-test includes direct Laurent comparisons off the interpolation
grid, nonintegral restrictions, and identities on output spaces.

All four solutions in the third example are also unknots. To
verify this write words in execution order. The first disk is
conjugated by \(2,4,6,3\) in generator indices. The \(6,3\)
commute with the full twist on \(1234\), and \(2\) commutes
with \(4\) and this full twist. Thus only \(4\) is needed.
After \(4\), the pair \(12\) remains a standard cap. On this
system the four-point twist can be replaced by a full twist
on \(34\), since the former passes the isolated cap around
the other two ends. More explicitly, shrink the cap into a
small subball just inside the boundary. The pure motion of
this subball around the other ends after factoring off the
\(34\) twist extends by dragging the subball in a boundary
collar disjoint from the other strings, with its internal
twist immaterial. The first operation on \(M\) therefore
becomes \(4,3^{2k},4^{-1}\). The second is \(2,1^{2l},2^{-1}\).

For adjacent generators \(a,b\) with \(a\) at a standard cap,
\[
                b a^2 b^{-1}=(ba)^3 a^{-2} b^{-2}.
\]
This follows by multiplying on the right by \(b^2a^2\) and
using \(aba=bab\). The first two factors on the right fix
the system because the triple contains that cap. At \(k=1\)
this leaves \(4^{-2}\), still preserving cap \(12\). At
\(l=1\) the second operation similarly leaves \(2^{-2}\).
Either operation can also be absent. Both remaining generators
twist caps of the closing matching \(S\), proving triviality.
