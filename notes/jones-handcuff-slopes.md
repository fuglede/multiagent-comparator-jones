# At most two zero slopes for any two-string tangle

**Update.** The [Gaussian gap theorem](jones-handcuff-unique.md)
sharpens the bound to one for actual tangles, and finds the only
candidate. Thus the two-zero hypothesis below is impossible. The
independence statement here still applies to arbitrary vectors.

Fix a four-ended tangle \(T\) consisting of two arcs. Use color
two on each arc. We impose **no rationality condition on \(T\)**.

A test joins \(12\) and \(34\) at two trivalent vertices and
connects the vertices by one edge, all in color two, with any
rational change of boundary coordinates. The test is indexed by
the slope of the separating circle of this tree on the four-point
sphere. The value is the [handcuff bracket](jones-handcuff.md)
when each vertex joins ends of the same arc.

**Theorem (paper proof).** Among all rational slopes at most
**two** tests have zero value. Every zero must join ends of the
same arc. If one is split, it is the only zero. In particular
either of the following would disprove Jones detection.

* Two distinct zero slopes for a single tangle.
* One zero with a nonzero color-four coefficient in the same
  fusion basis.

These are sufficient conditions. The nonsplit zero criterion
also applies if a tangle has only the color-zero coefficient
but has no separating disk of the required slope.

For [sums of proper rational tangles](jones-handcuff-sums.md)
the number of zero slopes is always zero.

## The family of test vectors

Use the reflected bilinear gluing form of the
[rational tangle theorem](jones-handcuff-rational.md), at \(n=2\).
A test is a line in the three-dimensional space with orthonormal
basis \(v_0,v_1,v_2\), for intermediate colors \(0,2,4\).
Take the reference line \(v_1\) at \(\infty\). Use \(R\)
for a half-twist at \(12\), choosing its sign as in the
degree formula, and \(J\) for the half-twist of the first
three ends exchanging 1 and 3. Choose slope coordinates
\[
                        R:r\mapsto r+1,\qquad J:r\mapsto-1/r .
\]
These are the usual rational tangle coordinates, up to convention.
For example one may use the two adjacent pair vectors on the
four-point sphere in the double cover. The two braid generators
give the opposite elementary shears, by the
[Fox calculation](jones-torelli.md#coordinates-and-the-determinant-test).
Equivalently use [rational tangle fractions](https://arxiv.org/abs/math/0311499)
with the elementary caps at infinity. The braid action factors
projectively through the modular group, since the center of the
three-braid group acts by scalars. More explicitly \(J^2\) and
\((JR)^3\) are projectively trivial. The stabilizer of infinity
in the modular group consists of translations and \(R\) is
diagonal. Thus \(Y_r=g v_1\), where \(g\infty=r\), is well
defined up to scalar. Moving the coordinates simultaneously
preserves linear independence of any list of test lines.

## Degrees seen from infinity

For a finite \(r\), all three coordinates of \(Y_r\) are nonzero.
Let \(D_i\) be twice the degree at \(t=\infty\) of coordinate
\(i\), considered up to adding the same constant to all three.
Then
\[
 D_i=
 \begin{cases}
     d(i,1)-i(i+1)r & r\in\mathbb Z,\\
     i-i(i+1)\lceil r\rceil & r\notin\mathbb Z,
 \end{cases}                                                     \tag{1}
\]
where \(d(i,j)\) is from the
[degree formula](jones-handcuff-rational.md#degrees-of-the-equal-color-change-of-basis).
In particular \(d(i,1)=(-1,0,-1)_i\).

For an integer use \(R^r J\). Otherwise take the nearest integer
\(k_0\) to \(r\), then repeat at \(1/(k_0-r)\), stopping at an
integer. Ties can be broken either way. Denominators strictly
decrease and all subsequent \(k_i\) have absolute value at least
two. This represents the test by
\(R^{k_0} J R^{k_1} J\cdots R^{k_l} J v_1\).
In the unique leading path from the rational tangle theorem,
the first internal index is 0 for \(k_1>0\) and 2 for \(k_1<0\).
All later contributions are independent of the output index.
Now \(d(i,0)=i-2\), \(d(i,2)=-i^2\), and the ceiling is
respectively \(k_0\) or \(k_0+1\). This proves (1).

In particular, once a zero is put at infinity, write the
coordinates of \(T\) in the corresponding gluing convention
as \(u_0,0,u_2\). If either outer coordinate is zero there is
no second zero. Otherwise a second zero \(r\) requires
\[
  2\deg(u_0/u_2)=D_2-D_0=
   \begin{cases}
        -6r & r\text{ integral},\\
        2-6\lceil r\rceil & r\text{ nonintegral}.
   \end{cases}                                                   \tag{2}
\]
Thus one degree already specifies an integer to test or a single
open unit interval, and can exclude both possibilities.

## Three different slopes are independent

First consider the three lines for \(\infty,r,s\). Expansion along
\(v_1\) leaves the outer two rows. If either \(r,s\) is integral,
or if they are in different open unit intervals, the degree
differences in (2) are distinct. The determinant has a unique
leading term.

For a general triple choose a Farey triangle such that no open
interval between its successive vertices contains two of the
points. Here neighboring rational numbers are represented by
primitive columns with determinant \(\pm1\). To find a suitable
triangle start at \(\infty,0,1\). If two or more of the points
lie in one open interval, flip across the corresponding edge,
subdividing that interval at the mediant in adjacent coordinates.
The opposite open interval now has at most one point. If a
further flip is needed, it is in one of the two new subintervals.
This terminates. In a chosen interval write a point as a primitive
positive integer combination of its two boundary vectors, choosing
their signs toward the interval. Each subdivision subtracts the
smaller coefficient from the larger for points still in a new
open interval. Equal coefficients give the new vertex. There
cannot be infinite nesting for the finite list.

Send the triangle back to \(\infty,0,1\) by a modular transformation.
This is possible since adjacent primitive columns form a basis,
and the third vertex can be taken to their sum, choosing cyclic
order for determinant \(+1\). If a tested point is a vertex,
use the cyclic symmetry of the triangle to make that point
infinity. The other points now include an integer or lie in
different open unit intervals, covered above.

Otherwise there is one point in each of
\((-\infty,0),(0,1),(1,\infty)\), so the three ceilings are
distinct. In the determinant the row term \(i\) of (1) gives
a common total. Among permutations there is a unique maximum
of \(-\sum_i i(i+1)\lceil r_{\pi(i)}\rceil\), obtained by
oppositely sorting the strictly increasing row factors and the
distinct ceilings. Any inversion relative to this ordering can
be improved by a swap. Thus the determinant again cannot vanish.

## Deducing the knot criteria

The color-two tangle is nonzero. At \(t=1\) crossing changes
are immaterial up to sign, and it specializes to the tensor for
its endpoint pairing. One way to see the nonvanishing is to
close against its own pairing, giving two color-two circles
after crossing changes, each of dimension three. The projectors
are regular here since \(\delta=-2\). Testing a different pairing
at 1 gives the theta graph up to sign after crossing changes.
Its trihedron evaluation for \((2,2,2)\) is nonzero by the
[trihedron formula](https://msp.org/pjm/1994/164-2/pjm-v164-n2-p07-s.pdf#page=5).
Thus zeros can only be handcuffs. Independence of any three test
vectors bounds the number of zeros by two.

If the resulting handcuff splits, take a small regular neighborhood
of the joining tree (including the vertex stars) adapted to the
splitting sphere. The sphere meets that neighborhood in one
meridian disk on the connector. The rest of the sphere is a
disk separating the two arcs in the exterior ball, at the
specified slope. Shrinking the original tree ball to this
neighborhood only adds a boundary collar with the four end
segments. Thus in these coordinates the tangle is a pair of
caps with possible local knots. Its vector is proportional
to \(v_0\) since any local knot acts by a scalar on \(f_2\).
Consequently it has just one zero by the rational tangle theorem.

So two zeros, or one with nonzero \(u_2\), certify nonsplitting.
Apply the [handcuff construction](jones-handcuff.md) to obtain
the claimed implication for Jones detection.
