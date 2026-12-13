# Detection for a rational tangle on the side of a repeated piece

Use a rectangle with three ends at the top and three at the
bottom. A **side attachment** means gluing the two left ends
of a four-ended tangle \(R\) to the top right and bottom right
ends of this rectangle, in order. The two right ends of \(R\)
become the new top right and bottom right ends. A horizontal
matching in \(R\) leaves the original picture unchanged.
Top and bottom braids are composed vertically.

**Theorem (paper proof).** Form one piece as follows.

1. Begin with any crossingless matching of the six ends.
2. Apply arbitrary three-braids at top and bottom.
3. Make one side attachment of **any rational tangle**.
4. Apply arbitrary three-braids at top and bottom again.

Repeat the piece \(n>1\) times vertically and close cyclically
without extra twists. If the result is a knot of Jones polynomial
one then it is trivial. All four braid words, the rational
fraction and the period are unrestricted. One can choose the
left side instead by reflection. The starting pieces with three
through strands amount to starting with **any three-braid**.

Two conditions on the one-dimensional bracket block, denoted
by \(a\), will suffice. By the
[minus-one theorem](jones-periodic-three-determinant.md) and
its proof we need
\[
           a(-1)=0,\qquad a\equiv0\bmod p                         \tag{1}
\]
as a value and a Laurent polynomial respectively, for any prime
\(p\mid n\). We will remove global signed monomials in \(A\)
freely, using \(A_0=e^{\pi i/4}\) for the value in (1).
Such monomials also include the one-dimensional contributions of
the outside braid words, so they can be ignored in testing (1).

## The side operation

Put \(q=A^{-2},\ y=-q^2=-t,\ \delta=-q-q^{-1}\).
Write the bracket of \(R\) as \(\alpha\) times the horizontal
matching plus \(\beta\) times the matching joining the two ends
on each side. The operation on the three-strand algebra is
\(\alpha I+\beta E\), where \(E\) closes the last top and bottom
ends together and adds a new straight strand on the right. Thus
\(E^2=\delta E\). In the
[coordinates \(a,X\)](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings)
the new through coefficient is
\[
                        \alpha a+\beta(\delta a+X_{22}).           \tag{2}
\]
Indeed the identity gives an extra loop under \(E\), and the
only other basis diagram producing the identity has both arcs
in positions \(23\).

We use the classification of rational tangles by their fractions
and the bracket specialization at \(A_0\), as in
[Sikora, §§2 and 7](https://arxiv.org/pdf/2005.08162)
and the [rational coordinates](jones-arborescent-curvature.md#bracket-coordinates-at-determinant-one).
Concretely the pair \((\alpha,\beta/i)\) at \(A_0\) is a common
phase times coprime integers giving denominator and numerator.
The projective value identifies the rational tangle up to
unframed isotopy. The sign of the elementary twist can equally
be chosen by its bracket. With through coefficient one, the
integer twists with single step \(I+qE\) have column
\[
                (1,x_l),\qquad x_l=(y^l-1)/\delta
                    =q(1+y+\cdots+y^{l-1})\quad(l>0),
\]
with the quotient formula valid for all integers \(l\).
In particular \(x_l(A_0)=-il\). A quarter turn gives
\((x_l,1)\). These statements also follow by taking powers
using \(E^2=\delta E\) and swapping the matchings.

## Starting with one through strand

Here \(a=0\) and the matrix of coefficients is an outer product
\(X=u v^{\mathsf T}\). Cut the single through arc. Each side
is a rational four-ended tangle, since the first braid words
only apply boundary moves to an elementary matching. Its two
coefficients are indexed by the arc on \(12\) or \(23\).
The corresponding fourth endpoint goes to the cut.

By (1),(2) we have \(\beta u_2v_2=0\) at \(A_0\).
If \(\beta=0\) there, \(R\) is horizontal. If \(u_2=0\)
there, the top tangle is the elementary one with a cap at
\(12\), by the same rational classification. Keep this cap
and the arc from the third top point to the cut on the top
side. The new bottom four-ended piece is the previous bottom
piece joined to \(R\) along the two consecutive ends consisting
of the cut and the last bottom point. It is arborescent. The
case \(v_2=0\) is the upside-down version. Thus in each case
there is still a separating disk meeting one strand, with
arborescent four-ended pieces on the two sides. The final
braids are boundary moves on the pieces.

Cutting at this disk in the annular closure exhibits a single
long knot. The ordinary closure is an arborescent knot, obtained
by gluing the two four-ended sides by their four corresponding
ends. The \(n\)-fold lift is its \(n\)-fold connected sum, so
unit Jones requires the ordinary closure to have unit Jones
by multiplicativity and the value at one. Use
[arborescent detection](jones-arborescent-curvature.md).
This proves the assertion in the one-through case.

## Starting with a braid

Write \(s_1,s_2\) for the braid generators, \(Y\) for the initial
braid, \(Z=(s_1 s_2)^3\). Remove its bracket phase so that \(a=1\).
In the two-dimensional block \(B\), change basis by
\(D=\operatorname{diag}(1,q^{-1})\), writing \(B=D M D^{-1}\).
Then
\[
      M(s_1)=\begin{pmatrix}y&1\\0&1\end{pmatrix},\qquad
      M(s_2)=\begin{pmatrix}1&0\\-y&y\end{pmatrix},\qquad
      M(Z)=-y^3 I .
\]
The rule \(X=(B-I)G^{-1}\) gives
\[
            X_{22}=\frac{\delta(B_{22}-1)-B_{21}}{\delta^2-1}.
\]
At \(A_0\) this equals \(i M_{21}(1)\), with argument 1
referring to \(y\). Thus (1),(2) require
\(\alpha+i M_{21}(1)\beta=0\) there. The rational tangle is
exactly the quarter turn with
\[
              (\alpha,\beta)=(x_l,1),\qquad l=M_{21}(1),
\]
up to phase. Mirroring the whole picture negates \(l\) since
it takes both integral shears to their inverses by simultaneous
diagonal conjugation. Take \(l\ge0\).

Set \(P_Y=(1-y)M_{22}+M_{21}\), and write
\([l]_y=1+\cdots+y^{l-1}\), zero at \(l=0\).
Multiplying the new scalar (2) by \(q(\delta^2-1)\) gives the
second necessary condition
\[
      P_Y\equiv (1-y+y^2)[l]_y + (1-y)(y+y^{-1})\pmod p.           \tag{3}
\]
Here \(q\delta=y-1,\ qx_l=-y[l]_y,\ q B_{21}=M_{21}\).
Notice that the right hand side has span three at \(l=0\),
equals \(y^{-1}\) at \(l=1\), and has span \(l+2\) at \(l\ge2\),
with extreme coefficients one. These statements hold at every
prime.

## A span bound for a double coset

Left or right multiplication by \(s_1\) does not affect \(P_Y\),
by its displayed matrix. It also leaves \(M_{21}(1)\) unchanged.
Multiplication by \(Z\) only contributes \(-y^3\) to the polynomial
as a factor, and negates \(M_{21}(1)\).

If \(l=0\) the braid is in \(\langle Z,s_1\rangle\), so \(P_Y\)
has span one, excluding (3). For \(l>0\), up to left and right
\(s_1\) powers and a central power one has
\[
               V=s_2^{-d_1}s_1^{d_2}\cdots s_2^{-d_h},
                    \qquad h\text{ odd},\quad d_j\ge1.             \tag{4}
\]
Indeed at \(y=1\) the map to \(\mathrm{PSL}_2(\mathbb Z)\)
is the usual \(B_3/\langle Z\rangle\) isomorphism by the
[three-strand presentation](three-strand-burau-reduction.md#from-artin-moves-to-cyclic-form).
Choose the integral sign with lower left \(l>0\), and use
outer shears to put both diagonal entries in \([1,l]\).
The remaining entry is then nonnegative by determinant one.
A nonnegative determinant-one matrix is a product of the
two positive shears by successively subtracting the smaller
row from the larger. Unless it is the identity the rows are
comparable, since strict inequalities in opposite directions
force determinant at least two or negative, except at identity.
Delete any outside upper shears to get (4). The case \(l=0\)
uses the same isomorphism and upper triangular matrices.

Now
\[
           \operatorname{span} P_V
                  \ \le\ \sum_i d_i\ \le\ M(V)_{21}(1)=l.          \tag{5}
\]
For the second inequality track the lower row at 1.
After the first negative power of \(s_2\) it is \((d_1,1)\).
Appending \(s_1^a s_2^{-b}\) changes the first entry \(x\)
to \(x+b(ax+z)\) where \(z\ge1\) is the second entry, gaining
at least \(a+b\). For the first inequality all exponents of
the matrix product lie between minus the sum of the odd powers
and the sum of the even powers in (4), using
\(M(s_2^{-1})=\left(\begin{smallmatrix}1&0\\1&y^{-1}\end{smallmatrix}\right)\).
The last factor lowers the top possible degree in the second
column by at least one, allowing the extra \(y\) in \(P_V\).
Reduction modulo a prime cannot increase this range.

Thus \(l\ge2\) is impossible. When \(l=1\) we have
\(Y=s_1^u Z^k s_2^{-1}s_1^v\). Since \(P_{s_2^{-1}}=y^{-1}\),
(3) forces \(k=0\) by the exponent, even in characteristic two.
The two outside powers act on the first two positions, away
from the attachment, so can be moved outside it. The side
piece has column \((q,1)\), i.e. the side crossing of the
same bracket type as \(s_2^{-1}\) after a quarter turn of the
local frame. Explicitly its action is \(I+q^{-1} E\) up to
phase. The two crossings cancel by Reidemeister II, leaving
the matching with both arcs on \(23\). One can also see the
cancellation by noting that the side crossing exchanges the
two right endpoints of the crossing of the \(23\) strands.
In the small disk containing these four endpoints the result
is rational with column proportional to the cap-cup matching,
since \(1+q^{-1}\delta+q^{-2}=0\). Thus rational classification
alone also gives the stated isotopy. We are back to a single
through arc with a rational tangle on each side, already handled.

## Calculation check

Run `python3 -S scripts/jones-periodic-three.py --self-test`.
The [script](../scripts/jones-periodic-three.py) checks (3)
on fixed examples by computing the scalar before the basis change
on all five crossingless states, then comparing with the
two-dimensional braid matrices. These checks are independent of
the general proof.

[Lean](../Proofs/JonesPeriodicSpan.lean) checks the general exclusion
at \(l\ge2\) by tracking both Laurent coefficients of the lower row,
their values at one, and their common support interval. With row
\((x,z)\) just before the last inverse lower shear, \(P_V\) is
\(x+y^{-1}z\). The theorem `incompatible` rules out (3) for
any shift and sign and any modulus \(p>1\). The reduction to this
shear word, the tangle arguments and the small cases are paper proofs.

For arbitrary sequences of side crossings interspersed with
ordinary full twists on a triple, see the
[side word theorem](jones-periodic-side-words.md).
