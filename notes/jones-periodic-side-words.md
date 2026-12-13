# Arbitrary words in a side crossing and a full twist

Begin with any crossingless matching on two rows of three ends
and apply any three-braids on the two rows separately. Number the
boundary ends clockwise from top left. Let
\[
           S=\sigma_3,\qquad J=(\sigma_1\sigma_2)^3 .
\]
Thus \(S\) crosses the two rightmost ends on the side and \(J\)
is an ordinary full twist on the top triple. Here a product of
operators acts on the rightmost input first.

**Theorem (paper proof).** Apply **any word** in \(S,J\) and their
inverses, then again any three-braids on the two rows separately.
Compose the resulting tangle \(n>1\) times and close cyclically.
If the result is a knot of Jones polynomial one, it is trivial.

There is no bound on alternations or exponents, nor any sign
restriction. This includes arbitrary products of the two
[conjugated twists in the example](jones-periodic-triple-twists.md#example-and-checks)
since the common first and last moves on the top triple can be
absorbed in the initial and final braids. The
[rational side proof](jones-periodic-rational-side.md) instead
allows an arbitrary rational tangle as a single side attachment.

The main calculation is a stabilizer test in two rational coordinates.
It works over every prime field, including characteristic two. The
only passage from a single Jones polynomial to this test uses
the [determinant and annular argument](jones-periodic-three-determinant.md#passing-from-a-power-to-one-copy)
for **all** periods greater than one.

## Two coordinates

Use \(q=A^{-2},\ t=q^2,\ y=-t,\ \delta=-q-q^{-1}\). Ignore
overall signed powers of \(A\). Write \(a=\pi(x)\) for the through
coefficient in a three-strand tangle vector, and let \(E\) be
the cap operator on the side as in the
[side calculation](jones-periodic-rational-side.md#the-side-operation).
Set
\[
                  f=\pi(E x)=\delta a+X_{22}.
\]
The two coordinates \((a,f)\) are Laurent polynomials in \(A\).
Under \(S^m\) they become
\[
      (a+x_m f,\ y^m f),\qquad x_m=(y^m-1)/\delta ,
\]
by \(E^2=\delta E\). To describe \(J\), let \(p_0\) have through
coefficient one and two-dimensional block zero. Then \(X=-G^{-1}\)
for this vector, so
\[
     \pi(E p_0)=\delta\gamma,\quad
     \gamma=\frac{\delta^2-2}{\delta^2-1}
            =\frac{t+t^{-1}}{1+t+t^{-1}} .
\]
The two full twist eigenvalues are \(1,t^3\). Dividing by \(t^3\),
the action is
\[
           J:(a,f)\longmapsto
                    (t^{-3}a,\ f+(t^{-3}-1)\delta\gamma a).        \tag{1}
\]
In particular at \(A_0=e^{\pi i/4}\) the two actions are
\[
             S^m:(a,f)\mapsto(a-imf,f),\qquad
             J:(a,f)\mapsto(-a,f).                                \tag{2}
\]
The last outside braid words have no effect on the vanishing
of \(a\). Before them the necessary conditions are
\(a(A_0)=0\) and \(a\equiv0\bmod p\) for any prime \(p\mid n\).

## The projective line

If the input has \(a=0\) but \(f\ne0\) in the rational function
field in characteristic \(p\), use the projective coordinate
\[
                 z=\frac{\delta a-f}{f}.
\]
It starts at \(-1\), and returns to \(-1\) precisely when \(a\)
vanishes again. Both matrices on this pair are invertible over
the field. Starting from this point all projective values belong
to \(\mathbb F_p(t)\) or infinity.

Put \(K=JS\). Directly from (1),
\[
 \begin{split}
  S(z)&=-t^{-1} z,\\
  K(z)&=\frac{d z+t(t-1)}{(-d+t^{-1})z-d},
                 \qquad d=t^2-t+1,\\
  K(z)+1&=\frac{t^{-1}z-1}{(-d+t^{-1})z-d}.                        \tag{3}
 \end{split}
\]
In particular \(K^2\) is projectively trivial and \(K(-1)=t\),
\(K(t)=-1\).

Write \(\deg\) for growth at infinity, i.e. numerator degree
minus denominator degree. Starting with \(z=-1\), apply
\[
                   S^{m_1}, K, S^{m_2}, K,\ldots,S^{m_s},K
                        \quad(m_i\ne0)                              \tag{4}
\]
in that order. At each step just after \(K\), \(z\) has degree
zero and is finite nonzero. Indeed \(w=S^{m_i}(z)\) has
degree \(l=-m_i\ne0\). The denominator in (3) has degree
\(2+\max(l,0)\), with a unique highest contribution. The numerator
of \(K(w)+1\) has degree at most \(\max(l-1,0)\) if nonzero.
Thus \(K(w)\) differs from \(-1\) by zero or by a function
of strictly negative degree. Moreover
\[
       K(S^{m_i}z)=-1\quad\Longleftrightarrow\quad
                      m_i=-1\ \text{and}\ z=-1                     \tag{5}
\]
on this set, since \(S^{m_i}z=t\) is required.
Consequently (4) returns exactly when every step is \(K S^{-1}=J\).
An additional final nonzero \(S\) power precludes return by degree.

## The braid represented by the stabilizer

There is a geometric reason to discard the scalar powers in this
calculation. In the braid group on the first four ends,
\[
                 K^2=Z_4\,\sigma_1^2,                              \tag{6}
\]
where \(Z_4\) is the four-strand full twist. Indeed
\(Z_4=J\sigma_3\sigma_2\sigma_1^2\sigma_2\sigma_3\) by winding
the last strand around the first three, and
\(\sigma_2\sigma_1^2\sigma_2=J\sigma_1^{-2}\).
Thus \(K^2\) commutes with \(K,S\). On the boundary sphere a
twist around the first four ends is equally a twist around
the complementary pair of ends \(5,6\), since a circle has the
same Dehn twist whichever side it bounds. Consequently \(K^2\)
acts by separate top and bottom braids, up to framing.

Write \(J=KS^{-1}\), pull all \(K^2\) powers aside, and reduce
the remaining word to alternating single \(K\)'s and nonzero
\(S\) powers. If its rightmost letter is \(K\), replace it by
\(S^{-1}J^{-1}K^2\), using \(K^{-1}=S^{-1}J^{-1}\). This
puts one more \(J\) power on the far right, where it fixes the
initial point. Combine the inserted \(S^{-1}\) with a neighboring
\(S\) power if present. Each such replacement removes one \(K\)
from the middle word. Continuing as needed leaves (4), possibly
empty and possibly with a final nonzero \(S\) power. By (5)
return to the initial point requires the entire braid word
to belong to
\[
                            \langle J,K^2\rangle .                 \tag{7}
\]
Conversely this group fixes the point. In particular every
return, even one first deduced **modulo a prime**, is realized
by separate boundary braids on the two triples.

## Input with a single through strand

Consider the crossingless input with one through arc before the
first two outside braids. After those braids its sides are rational
four-ended tangles and \(a=0,\ X=u v^{\mathsf T}\), so
\(f=u_2v_2\). For these rational columns, if the second coefficient
vanishes modulo a prime it already vanishes integrally and the
corresponding tangle has an actual end cap at \(12\).

Here is a direct proof. Either crossingless cap can be obtained from
the first one by three-strand braiding, since \(\sigma_1\sigma_2\)
takes the first to the second up to framing. So the coefficient
at issue is up to a unit \(M(Y)_{21}\) for the
[three-strand matrices](jones-periodic-rational-side.md#starting-with-a-braid).
If zero at \(y=1\), the integral shear action shows that the
braid is a power of \(\sigma_1\) times a central power, which
fixes the first cap as a rational tangle up to framing. Otherwise
use the [positive shear representative](jones-periodic-rational-side.md#a-span-bound-for-a-double-coset)
\(V=\sigma_2^{-d_1}\sigma_1^{d_2}\cdots\sigma_2^{-d_h}\).
Its lower left entry has leading coefficient one. After the first
inverse lower shear the lower row is \((1,y^{-1})\), with the
first degree strictly larger. Appending either generator from
\(\sigma_1,\sigma_2^{-1}\) preserves that strict inequality
and the leading coefficient of the first entry, by their row
updates. The outside powers only multiply the entry by a unit.
Thus no prime can annihilate it. The bottom cap calculation
is the same after turning the diagram over.

If \(f\ne0\) modulo the prime, (7) now keeps the input split.
If \(f=0\) modulo the prime, there is an end cap on the first
two points of at least one triple. This cap stays in place under
\(S\), and also under \(J\). For the top cap, the central full
twist on its triple is a twist around the complementary single
end in its four-ended tangle, trivial up to framing. For a bottom
cap, \(J\) acts only on the opposite side. With such a cap fixed,
\(S\) is a boundary half twist on the remaining four-ended
tangle, so that tangle stays rational. Thus in either case the
word leaves a single through arc with rational sides, also after
the last two outside braids.

## Input with three through strands

The initial braid \(Y\) has \(a=1\) after removing its phase.
Put \(l=M(Y)_{21}(1)\) with argument \(y=1\). At \(A_0\)
we have \(f=i l\) by the same side calculation. By (2) the
final \(a\) before the outside braids is \(\pm1\) plus an
integer multiple of \(l\) there. Therefore \(|l|=1\).

By the three-braid shear reduction we have
\(Y=\sigma_1^u J^k\sigma_2^{-1}\sigma_1^v\), absorbing the
integral sign in the central power. The outer \(\sigma_1\)
twists on the top and bottom can move past the entire middle
word, since the top twist commutes with \(J\) and both are
disjoint from \(S\). Absorb \(J^k\) in the word. Applying
\(S^{-1}\) to \(\sigma_2^{-1}\) gives the crossingless matching
with both caps on \(23\), as in the
[side cancellation](jones-periodic-rational-side.md#a-span-bound-for-a-double-coset).
Hence start instead with this one-through matching and insert
\(S\) as the first operation. The preceding case applies.

Finally the disk meeting a single through arc expresses the lift
as the connected sum of \(n\) copies of the ordinary closure.
The latter glues two rational four-ended tangles. Unit Jones
forces that knot to be trivial by
[arborescent detection](jones-arborescent-curvature.md), exactly
as in the [one-through case](jones-periodic-rational-side.md#starting-with-one-through-strand).
This proves detection.

## Verification

[Lean](../Proofs/JonesPeriodicSideWords.lean) checks the degree
argument directly on integer Laurent coefficient functions modulo
\(p\). The theorem `Jones.Periodic.SideWords.stabilizer`
uses homogeneous coordinates \((r,s)\) with \(z=r/s\).
The input is a pair with equal highest nonzero degrees and
\(r+s=0\) modulo \(p\). It proves the exact condition for return
for any sequence (4) and an additional final side power.
One may start from \((-1,1)\). No facts about the entries of
the original tangle besides its projective point are needed.

Run `python3 -S scripts/jones-periodic-three.py --self-test`.
The [script](../scripts/jones-periodic-three.py) verifies the two
coordinate transformations on all five matching states by direct
cap operations. In coordinates \((\delta a-f,f)\) with crossing
phases removed the matrix for \(K\) in (3) carries the common
factor \(q^2\). The script also verifies (6) by the Artin action.
The descent from Jones one, braid-word reduction and topological
conclusions are paper proofs.
