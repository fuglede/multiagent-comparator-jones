# Arbitrary three consecutive indices in a parabolic four-braid

Use the [integer line](four-strand-parabolic-line.md) with
\(a,b,c\) in order, \(u=ca^{-1}\), \(v=bub^{-1}\),
\(\Delta=bacbac\), and \(a_i=v^i a v^{-i}\). Products act on
columns with the rightmost factor acting first.

**Theorem (paper proof, with Lean checks below).** For the parabolic
fold, suppose the indexed word before the translation or reflection
uses indices in **any three consecutive integers**. Then a knot
closure with Jones polynomial one is trivial. The new part is the
reflection with the three integers arbitrarily far from its center.
There is no bound on the number, sizes or signs of the powers.

**Consequence.** If \(D\) is any four-braid commuting with \(b\),
the Jones polynomial detects the unknot on
\[
                            D (ca^{-1})^m
\]
for every integer \(m\). A unit Jones knot in this family has
\(|m|=1\) or \(3\). For \(|m|=3\) only the negative parabolic
exponents occur after mirroring to positive writhe.

## Two moments localize the indices

Take the normal form from the [line proof](four-strand-parabolic-line.md#exact-group-structure).
The translation and the two windows containing both 0 and 1 in the
reflection case are [already proved](four-strand-parabolic-line.md#arbitrary-length-on-three-consecutive-indices).
For the rest the braid is
\[
                       W\Delta,\qquad
           W=\prod_j a_{i_j}^{k_j},\qquad \sum_j k_j=q=-3,-5 .
\]
Use either value of \(q\). Reflection by \(\Delta\) exchanges indices
\(i\) and \(1-i\), so use the indices \(1-n,-n,-1-n\) with \(n\ge1\),
called near, middle and far. Let \(p,l,f\) be the respective sums
of signed powers.

Write \(r(i)=i(i-1)\) for the level. The two
[reflection moments](four-strand-parabolic-line.md#lean-verification)
give
\[
 p+l+f=q,\quad Ap+Bl+Cf=0,\quad A^2p+B^2l+C^2f=0,
 \qquad A=n(n-1),\quad B=n(n+1),\quad C=(n+1)(n+2).
\]
In fact this calculation permits both indices at each of the
three levels. Apply the equations to \((X-B)(X-C)\) and
\((X-A)(X-C)\) to obtain
\[
       4(2n+1)p=(n+1)^2(n+2)q,\qquad 4l=-(n-1)(n+2)q .
\]
Multiplying the first equation by eight shows \(2n+1\mid 3q\).
The only possibilities with \(n\ge1\) are \(2n+1=3,5,9,15\).
For 9 and 15 the middle sum would be nonintegral. This leaves

| \(n\) | \(q\) | \(p\) | \(l\) | \(f\) |
|---:|---:|---:|---:|---:|
| 1 | −3 or −5 | \(q\) | 0 | 0 |
| 2 | −5 | −9 | 5 | −1 |

From here on we use the actual three consecutive indices. In
particular the middle generator commutes with the other two.

## Eliminating the second row at an eighth root

Use \(y=-t\), and the [unit vectors and Hermitian form](four-strand-parabolic-line.md#one-scalar-for-every-distance)
\(z_i=V^i e_1\), where \(V\) acts by \(v\). Denote the pairing by
\[
          F_d=h(z_i,z_{i+d})
              =1-\frac{2-y^d-y^{-d}}{2-y-y^{-1}} .
\]
The form is conjugate linear in the first variable. Set
\(Y=-y^{-2}B_{W\Delta}\) using the standard three-dimensional
Burau matrix. By the [parabolic trace table](four-strand-parabolic-blocks.md#forming-the-blocks),
\(\operatorname{tr}Y=1,\ \det Y=-y^q\), and the normalized reflection
\(-y^{-2}B_\Delta\) takes \(z_i\) to \(z_{1-i}\).

At \(y=e^{3\pi i/4}\) the form is positive definite since
\(|\arg t|=\pi/4\). Take \(x=z_{-2}\). All factors of \(W\) except
those at the middle fix \(x\) because \(F_1=0\). The middle factors
multiply it by \(y^l\) in total. Therefore
\[
     A_0=h(x,Yx)=y^5 F_5,\qquad
     J=h(x,Y^2x)=A_0+y^{-5}-y^{-5}\overline {A_0}.
\]
The second equation follows from Cayley–Hamilton and unitarity.
The Gram determinant for \(x,Yx,Y^2x\) must be nonnegative. Put
\(r=\sqrt2\). Here \(F_5=2r-2\), so
\[
 A_0=(2-r)(1-i),\quad 2(J-A_0^2)=4-r+(24-17r)i .
\]
The determinant is
\[
          (1-|A_0|^2)^2-|J-A_0^2|^2=-44+30r<0 .
\]
This eliminates \(n=2\) without any word calculation.

## Grouping the subsets by far positions

In the first row the middle power disappears. Write
\(N=a_0,\ L=a_{-2}\), and combine powers to give
\[
           W=N^{i_0} L^{b_1}N^{i_1}\cdots L^{b_r}N^{i_r}.
\]
All \(b_j\) and internal \(i_j\) are nonzero. We show \(r=0\),
so the braid is \(a^q\Delta\), which
[destabilizes](four-strand-parabolic-blocks.md#the-matrix-entries-of-one-block).
Assume \(r>0\).

In the [subset expansion](four-strand-parabolic-line.md#one-scalar-for-every-distance)
the sum over nonempty subsets must vanish. Put \(Z_k=y^k-1\).
Every selected power contributes \(Z_k\), and successive selected
positions contribute the pairing at their distance. Across the
end of the period reflect the first selected index by \(i\mapsto1-i\).
Subsets with no far selection contribute zero because \(F_1=0\).

Fix a nonempty subset of the far positions, say of size \(h\).
In each of the \(h-1\) internal gaps, the near powers combine
to one exponent \(k\). Likewise write \(i,j\) for the combined
near exponents preceding the first selected far position and
following the last. Summing **all** choices at near positions now
gives exactly the product of

* \(Z_b\) at each selected far power,
* \(1+F_2^2 Z_k\) at each internal gap,
* the closing factor
  \[
                 S(i,j)=F_5+F_2 F_3(Z_i+Z_j).                  \tag{1}
  \]

Indeed, a far-to-far gap contributes \(F_0=1\) if empty, and a
nonempty visit to the near vertex contributes \(F_2\) on each side.
Consecutive near selections have pairing one, so their weights sum
to \(Z_k\) over all nonempty choices. At closure the far vertex and
its reflection are five apart. One near end changes the distance
to three and adds an ordinary edge of length two. Selecting near
positions on both ends gives zero by \(F_1=0\).

Measure degrees at infinity, allowing simultaneous negation of
all exponents to measure them at zero. This works since every
\(F_d\) is reciprocal. Use the chosen signs from now on and put
\[
      k^+=\max(k,0),\qquad C(i,j)=\max(0,i-1,j-1).
\]
The closing degree is at most \(4+C(i,j)\). For the complete set
of far positions choose the direction so that
\((i_0,i_r)\) is neither \((1,0)\) nor \((0,1)\). Then
\[
                       \deg S(i_0,i_r)\ \ge\ 3+C(i_0,i_r).     \tag{2}
\]
To see this use \(F_5=-y^4-2y^3+\cdots\) and
\(F_2 F_3=y^3+3y^2+\cdots\). The top degree can cancel only
if exactly one exponent is one and the other is nonpositive.
When the other is negative the coefficient in degree three
is \(-2+3-2=-1\).

Write \(P\) for the sum of positive parts of all far and all
internal near exponents. Every internal gap of the complete set
has degree \(2+i_j^+\), since \(i_j\ne0\). The complete product
therefore has degree at least
\[
                     P+2(r-1)+3+C(i_0,i_r).
\]
For \(h<r\) a product has degree at most
\[
                     P+2(h-1)+4+C(i_0,i_r).
\]
Indeed combined internal powers have positive part bounded by the
sum of the original positive parts, even when they cancel. Each
internal near power transferred to either end can increase \(C\)
by at most its positive part, counted just once in \(P\).
The second bound is strictly smaller. This proves nonvanishing
and finishes the theorem.

## Returning to the middle generator

Conjugate by \(ba\) to take \(b\) to \(a\) and \(u\) to \(v\).
After mirroring if necessary, the conjugate is \(D'v^m\) with
\(D'\) commuting with \(a\). Its fold belongs to
\(\langle a,Z\rangle\) with \(Z=(ab)^3\), since a matrix commuting
with a shear preserves its unique rational fixed line. Therefore
use the [line group](four-strand-parabolic-line.md#exact-group-structure)
to write \(D'=W v^s\Delta^e\). Unit Jones requires
\((e,q)=(0,1),(1,-3),(1,-5)\) where \(q\) is the sum of powers
in \(W\).

The permutation of the indices induced by \(v^s\Delta^e\) fixes
0. Indeed conjugation by \(W\) has trivial action on the
abelianization of the line group generated by the \(a_i\), and
the distinct generators give independent classes there. Thus
\(s=-e\) and \(W\) commutes with \(a_0\). Such a \(W\) uses only
\(-1,0,1\) after reduction. For clarity, remove from the right
of a reduced \(W\) any exposed powers at those three indices,
commuting them to the end when possible. If a nonempty word \(P\)
remains then \(P a_0 P^{-1}\) is reduced. Any possible merge
across the central letter would expose a removable power of \(P\).
This contradicts \(P a_0 P^{-1}=a_0\) by the
[normal form](four-strand-parabolic-line.md#certifying-nontriviality-with-the-line-group).

For \(e=0\) the total translation is \(m\), necessarily \(\pm1\)
by the first derivative. For \(e=1\) the reflection on indices
is \(i\mapsto-m-i\). A four-cycle requires \(m\) odd. Conjugate
by a power of \(v\) to put the reflection at \(1/2\), and use
\(\Delta\) to exchange sides if necessary. The new middle index
is \((1-|m|)/2\). The theorem and the exclusion of \(n=2\) now
give the stated conclusion.

## Verification boundary

The [Lean module](../Proofs/FourStrandLineWindow.lean) proves
**unitJones_three_levels** directly from the signed word support,
sum, knot and Jones coefficient hypotheses. It uses the two
previously checked reflection moments. The module also checks
the scalar eighth-root inequality, the choice of direction and
the strict loss between the two degree bounds. The matrix and
braid arguments and the Laurent degree estimates giving those
bounds are paper proofs. No search over words is used.
