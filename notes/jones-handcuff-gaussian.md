# A Gaussian integer test for all arborescent handcuff exteriors

Here is a second way to control the middle color of a two-string
tangle. It survives arbitrarily many changes between horizontal
and vertical composition.

**Theorem.** Suppose a spatial handcuff graph has an arborescent
two-string tangle outside a neighborhood of its joining tree.
Then its [bracket in color two](jones-handcuff.md) vanishes
**if and only if the graph splits**. Consequently the associated
two-box knot has Jones polynomial one precisely when it is
unknotted. Arbitrary local knots on the graph edges are allowed.

Here arborescent means built from rational tangles by horizontal
sums and rational changes of boundary coordinates. The final tangle
must consist of two arcs, so no intermediate expression can have
a closed component. In the split case the separating sphere cuts
the doubled connector into a connected sum. Each single-lobe
pattern is trivial by retracting the clear root disk, regardless
of knotting of its bands.

For a **general** two-string tangle one strict inequality at
\(t=i\) will exclude **every** rational handcuff attachment.
The [regularity and parity argument](jones-handcuff-unique.md)
verifies the input condition below and gives a stronger test
which leaves at most one candidate for any tangle.

The proof below is on paper with a
[Lean verification of the gluing estimates](../Proofs/JonesHandcuffGaussian.lean)
and a [small integer check](../scripts/jones-handcuff-gaussian.py)
on the rational base cases. It is independent of the degree
comparisons [for one sum](jones-handcuff-sums.md).

## Three coordinates at a collision

Use the [scalar coordinates and turn matrix](jones-handcuff-sums.md#multiplication-and-the-two-ends-of-the-degree-range).
Set \(h=t+t^{-1}\), \(d=h+1\), \(e=h^2+h-1\).
For a tangle with nonzero generic scalar \(u_0\), divide by
\(u_0\). Suppose
\[
           b=u_1/u_0,\qquad c=(u_1-u_2)/(h u_0)
\]
are regular at \(t=i\). Denote their values by \(B,C\).
The division in \(c\) retains information even though the last
two scalars coincide there. A nonzero \(B\) excludes a generic
zero in the middle channel. This is a test of a ratio, so
scalar factors in a tangle may be discarded first.

Write \(F\) for the quarter turn, \(R^m\) for translation by
\(m\) twists, and \(\circ\) for horizontal composition. These
operations preserve regularity and act by
\[
\begin{aligned}
 F(B,C)&=(1-B-C,C),\\
 R^m(B,C)&=i^m(B,C-imB),\\
 (B,C)\circ(B',C')&=(BB', BC'+CB').                              \tag{1}
\end{aligned}
\]
Indeed on \((1,b,b-hc)\) the first coordinate after \(F\)
is \((1+(d+e)b-ehc)/d\), which has value one, and the second
is \((1-b+ec)/d\). The difference of the last two is \(hc\).
For \(R\) the last two eigenvalues are \(-t^{-1},t^{-3}\)
with difference \(-h t^{-2}\). The product rule follows by
multiplication of the generic channels. The caps have \((0,0)\)
and the horizontal identity has \((1,0)\). Hence (1) takes
values in the Gaussian integers on the entire tangle class.

## Excluding every slope by one inequality

Define
\[
 X=B,\qquad Y=-i(B+C),\qquad N=|X|,\qquad
 G=\operatorname{Im}(\overline X Y)
   =-|B|^2-\operatorname{Re}(\overline B C),\qquad L=19/10.
\]
We claim that any rational change of coordinates, denoted by
primes, satisfies
\[
                          G'\ge G-LN-LN'.                       \tag{2}
\]
Thus **\(G>LN\)** in any coordinates suffices to exclude a zero
in every rational test. Indeed \(B'=0\) would give \(G'=N'=0\).
Testing after a coordinate change is equivalent to moving the
joining tree by the reflected change, which ranges over all
rational slopes.

In the \((X,Y)\) coordinates (1) is affine:
\[
  R^m: (X,Y)\mapsto i^m(X,Y-mX),\qquad
  F: (X,Y)\mapsto -i(Y,-X)+(1,-i).
\]
Write the composite as
\[
        \binom{X'}{Y'}=u
          \begin{pmatrix}p&q\\r&s\end{pmatrix}\binom X Y
                         +\binom{\alpha}{\beta},                 \tag{3}
\]
where \(u\) is a fourth root of unity and the integer matrix
has determinant one. On the auxiliary projective coordinate
\(-Y/X\) the **linear** part gives the ordinary modular action.
The affine maps factor through this group as well, since
\(F^2=(FR)^3=1\) by (1).

When \(q=0\) the change is an integer translation on slopes
and \(G'=G\). Otherwise the key estimate is
\[
                         |\alpha|\le L |q| .                    \tag{4}
\]
The inverse change gives \(|q\beta-s\alpha|\le L |q|\) too.
Substitute \(Y=(\bar u(X'-\alpha)-pX)/q\) and
\(Y'=(-uX+s X'+q\beta-s\alpha)/q\) in the two areas. The
mixed terms agree, leaving
\[
 G'-G=\operatorname{Im}\left(
   \frac{\overline X\bar u\alpha+\overline{X'}(q\beta-s\alpha)}q
                         \right).
\]
This proves (2) given (4).

## A uniform translation estimate

For \(q\ne0\) put \(w=p/q\), the slope sent to infinity, and
\[
                        Z(w)=\frac{\alpha}{iuq}.
\]
This is well defined. Two choices sending \(w\) to infinity
differ on the left by a translation, which scales numerator
and denominator by the same phase. One can also change the
sign of the matrix and \(u\) simultaneously.

Composing on the right by \(R^m\) and by \(F\) gives respectively
\[
 Z(w+m)=i^m Z(w),\qquad
 Z(-1/w)=1+\frac{i}{w}(Z(w)-1),\qquad Z(0)=1.                    \tag{5}
\]
For example right composition by \(F\) changes the first matrix
row to \((-q,p)\), the phase to \(-iu\), and \(\alpha\) to
\(\alpha+u(p-iq)\). Equations (5) imply
\(Z(-w)=\overline{Z(w)}\), by the generators starting at zero.
It suffices to bound \(0<w\le1/2\). Choose \(m\) nearest to
\(1/w\), so \(m\ge2,\ v=m-1/w\) has \(|v|\le1/2\) and
smaller denominator than \(w\). Then
\[
                  Z(w)=1+iw+i^{-m-1}w Z(v).                     \tag{6}
\]

We show by induction on denominator that
\[
                   9/20\le |Z(w)|\le 19/10 .
\]
For integers this follows from (5). For positive reduced \(w\)
as above, (6) gives \(|Z(w)-1|\le2.9w\). The same bound in
absolute value for the smaller \(v\) follows from (6) at \(v\)
and induction, including \(v=0\). Thus
\[
         |Z(w)-(1+(i+i^{-m-1})w)|\le 2.9 |mw-1|.                \tag{7}
\]
The following decimals are exact rationals.

* For \(m\ge6\), use \(2.9w\le2.9/5.5<0.55\).
  For \(m=4\) the center in (7) is 1 and the error is at most
  \(2.9/7\). For \(m=5\) the center is \(1-w+iw\), of norm
  between \(1-w\) and 1, and the error is at most \(1.45w\).
  Use \(w\le2/9\).
* For \(m=2\), the center is \(1+2iw\) on \([0.4,0.5]\).
  Its norm minus the error is at least
  \(\sqrt{1.64}-0.58>0.45\). The norm plus error is convex
  so its maximum is at an endpoint, at most
  \(\max(\sqrt{1.64}+0.58,\sqrt2)<1.9\).
* For \(m=3\) the center is \(1+(1+i)w\) on \([2/7,0.4]\).
  The lower bound follows from \(1+2/7-0.58>0.45\).
  Up to \(w=0.385\) use convexity of the norm plus error
  again. Its values at \(2/7\) and \(0.385\) are both below
  1.9 (at the latter it is
  \(\sqrt{1.385^2+0.385^2}+0.4495\)).
  For \(0.385\le w\le0.4\), \(v=3-1/w\) is between 0.4
  and 0.5, so use (7) at \(v\) with \(m=2\) inside (6).
  The new center is \(1+w+i(w+2(3w-1))\), of norm at most
  \(\sqrt{1.4^2+0.8^2}\), and the error is at most
  \(2.9|5w-2|\le0.2175\). Their sum is below 1.9.

This proves (4). It also gives \(N\ge(9/20)|q|\) for the
rational tangle obtained by acting on the caps, since
\((X,Y)=(0,0)\) initially. Its fraction is \(-s/q\) with
denominator \(|q|\) by (3).

## Bounds preserved by a tangle tree

For \(N>0\) put \(A=G/N+N/2\), using \(A\) only in this section
for a real number. Call a rational tangle **proper** if its slope
has denominator at least two. Such a tangle satisfies
\[
  N\ge2.82,\quad A\ge0,\qquad
  N\ge4,\quad A\ge0.84\quad\text{if both strings run across}.   \tag{8}
\]
Indeed (2) applied to the caps gives \(A\ge N/2-L\).
For denominator at least 13 use \(N\ge(9/20)\cdot13\).
For smaller denominators the [exact check](../scripts/jones-handcuff-gaussian.py)
uses only 23 reduced fractions \(p/q\) with \(1\le p\le q/2\)
and \(2\le q\le12\). Translation and mirroring preserve \(N,G\).
The through condition means \(q\) is odd, by the three endpoint
pairings modulo two, or by tracking the generators. To check
(8) over integers set \(a=10G+5N^2\). The tests are
\(10^4 N^2\ge282^2,\ a\ge0\), and for odd denominator
\(N^2\ge16,\ (5a)^2\ge42^2 N^2\).
For example \(1/2\) gives \((B,C)=(2+2i,-2i)\) and \(A=0\),
whereas \(1/3\) gives \((4-i,-3)\) and \(A=7/(2\sqrt{17})\).

For composite pieces our inductive bound in **every** rational
coordinate system will be
\[
                  N\ge1,\qquad A\ge N/2+5/N-L .                  \tag{9}
\]
To see how it arises take two pieces with norms \(x,y>0\)
and respective real quantities \(A_1,A_2\). By (1) their
horizontal product has
\[
             N=xy,\qquad G=xy(yA_1+xA_2).
\]
We will show
\[
                    G-LN=xy(yA_1+xA_2-L)\ \ge5.                 \tag{10}
\]
Then (2) gives \(G'\ge5-LN'\). In particular \(N'=0\) is
impossible. The Gaussian coordinates give \(N'\ge1\) and
the inequality for \(A'\) is (9).

There are three cases in (10).

1. Both factors are proper rational tangles. At least one runs
   across, since otherwise joining the two facing caps creates
   a closed component. Put that factor second. The lower bound
   \(2.82\cdot4(2.82\cdot0.84-1.9)>5\) suffices.
2. The first is proper rational and the second satisfies (9).
   Use \(L/x\le0.7\) and discard the nonnegative \(A_1\) term.
   The result is at least \(x^2(y^2/2-2.6y+5)>5\) by completing
   the square and using \(x\ge2.82\).
3. Both satisfy (9). With \(u=x-1,\ v=y-1\) nonnegative,
   ten times the lower bound expands as
   \[
        53+44(u+v)+41(u^2+v^2)-55uv+
                         u^2v+uv^2+10u^2v^2.
   \]
   The quadratic part is nonnegative by \(2uv\le u^2+v^2\).

The [Lean proof](../Proofs/JonesHandcuffGaussian.lean) checks
these three estimates over a linearly ordered commutative ring
after clearing denominators. It also checks the step from
(2) and (10) to nonvanishing and (9).

## Completing the induction

Inductively each piece is rational with possible local knots,
or satisfies (9) in all rational coordinates. Local knots can
be ignored in this argument since they act on the two-strand
projector by nonzero scalars. At a sum, a rational integer is
just a twist. A rational infinity factor is a pair of caps,
so leaves a cap on the outside and a single possibly knotted
arc on the other side, unless it produces a closed component.
These statements also apply with local knots on the caps.
In all other cases use (10) and (2). Rational boundary changes
preserve the alternatives. This proves the induction without
a bound on the depth of the tree.

For a composite final piece (9) gives \(B\ne0\) in every
coordinate system. For a rational final piece, the caps at
infinity are split, an integer has \(|B|=1\), and a proper
rational piece satisfies (8). This proves the theorem.
A non-arborescent tangle failing the sufficient inequality
\(G>LN\) is not decided by that inequality.

## Reproduction

~~~sh
python3 -S scripts/jones-handcuff-gaussian.py --self-test
python3 -S scripts/jones-handcuff-gaussian.py '["turn",["sum","1/2","1/3"]]'
~~~

The sum before turning has \(N^2=136,\ G=28\), so already
passes (10). The script implements just (1) and the inequalities.
It does not check the topology or whether the supplied expression
contains a closed component.
