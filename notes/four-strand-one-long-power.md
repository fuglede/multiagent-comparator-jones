# One long power and one crossing

Consider a knot with unit Jones polynomial represented by
\[
                        g c^k h c,\qquad g,h\in\langle a,b\rangle ,
\]
where \(a,b,c\) are the positive four-braid generators.
We take \(k\ge6\) and writhe \(w=1,3,-1\). This writhe condition
is automatic for \(k\ge7\) by the
[power quotient test](four-strand-power-quotient.md). At six it
leaves out the exceptional possibility \(w=-5\).

We use an exact reciprocal equation which removes the large exponent.
In particular the Jones equation forces the following **two** traces
to have the same leading term. One is the three-braid trace of \(gh\).
The other is obtained by replacing the long power by an inverse
crossing and correcting the resulting exchange trace.

## The two traces

Use the [end-power interpolation](four-strand-twist-splits.md#interpolation-and-the-two-derivatives)
with \(y=-t,\ d=1-y,\ r=y+y^{-1},\ p=r-1,\ L=2-r\).
Write \(\tau\) for the trace of \(gh\), \(E\) for the loop-restored
exchange trace before writhe correction, and set
\[
  M=k+1,\qquad e=w-M,\qquad V_0=r+d E/L,\qquad
  \tau_*=\begin{cases}r+1&w=1\\y&w=3\\y^{-1}&w=-1.\end{cases}
\]
Indeed \(T=d(-y)^{-(w+1)/2}=(1-y^{-1})(\tau_*-r)\).
Using \(y^k+y-r=y^k-y^{-1}\), interpolation becomes
\[
          V_0=\tau+(1-y^{-1})K,\qquad K=\frac{\tau-\tau_*}{y^k-1}.
                                                                         \tag{1}
\]
These are rational function identities. In particular we need not
assume \(K\) regular at one. Use a bar to invert \(y\).
Since \(y^e\bar\tau=\tau,\ y^{e+k}\bar\tau_*=\tau_*\), we have
\(y^e\bar K=-\tau-K\). Consequently
\[
                           V_0=y^{e-1}\bar V_0 .
\]

Write \(D_g,D_h\) for the [diagonal polynomials](four-strand-exchange.md#a-reciprocal-equation),
\(S=D_gD_h,\ N_0=y^{e+2}\bar S,\ J=(rd-D_g)(rd-D_h)\).
Then \(p d V_0=p r d+pN_0-J\) by the exchange pairing.
Expanding \(p d(V_0-y^{e-1}\bar V_0)\) gives \(rd/y^2\) times
the difference of the two sides in
\[
 \boxed{\quad G_gG_h=y^{e+3}\overline{G_gG_h},\qquad G_g=D_g+y^2.\quad}   \tag{2}
\]
Thus the same corrected product as for
[two positive crossings](four-strand-equal-sign.md#removing-the-trace)
works with arbitrarily many twists on one side. Substitution for
\(pN_0\) in the formula for \(V_0\) gives
\[
        p d V_0=\frac{d}{y^2}S+\frac{D_g+D_h}y
              -p y^e(\bar D_g+\bar D_h)+y-p y^{e-2}.                    \tag{3}
\]

At one use the signed entries \(\lambda,\mu\) (the negatives of
the lower left entries), traces \(T_g,T_h\), exponent sums
\(e_g,e_h\), and integers \(A,B,R,\epsilon\) of the
[derivative calculation](four-strand-twist-splits.md#interpolation-and-the-two-derivatives).
In particular \(R=\tau(1)-2\), and \(\epsilon=1\) for \(w=1\),
\(-1\) otherwise. By the
[Lean equations](../Proofs/FourStrandEndObstruction.lean)
and \((w-1)(1+\epsilon)=0\), we have
\[
         MR=kA+\epsilon,\qquad A+B=e-1,\qquad A\equiv\epsilon\bmod M .
                                                                         \tag{4}
\]
The second equation can also be written
\[
 (\mu-1)(T_g+e_g-3)+(\lambda-1)(T_h+e_h-3)
                          =(\lambda-1)(\mu-1).                          \tag{5}
\]

In fact \(A\ne\epsilon\). Otherwise \(R=\epsilon\), forcing
\(\tau=y^{-k/2}\tau_*\) with \(k\) even. At trace three use the
[three-braid normal form](four-strand-unitary-obstruction.md#the-other-folded-images).
Up to center and conjugation the positive shear word is \(a b^{-1}\),
since the integral trace is at least two plus the product of the
two letter counts. At trace one the integral matrix cubes to
\(-I\), so the cube is central and writhe gives trace \(y^{e/2}\)
as in [the opposite-power argument](four-strand-opposite-powers.md#a-relation-independent-of-the-twist-size).
But at a primitive \(k\)-th root we have \(\tau=\tau_*\) by
interpolation, while \(y^{-k/2}=-1,\ \tau_*\ne0\).

It follows that
\[
           |A|\ge k,\qquad |R|\ge k-1,\qquad
           \frac{k-1}{k}\le R/A<1 .                                   \tag{6}
\]
In particular \(\tau\) has all nonzero coefficients of the sign
of \(A\), by the hyperbolic three-braid normal form.
Also \(\deg\tau\ge-2\), with \(\deg\) the highest degree. Indeed
\([k]_y\mid\tau-\tau_*\) by the nontrivial \(k\)-th roots.
If \(\deg\tau<-2\), the nonzero difference would have span
\(\deg\tau_*-e+\deg\tau<k-1\). Hence (1) gives
\[
                 \deg(V_0-\tau)\le\max(1,\deg\tau)-k ,
\]
and the two leading terms agree.

## Reductions on a piece

We may interchange the pieces by reversing the word and cycling,
also reversing both pieces. This preserves the knot type up to
reversing orientation and preserves the diagonal data. We can
absorb outside powers of \(a\) into the other piece since \(a\)
commutes with \(c\). If a piece becomes \(b^q\) after this operation,
then \(q=1\) gives a destabilization by \(c^k b c=b c b^k\).
For \(|q|\ge2\) use
\[
                         c^k b^q c=c^{k+1}b c^q b^{-1}.
\]
This follows from \(c^{-1}b c=b c b^{-1}\).
The [large same-sign theorem](four-strand-consecutive-powers.md)
excludes \(q>1\), and the [opposite-power theorem](four-strand-opposite-powers.md)
gives the unknot for \(q<-1\).

Write \(B_0=b^{-1},\ Z=(ab)^3\). Use the
[alternating representatives](four-strand-opposite-powers.md#representatives-and-the-zero-case).
For a nonunit piece with absolute entry \(Q\ge2\), write
\([l,u]\) for the degree interval of \(D_h\), \(N=u-l\) for
its alternating length, \(\eta\) for the common endpoint sign,
and \(H,L_0\) for the highest and lowest degrees of \(G_h\).
Here \(Q\ge N\), the representative writhe is \(l+u\), and
\[
                H\ge0,\quad L_0\le4,\quad H-u\ge-2 .
\]
Indeed the only possible cancellation at the top is \(u=2\)
with negative sign. The [endpoint table](four-strand-equal-sign-endpoints.md#end-coefficients-at-2)
gives loss at most two, with loss two requiring \(B_0 a^v B_0\)
and \(v\equiv5\bmod6\). The bottom follows by reflection.
The length-two piece \(B_0^2\) has diagonal \(1+y^{-2}\)
before the center and gives the same bounds directly.

### A zero lower left entry

If \(\lambda=0\), write \(g=Z^j\) after moving outside powers.
By (6) the exponent \(j\) is odd. Then
\[
 A=-4\mu,\qquad B=R+8+6j\mu,\qquad
         ((8-6j)M-4)\mu=M(M+9-w)+\epsilon
\]
by (4). Since \(4|\mu|\ge M-1\), we must have \(j=1\).
Indeed \(j\le-1\) would give
\((14M-4)(M-1)\le4(M^2+10M+1)\), impossible for \(M\ge7\).
For \(j\ge3\) the same test with \(10M+4\) excludes \(M\ge8\).
At seven the numerator is between 90 and 120, while the
absolute denominator is 74 for \(j=3\) and at least 158 thereafter.

Thus \(\mu>6\) and
\[
       T_h=4\mu-2-(4\mu+\epsilon)/M>3\mu .
\]
Now \(G_g=-y^3d+y^2\) has endpoint degrees two and four.
By (2), \(H+L_0=e-3\), forcing \(l=L_0<0\).
The outside exponent on \(h\) is \(e-6-l-u=H-u-3\).
Since \(h\) has negative central sign, \(T_h>3\mu\) forces
\(H-u<0\), so \(u=2\). Therefore
\[
                       \mu\ge N\ge5-e .
\]
But \(\mu=(M^2+(9-w)M+\epsilon)/(2M-4)\le5-e\),
as \(M^2-(3+w)M-20+4w-\epsilon\ge0\), with equality only at
\(M=7,w=3\). Equality gives \(N=9,\ H-u=-2\), requiring
\(v=7\) in the loss-two case above. This violates \(v\equiv5\bmod6\).

## A unit lower left entry

Suppose \(|\lambda|=1\). After moving outside powers write
\(g=Z^j B_0\) with any integer \(j\). This follows by the shear
normalization, since \(Z B_0=a^2 b a^2\).
Then \(\lambda=-(-1)^j,\ e_g=6j-1,\ T_g=-2\lambda\),
and \(G_g=(-1)^j y^{3j-1}+y^2\).
If \(j=1\), use the reduction to \(b\) above.

At other odd \(j\), (5) gives \(6(j-1)(\mu-1)=0\), so
\(\mu=1\). This also disposes of a single signed entry \(+1\)
in either position once we handle two unit entries.
For even \(j\), (5) gives
\[
           T_h=2-e+3j(\mu+1),\qquad A=e-3j(\mu+1).                     \tag{7}
\]

### Two unit entries

By the preceding argument we need only like signed entries.
Write the two normalized words as \(Z^j B_0,Z^l B_0\), with
outside powers \(a^i,a^{i'}\). Exclude a central exponent one.
The binomials in (2) give \(3(j+l)=e+1\), so \(i+i'=-e\).
Also
\[
             R=(i+2)(i'+2)-4 .
\]
When \(\lambda=\mu=1\), \(A=e-8\), so \(M\mid w-8-\epsilon\)
by (4). This requires \(M=8,\ w=\pm1\), with \(w=-1\)
impossible modulo three in \(3(j+l)=e+1\).
Thus \(e=-7,\ R=-13\), impossible since the two factors
would have sum eleven and product \(-9\).
When \(\lambda=\mu=-1\), \(A=e\), so \(M\mid w-\epsilon\),
giving \(w=\pm1,\ R=e+1\). The discriminant of the two factors
is \((e-6)^2-40\). This cannot be a square since \(e\le-6\)
and the even factor pairs of 40 have half sums eleven and seven.

### The noncentral negative crossing

Take \(j=0\), so \(g=B_0\). Again \(A=e\) requires \(w=\pm1\)
and \(R=e+1\). Put \(n=-e\), so \(n=k\) or \(k+2\).
Since \(G_g=y^{-1}+y^2\), (2) and
[diagonal reciprocity](four-strand-exchange.md#a-reciprocal-equation) give
\[
            \operatorname{tr} M_h=(D_h-y^{e+2}\bar D_h)/d
                   =(y^{-n}-y^2)/d .
\]
Thus \(T_h=n+2\). The upper right entry of the integral matrix
of \(h\) is \(1-2n\), since multiplying on the left by the lower
unit shear adds it to the trace.

We classify these two conditions by an indefinite quadratic form.
In cyclic positive shear form the sum of the two letter counts
is at least the trace span \(n+1\) and their product is at most
\(T_h-2=n\). Hence one count is one, the other \(n\), and
the cyclic word is \(a B_0^n\) or \(a^n B_0\). The central sign
is positive. If the integral conjugator has first row \((x,y)\)
(using \(y\) only locally as an integer), the upper right entry
of the conjugate is, respectively,
\[
                 F(x,y)=x^2-nxy-ny^2,\qquad -F(y,-x).
\]
To solve \(F(x,y)=\pm(2n-1)\) with the row primitive, minimize
\(|y|\) using right multiplication of the row by
\[
                  C=\begin{pmatrix}n+1&1\\ n&1\end{pmatrix}
\]
and its inverse, both preserving \(F\). We may take \(y>0\),
as \(y=0\) gives \(F=1\). The inequalities
\(|x+y|,|(n+1)y-x|\ge y\) leave three intervals.
At \(x\le-2y\) or \(x\ge(n+2)y\), \(F\ge(n+4)y^2\).
Only \(y=1\) could work, but the first two values \(n+4,2n+9\)
strictly straddle \(2n-1\) for \(n\ge6\).
At \(0\le x\le ny\) we have \(F\le-ny^2\), requiring
\(y=1\) and \(x(n-x)=n-1\). Hence only \(F=1-2n\)
occurs, at \(x=1,n-1\).

Thus only the conjugate of \(a B_0^n\) is possible. Its writhe
\(1-n=e_h\) removes the center, and multiplication by \(C\)
does not change the conjugate. For \(x=n-1\), multiply the row
by \(C^{-1}\) and change its sign to get \((1,-2)\).
Conjugators with the same first row differ on the left by a lower
shear. By the projective quotient and writhe, \(h\) is therefore
a conjugate by a power of \(b\) of
\[
                   a^2 B_0^n a^{-1}
           \quad\text{or its reversal}\quad a^{-1}B_0^n a^2 .
\]

Both give unknots. Close the first strand around \(h\) and
the fourth around \(c B_0 c^k\), using cyclicity. This glues
two rational tangles. Indeed
\(a^2 B_0^n a^{-1}=a B_0 a^{-n} b\), so both partial closures
have an outer twist box, one middle crossing and one outer
crossing, up to reversal and twists of the two remaining strands.
As in the [two boundary twists argument](four-strand-exchange-detection.md#closing-the-surviving-tangles),
the outside arc and the strand past the middle crossing give
the two arcs joining the outer boxes. The single outer crossing
is a boundary half twist on the twist box, and the middle crossing
another boundary half twist. This works independently of the signs.
Powers of \(b\) at either boundary preserve rationality. Apply
[detection for a chain of rational tangles](jones-tangle-tree.md).
