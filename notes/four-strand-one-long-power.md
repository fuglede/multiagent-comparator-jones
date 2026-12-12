# One long power and one crossing

**Theorem (paper proof).** Suppose a knot with unit Jones polynomial
is represented by
\[
                        g c^k h c,\qquad g,h\in\langle a,b\rangle ,
\]
where \(a,b,c\) are the positive four-braid generators.
If \(k\ge6\), the knot is
the unknot. For two negative powers apply this to the mirror.
In the proof we use \(w\in\{1,3,-1\}\). This follows for
\(k\ge7\) by the [power quotient test](four-strand-power-quotient.md).
At six the [cube-root derivative](four-strand-cube-derivative.md)
excludes the exceptional possibility \(w=-5\).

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
reversing orientation and preserves the diagonal data. We may
also order the two outside slots independently in polynomial
and integral comparisons. Indeed the interpolation formula is
symmetric in the two powers of \(c\), so for these comparisons
we may reverse and restore their order by swapping the powers.
When using a braid reduction we keep the actual order of the powers.
We can absorb outside powers of \(a\) into the other piece since \(a\)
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

### An arbitrary nonzero even central exponent

It remains to consider \(g=Z^j B_0\) with \(j\ne0\) even
and the other absolute entry \(Q\ge2\).
Set \(s=3j,\ n=s-e\) and use the above notation
\(l,u,H,L_0,\eta\) for the normalized other piece \(h\).
Write the word as \(g a^i c^k h a^{i'} c\).
Use \(I=i+1,\ J'=i'+1\), taking \(I\ge J'\) by reversal.
Let \(\alpha,\gamma\) be the two diagonal entries of \(h\)
at one divided by \(\eta Q\), and \(\theta=\alpha+\gamma-2\eta/Q\).
Then \(1/Q\le\alpha,\gamma\le1-1/Q\), \(0\le\theta\le2\).

Since \(G_g=y^{s-1}+y^2\), we have \(H+L_0=2-n\) by (2).
Put \(\beta=H-u,\ \xi=l-L_0\). The writhe and the
[integral product calculation](four-strand-consecutive-powers.md#a-forced-sign-for-the-leading-coefficient)
give
\[
  I+J'=1-s+\beta-\xi,\quad
  \frac{A}{\eta Q}=2-I-J'-\theta,\quad
  \frac{R}{\eta Q}=(I+\alpha)(J'+\gamma)-(1+\eta/Q)^2 .                \tag{8}
\]

Here the two polynomial comparisons are particularly simple.
Use \(Z_0\) as in the
[two-power calculation](four-strand-opposite-powers.md#a-relation-independent-of-the-twist-size),
so \(d^2\tau=S+N_0-pZ_0\).
The high and low lists of the lower left polynomial of \(h\)
are \(C_h,T_h\), respectively, with central sign removed.
Those of \(g\) both equal one since the lower left polynomial
is \(y^s\). Thus with \(X=1/y,\ P=1-X+X^2\),
\[
 \begin{aligned}
 p d V_0 &= y^{-1}(1-y^s)G_h+p(y^{s-1}-y^{1-n}),\\
 p^2Z_0 &= \eta y^{s+u+I+1}P^2(T_h+X^{I-J'}C_h)\\
        &=(y^{s-2}+y^2)G_h-p^2y^s-p y^{2-n}+p d^2(V_0-\tau).
 \end{aligned}                                                         \tag{9}
\]
Indeed \(N_0=yG_h-y^{1-n}\) by (2), and the rest follows from (3).
By (1) the final error in (9) has degree at most
\[
             \max(4,H+\max(0,s),s+1,3-n)-k .
\]

**Positive \(s\).** Here \(s\ge6,\ n\ge10,\ L_0=l<0\).
So \(\xi=0\) and the sign of the leading coefficient of \(G_h\)
is \(\eta\) by reciprocity.

* If \(H\ge5\), then \(u=H\) and the second equation of (9)
  forces \(I=-3,\ J'=4-s\), hence \(s\ge12\).
  But by (8),
  \[
       R/(\eta Q)\ge (2+1/Q)(s-5+1/Q)-(1+1/Q)^2
                  >s+1\ge A/(\eta Q),
  \]
  contrary to (6).
* At \(H=4\), \(u=4\). The coefficient at degree \(s+2\)
  on the right is \(\eta-1\). If \(\eta=-1\) this requires
  \(I=J'\), impossible since \(I+J'=1-s\) is odd. Otherwise
  \(J'\le I\le-4\), so \(s\ge12\) and
  \(R/(\eta Q)\ge3(s-6)-9/4>s+1\), again impossible.
* At \(H\le3\), the term \(-p^2 y^s\) leads. Thus
  \(\eta=-1,\ I=1-u,\ J'=H-s\). We cannot have \(u<2\),
  since then \(G_h\) would have positive leading coefficient.
  If \(u=2\), then \(H\le1\) by cancellation. The linear
  comparison of (9) after dividing by \(-y^{s+2}P^2\)
  gives \([X]T_h=0\), impossible since \(h\) is mixed.
  Indeed for a mixed piece with \(b\) positive runs and last
  negative length \(j_1\) we have
  \([X]T_h=b+1-[j_1=1]\).
  At \(u=3\) we have \(H=3\) and the two linear comparisons
  in (2) and (9) give
  \[
                       1-z-1=0,\qquad [X]T_h+[s=6]=1 ,
  \]
  where \(z\) counts unit negative end runs. The first subtracts
  the low linear coefficient of \(D_h\) from its high one
  and includes the correction at degree two. Thus \(z=0\)
  and \(h\) must be pure with \(s\ge12\). Here \(Q=n+4\),
  \(\alpha=\gamma=1/Q\), so
  \(R/(\eta Q)=2s-7-(s-3)/Q>s+1\), impossible.

**Negative \(s\).** Here \(s\le-6\). Compare the degrees
\(H+2,\ 3-n=H+L_0+1\) on the last line of (9).

* If \(L_0\le1\), then \(\xi=0\) and \(I\le1-s+\beta\).
  Hence \(J'\ge0,\ I+J'\ge5\).
  In (8) we have \(A/(\eta Q)\le-3\) but
  \(R/(\eta Q)\ge-9/4\), contrary to (6).
* If \(L_0=2\), the lowest coefficient of \(G_h\) is positive.
  Indeed \(l\ge2\), with no cancellation at two.
  The leading coefficient then has sign \(\eta=1\).
  But \(-p y^{2-n}\) leads on the last line of (9).
* Otherwise \(l=2,\ \eta=-1,\ H=u\). The negative count in
  the alternating word is \(1\bmod6\), hence at least seven.
  Thus \(H\ge9\), and \(L_0=3\) for a mixed word, four for a pure
  one, by the low coefficient formula. The leading comparison
  gives \(I=L_0-s=H+2L_0-2-e\ge17,\ J'=-1\).
  Dividing the second comparison by \(-p y^{2-n}\) now gives
  \[
                         P T_h\equiv1\bmod X^{L_0-1}.
  \]
  A pure power has \(T_h=1+X+X^2+\cdots\), violating the
  quadratic term. In the mixed case \([X]T_h=1\) requires
  a single positive run with final negative length one,
  giving \(\gamma>1/2\). But then
  \[
        |R|/Q\le(I+1)/2+1<(5/6)(I-3)\le (5/6)|A|/Q ,
  \]
  contrary to (6).

This proves detection for all the zero and unit entries under the
hypotheses of this note.

## Both intervals contain two strictly

Suppose now that both entries have absolute value at least two
and both intervals of \(D\) contain degree two in their interiors.
Use \(g,h\) for the normalized pieces and \(a^i,a^{i'}\)
for the outside slots, with \(i\ge i'\). Write
\([l_g,u_g],[l_h,u_h]\) for the two intervals and \(U=u_g+u_h\).
Use \(q,Q\) for the absolute entries, \(\eta_g,\eta_h\)
for the central signs, \(\delta=\eta_g\eta_h\), and
\(\theta_g,\theta_h\) for the normalized trace parameters in (8).

By (2), \(U+l_g+l_h=e+3\), so \(i+i'=-3\). Therefore
\[
                 \frac{A}{\delta qQ}=3-\theta_g-\theta_h<0.            \tag{10}
\]
To see the strict inequality, if the left side were positive the
[determinant square](four-strand-twist-splits.md#interpolation-and-the-two-derivatives)
would imply
\[
 \frac56\le R/A\le \frac{3-\theta_g-\theta_h}4
                              -\frac{\eta_g}q-\frac{\eta_h}Q\le\frac34 .
\]
The last step uses that each unsigned diagonal entry is at least one.
In particular \(\theta_g,\theta_h>1\), and the leading sign of
\(\tau\) is \(-\delta\).

We can discard the case where either piece is a power of \(b\)
up to outside powers. In particular no piece here has absolute
entry two, since that would require \(Z B_0^2=a b^2 a\).
More generally the normalized piece \(Z B_0 a^v B_0\) equals
\(a b^{v+2} a\) by its integral matrix and writhe.
Such a piece gives the earlier reduction to two long powers.

Compare the coefficient of degree \(U-1\) in (3), divided by
\(-\delta\). It is
\[
                        1+\eta_g[l_g=1]+\eta_h[l_h=1] .
\]
No term lies higher. At most one low endpoint can be one since
\(l_g+l_h=e+3-U\le-7\). The leading sign of \(p d V_0\)
must be \(\delta\), so this coefficient must vanish. Place
\(l_h=1,\ \eta_h=-1\), by interchanging and reversing the pieces
if necessary. The negative letter count in \(h\) is \(2\bmod6\).
The count two has just been excluded. A pure power with count
at least eight has \(\theta_h=4/Q\le1/2\), so \(h\) is mixed
and \(u_h\ge9\).

Write \(k_g,k_h\) for the numbers of positive runs and \(z_g,z_h\)
for the numbers of unit negative end runs, zero for pure pieces.
Use the [high and low lists](four-strand-equal-sign.md#the-four-coefficients)
\(H_g,E_g,C_g,T_g\) and likewise on \(h\).
Here \(\deg\tau=\deg V_0\le U-4\), so \(d^2\tau=N_0+S-pZ_0\)
of degree at most \(U-2\) forces \(i=-1,\ i'=-2\):
\(S,N_0,pZ_0\) have respective degrees \(U,U-1,U+i+1\).
The next coefficient gives
\[
                         [L_g=1]+[I_h=1]=1,                           \tag{11}
\]
where \(L_g,I_h\) are the final and initial negative lengths.
Indeed the two lists to compare are
\(H_g H_h+X E_g E_h\) and \(P(C_g T_h+X T_g C_h)\).
For a mixed piece \([X](C_g-H_g)=[L_g=1]\),
and for a pure piece of length at least three both sides are zero.
Use the reversed formula for \(h\).

Through the quadratic term, the two comparisons (2) and (3) give
\[
\begin{aligned}
 (H_g+\eta_g X^{u_g-2})H_h &\equiv E_g(E_h-X),\\
 -p d V_0/(\delta y^{U-1})&\equiv(1-X)H_g H_h-P E_g
                                                    \pmod{X^3}.
\end{aligned}
\]
The linear term of the first gives
\(z_g+z_h=3+\eta_g[u_g=3]\).
The linear term of the second, after substituting the first, is
\(k_h-1-\eta_g[u_g=3]\) and cannot be positive.
Now (11) gives \(z_g+z_h\le3\), so \(u_g\ge4,\ k_h=1\).
Thus \(z_g=2,\ z_h=1\). In particular \(h\) has a single
positive run between negative lengths one and \(j_1\ge7\).
The positive length \(v\) satisfies \(v>j_1-3\) since
\(\theta_h=(v(j_1+1)+4)/((v+1)j_1+1)>1\).
Hence both quadratic coefficients of \(H_h,E_h\) are two.

The second comparison now has zero linear term and quadratic
coefficient \(1-\eta_g[u_g=4]\) by substitution. This forces
\(u_g=4,\ \eta_g=1\). The first comparison then gives
\([X^2](H_g-E_g)=-k_g\), impossible by
[the bound (18)](four-strand-consecutive-powers.md#coefficients-for-mixed-g)
since both ends on \(g\) are unit.

## One upper endpoint at or below two, the other interval interior

Assume \(u_g\le2,\ l_h<2<u_h\). Keep the notation \(q,Q,\delta\)
above, \(N,N'\) for the alternating lengths, \(U=u_g+u_h\),
and write
\[
  x=\alpha_g+\gamma_h,\qquad z=\gamma_g+\alpha_h,\qquad
  \Delta=\eta_g/q+\eta_h/Q .
\]
Here \(\alpha,\gamma\) on each piece are the two unsigned diagonal
ratios. For \(I=i+1\ge J'=i'+1\), the two integral formulas are
\[
 \begin{aligned}
 A_*:=A/(\delta qQ)&=2-I-J'-\theta_g-\theta_h,\\
 R_*:=R/(\delta qQ)&=(x+J'-1)(z+I-1)-\Delta^2 .
 \end{aligned}                                                         \tag{12}
\]
As before, when \(I+J'\ge-1\) these are both negative, since
positive \(A_*\) would imply \(R/A\le(2-I-J')/4\).
Write \(s=\deg G_g-u_g\). Then \(I+J'=s-1\) by (2).

### At two

At \(u_g=2\), the leading coefficient match in (2) forces
\(\eta_g=-1,\ s=-b,\ b=1,2\), with the first surviving
normalized coefficient one. Now \(A_*=3+b-\theta_g-\theta_h>0\)
using (6) to exclude zero. The top term in (3) comes from
\(d S/y^2\), since \(e=U+l_g+l_h-3-b\) and \(l_g\le-5\).
Hence \(d^2\tau\) has top degree \(U-1\) and coefficient \(\delta\).
In \(d^2\tau=S+N_0-pZ_0\) the term \(N_0\) has degree \(U-1-b\).
The leading term forces \(I=0,\ J'=-1-b\) and the next
coefficient gives
\[
                            L_g,I_h\ge2
\]
by the same lists as in (11). As before we have removed \(Q=2\).
Consequently \(b=1\), with \(g=B_0 a^v B_0^j\) before the
center, \(v\equiv5\bmod6,\ j\ge2\). Indeed the normalized
next high coefficient of \(D_g\) is \(k_g+1-z_g\).
Hence \(q\ge13\) and \(\theta_g>5/6\).
But (4) and (12) require
\[
 (1+\Delta)^2+(2-x)z=A_*-R_*
             \le(4-\theta_g-\theta_h+1/(qQ))/M .
\]
At \(Q\ge5\) this fails since
\((1-1/13-1/5)^2>(4-5/6+1/65)/7\).
For \(Q=3,4\) the restriction \(I_h\ge2\) forces
\(h=Z B_0^Q\), with \(\theta_h=4/Q\).
Use \((1-1/13-1/3)^2>(4-5/6-1+1/39)/7\).

### Below two

Here \(s=2-u_g\ge1\). The leading comparison in (2) forces
\(\eta_g=1\), and \(A_*,R_*<0\).
For either piece with unsigned trace \(T\), absolute entry \(q\)
and central sign \(\eta\), write
\[
       \psi=\frac{q-T-\eta(l+u-4)}{q+\eta},\qquad B_1=T-N-1 ,
\]
using that piece's length \(N\).
Divide (5) by \((\lambda-1)(\mu-1)\) to obtain
\(\psi_g+\psi_h=i+i'+3=s\). Indeed the contribution of the
first piece is \(\psi_g-1-i\) and similarly for the second.
Thus
\[
                 \psi_h=\frac{(s-1)(q-1)+B_{1,g}}{q+1}.               \tag{13}
\]

We recall the simple [shear estimates](four-strand-equal-sign-exterior.md#a-bound-on-the-missed-distance).
For a mixed piece with positive and negative counts \(V,J_1\),
\(B_1\ge(V-1)(J_1-1)\).
A mixed interior piece has \(\psi_h<1\) since
\(|l_h+u_h-4|\le N'-2\). A pure interior piece has
\(\psi_h<2\) by substitution, using \(3\le u_h\le Q+1\)
and \(Q\ge3\).
Thus \(s\le2\). Indeed for \(s\ge3\) a pure \(g\) would need
\(s\ge8\) by its central sign, giving
\(\psi_h=(s-2)(q-1)/(q+1)\ge2\).
For mixed \(g\), \(V\ge8-s\) when \(3\le s\le7\).
Then \((s-3)(q-1)+B_{1,g}\ge4\) by \(q\ge V+2\),
also immediate for \(s\ge8\). This contradicts (13).

Put \(T_0=2+u_h\). The top degrees of \(S,N_0\) are
\(T_0-s,T_0-1\). If \(l_h=1\), (3) gives \(d^2\tau\)
of degree \(T_0-1\) with coefficient one, coming from
\(-p y^e\bar D_g\) after division by \(p d\).
Thus \(\delta=-1\), and \(pZ_0=S+N_0-d^2\tau\)
would have normalized leading coefficient \(2+[s=1]\).
At \(s=2\) this requires \(I=J'\), impossible by their odd sum.
At \(s=1\) the coefficient three is impossible.
Hence \(l_h\le0\), and (3) gives \(\deg(d^2\tau)\le T_0-2\).
The leading comparison now gives \(I=s-1,\ J'=0\).

### Distance two

A pure \(g=B_0^q\) has already been handled.
Thus \(V\ge6\) is divisible by six, and \(B_{1,g}\ge5\).
By (13), \(\psi_h>1\), so \(h\) is pure. In fact
\(u_h\ge6,\ Q\ge6\), since \(u_h=3\) gives \(\psi_h=0\).
Compare
\[
          (1+X^2 H_g)H_h\equiv E_g(E_h+\eta_h X^{2-l_h})
                                                         \pmod{X^3}
\]
from (2). The linear term gives \(k_g=1\) and the quadratic gives
\(E_{2,g}=1-\eta_h[l_h=0]\).
If \(l_h=0\), then \(\eta_h=-1\), and (3) gives
\(d^2\tau\) leading at degree \(T_0-2\) with coefficient one.
At this degree \(S,N_0\) have normalized coefficients one and
one, respectively (the latter from \(k_g=1\)). Thus \(pZ_0\)
would have normalized coefficient three. Its actual coefficient is
\([X](P C_g T_h)+1=3-[I_g=1]\), so \(I_g\ge2\).
Thus \(L_g=1\) by \(E_{2,g}=2\).
Write \(j=I_g\), so \(q=(V+1)j+1\), and \(Q=u_h\ge9\)
since the central sign is negative. Substitution in (13) gives
\[
        \frac{2Q-6}{Q-1}=\frac{2Vj}{q+1},\qquad
               Q-N=(j-2)(V/(j+2)-1).
\]
Since \(e=Q-N-1\le-4\), we have \(j\ge5\).
But (12) gives
\[
       0<R_*-A_*=x(z+1)-(1+\Delta)^2
          \le(1/5+1/9)(2+1/9)-(1-1/9)^2<0 .
\]
If \(l_h<0\), then both ends on \(g\) are unit since
\(E_{2,g}=1\). Thus \(\theta_g=2-4/q,\ q\ge8\).
Now \(-A_*\ge1/2\), whereas
\[
 R_*=(1/Q-1/q)(1+1/Q-1/q)-(1/q+\eta_h/Q)^2
                  \ge -1/8-(1/8+1/6)^2 .
\]
This violates (6).

### Distance one

At \(u_g=1\) the coefficient at degree \(U-1\) in (3),
divided by \(-\delta\), is \(1+\eta_h[l_h=0]\).
By (6) and \(A_*<0\), it cannot be positive. Thus
\[
       l_h=0,\qquad \eta_h=-1,\qquad N=N'-e\ge N'+4.
\]
We have \(Q\ge3\), and \(\theta_g+\theta_h>2\).
The linear term of (2) gives
\[
                        k_g+z_h=2-[u_h=3].
\]
If \(u_h=3\) then \(h=Z B_0^3\), giving
\(\theta_h=4/3,\ \psi_h=0\). By (13) the positive count on \(g\)
is one, so \(\theta_g\le(N-1)/(2N-3)<2/3\), impossible.
For \(u_h>3\), (3) gives modulo \(X^2\)
\[
 -p d V_0/(\delta y^{U-1})\equiv (1-X)H_g H_h-X H_h-P E_g .
\]
Thus \(k_h+1\le z_g+z_h\) since the constant term vanishes.

For mixed \(h\), if \(k_g=2\), we have \(z_h=0,\ z_g=2\)
and \(k_h=1\). Before its center write
\(g=B_0 a^v B_0^j a^{v'} B_0\). Since \(v+v'\equiv1\bmod6\),
\(v v'\ge6\). Then
\[
           B_{1,g}-(q+1)=j(v v'-2)-4\ge0,
\]
contradicting (13) since \(\psi_h<1\).

If \(h\) is pure, \(Q=u_h\ge9,\ k_g=2\).
Now \(\theta_g>2-4/Q>3/2\), again giving the displayed
two-run form of \(g\). Put \(V=v+v'\). The quadratic comparison
in (2) reads
\[
     (1+X H_g)H_h\equiv E_g(E_h-X^2)\pmod{X^3},
\]
so \(E_{2,g}=3\) since \(H_{1,g}=1\).
The [two-run formulas](four-strand-consecutive-powers.md#two-positive-runs-on-g)
give
\[
 \begin{aligned}
 q&=j(v+1)(v'+1)+V+2,\qquad A=4q-Q(j(V+2)+4)>0,\\
 R&=j(V+2-Q),\qquad 3=1+[v\ge2]+[v'\ge2]+[j\ge2].
 \end{aligned}
\]
If \(j\ge4\), one positive length is one, so
\(4q/(j(V+2)+4)<8+4/j\le9\), impossible.
Thus \(j\le3\). But (13) gives
\(4(q+1)=(Q-1)(j(V+3)+V+7)\), so
\[
       A=(Q-j-1)V+Q(j+3)-3j-11>5V,\qquad R<3V ,
\]
contrary to (6).

If \(k_g=1\), then \(z_h=1,\ z_g\ge k_h\ge1\).
Both ends on \(g\) cannot be unit. Indeed then
\(\alpha_g=\gamma_g=1-1/q,\ \theta_g=2-4/q,\ q=N\ge9\).
From (12),
\[
     R_*=(\gamma_h-1/q)(\alpha_h-1/q)-(1/q-1/Q)^2 .
\]
At \(q\ge15\), \(-R_*\le1/q+1/q^2\) if \(Q\ge q\),
and \(-R_*\le1/Q^2\) otherwise. But
\(-A_*=\theta_h-4/q>1/2-4/15\) by the unit end on \(h\).
This violates (6) since \(Q\ge5\).
The only smaller possibility \(q=9\) has \(N'\le5\),
so \(h\) has one positive run of length one or two,
with \(5\le Q\le7\) and \(\theta_h>1\), also impossible.

So both pieces have one positive run and one unit negative end.
Write \(v,v'\) for the positive lengths, \(j,j'\ge2\) for
the longer negative lengths. Equations (13) and (12) require
\[
   \frac{(v-1)j}{(v+1)j+2}=\frac{2(j'-2)}{(v'+1)j'},\qquad
   \frac{v(j+1)}{(v+1)j+1}+\frac{v'(j'+1)+4}{(v'+1)j'+1}>2 .
\]
At \(v=1\) we get \(j'=2\), and the inequality becomes
\(1/q>1/Q\), contrary to \(q=2N-3>2N'-3=Q\).
Thus \(v\ge7\), and the first left side is at least \(2/3\).
Consequently
\[
                        v'=1,\qquad j'=v+1-\frac{v-1}{j+1}.
\]
For \(j\ge3,\ v\ge13\), we have \(\theta_g<4/3\) and
\(j'\ge11\). At \(v\ge19\) this gives \(j'\ge15\)
and \(\theta_h=1/2+4.5/(2j'+1)<2/3\).
At \(v=13\), \(\theta_g\le52/43,\ \theta_h\le16/23\).
For \(j\ge3,\ v=7\), integrality forces \(j=5,\ j'=7\),
again giving \(\theta_g+\theta_h<2\).

Finally \(j=2,\ v=6m+1\) gives \(j'=4m+2,\ e=-2m\),
\(q=12m+5,\ Q=8m+5\) and \(A=18m\).
Thus \(M=2m+w\) divides \(9w+\epsilon\).
Since \(M\ge7\) is odd this forces \(M=13,w=3,m=5\).
Now (4) gives \(R=83\). But at one the diagonal entries
before the centers are \(63,32\) and \(23,2\), respectively.
Substitution in (12), in either relative order, gives
\(R=0\) or \(651\).

## Both upper degrees at most two

Use the notation of (12) and set \(s_g=\deg G_g-u_g\) and
similarly for \(h\). Both lowest degrees are unchanged by adding
\(y^2\), and (2) gives
\[
           I+J'=s_g+s_h-1,\qquad
                   (\psi_g-s_g)+(\psi_h-s_h)=0 .                       \tag{14}
\]
The second equality follows from (5). Neither piece can have
upper degree two with positive sign, since doubling the leading
coefficient is impossible. At upper degree two with negative sign,
the loss is one or two and the leading coefficient after cancellation
is \(-1\). These assertions include absolute entry two, for which
the uncorrected upper degree is a multiple of three.

### Both upper degrees strictly below two

The linear comparison in (2) is
\[
                k_g+k_h=\eta_g[u_g=1]+\eta_h[u_h=1].
\]
An upper degree one requires a mixed word. Therefore every mixed
piece has upper degree one, positive sign and one positive run.
On such a piece \(s_g-\psi_g=B_{1,g}/(q+1)\ge0\), with
equality only if the positive length is one.
On a pure piece with positive sign we may discard \(B_0^q\)
by the reduction to two long powers. Otherwise
\(s_g\ge8,\ s_g-\psi_g=(s_g-2)(q-1)/(q+1)>0\).
For a pure piece with negative sign and \(u_g<2\) one has
\(u_g\le-3,\ \psi_g=(2u_g-6)/(q-1)<0\).
Thus (14) forces both pieces to be \(B_0^i a B_0^j\)
with positive \(i,j\), without center.

Now \(U=2\), the top degree of \(N_0\) is three, and
in (3) the terms of degree one from \(dS/y^2\) and \(y\)
cancel, so \(\deg(d^2\tau)\le0\).
Comparison of \(S+N_0-pZ_0\) gives \(I=1,J'=0\),
then \(4-[I_g=1]-[L_h=1]=3\) from the next coefficient.
Indeed the left side is \([X](P C_g T_h)+1\),
the right side \([X](E_g E_h)+1\).
Thus the single outside \(a^{-1}\), between \(h\) and \(g\)
after commuting past \(c\), is separated from one of the positive
\(a\)'s by exactly one \(B_0\). Replace \(a B_0 a^{-1}\)
by \(B_0 a^{-1} b\), or \(a^{-1}B_0 a\) by \(b a^{-1} B_0\).
There are now just two occurrences of the first generator.
Apply [two-crossing detection](four-strand-two-crossings.md).

### At least one upper degree two

If both are two, (3) gives \(d^2\tau\) of degree \(U-1\)
and leading coefficient \(\delta\), whereas
\(\deg N_0\le U-3\). Thus \(I=0,\ J'\le-3\)
and the linear comparison gives \(L_g,I_h\ge2\) as in
the case of a degree-two piece paired with an interior interval.
Both pieces must therefore have loss one, one positive run
of length at least five and exactly one unit negative end.
Hence \(J'=-3,\ q,Q\ge13\), and both normalized traces
exceed \(5/6\). By (4) and (12),
\[
 (1+\Delta)^2+(3-x)z=A_*-R_*
             \le(5-5/3+1/169)/7<(1-2/13)^2 ,
\]
which is impossible.

Finally take \(u_g=2,\ u_h<2\). The leading comparison in
(2) forces \(\eta_h=1\). For \(g\) we claim \(\psi_g-s_g<1\).
Indeed if \(s_g=-1\) we need \(k_g+1-z_g=1\), so there are
just two types. For a single positive run with longer negative end
\(j\ge2\) we have \(\psi_g=-2/j\). For two positive runs \(v,v'\)
with both ends unit and internal negative length \(j\), substitution
gives
\[
                  1+\psi_g=(j-1)(v+v'+1)/(q-1)<1 ,
\]
using \(q=j(v+1)(v'+1)+v+v'+2\).
At loss two the form \(B_0 a^v B_0\) gives \(\psi_g=-2\).
By (14), \(s_h-\psi_h<1\). The estimates following (13)
exclude \(s_h\ge2\), after removing the pure power \(B_0^Q\).
Thus \(u_h=1\).

Now (3) gives \(d^2\tau\) of degree \(U-1=2\)
with coefficient \(\delta\). So \(A_*>0\) by the leading sign.
This requires \(s_g=-2\), since \(s_g=-1\) would give
\(I+J'=-1\). Again \(\deg N_0=U-2\), so \(I=0,\ J'=-2\)
and the linear comparison requires \(L_g\ge2\), contrary to
the loss-two form.

## A lower degree at or above two

Place \(l_h\ge2\). Both intervals cannot start this high by (2),
since \(e+3<0\). Put
\[
  u=u_g,\qquad v=u_h,\qquad s=\deg G_g-u,\qquad
  t=l_h-\min\deg G_h,\qquad b=\max(0,-t),\qquad m=s+b .
\]
Thus \(l_h=2+\max(0,t),\ v=l_h+N'\).
The high coefficient of \(G_g\) divided by \(\eta_g\) must
equal the low coefficient of \(G_h\) divided by \(\eta_h\).
Use the following table for the two ratios, applying the right
column when reading from the bottom.

| High condition on \(g\) | Ratio | Low condition on \(h\) |
|---|---|---|
| \(u<2\) | sign of the piece | \(l_h>2\) |
| \(u>2\) | 1 | |
| \(u=2,\ \eta_g=1\) | 2 | \(l_h=2,\ \eta_h=1\) |
| \(u=2,\ \eta_g=-1\) | first surviving coefficient after removing the sign | \(l_h=2,\ \eta_h=-1\) |

In the last row on the right, the negative count in \(h\) is
\(1\bmod6\), hence at least seven. The loss \(b\) is one
with ratio \(k_h\) when mixed, two with ratio one when pure.
On the left use the same loss table as before.

By (2), (5) and (12),
\[
 \begin{aligned}
 e&=2u+2l_h-N+N'+s-t-3,\\
 I+J'&=s-t-1,\qquad \psi_g+\psi_h=s-t,\\
 R_*-A_*&=(x+J')(z+I)-(1+\Delta)^2 .
 \end{aligned}                                                         \tag{15}
\]
The following degree comparison is useful because \(m\) can be
large in either direction relative to the uncorrected product.
Relative to \(U\), \(N_0\) has degree \(s-t-1\). In (3) the
degrees of \(dS/y^2\) and \(-p y^e\bar D_g\) are
\(-1,m\) relative to \(U\), with coefficients
\(-\delta,-\eta_g\). The other terms are strictly below their
maximum. In fact the two direct terms have relative degrees
\(-1-u,-1-v\), the other reciprocal term \(s-t-2+l_g<m\),
and \(U+m\ge4\) since \(u+s\ge0,\ v\ge4\).
The comparison transfers to \(d^2\tau\) with reversed sign
by (1), since \(d/p\) has leading coefficient \(-1\).
In particular for \(m\ge0\), \(A_*\) has sign \(\eta_h\).

### Nonpositive \(m\)

If \(m=0\) and \(t\le0\), then \(I+J'=-1\), so
\(A_*<0,\ \eta_h=-1\). At degree \(U\) the coefficient of
\(pZ_0=S+N_0-d^2\tau\) divided by \(\delta\) is then two,
impossible with \(I+J'\) odd.

If \(m<0\), write \(s=-a_0\), where \(1\le a_0\le2\).
Here \(u=2,\ \eta_g=-1,\ N\ge7\), and \(\deg N_0\le U-2\).
The leading term forces \(I=0,\ J'=-1-a_0-t\).
At degree \(U-1\) the coefficient of \(d^2\tau\) divided
by \(\delta\) is
\[
              1+\eta_h[m=-1]=1-[L_g=1]-[I_h=1].
\]
The first expression uses (3), the second uses \(S+N_0-pZ_0\).
If \(t\ge0\), the table gives \(\eta_h=1\). Thus \(m=-2\)
and \(L_g\ge2\), impossible since loss two has both ends unit.
If \(t<0\), we have \(s=-2,\ t=-1\), hence \(J'=-2\)
and \(\theta_g=2\). Now \(A_*=2-\theta_h>0\) by (6).
But \(q\ge7,\ Q\ge13\), so
\[
 (1-1/7-1/13)^2
 \le (1+\Delta)^2+(2-x)z=A_*-R_*
 \le (2+1/91)/7 ,
\]
a contradiction. This leaves \(m=0,\ t>0\) for later.

### Positive \(m\)

Here \(d^2\tau\) leads strictly above \(S,N_0\).
Thus \(\eta_h=-1,\ I=m,\ J'=-1-\max(0,t)\), and \(A_*<0\).
We need
\[
                    (x+J')(z+I)>(1+\Delta)^2                           \tag{16}
\]
by (6) and (15). This is impossible for \(t>0\) since \(x<2\).
Also \(t=0\) would give positive sign. Hence \(t=-b<0,\ l_h=2\).
Write \(V',J_1'\) for the positive and negative counts on \(h\).
We have
\[
                    \psi_g-s=b-1+B_{1,h}/(Q-1)\ge0.                   \tag{17}
\]
For a pure piece the right side is zero since \(b=2\).

If \(s>0\), the table forces \(\eta_g=1\).
The estimates after (13) give \(\psi_g-s\le0\), with equality
only when \(u=1\) and the positive count on \(g\) is one,
after discarding \(B_0^q\). So \(I=1+b\).
On \(g\) both ratios are at most \(1/2+1/(2q)\), by direct
multiplication of \(B_0^i a B_0^j\).
A pure \(h\) would then give \(x\le2/3+1/7<1\).
Otherwise (17) gives \(V'=1\), and the same ratio bound holds
on \(h\). Now \(Q\ge13,\ N=N'+4+b-e\ge17,\ q\ge17\).
Thus (16) fails since
\[
 (x-1)(z+2)\le4(1/34+1/26)<(1-1/13)^2 .
\]

Take \(s\le0\). We have \(u\ge2,\ N=N'+2u+1+I-e\ge N'+10\).
If \(h\) is pure, \(I\le2,\ Q\ge7\), so (16) fails again:
\[
 (x-1)(z+I)\le(3+1/7)/7<(1-1/7-1/17)^2 .
\]
Thus \(b=1,\ s=0,\ I=1,\ J'=-1\).
At \(u=2\) the table would give \(\eta_g=1\) and \(k_h=2\).
At \(u>2\) it gives \(k_h=1\). We deal with these two possibilities
together at first.

At degree \(U\) the coefficient of \(d^2\tau\) normalized by
\(\delta\) is \(-(k_g-1)\), from \(-d y^e\bar D_g\).
Hence \(pZ_0\) has normalized coefficient \(k_g+1\), since both
\(S,N_0\) start here. Equivalently
\[
                       [I_g=1]+[L_h=1]=k_h .                          \tag{18}
\]
Put \(\rho=B_{1,h}/(Q-1)=\psi_g\). Substituting (17) into
\(\theta_g+\theta_h>2\) gives
\[
            1<\eta_g\frac{N'+4-e-\rho}{q}
                     +\frac{N'+3-\rho}{Q}.                            \tag{19}
\]
Since \(N'\ge8,\ Q\ge 2N'-3\), the second fraction is less
than one. Also \(\rho<2\) since the two diagonal entries
on \(h\) are at most \(Q-1\). Thus \(\eta_g=1\) and \(g\)
is mixed, since a positive pure piece has \(\theta_g=0\).

If \(V'=1\), we have \(k_h=1\). With \(I_g\ge2\),
\(x-1\le 1/(2Q)\) and (16) fails. Otherwise \(L_h\ge2\)
by (18). Thus \(\gamma_h=(1+I_h)/Q\le6/17\), using
\(I_h\ge5\) for \(L_h=2\) and \(\gamma_h<1/3\) for larger
\(L_h\). Also
\(\alpha_h+\gamma_h=(N'+1)/Q\le9/13\).
But now
\[
  (x-1)(z+1)\le\gamma_h(2+9/13-\gamma_h)
      \le(2+9/13-6/17)6/17<(1-1/13)^2 ,
\]
again impossible.

Suppose \(V'\ge2\). We have \(Q\ge3N'-8\), since for
\(V'\ge2,\ J_1'\ge4\) the shear bound
\(2N'-3+(V'-1)(J_1'-3)\) differs from \(3N'-8\) by
\((V'-2)(J_1'-4)\). Thus \(q<3N-8\) by (19), since
\[
           (N-2)/(3N-8)+(N'+3)/(3N'-8)
                    \le17/49+12/19<1 .
\]
This excludes \(V\ge2,\ J_1\ge4\) on \(g\), by the same bound.
For \(V=1\) we must have \(u>2,\ k_h=1\).
When \(u>2\) the linear term in (2) gives
\[
          3-z_g-z_h+[u=3]=[X^2]E_h=3-z_h .
\]
Thus \(V=1\) implies \(z_g=0\) since \(u\ne3\). But then
\(q=J_1+I_g L_g\ge3N-7\).

It remains to consider \(J_1=2,3\).
For \(J_1=3\), two positive runs give
\(q\ge2N-3+V-1\ge3N-8\) from the product of their lengths.
Thus there is one run and \(q=2N-3\). Now (19) gives
\(Q<2(N'+3)\), whereas
\[
     \frac{N'-3}{2(N'+3)}
       <\rho=\frac{8-2u}{2N-2}\le\frac{2}{N-1}.
\]
Here \(B_{1,h}\ge(V'-1)(J_1'-1)\ge N'-3\).
This is impossible for \(N'\ge9,\ N\ge N'+10\).

For \(J_1=2\), \(q=N,\ \rho=(6-2u)/(N+1)>0\), so
\(u=2,\ k_h=2\). In this case \(B_{1,h}\ge N'+3\).
Indeed the trace of the two-run shear word contains the extra
term \(v_1 v_2 j(J_1'-j)\), for internal negative length \(j\).
Consequently
\[
             B_{1,h}\ge V'(J_1'-1)\ge V'+J_1'+3 .
\]
But \(\rho=2/(N+1)\), so (19) requires
\[
          \rho<(2+\rho)/N<(N'+3-\rho)/Q<\rho .
\]
This finishes the positive \(m\) case.

### The last case, \(m=0,\ t>0\)

Here \(s=0\). The coefficient table gives
\[
           u>2,\quad \eta_h=1,\quad l_h=2+t,\quad A_*>0 .
\]
First \(t\le2\). To see this put
\(f=a Z\,\operatorname{mirror}(h)\,a\), using the
[reflection formulas](four-strand-equal-sign-interior.md#conventions-and-reflection).
Its upper degree is \(2-t\), its sign positive and
\(\psi_f=-\psi_h\). Hence
\[
                  -\psi_g=t-\psi_f
                     =\frac{(t-1)(Q-1)+B_{1,f}}{Q+1} .                \tag{20}
\]
The right side is at least two for \(t\ge3\), by the same
estimate as after (13). But \(\psi_g>-2\) since
\(T_g^{\rm abs}\le2q-2,\ |l_g+u-4|\le N-2,\ N\le q\),
where \(T_g^{\rm abs}\) is the unsigned integral trace
of the normalized piece.

Now \(S\) and \(d^2\tau\) both lead at \(U\) with coefficient
\(\delta\), and \(\deg N_0=U-1-t\). Thus \(I<0\), forcing
\(I=-1,\ J'=-t\). Dividing by \(\delta y^U\), (3) gives
\[
            d^2\tau/(\delta y^U)\equiv (1-X)E_g+X\pmod{X^2}.
\]
Indeed the reciprocal \(D_g\) term contributes the first
summand and \(dS/y^2\) the second. Consequently the coefficient
at \(U-1\) in \(pZ_0\), normalized by \(\delta\), gives
\[
   1+[t=1]=[X](H_g H_h)-k_g=[t=1]-\eta_g[u=3].
\]
The last equality uses the linear term in (2). Therefore
\[
        u=3,\quad\eta_g=-1,\quad N=N'+7+t-e,\quad
        \Delta=1/Q-1/q .
\]

**Distance two.** For mixed \(f\) the positive count is a
positive multiple of six, so (20) gives \(\psi_g<-1\).
This forces the negative count in \(g\) to be two.
Indeed for \(J_1\ge3\) one has \(2q-T_g^{\rm abs}\ge N\).
Expand the integral shears as in the
[lower bound on the entry](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial).
The constant contribution to twice the entry minus the trace
is \(2J_1-2\). For each nonempty selection of positive runs
the multiplier, apart from the selected lengths and the intervening
negative lengths, is \(2ij-i-j\) where \(i,j\) are the total
negative lengths before and after the selection. This is nonnegative
and for a single run at least \(J_1-2\). The bound follows,
giving \(\psi_g=(q-T_g^{\rm abs}+2-N)/(q-1)>-1\).

Thus either \(f\) is pure or \(g\) has just two negative letters.
In the first case both diagonal ratios on \(h\) are \(1-1/Q\)
by reflection. In the second both ratios on \(g\) are \(1-1/q\).
Hence \(x,z\ge1-\xi\), where \(\xi=1/Q\) or \(1/q\), respectively.
Since \(x<2,\ q\ge N\ge15\), we have
\[
 \begin{aligned}
 A_*-R_*&=(1+\Delta)^2-(2-x)(1-z)\\
        &\ge(1+1/Q-1/q)^2-(1+\xi)\xi\\
        &\ge 1-3/q\ \ge 4/5.
 \end{aligned}
\]
This violates (4), which gives \(A_*-R_*\le(5+1/30)/7\).

**Distance one.** Now \(I=J'=-1\), so the arithmetic mean
bound in (12) gives
\[
     \frac56\le R/A\le \frac{A_*}4-\Delta
                         =1-\frac{x+z+2\Delta}{4}.
\]
Thus
\[
            \theta_g+\alpha_h+\gamma_h+2/Q\le2/3.                     \tag{21}
\]
We have \(Q\ge3\) since the negative count on \(h\) is
\(3\bmod6\). The linear term already compared gives
\(z_g+z_h=1+k_h\). A unit negative end contributes more
than \(1/2\) to the corresponding diagonal ratio by the adjacent
positive shear. Two unit ends would violate (21), so \(h\)
is pure and \(z_g=1\). Then \(Q\ge9\) by (21) and the congruence.
Now \(\psi_h=-4/(Q+1)\), so (15) gives
\[
       T_g^{\rm abs}=2q+1-N-4(q-1)/(Q+1).
\]
Since \(z_g=1\) implies \(J_1\ge3\), we have \(q\ge2N-3\).
Thus \(\theta_g=(T_g^{\rm abs}+2)/q>3/2-4/(Q+1)>2/3\).
This final contradiction completes the proof.
