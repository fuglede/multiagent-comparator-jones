# Redistributing twists between two end runs

Let \(a,b,c\) denote the positive generators, \(g,h\) arbitrary
three-braids on \(a,b\), and put
\[
                        \beta_{m,n}=g c^m h c^n.
\]
Write \(M=m+n\) and \(\tau\) for the reduced three-strand Burau
trace of \(gh\) in the variable \(y=-t\).

**Rigidity theorem (paper proof with a short integer certificate).**
Fix \(g,h,M\). If two distinct **unordered** pairs \(\{m,n\}\)
give knots with Jones polynomial one, then \(|M|=1\) and **every**
split of \(M\) gives the unknot.

**Length consequence.** Suppose \(\beta_{m,n}\) is a counterexample,
\(k=\max(|m|,|n|)\ge7\), and \(\min(|m|,|n|)\ge2\).
Then \(\min(|m|,|n|)=k-1\), and
\[
     \operatorname{span}\tau\ \ge\
       \begin{cases}
          2k-2&mn<0,\\
          2k-4&mn>0.
       \end{cases}                                                     \tag{1}
\]
In particular a word for \(gh\), even up to conjugacy and central
powers in the three-braid group, must have at least this length.
Each letter increases the available degree interval by at most
one, and a central power only multiplies the trace by a monomial.
The trace is nonzero under these hypotheses by the congruences below.
The [opposite-power proof](four-strand-opposite-powers.md) now
excludes the first case outright, even for \(k=5,6\).

## Interpolation and the two derivatives

The [Lean interpolation](../Proofs/FourStrandEndPowers.lean) and
[integer consequences](../Proofs/FourStrandEndObstruction.lean)
allow each power to be an arbitrary list of signs on the last
generator. The first equation is checked over a commutative ring
after multiplication by \(1+t+t^2\), writing
\((y^m-1)(y^n-1)/L=t[m]_y[n]_y\) with signed geometric sums.
The derivative equations start from the knot and Jones coefficient
predicates and require no writhe bound.

Set \(r=y+y^{-1},\ d=1-y,\ p=r-1,\ L=2-r,\ H=1-r\).
Write \(E\) for the [loop-restored exchange trace](four-strand-exchange.md#a-reciprocal-equation)
of \(g c h c^{-1}\) and \(U=\tau-r\).
The [four-strand trace](four-strand-unitary-obstruction.md#the-two-blocks)
of \(\beta_{m,n}\) before the writhe correction is
\[
   \mathcal T_{m,n}=(H+y^M)U
              +(y^m-1)(y^n-1)(E/L-U).                                \tag{2}
\]
Indeed it is affine separately in \(y^m,y^n\) by the quadratic
generator relations. Setting either variable to one gives
the [single power formula](four-strand-power-quotient.md#eliminating-the-unknown-three-braid)
since the traces of \(gh,hg\) agree. At \(m=1,n=-1\) the product
of the two differences is \(L\). This verifies all four coefficients.

For fixed \(M\), two distinct unordered pairs give distinct products
of differences. This follows by comparing \(y^m+y^n\).
The target \(T=(1-y)(-y)^{-(w+1)/2}\) depends only on writhe \(w\).
Consequently two successes force
\[
                         E=LU,\qquad (H+y^M)U=T .                       \tag{3}
\]
After mirroring to positive writhe the [quotient calculation](four-strand-power-quotient.md)
applies to the second equation for **every** order, since it is
already the single power formula. It gives the following table.
Write \(e=e_g+e_h=w-M\) for the writhe of \(gh\).
\[
\begin{array}{c|r|c|c|c}
  w&M&e&\tau&U\\ \hline
  1& 1&0&r+1&1\\
  1&-1&2&y&-y^{-1}\\
  3& 1&2&y&-y^{-1}
\end{array}
\]
In particular every split has one crossing power even and one odd.
All permutations are conjugate to that of \(ghc\), by cycling as
needed, so all closures are knots. Equation (2) gives unit Jones
for all. It remains to show triviality.

Use the [exchange notation](four-strand-exchange.md) at \(y=1\).
Let \(-\lambda,-\mu\) be the lower left entries and \(T_g,T_h\)
the traces. Set
\[
\begin{aligned}
 A&=\mu(T_g-2)+\lambda(T_h-2),\\
 B&=4-T_g-T_h+e_g\mu+e_h\lambda-\lambda\mu,\\
 \eta_g&=T_g-2+e_g\lambda-\lambda^2 .
\end{aligned}
\]
In \(y=\exp(x)\) we have
\(E=A x+(e A/2+B)x^2+O(x^3)\).
For clarity, multiply \(E\) by \(1+t+t^2\) as in
[the division-free computation](../Proofs/FourStrandExchangeTrace.lean).
The first derivative is \(A\), the second \((e+2)A+2B\)
by the block derivative and the product rule in the
[exchange obstruction](../Proofs/FourStrandExchangeObstruction.lean).
The multiplying factor has value and first derivative one.
These formulas are identities for the trace, with no knot
assumption on the exchange.

There is also a useful constraint for **one** successful split.
Write \(D=mn,\ R=\tau(1)-2,\ \epsilon=-(-1)^{(w+1)/2}\).
Since \(\tau=y^e\bar\tau\), we have \(2\tau'(1)=e\tau(1)\).
Expanding (2) through degree two, using \(L=-x^2+O(x^4)\),
gives
\[
       MR-DA=\epsilon,\qquad
       Me-(D+1)R-DB=-w\epsilon .
\]
Thus the same [cubic as for two middle powers](four-strand-middle-powers.md#the-exchange-cubic-reappears)
appears for arbitrary three-braid pieces:
\[
      M^3-wM^2-w\epsilon M+\epsilon
            =-mn\big((mn+1)A+MB+\epsilon\big).
\]

There is a second elimination that works even for zero lower left
entries. Let \(d_g\) be the top left minus bottom right entry of the
integral matrix of \(g\), likewise \(d_h\), and set
\(X=\mu d_g-\lambda d_h\). Expanding the determinant-one identities
gives \(X^2=A(A+4(\lambda+\mu))-4\lambda\mu R\). Thus
\[
        MX^2=MA(A+4(\lambda+\mu))-4\lambda\mu(DA+\epsilon).
\]
This is `unitJones_square` in the Lean proof. In particular every
odd prime dividing \(A\) and coprime to \(M\lambda\mu\) must
admit \(-M\lambda\mu\epsilon\) as a quadratic residue. For
\(M\ge0,\ A\lambda\mu>0\), retaining just the sign of the square
gives the [sign bound](four-strand-consecutive-powers.md#a-forced-sign-for-the-leading-coefficient)
used for large consecutive powers.

In the constant case (3), write \(c_0=1-e\in\{1,-1\}\).
The table gives \(\tau(1)=2+c_0\) and \(U(1)=c_0\).
Since \(E=LU\), we obtain
\[
 A=0,\qquad B=-c_0,\qquad
       (\mu-\lambda)\eta_g=\lambda^3-e\lambda^2-c_0\lambda .           \tag{4}
\]
The last equation follows by eliminating \(T_h\). It also holds
with the pieces exchanged. We stress that the two lower left
entries need **not** be odd or coprime here.

If both are nonzero then \(-c_0\lambda\mu\) is a square.
In fact insert opposite rational powers of the upper shear
between the matrices to make both traces two, using \(A=0\).
Writing the resulting top left entries as \(1+s,1+t\), the
determinants give upper right entries \(s^2/\lambda,t^2/\mu\).
The trace of the product is \(2-(\mu s-\lambda t)^2/(\lambda\mu)\).
An integral rational square is an integer square.

## Zero and unit lower left entries

We will use
\[
       p y^{e+2}\bar D_g\bar D_h=J_gJ_h+p d^2 U,\qquad
            J_g=rd-D_g ,                                              \tag{5}
\]
which is just \(E=LU\) by \(tL=d^2\) and the
[partial closure formula](four-strand-exchange.md#a-reciprocal-equation).
Outside powers of \(a\) preserve \(D_g,J_g,\eta_g\).
Write \(B_0=b^{-1}\) in braid words and \(Z=(ab)^3\).

If \(\lambda=0\), then \(\mu\ne0\) since two upper triangular
integral matrices would give product trace \(\pm2\). The first piece
is \(Z^j a^i\) by the projective quotient. Move the outside power
into \(h\) and continue to use (4) for the new pieces. We have
\(T_g=2\), so \(j\) is even and \(T_h=2+c_0\).
Now \(B=-c_0\) gives \(6j\mu=0\). Thus \(g=1\) and the two powers
combine to one crossing. Destabilize and use
[three-strand detection](three-strand-automatic-detection.md).

Next suppose \(|\lambda|=1\) and the cubic in (4) vanishes.
Normalize \(g=Z^j B_0\) by absorbing the outside powers into \(h\).
Then \(\lambda=-(-1)^j,\ \eta_g=(6j-3)\lambda-3\).
If \(\lambda\ne\mu\), (4) forces \(g=B_0\) or \(Z B_0=a^2 b a^2\).
For \(e=2\) only the latter is possible since the cubic is
\(\lambda(\lambda-1)^2\). For \(e=0\) we may mirror to take
\(g=B_0\), moving outside powers again. Now take \(g=B_0\) at
\(e=0\) or \(g=b\) at \(e=2\). In both cases \(T_h=2\) by \(A=0\),
\(e_h=1\), and \(\tau(1)=2+c_0\) forces the upper right entry of
\(h\) to be one. Such a matrix is the conjugate of the upper unit
shear by an integral lower shear. Its writhe fixes the central lift,
so \(h=B_0^k a b^k\) for some \(k\). The single first generator
allows destabilization.

If \(\lambda=\mu\) with both unit, the square test gives \(e=2\)
and (4) gives \(\lambda=\mu=1\).
Normalize to \(Z^j B_0 a^i c^m Z^l B_0 a^k c^n\) with \(j,l\) odd.
Now \(A=0\) gives \(i+k=-8\), hence \(j+l=2\).
In (5) both products \(D_gD_h,\bar D_g\bar D_h\) are independent
of the split \(j+l=2\). Thus (5) fixes
\(D_g+D_h=-y^{3j-1}-y^{3l-1}\).
At \(y=2\), \(j=l=1\) satisfies (5) by substitution, so it is
the only possibility by the strict arithmetic mean inequality.
Move the powers in \(Z B_0=a^2 b a^2\) into the outside slots.
The first piece can now be taken to be \(b\), already dealt with.

## Short columns

Suppose \(1\le|\lambda|\le8,\ |\lambda|\le|\mu|\), with the cubic
in (4) nonzero. Its signed divisors give all \(\mu-\lambda\).
Keep the square condition and recover both \(\eta\)'s from (4).
The [certificate](../scripts/four-strand-twist-splits.py) uses the
[continued fraction lift](four-strand-exchange-detection.md#small-inputs)
without the oddness or coprimality restrictions on the pair.
It also uses the above formula for \(\eta\) at a unit entry.
There are eighteen pairs. Check (5) at \(y=2\), then place the
two outside powers \(a^i,a^k\) after the normalized pieces.
The sum \(i+k\) is fixed by \(e\), so \(\tau(1)=2+c_0\) is a
quadratic equation for \(i\).

Exactly four orientations remain, given up to cycling and reversal by
\[
       e=0,\quad g=B_0^2 a B_0,\quad
       h=a^{-1} Z B_0 a B_0^2 a^{-1}=b^2 a^{-1} b .
\]
Here both outside powers have been included in \(h\).
The identity follows by the integral matrix and writhe, or the
Artin relations. There are exactly two occurrences of the **first**
generator with opposite signs. Apply
[exchange detection](four-strand-exchange-detection.md) after
interchanging the ends. This works for every \(m,n\).
The finite steps run with `python3 scripts/four-strand-twist-splits.py`.

## Long columns

It remains to exclude \(|\lambda|,|\mu|\ge9\).
Here we detail the changes to the
[exchange degree argument](four-strand-exchange-detection.md#matching-degrees-for-the-remaining-inputs).
Use its alternating representatives and its letters \(N,M'\)
for their lengths, using \(M'\) to avoid the total twist \(M\).
Both lengths are at least six by the Fibonacci estimate for
the first column. Use \(l,u\) for the extremes of \(D\) and
\[
           s=\max\deg J-u,\qquad t=l-\min\deg J .
\]
The end coefficient table of that argument applies unchanged
because it uses a single alternating representative and no
permutation hypothesis.

The added term on the right of (5) has degrees in \([-1,3]\)
for \(e=0\) and \([-2,2]\) for \(e=2\).
Both other products must match beyond those ends. Indeed each
\(J\) has top degree at least one, so top sum at most three would
require both \(u\le2\). Then both \(l\le-4\), making the left
top \(e+3-\sum l\) too large. Likewise each \(J\) has minimum
degree at most zero. If the bottom sum is at least \(-2\),
then both \(l\ge-2\), both \(u\ge4\), and the left minimum
\(e+1-\sum u\) is too small. Hence
\[
               \sum(l+u)=e+3-\sum s=e+1+\sum t .
\]
The two normalized leading coefficients multiply to one at
each end. We exclude \(u=2\) or \(l=-1\) as follows.
Mirror if necessary so \(u_g=2\), and write \(e'\) for the
possibly mirrored \(e\). Equation (4) still holds with \(e'\)
and the original \(c_0\), since mirroring negates both lower
left entries and preserves \(\eta_g\). A coefficient two
cannot be matched. As in the exchange proof, cancellation
requires negative central sign and word \(B_0 a^v B_0\) before
the center. Thus \(q=v+2=N,\ \lambda=q,\ \eta_g=-2q(q-1)\)
since the representative writhe is \(4-N\). By (4),
\[
        \mu=q-\frac{q^2-e'q-c_0}{2(q-1)} .
\]
For \(e'=-2\) this is impossible modulo \(q-1\), since
\(q\ge9\) and the numerator is \((q+1)^2\).
For \(e'=0,2\) we get \(\mu=(q+e'-1)/2\).
The correction \(s_g=-1\) requires a correction of three on
the other piece. An upper correction would give \(u_h=-1\),
contradicting \(\sum(l+u)=e'+1\). A lower one gives \(l_h=2\)
and \(\sum(l+u)=e'+4\), hence \(M'=N+e'-4\).
But \(|\mu|<M'\), contradicting the shear bound.
All corrections are now nonnegative
and sum to two. Two upper ones would give both \(u=1\), and
two lower ones both \(l=0\), again impossible.

Here are the two configurations. Write \(q,Q\) for the absolute
entries, and \(\theta=(a+d-2\epsilon')/q\) for the normalized
trace of an alternating representative with unsigned diagonal
entries \(a,d\) and central sign \(\epsilon'\). It lies in
\([0,2]\).

* **Two at one end.** Mirror if necessary to put \(s_g=2\), using
  the signed \(e\) after mirroring. Then \(u_g=0\) and its central
  sign is positive. Its positive length is a multiple of six.
  A pure power has \(\eta_g=0\), impossible by (4) at the original
  coordinates, since mirroring preserves \(\eta\). Thus \(N\ge8\).
  The top-three comparison in
  [the correction of two](four-strand-exchange-detection.md#a-correction-of-two-at-one-end-is-impossible)
  applies. Indeed \(u_h\ge N+e+3\ge9\) while the error in (5)
  has top degree at most four even after mirroring.
  It gives \(g=B_0 a^{N-2}B_0\) up to center and outside powers.
  Hence \(\theta_g=2-4/q>1\).
  The outside powers sum to \(-1\), so \(A=0\) requires
  \(\theta_g+\theta_h=1\), impossible.
* **One at each end.** Put \(s_g=t_h=1\) and let \(f\) be the
  normalized mirror of \(h\). Both \(g,f\) have upper degree one,
  positive central sign and positive letter counts congruent to
  one modulo six. We have \(M'=N+e,\ \lambda=-q,\ \mu=Q\).
  With these representatives the outside powers sum to zero.
  Equation \(A=0\) gives \(\theta_g=\theta_f\).
  The two products in (5) have extremes \(2+M',-N\), so the same
  [three coefficients at both ends](four-strand-exchange-detection.md#a-correction-of-one-at-each-end)
  give (15)–(16) there. In detail the number of positive runs in
  each piece equals the number of unit end runs in the other.
  A mismatch of one and two would give \(\theta>3/2\) and
  \(\theta<3/2\) respectively. With one run each the quadratic
  comparison forces the longer end lengths to be at least three,
  and equality of the normalized traces rules out mixing a single
  positive letter with at least seven. The shear bound (17) there
  therefore gives \(q\ge2N+3,\ Q\ge2M'+3\) unless both positive
  lengths are one. These comparisons do not require odd entries.

In the latter configuration \(\eta_g=-q(q-N+2-\theta_g)\).
Consequently (4) gives
\[
     qQ=(M'-2+\theta_g)q+(N-2+\theta_g)Q-c_0
                                      \le M'q+NQ+1 .
\]
The two shear bounds would give \(M'q+NQ\le qQ-3(q+Q)/2\).
So both positive lengths are one. Now \(q=2N-3,\ Q=q+2e\)
and \(\eta_g=-(q^2-1)/2\). Substituting once more gives
\[
                         q^3+e q^2-c_0q=(q+e)(q^2-1),
\]
forcing \(e=0\). Thus \(g,f\) have the forms \(B_0^j a B_0\)
or its reversal, \(j=N-2\ge4\).
Put the outside powers \(a^i,a^{-i}\) after \(g\) and the
mirror of \(f\), respectively. If \(a_0\) is the upper left entry
for \(g\) and \(d_0\) the lower right for \(f\), multiplication
at one gives
\[
                  \tau(1)=2+(a_0-d_0-iq)^2 .
\]
Here \(a_0-d_0=0\) or \(\pm(j-1)\) and \(q=2j+1\), so this
cannot be three. This finishes the rigidity theorem.

## Proof of the length consequence

Mirror to positive writhe and apply the
[power quotient test](four-strand-power-quotient.md) using the
larger power as the order. The smaller absolute value is \(k-1\).
Writhe five is excluded. In writhe three, applying the test at
both \(k,k-1\) forces the larger power to be \(k\) and the other
\(1-k\). Indeed the other exponent must be one modulo \(k\)
and the larger one must be one modulo \(k-1\).
Thus the same-sign case can only have writhe one.

For opposite signs we have \(|M|=1\). Let \(\tau_*\) be the trace
in the table for \(w,M\). The trace congruences at the two coprime
orders imply
\[
                [k]_y[k-1]_y\mid \tau-\tau_*,
                      \qquad [j]_y=1+y+\cdots+y^{j-1}.
\]
Indeed at either order the remaining exponent is congruent to \(M\).
If \(\tau=\tau_*\), then (2) gives the same target at the split
\(\{0,M\}\), which is a knot since the permutation is conjugate
to that of the original split. Rigidity proves triviality.
Otherwise the difference has span at least \(2k-3\).
Both traces are reciprocal with the same center \(e/2\), an integer.
Since the target span is at most two, \(\tau\) has even span at
least \(2k-2\).

For equal signs put \(f=y^{-e/2}\tau\), so \(\bar f=f\).
Here \(e/2=1-k\) for two positive powers and \(k\) for two negative
ones. For positive powers the two trace congruences say
\[
                  f\equiv1\bmod[k]_y,\qquad
                  f\equiv1+r\bmod[k-1]_y .
\]
For negative powers the two residues are exchanged. Set
\[
            X=(y^{-1}+y^{2-k})[k]_y .
\]
This is symmetric about zero, zero modulo \([k]_y\), and
\(r\) modulo \([k-1]_y\). Thus \(f\) is congruent to
\(1+X\) or \(1+r-X\), respectively, modulo \([k]_y[k-1]_y\).
Both representatives have span \(2k-4\) and center zero. If
\(f\) had smaller span, its difference from the representative
would have span \(2k-4\), too small for a nonzero multiple of the
modulus. In fact equality in (1) here forces the displayed
representative exactly.
