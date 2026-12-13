# One outside power in the half-twist centralizer theorem

This completes the proof of the
[centralizer theorem](four-strand-centralizer.md).
Use its notation and equations (1)–(9). Assume \(|p|\ge2\) and
\(D>5\), with one outside power zero. Invert and exchange ends
if necessary so that
\[
           \beta=a^p X,\quad p\ge2,\qquad
           T=M_{22}+\tfrac12(1+y^p)(M_{11}+y^{S+R}).                 \tag{10}
\]
We may reverse the internal list at any point. Indeed reading
the word backwards replaces \(K\) by \(bL=L^{-1}KL\), and the
conjugation by \(L\) can be removed since it commutes with \(a\).
It fixes \(\Delta\) under reversal. The closure under reversal
alone is unchanged up to orientation, since a half turn in space
also swaps \(a,c\), which is inner. Write \(E=A-r+1\ge0\), the
sum of the excesses \(|n_i|-1\).

In several cases we obtain \(X\) as a product of powers of \(b\)
and at most two letters \(L^{\pm1}\). This suffices by the
[end-generator theorem](four-strand-two-crossings.md) since
there are at most two \(c\)'s. Two useful identities are
\[
      KL=\Delta b^{-1},\qquad L^{-1}K=b.
\]
Also, if \(X\) starts with \(b^{-1}L\), ends with \(L^{-1}\),
and has just one other \(L^{\pm1}\), cycle the final \(L^{-1}\)
to the front. Then
\[
              L^{-1}a^p b^{-1} L
          =a^{p-1}(c^{-1}b^{-1}c)a
          =a^{p-1}b c^{-1} b^{-1}a .
\]
This too reduces to two occurrences of \(c\).

## A second coefficient rule

For either \(M_{ii}\) consider the preferred path at the **low**
end in (8). Let \(s_0\) be the number of switch pairs and \(u_0\)
the number of internal unit powers. Include the two fixed boundary
states in the path. For each internal unit power count how many of
its two neighbors are in the opposite state, obtaining \(d_i=0,1,2\).
The ratio of the coefficient one place above the lowest to the
lowest coefficient is
\[
                 2(r-s_0)-2u_0+\sum_{|n_i|=1} f(d_i),\qquad
                    f(0)=0,\quad f(1)=1,\quad f(2)=3/2.              \tag{11}
\]
Indeed in \(K_1/y\) at zero the diagonal entries are
\(\pm(1+2y+O(y^2))\) and the switch product is
\(-2(1+2y+O(y^2))\). These give the first term. Flipping one unit
power costs one degree and changes the leading sign. It creates,
preserves, or removes a switch pair, hence gives relative coefficient
\(-2,-1,-1/2\) respectively. No other change contributes.

## Mixed internal list

Suppose \(P,Q>0\). The high end in (10) is \(R+P+p\),
with coefficient of magnitude \(2^{b_--1}\), by (8).
Thus there is exactly **one negative run**. Then \(C=2\).
The high and low degrees required in (7) give successively
\[
                   R=r-2P,\quad e=-P,\qquad
             \min\deg T=R-Q+1-E.                                   \tag{12}
\]
Since (10) starts no lower than \(R-Q\), \(E\le1\).
Relative to the required sign (5), the coefficient at \(R-Q\)
is \(2-2^{b_+-1}\).

If there is just one positive run, this forces \(E=1\). Order
the runs positive then negative. Say they have lengths \(i,j\).
All powers are units except one of absolute value two.

* If the extra unit is at positive position \(t\), then
  \[
                 X=\Delta^{-1} b^{-t} L b^{-(i-t)} L b^{j+1}.
  \]
  Combine \(\Delta^{-1}\) with the first \(L\) using
  \(\Delta^{-1}L=b^{-1}L^{-1}b^{-1}\).
* If at negative position \(t\) within that run, then
  \(X=b^{-i} L b^t L^{-1} b^{j-t+1}\).

Both are covered by the two-occurrence test.

With two positive runs we instead need \(E=0\), so the runs
are \(+1,-1,+1\) of lengths \(i,j,k\ge1\). At \(R-Q\) the
coefficients of \(M_{22}\) and \(M_{11}/2\) are opposite, each
of magnitude two. The other terms in (10) do not affect the
next coefficient since \(P\ge2,\ p\ge2\).
Write \(F(1)=3/2\), \(F(n)=2\) for \(n>1\).
A run with opposite states at both boundaries contributes \(F(n)\)
to the sum in (11). The \(22\) path has one switch pair and
boundary correction \(2+F(j)\), since the initial and final
runs each have just one contact with an opposite state.
The \(11\) path has two switch pairs and correction
\(F(i)+F(j)+F(k)\). Subtracting the ratios gives \(4-F(i)-F(k)\).
Consequently the next coefficient divided by the required sign is
\[
                        2(4-F(i)-F(k))=[i=1]+[k=1].
\]
By (12) we need exactly one of these equalities. Take \(i=1\)
by reversal. Then
\[
                           X=b^{-1}L b^{j+1} L b^{-k}L^{-1},
\]
as follows also from \(LK=\Delta L b^{-1}L^{-1}\).
Use the initial cancellation above.

## Negative internal list

Suppose \(Q=A>0,\ P=0\). Again \(C=2\). The high end of (10)
is \(R+p\) by (8), so (7) gives \(R=r,\ e=0\). At degree
\(R-Q\) the terms \(M_{22}, M_{11}/2, y^{S+R}/2\) contribute
\(-2,1/2,1/2\), respectively. Thus the span is \(A+p\).
Equating it to \(D-2=2A+p-r\) gives \(A=r\), so the only
exception to unit powers is one \(-2\), say at position \(i\).
Then \(X=L b^i L^{-1} b^{r-i}\), as required.

## Positive internal list

For the empty list, (3) and (10) give \(T/y^R\) equal to
\((y^{p+1}-1)/(y-1)\) or \((y-y^p)/(y-1)\).
Neither has span \(D-2=p-3\).
Now let \(P=A>0,\ Q=0\), so \(C=0\).
Use \(\eta,B\) of (9) and set \(\delta=[\eta=-1]\).
The high end has degree \(R+A+p-\delta\); if \(\delta=1\)
its coefficient has magnitude \(B\), forcing \(E=0\).
From the high degree and then the span in (7),
\[
 \begin{split}
 R&=r+2-2A-2\delta,\qquad e=1-A-\delta,\\
 \min\deg T&=R+3-E-\delta .
 \end{split}
\]
Thus \(\eta=(-1)^{E+\delta}\), forcing \(E\) even. At the low end
\(M_{22}+M_{11}/2\) cancels at degree \(R\), and \(y^{S+R}\)
starts strictly later. We need \(3-E-\delta\ge1\), leaving only
\(E=0,2\).

If \(E=0\), then \(X=\Delta^{2-\delta} b^{-r}L^{-1}\).
For \(\delta=1\) use \(\Delta L^{-1}=bLb\).
For \(\delta=0\) the writhe \(10-r+p\le3\) forces \(r\ge9\).
After cycling \(L^{-1}\), remove the scalar \(y^4\) for \(\Delta^2\).
The trace of \(a^{p-1}c^{-1} b^{-r}\) is
\[
 y^{p-1}+y^{-1}+y^{-r}
       -\left(\sum_{t=1}^r y^{-t}\right)
                    (1-y-\cdots-y^{p-1}).
\]
This follows by multiplying the three original Burau rows.
For \(p=2\) the low degree is \(-1\), and for \(p\ge3\) it
is \(-r+2\). Neither is \(-r+3\), required since \(R=4-r\).

Finally \(E=2\) requires \(\delta=0,\ e=-r\). Now \(A=r+1\ge3\),
and at \(R+1\) only \(M_{22}+M_{11}/2\) matters. The preferred
paths have zero and one switch pair respectively. All internal
states are lower. In (11) the \(22\) correction is zero. For
\(11\) it is the number of unit powers among the first and last
positions, since if there is only one position it is nonunit.
The coefficient divided by the sign (5) is therefore two minus
this number. It must be one, so exactly one endpoint is nonunit.
Take it first. The two extra units occur at positions \(1,i\)
with \(i=1\) allowed. Hence
\[
 \begin{split}
 X&=\Delta^{-1}b^{-1} L b^{-(i-1)} L b^{-(r-i)} L^{-1}\\
  &= b^{-1} L b^{-i} L^{-1} b^{-(r-i+1)} L^{-1}.
 \end{split}
\]
The initial cancellation again applies. This finishes the proof.
