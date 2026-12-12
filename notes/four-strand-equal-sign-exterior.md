# One exterior interval and one interior interval

**Theorem (paper proof with a short exact certificate).** Consider a knot
closure of \(g a^i c h a^k c\), with Jones polynomial one, in the
[notation of the interior proof](four-strand-equal-sign-interior.md#conventions-and-reflection).
Assume \(q,Q\ge3\) and
\[
                        \operatorname{span}(G_gG_h)\ge18 .
\]
If one interval of \(D\) contains 2 strictly and the other **misses**
2, the knot is trivial. The span is the largest exponent minus the
smallest. We allow all central powers and all outside powers.

We use (2), (4), (5) of the [two-crossing calculation](four-strand-equal-sign.md)
and (11), (12) of the interior proof, including their reflected forms.
Use \(V,J\) for the counts of \(a,B\) in the alternating part of
\(g\), \(N=V+J\), and \(V',J',M\) for the second piece. Use \(k_g\)
for the number of positive runs, \(I_g,L_g\) for the first and last
negative lengths, and \(z_g\) for the number of these two lengths
equal to one. For a pure power \(B^q\), set \(I_g=L_g=q\).
All these conventions refer to the current choice of coordinates.

## A bound on the missed distance

Reflect and cycle if necessary to put
\(u_g=2-t,\ t\ge1,\ l_h<2<u_h=v\).
The right side of (2) is zero or has span at most twelve and is
anti-reciprocal about \((w+1)/2\). Hence the two leading terms
on the left must cancel, and the next two coefficients match as
well. In particular
\[
 \epsilon=1,\quad 2+v+l_g+l_h=w+1,\quad i+k=t-3,\quad
 e_h=N+w+t-3,\quad v\ge5 .
\]
Indeed \(2(v+2)=N+t+M+w+1\), and \(v\ge12\) in reflected rows.

Set \(b_g=\tau_g-N-1\), and similarly \(b_h=\tau_h-M-1\).
For a mixed piece the positive shear expansion gives
\[
 b_g\ge(V-1)(J-1),\qquad
 q\ge 2N-3+(V-1)(J-3)+[k_g\ge2](V-1)(J-2).
\]
See the [shear estimates](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial)
and the two-run contribution in the [interior proof](four-strand-equal-sign-interior.md#the-power-has-center-exponent-one-in-some-description).
For \(t\ge2\), we have \(e_h\ge N-6\). A mixed second piece
satisfies \(\psi_h\le1-2/(Q+s)\) by \(|e_h-4|\le M-2\).
A pure second piece has
\(\psi_h=1+(-2+s(3-e_h))/(Q+s)\).
For \(s=-1\) this gives \(\psi_h\le2-2/(Q-1)\) since \(e_h\le M+2\).
For \(s=1\) the same bound follows from \(e_h=2v-Q,\ v\ge5\)
(and \(Q\ge5\)).

For \(t\ge3\), (12) and
\[
               t-\psi_g=\frac{(t-1)(q-1)+b_g}{q+1}
\]
now imply
\[
            (t-3)(q-1)+b_g-4\le\frac{8-2(q+1)}{Q-1}.
\]
A mixed first piece has even central exponent \(m\le-2\), so
\(V\ge8-t\). At \(t=3\) we have \(b_g\ge4,\ q\ge7\), at
\(t=4,5,6\) the left side is positive by \(q\ge V+2\), and for
\(t\ge7\) use \(q\ge3\). A pure first piece requires \(t\ge8\)
and has \(b_g=1-q\), again impossible.

## Two leading equations for distances one and two

Write \(X=1/y,\ P=1-X+X^2,\ R=1+X^2\), with the series \(H,E,C,T\)
of the [coefficient calculation](four-strand-equal-sign.md#the-four-coefficients).
We have
\[
 E_g(E_h+sX^{2-l_h})\equiv (1+X^t H_g)H_h\pmod{X^3}.                \tag{18}
\]
This is (2) since \(2-l_g\ge4,\ v-2\ge3\). Scaling (5) by
\(s X^{v+3}\) and using (18) gives
\[
\begin{split}
 &P^2(1+X)(X^{t-2-i} C_g T_h+X^{t-2-k} T_g C_h)\\
 &\qquad\equiv R\big(H_h+X^{t-1} R H_gH_h-sP X^{1-l_h}E_g\big)
                         \pmod{X^2}.                                  \tag{19}
\end{split}
\]
Before substitution the bracket is
\(P X^{-1} E_g E_h +X^t H_g H_h-X^{-1}(1-X)^2H_h\)
up to terms of order at least two. The scaled \(K\) has order at
least two in both descriptions.

With \(i+k=t-3\), the left side of (19) has no leading cancellation.
At \(t=1\) its powers must both start at zero. At \(t=2\) one starts
at zero and one at one. Thus \(l_h\ne1\) in both cases by the constant
term, and by reversal we can take
\[
    (t,i,k)=(1,-1,-1)\quad\text{or}\quad (2,0,-1).
\]
The linear term of (18) gives \(k_g+z_h=1+[t=1]\).
The linear term of (19), using
\([X]C_g=[X]H_g+[L_g=1]\) and its reversal, gives
\[
 \begin{array}{c|c}
 t=1&1=-s[l_h=0]\\
 t=2& k_g-[I_g=1]+[I_h=1]=-s[l_h=0].
 \end{array}                                                         \tag{20}
\]

## Distance two

Suppose first \(g\) is mixed. Then \(V\ge6\) is divisible by six,
\(b_g\ge5\) and \(2-\psi_g\ge1+3/(q+1)\).
This forces \(h\) pure with \(s=-1\) by (12). Indeed a mixed \(h\)
has \(\psi_h\le1-2/(Q+s)\), and a pure \(h\) with \(s=1\) has
\(\psi_h\le1\) since \(e_h\ge2\). Here \(Q\ge5\), and
\(8/(Q-1)\le2\). Consequently \(k_g=1\). Write \(W=B^I a^V B^L\).
The quadratic term of (18) gives
\([I\ge2]+[L\ge2]=[l_h=0]\), using (9) of the exchange proof and
\([X^2]H_h=[X^2]E_h=1\).
Both lengths one would make \(q=V+2\) even. Thus by (20)
\(l_h=0,\ I\ge2,\ L=1\).

In (11) the left side is \((2x-1)(1+2z)\), with
\(x<1/2+1/Q,\ z<1+1/Q\). Hence
\[
       (1-2/Q)^2-2/(qQ)<(2/Q)(3+2/Q).
\]
This gives \(Q<11\), so \(Q=v=9\) since \(3\mid Q\) and \(Q\) is odd.
Now \(N=10-w=V+I+1\). The possibilities for \((V,I)\) are
\((6,2),(6,4),(6,6),(6,8),(12,2)\).
Using \(a=V+1,\ d=IV+1,\ q=d+I\), only the first satisfies
\((q+4+N-a-d)(Q-1)=4(q+1)-\delta\) from (12).
For that pair the left side minus the right side of (11) times
\((qQ)^2\) is \(-6480\).

### The power families

Otherwise \(g=B^q\). Set \(F=Q-D,\ H=A-B,\ T=A-F-2s\) using
the unsigned entries of \(h\). We have \(AF+1=HQ\) and
\(1\le H\le\min(A,F)\). Substituting \(e_h=q+w-1,\ \psi_g=2\)
in (12) and expanding (11) gives
\[
       T=s\left(3-w-q-\frac{\delta}{q+1}\right),\qquad
                       (q+2)T=2qH-\sigma s .
\]
Hence \(q+1\mid8\) if \(\delta\ne0\), and otherwise
\(q\mid 2(3-w)+\sigma\), nonzero of absolute value at most 33.

For each choice take each residue \(A\bmod H\) for which
\(H\mid A(A-T-2s)+1\). Start at the smallest \(A\) with
\(A,F\ge H\). Recover the alternating word \(W_0\) from the column
\((A,Q)^t\), and the central exponent \(m'\) from \(e_h\), checking
its sign. We may do this even when the initial \(Q\) is even.
Increasing both \(A,F\) by \(nH\) gives exactly
\[
                        h=Z^{m'} B^n W_0 b a^n B .
\]
Indeed the operation \(h\mapsto B h b a B\) preserves the exponent
sum, acts as this shift by \(H\) at one and leaves \(H\) unchanged.
The matrix and exponent sum determine the braid by the integral
lifting argument. The [certificate](../scripts/four-strand-equal-sign-exterior.py)
gives the complete table after integrality and sign checks.
\[
 \begin{array}{c|r|r|r|r|r}
 q&w&H&A&F&m'\\\hline
 31&19&25&78&33&9\\
 31&19&25&92&47&9\\
 7&13&11&29&14&3\\
 7&13&11&30&15&3\\
 3&-1&1&4&1&0\\
 3&1&1&1&2&1
 \end{array}
\]
In each of the first four rows the original four-strand trace defect
at \(n=0,1,2\) is the same nonzero Laurent polynomial within the row.
This excludes every \(n\) by [interpolation](four-strand-equal-sign-interior.md#six-families-disappear-by-interpolation),
since the parameter occurs once with each sign. The fifth row
has zero central exponents and is covered by the
[alternating case](four-strand-equal-sign-alternating.md).
The sixth is \(B^3 c Z B^{n+2} a^n B a^{-1} c\).
Moving \(Z\) next to the last \(B\) and using \(ZB=a^2 b a^2\)
gives \(B^3 c B^{n+2} a^{n+2} b a c\).
Now \(a^{n+2} b a=b a b^{n+2}\) leaves only one occurrence of
the first generator. Destabilization and
[three-strand detection](three-strand-automatic-detection.md)
finish this case.

## Distance one

By (20), \(s=-1,\ l_h=0\). Thus \(J'\) is an odd multiple of
three, \(M=v=N+w-2\ge5\), and \(N+M\ge17\).
Here \(V=1,7,13,\ldots\), so \(g\) is mixed.
Set \(u=b_g/(q+1)\). Equation (12) reads
\[
           \psi_h=u-\frac{\delta}{(q+1)(Q-1)},\qquad
           (1-u)(Q-1)=4+b_h-\frac{\delta}{q+1}.                      \tag{21}
\]

### A pure second piece is impossible

Suppose \(h=Z^{m'}B^Q\). Then \(k_g=2\), so \(V\ge7,\ J\ge3\),
and \(Q=M\ge9\). As \(b_h=1-Q\), (21) gives
\(u\ge 3/2-1/(q+1)\).
Both end lengths of \(g\) must be one, since otherwise
\(\tau_g<3q/2\) by the shear ratios. Write
\(W=B a^{v_1}B^j a^{v_2}B\), and set \(F=q-a,\ L=q-d\).
Multiplication gives
\[
             F+L=2+j(V+2),\qquad FL=1+jq.
\]
Thus (21) and (11) read
\[
 \begin{split}
   (Q-1)(N+3+F+L)&=4(q+1)-\delta,\\
   (Q+2)(F+L)&=4q-2Q+4+2Qj-\sigma .
 \end{split}
\]
Eliminating \(q\) and using \(N=V+j+2\) requires
\[
         (Q-1)(V+3j+3)-3jV-4j-17\le0.
\]
By \(Q\ge V+j-5\) the left side is at least
\(V^2+jV+3j^2-3V-19j-35\), positive for \(V\ge13\), and for
\(V=7,\ j\ge5\). For \(V=7,\ j\le4\) use \(Q\ge9\) directly.

### A bound forcing short run lists

Suppose now \(h\) mixed. We have \(Q\ge2M-3\ge7\), since \(J'\ge3\).
From the definitions and (21),
\[
       x+z=1+\frac{N+1+u}{q}
                +\frac{M-4+u+\delta/(q+1)}{Q}.
\]
This is greater than one, using \(Q>q\) if \(M=5\) and \(q<7\)
or just \(M\ge5,\ Q\ge7,\ u\ge0,\ \delta/(q+1)\ge-2\)
(the last numerator is negative only for \(q<7,\ M=5\)).
Thus the two factors \((2x-1),(2z-1)\) of (11) are positive.
Their arithmetic mean gives
\(x+z\ge2+2/q-2/Q-1/(qQ)\).
Indeed the square root on the right of (11) differs from
\(1+2/q-2/Q\ge5/7\) by less than \(2/(qQ)\), and \(qQ(x+z)\)
is integral. Substitution gives the useful inequality
\[
     (q-2N)Q+(Q-2M+2)q
       \le 2+\frac{2\delta q}{q+1}-2(q+Q)(1-u).                       \tag{22}
\]

We claim \(q<2N+3\). Otherwise the left side is at least
\(3Q-2N-3\ge4M-26\), since \(M\ge N-7\).
For \(\delta\le0\) the right side is strictly below \(-6\)
by (21). For \(\delta>0\) it is below 18 and
\(M\ge N+3\). In this last case \(N\ge10\) if \(V\ge7,\ J\ge3\).
For \(V=1\) use instead
\(u=0\), making the right side less than \(-6\) as
\(q+Q\ge N+M\ge17\). If \(J=2\) one has \(q=N\).
This proves the claim. In particular \(k_g\ne2\) by the two-run
bound, so \(k_g=z_h=1\).

Write the end lengths of \(h\) as \(1,L\) in either order,
where \(L\ge2\), and let \(\ell\) be the length of the positive
run next to that single \(B\). The quadratic term of (18) gives
\[
                  [V\ge2]=1+[\ell=1]-[L=2].                           \tag{23}
\]
Indeed \([X^2]E_g=[X]H_g+[V\ge2]\), and
\([X^2](H_h-E_h)=[\ell=1]-[L=2]\).
For the latter use (10) of the
[exchange proof](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial)
with the single \(B\) first. Then \(C-U\) starts with
\(X^{1+\ell}\), and \(P_{22}/X\) starts with \(X^L\).

### Excluding seven or more positive letters in the first piece

For \(V\ge7\), the bound \(q<2N+3\) forces \(J=2,3\).
When \(J=2\), \(a=d=q-1,\ q=N\ge9\). Orient \(h\) with the
single \(B\) first, so \(A/Q>1/2\). Equation (11) implies
\[
       (1-2/q+2D/Q)(2-2/q)<(1+2/q)^2 .
\]
This fails for \(q\ge11\). At \(q=9\) it requires \(D/Q<1/32\),
whereas \(D/Q>1/(L+1)\) and \(L+1\le M\le26\).

For \(J=3\) we have
\(q=2N-3=2V+3\ge17,\ u=(V-1)/(V+2)\ge2/3\).
Set \(c_h=Q-2M+3\ge0\). Equation (22) gives
\[
             c_h(q-3)\le q+6M-9+18
                   \le 4q+120 .
\]
Here \(M\le N+17\) and \(u<1\) by (21).
For two or more positive runs in \(h\), we have \(J'\ge9\)
since \(z_h=1\), hence
\(c_h\ge(V'-1)(2J'-5)\ge13\).
This contradicts the displayed bound for \(q\ge19\).
At \(q=17\), \(c_h\le13\), so equality in the shear estimate
would require \(V'=2,\ J'=9,\ M=11\). Now the first inequality
gives \(14 c_h\le92\), again impossible.

Consequently \(h\) has just one positive run. Then
\[
           Q-1=(V'+1)L,\qquad
           \psi_h=\frac{2L-4}{(V'+1)L}.
\]
If \(V'=1\), (23) requires \(L=2\), contrary to (21).
For \(V'\ge2\), (21) would give
\((2/3)(V'+1)L\le 2L-4+8/(q+1)\), also impossible.

### The remaining family destabilizes

We have \(V=1,\ u=0\). By (23), \(L=2,\ \ell\ge2\).
Set \(c_g=q-2N+3=(I_g-1)(L_g-1)\ge0\), and use \(c_h\) as above.
Now (22) becomes
\[
       (c_g-1)Q+(c_h+1)q\le 2+2\delta q/(q+1).
\]
Also \(q+1\mid\delta\) from (21).
If \(h\) has two or more positive runs, \(J'\ge9,\ V'\ge3\),
so \(c_h\ge26\). Substituting \(Q=2M-3+c_h\) and \(q\ge2N-3\)
would require
\(c_h(q-1)\le2w-2+2\delta q/(q+1)\le52\).
For \(q>3\) this fails, and at \(q=3\) the right side is at most 48.
Hence \(h\) is \(Z B a^{v'} B^2\) up to reversal.
Here \(\psi_h=0\), giving \(\delta=0\) and then \(c_g=0\).

Reverse both if necessary to put \(g=B a B^r\).
Then \(q=2r+1,\ Q=2v'+3,\ Q-q=2w-4\).
With \(h\) as displayed, (11) becomes \(Q-q=2\sigma\).
Indeed the two factors are \(1+\Delta,1+4\Delta\)
for \(\Delta=1/q-1/Q\).
Reversing just \(h\) gives \(Q-q-(q-3)(Q-3)=2\sigma\).
For \(q\ge5,\ Q\ge7\) its left side is at most \(1-Q\).
At \(q=3\) we may reverse both since \(g\) is symmetric.
Thus \(w=1,3\), in the original coordinates and with the displayed
orientation.

Write \(A=a^{-1},\ C=c^{-1}\) in braid words. Using \(Z B=a^2 b a^2\),
\(a b a^n=b^n a b\), and \(a B A=B A b\) gives
\[
 \begin{split}
    g A c h A c &=g a c b a^{v'+2} B^2 A c
                   = g c b^{v'+1} A b c\\
        &\sim c b^{v'+1} A b c B a B^r
                   = B c^{v'+1} b^2 a B c B^r .
 \end{split}
\]
The last step uses \(b c B=C b c,\ c b^{v'+1} C=B c^{v'+1} b\)
and \(A b a=b a B\). The single first generator again allows
destabilization. This proves the theorem.

The only finite family calculation is reproduced by
`python3 scripts/four-strand-equal-sign-exterior.py`.
