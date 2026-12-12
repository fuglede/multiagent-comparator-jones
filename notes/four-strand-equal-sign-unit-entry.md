# Equal signs with a unit lower left entry

**Theorem (paper proof with a residue certificate).** Let \(a,b,c\)
be the standard positive generators, \(B=b^{-1}, Z=(ab)^3\).
Suppose the closure of \(g c h c\), with \(g,h\in\langle a,b\rangle\),
is a knot with Jones polynomial one. If either three-braid has lower
left entry \(1\) or \(-1\) at \(y=1\), the knot is trivial.

Use the [equal-sign equations](four-strand-equal-sign.md) (1), (2)
and (5). Move the piece with a unit entry to the first position and
absorb its outside powers in its neighbor. As in the
[exchange proof](four-strand-exchange.md#when-one-absolute-value-is-one)
we can write
\[
            g=Z^m B,\quad D_g=(-1)^m y^{3m-1},\quad
            G_g=D_g+y^2,\quad e_g=6m-1.
\]
If \(m=1\) we are done. Indeed \(Z B=a^2 b a^2\), so commuting
\(a\) through \(c\) and cycling puts \(c b c\) together.
Replace it by \(b c b\) and destabilize to three strands.
Use [three-strand detection](three-strand-automatic-detection.md).

Retain \(w,\sigma=(-1)^{(w+1)/2},\delta=\Xi'(1)\) as in the
[reflection calculation](four-strand-equal-sign-interior.md#conventions-and-reflection).
Originally \(w=\pm1,\pm3,\pm5\), with \(\delta=8,-8\) at \(5,-3\)
respectively and zero otherwise. The reflection
\(x^\dagger=aZ\,\operatorname{mirror}(x)\,a\) changes \(w,\delta\)
to \(14-w,-\delta\). It preserves the necessary equations with
the reflected right sides and makes no topological assertion.
For the first piece \(g^\dagger=a^{-1} Z^{2-m}B a^{-1}\), since
\(b=Za^{-2} B a^{-2}\). Thus on normalizing the first piece the
reflection replaces \(m\) by \(2-m\) and \(h\) by
\[
                      h^*=Za^{-3}\operatorname{mirror}(h)a^{-3}.       \tag{18}
\]
Indeed the two separating powers first change from 0 to \(-3\) and
then each absorbs an additional \(-1\). This substitution is involutive.

## A trace and a matrix entry fix the residues

Take \(m=0\) or \(m=2\), using (18) for \(m=2\) so that in the chosen
description \(g=B\). Write
\[
          M_h(1)=\begin{pmatrix}a&b\\q&d\end{pmatrix},\qquad T=a+d
\]
using matrix entries in the formulas. Here \(h\) includes all outside
powers and has writhe \(w-1\). Then
\[
                     T=4-w-\delta/2,\qquad
                     2b=6-3T-\sigma.                                  \tag{19}
\]
In fact \(G_g(1)=2,\ G_g'(1)=1\) and
\(2G_h'(1)=wq-T+4\). Differentiating (2) gives the first equation.
Dividing (1) by \(p(1-y)\) and taking the limit at one gives
\(-(T-2)-2(T+b-2)=\sigma\). These identities also hold after (18).
For instance before reflection at \(m=2\) the trace equation is
\(T=10-w-6q-\delta/2\), and (18) sends \(T,b,q\) to
\(-T-6q,b+3T+9q,q\).

All twelve choices of effective writhe give \(b\ne0\).
The top left entry must satisfy
\(a(T-a)\equiv1\bmod |b|\). One representative per allowed residue
suffices. Conjugation by \(B^n\) changes \(a\) to \(a-nb\), preserving
\(b,T\). These three entries determine the whole matrix, and the
matrix together with writhe determines the braid by the projective
quotient. The [certificate](../scripts/four-strand-equal-sign-unit-entry.py)
verifies a complete set of twelve representatives over the twelve
writhes by these tests.

For each representative \(h_0\), test \(h=B^n h_0 b^n\) at
\(n=-1,0,1\), undoing (18) when \(w>5\). The trace difference is
constant in \(n\) by [three-point interpolation](four-strand-equal-sign-interior.md#six-families-disappear-by-interpolation),
since in each row the three exact Laurent polynomials coincide.
It vanishes only at the four original representatives
\[
              B a^2 B^2 a B a^{-1},\quad
              B a B a B a B a^{-1},\quad
              B a^3 B a^{-1},\quad
              Z B^3 a^{-1}.
\]
In particular no reflected row survives.

For these four rows, cycle to the closure of \((c B c)h\) and close
position four first. The partial closure of \(c B c\) is a two-string
tangle on positions two and three, with a straight first strand.
A full twist \(b^2\) slides through the tangle by a full turn of
its ball. Thus cycling the conjugating powers around the closure
reduces \(n\) modulo two. For both \(n=0,-1\), free cancellation
and \(Z B=a^2 b a^2\) give words of length at most eleven, as checked
in the certificate. Apply [eleven-crossing detection](../Proofs/FourStrandElevenDetection.lean).

## Two unit entries and odd centers

If \(m\ne1\) is odd, \(G_g(1)=0\) and \(G_g'(1)=3-3m\).
Thus the derivative of (2) says \(6(1-m)G_h(1)=\delta\).
The factor \(6(1-m)\) has absolute value at least twelve, so
\(G_h(1)=0\), and the other piece also has a unit entry and odd
center. Hence it remains in the two-unit case to treat equal parities.
Write the second piece as \(Z^n B\), moving the outside powers to
the two slots \(a^i,a^k\). Put \(p_0=m+n,\ s=(-1)^m=(-1)^n\).
The same determinant and derivative evaluations as in (19) give
\[
 i+k=w-6p_0,\qquad (5+2i)(5+2k)=(1+4s)^2-2\sigma,\qquad
 \delta=(1+s)^2(3p_0+1-w).
\]
Taking \(i\le k\) by cycling, the divisors give just
\[
\begin{array}{c|r|r|rr}
 s&w&p_0&i&k\\\hline
 -1&-1&0&-2&1\\
 -1&1&2&-8&-3\\
 -1&1&0&-2&3\\
 -1&3&2&-6&-3\\
 1&-5&-2&-2&9\\
 1&-3&-2&-2&11\\
 1&1&0&-1&2
\end{array}
\]
Assume neither center is one. The product \(P=G_g G_h\ne0\) satisfies
\(P=y^{3p_0+2}\bar P\), as both factors are binomials of the same
sign type. Thus (2) has left side
\((1-y^{w-3p_0-1})P\). The zero right sides leave only
\(w=1,p_0=0\). At \(w=-5\) the left side vanishes and the right
does not. At \(w=-3\) the width of \(P\) is
\(|3m-3|+|3n-3|\ge12\), while the right side has width eight.

For \(w=1,p_0=0\) the product \(D_gD_h\) and the trace \(\tau\)
in (1) are independent of \(m\), since the centers cancel in the
three-strand product. Thus (1) fixes \(D_g+D_h\), hence
\(y^{3m}+y^{-3m}\) for the given parity. The certificate checks
that \(m=1\) in the odd row and \(m=0\) in the even row realize
the required trace. Only their negatives can give the same sum.
All resulting cases have a center one or zero, already settled.

## Distant even centers

It remains to consider \(|(M_h)_{21}(1)|=Q\ge3\), and even
\(m\le-2\) after (18). Put \(t=2-3m\ge8\). The first piece now has
\[
 e_g=3-2t,\quad c_g=y^{2-t},\quad D_g=y^{1-t},\quad
 G_g=y^{1-t}+y^2.
\]
Write \(h=Z^{m'}W'\) in the alternating representative with outside
powers moved into \(i,k\). Use \(l,u\) for the extremes of \(D_h\),
\(s=(-1)^{m'}\), and \(A,D,Q\) for the unsigned entries as in the
[interior argument](four-strand-equal-sign-interior.md).
Write \(M=u-l\ge3\) and let \(L,U\) be the extremes of \(G_gG_h\).
We first justify the matching
\[
                        U+L=w+1.                                      \tag{20}
\]
The right side of (2) has width at most twelve in either description.
If \(U-L>12\), the two terms must therefore match at the ends. Indeed
their outermost degrees otherwise span more than \(U-L\).

Suppose \(U-L\le12\). Since the width of \(G_g\) is \(t+1\), we have
\(t=8\) and \(G_h\) has width at most three. This forces \(M=3\).
To see it, width can decrease from \(M\) only if one endpoint is
two and its coefficient is \(-1\). If \(u=2\), the central exponent
is then odd and negative, so \(W'\) has at least five positive letters
and \(M\ge7\). The drop is at most two by (8)–(9) of the
[exchange detection proof](four-strand-exchange-detection.md).
Indeed a vanishing next coefficient requires a single positive run
between two single negative letters, in which case the second
coefficient is nonzero. Reflect for \(l=2\).
Consequently \(W'\) is \(B^3\) or \(BaB\), with center exponent one,
since the interval must contain two. The width is exactly twelve,
still forcing (20) except possibly at \(w=-5,19\).
In these two cases \(A=D\) is one or two and \(e_h=1+2A\).
Equation (11) gives
\[
          (9+2A+6i)(9+2A+6k)=55,\qquad i+k=w+10-2A .
\]
The factor sum \(78-8A+6w\) is none of \(\pm56,\pm16\).
So (20) holds and the product width is at least twelve.

If \(u\le2\) then \(U\le4\), so \(U-L\le12\) by (20). The two
width-twelve possibilities just found have \(u>2\). Thus \(u>2\)
and \(U=2+u\). We have \(U+2>\deg K\) in (5), using (20) with
width at least twelve and \(\deg K\le6\) in original coordinates,
\(\deg K\le11\) after reflection. Define \(l_0=\min\deg G_h\).
Equation (20) gives
\[
                         i+k=t-3+l_0-l .
\]
In (5) the degrees on the left are
\(U+3-t+i,\ U+3-t+k\), with coefficients of sign \(s\) at their
respective tops. They cannot cancel. The first term on the right
has degree \(U+2+l_0-l\) with coefficient \(s\). The term containing
\(-y d^2D_h\) in the bracket has degree \(U+2\) with coefficient
\(-s\). All others have lower degree than \(U+2\).

* If \(l>2\), the latter term alone leads, with the wrong sign.
* If \(l<2\), then \(l_0=l\). The leading terms cancel, so
  \(\max(i,k)\le t-2\), hence \(\min(i,k)\ge-1\).
  The factors in (11) are \(3+2k+2D/Q,\ 3+2i+2A/Q\). Both are
  greater than one and their sum exceeds \(2t\). Their product
  therefore exceeds \(2t-1\ge15\), while the right side is at most
  \((3+2/3)^2+2/3<15\).
* Let \(l=2\). The sign \(s=1\) gives lowest coefficient two for
  \(G_h\) and violates leading coefficient matching in (2).
  So \(s=-1,\ l_0=2+b\) with \(b\ge1\). Here matching coefficients
  is valid since the product width exceeds twelve by the width-three
  test above. The highest degree in (5) fixes
  \(\{i,k\}=\{t+b-1,-2\}\). Orient by reversal to take \(k=-2\).
  The first factor in (11) is \(-1+2D/Q\). It must be positive,
  so \(D>Q/2\), ruling out a pure power and requiring a final
  single \(B\). The bottom coefficient of \(G_h\) must have absolute
  value one. By the low-end formula of the exchange proof it follows
  that \(b=1\) and there is exactly one positive run.

In this last case let \(V,J\) be its positive and negative lengths.
Since \(J=3m'-2\ge2\) with odd \(m'\), we have \(J\ge7\).
The derivative equation (12), with \(\psi_g=t\), now gives
\[
                (V-1)(J-1)=\delta/2.
\]
Indeed \(\psi_h=(Q-A-D+M)/(Q-1)\) since \(e_h=M+4\), and
\(A+D=2+VJ\). Consequently \(V=1,\ \delta=0\).
Thus \(W'=B^{J-1}aB,\ A=2,\ D=J,\ Q=2J-1\). The writhe gives
\(M=w+t-7\) and \(Q=2w+2t-17\). Equation (11) becomes
\[
            2t+15-2\sigma=9Q,\qquad 16t=168-2\sigma-18w .
\]
None of \(w=-5,-1,1,3,11,13,15,19\) gives \(t\ge8\) with
\(t\equiv2\bmod 6\). This finishes the proof.

The finite checks run with
`python3 scripts/four-strand-equal-sign-unit-entry.py`.
