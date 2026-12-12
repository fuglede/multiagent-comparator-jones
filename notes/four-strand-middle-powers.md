# Arbitrary powers in two middle runs

**Theorem (paper proof with a small integer certificate).** Let \(a,b,c\)
be the standard four-strand generators. If
\[
                         a^p c^u b^m a^r c^v b^n
\]
closes to a knot with unit Jones polynomial, it closes to the unknot.
All six exponents are arbitrary integers.

This applies when, cyclically, the middle generator occurs in at
most two runs, since the two outer generators commute. The argument
extends [two middle crossings](four-strand-middle-twice.md) by
factoring the second term of the trace at \(t=-1\). Together the
first two terms force a unit crossing or a pair of canceling full
twists, once the case \(|m|=|n|=1\) is set aside.

The topological conclusion also follows from the earlier
[tangle-chain proof](jones-four-run-reduction.md#constructing-the-chain)
by the two occupied slots case, after splitting when necessary.
The trace proof here gives a separate arithmetic classification
and a Lean derivation of the two integer constraints.

## Two equations at the integral point

Mirror to positive writhe \(w=1,3,5\) by the
[writhe bound](four-strand-unitary-obstruction.md). Set
\[
 P=p+r,\quad Q=u+v,\quad S=P+Q,\quad M=m+n,\quad w=M+S,\qquad
 \sigma=(-1)^{(w+1)/2} .
\]
Then unit Jones requires
\[
\begin{aligned}
           mn(prQ+uvP)-MPQ &=-\sigma ,                                \tag{5}\\
            mn(1+pr)(1+uv)&=MS+PQ+mn-w\sigma .                        \tag{6}
\end{aligned}
\]
To see this use (1) of the [two-crossing calculation](four-strand-middle-twice.md#a-symmetric-trace-calculation).
Put \(y=-t=\exp(x),\ z_j=y^j-1,\ L=2-y-y^{-1}\).
In each block an arbitrary power acts by \(I+z_j P_i\) since
\(P_i^2=P_i\), so the formula still applies with \(D=z_m,D'=z_n\).
Clearing denominators gives
\[
      L^2 T=L(L+z_m+z_n)U+z_m z_n N,\qquad
              T=(1-y)(-y)^{-(w+1)/2}.
\]
Write \(E_i\) for the elementary symmetric polynomials in
\(z_p,z_r,z_u,z_v\) and \(e_i\) for those in \(p,r,u,v\).
On expanding the symmetric expression for \(N\) one gets
\[
           U=(L+z_P)(L+z_Q),\qquad
           N=L^3+L^2 E_1+L E_2+E_3+E_4 .
\]
Therefore
\[
\begin{aligned}
  L^2 T&=-\sigma x^5+\tfrac12 w\sigma x^6+O(x^7),\\
  U&=PQ x^2+(S PQ/2-S)x^3+O(x^4),\\
  N&=e_3 x^3+(S e_3/2-e_4-e_2)x^4+O(x^5).
\end{aligned}
\]
Here the quartic term of \(E_3\) is \((S e_3-4e_4)/2\).
Degree five gives (5) since \(e_3=prQ+uvP\).
Subtract \(w/2\) times the degree-five equation from degree six.
This gives \(w\sigma=MS+(mn+1)PQ-mn(e_4+e_2)\).
Use \(e_2=PQ+pr+uv\) to obtain (6).

### The exchange cubic reappears

Multiply (6) by \(M\), then eliminate \(MPQ\) with (5). This gives
\[
  mn\big(prQ+uvP-M(pr+uv+pruv)\big)
               = M^3-wM^2+w\sigma M-\sigma .
\]
Thus the product of the middle powers divides the same
[cubic](four-strand-exchange.md) that occurs for a pair of three-braid
pieces in an exchange presentation. In particular at \(w=1\)
the polynomial factors as \((M-1)^2(M+1)\).

The [Lean module](../Proofs/FourStrandMiddlePowers.lean) proves
the trace factorization after removing a common factor of \(-(1+t)\)
by polynomial expansion. It uses no division by a loop value.
In the namespace `Jones.TL₄.MiddlePowers`, `unitJones_equations`
derives (5) and (6) from the knot and coefficient hypotheses by
evaluating in two square-zero variables, and `unitJones_dvd` proves
the cubic divisibility above. The sign named `Exchange.epsilon`
in Lean is \(-\sigma\). These identities hold at arbitrary writhe.
The classification and the topological reductions below are paper
arguments.

## A bound with two unit exceptions

If \(mn=0\), (5) already forces \(|M|=1\), yielding the
one-middle-crossing case after cycling and combining powers.
Assume henceforth \(|mn|\ge2\), since the remaining case is the
[two-crossing theorem](four-strand-middle-twice.md).
If \(P Q=0\), (5) is impossible. If \(p=0\), then \(P=r\)
divides the left side of (5), so \(|r|=1\) and we can destabilize
the first strand. The other zero outer exponents are similar.
Thus we may assume all of \(m,n,P,Q,p,r,u,v\) nonzero. We use
\[
           |1+pr|\ge |P|,\qquad |1+uv|\ge |Q| ,
\]
since \((1+pr)^2-P^2=(p^2-1)(r^2-1)\) and likewise on the other side.

Order \(|m|,|n|,|P|,|Q|\) as \(A\le B\le C\le D\).
Write \(c_0=w^2-2w\sigma\), which is 3 or 35.
The right side of (6) is the second elementary symmetric function
of the four signed numbers minus \(w\sigma\), hence equals
\[
                    R=(c_0-A^2-B^2-C^2-D^2)/2 .                       \tag{7}
\]
Suppose \(D>19\). Then \(R<0\), and \(-R\ge ABCD\).
Since \(D-C\le A+B+5\), this gives
\[
          2(AB-1)CD\le A^2+B^2+(A+B+5)^2-c_0 .
\]
If \(B\ge3\), the left side is at least \(40(B-1)B\), larger
than \(2B^2+(2B+5)^2\). For \(B=2\), the cases \(A=1,2\)
require respectively \(80\le69\) or \(240\le89\).
Consequently \(A=B=1,\ C\ge D-7\ge13\), with the two large
numbers of opposite signs.

Let \(s,t\) be the two small signed numbers. Then
\[
            -R=CD+\kappa,\qquad
            \kappa=(2+(w-s-t)^2-c_0)/2 .
\]
At least one large number is a middle power, since \(|mn|\ge2\).
It divides \(\kappa\) by (6). But \(|\kappa|\le12\) by
\(s+t=0,\pm2\) and the three values of \(w\).
Thus \(\kappa=0\) and both outer inequalities are equalities.

* If \(P,Q\) are the small numbers, \(pr=uv=-2\) since neither
  product vanishes. Equation (5) now says
  \(-2mn(P+Q)-(m+n)PQ=-\sigma\).
  The large magnitudes force \(P+Q=0\), so \(m+n=w=-\sigma=1\).
  The unordered pairs of exponents are \(\{2,-1\},\{-2,1\}\)
  in some order.
* Otherwise take \(n,P\) small by cycling and swapping ends.
  Again \(pr=-2\), and (6) gives \(1+uv=-nQ\) because
  \(mQ<0,\ R=mQ\). If \(P=n\), the left side of (5) becomes
  \(-4mnQ-m-Q\), impossible for \(|m|,|Q|\ge13\).
  Thus \(P=-n\), and one of \(p,r\) equals \(n\).

## The small integers

When \(D\le19\), the [certificate](../scripts/four-strand-middle-powers.py)
uses only (5)–(6). Take \(2\le |m|\le19,\ 1\le |n|\le|m|\)
and \(P\le Q,\ Q=w-m-n-P\), with \(P,Q\) nonzero of absolute
value at most 19. For each of the three writhes require
\(|R|\ge |mnPQ|\) and take all signed divisors \(U\) of
\(R/(mn)\) when integral. Set \(V=R/(mnU)\).
Equation (5) now has \(pr=U-1,\ uv=V-1\).
To recover the pairs use the integer roots of
\[
                     X^2-PX+U-1,\qquad X^2-QX+V-1 .
\]
Keeping both roots nonzero yields exactly 86 rows, counting the
roots of each quadratic as an unordered pair. This ordering of the
roots is only for the two arithmetic equations. Both reductions
below work in either order. The check gives

* 69 rows with \(|n|=1\) and an outer exponent equal to \(n\),
* 17 rows with \(w=m+n=1,\ \{p,r\}=\{-2,1\},\ \{u,v\}=\{2,-1\}\).

This step uses no search over braid words. Run
`python3 scripts/four-strand-middle-powers.py` to reproduce it.

## Removing the last cases

For a middle power and an outer power of the same unit sign,
mirror, cycle, reverse or swap ends to arrange \(n=u=1\).
With \(B=b^{-1}, C=c^{-1}\) use
\[
       b^m a^r c^v b=(b^m a^r b)(B c^v b)= b^m a^r b c b^v C .
\]
The \(C\) cancels \(c^u\) cyclically through \(a^p\). Destabilize
and use [three-strand detection](three-strand-automatic-detection.md).

For the other family we give the tangle isotopy in detail. Let
\(V(j)\) be the vertical two-strand braid box of power \(j\),
and \(H(j)\) its quarter turn in the plane. Let \(+\) join boxes
side by side, identifying the two right ports of the first with
the two left ports of the second. Then
\[
              V(2)+V(-1)=V(-1)+V(2)=V(-2) .                           \tag{8}
\]
For a verification, let \(v_0\) add a positive vertical crossing
at the bottom, \(h_0\) its quarter turn at the right. They satisfy
the braid relation at the three adjacent ports.
Set \(0=H(0)\), the two horizontal straight arcs.
Then \(v_0(0)=0\) by a curl, and \(h_0^{-1}(0)=V(1)\),
\(h_0(0)=V(-1)\). Hence
\[
    h_0 V(2)= h_0 v_0 h_0^{-1}(0)
             =v_0^{-1} h_0 v_0(0)=V(-2) .
\]
This proves one order of (8), and a half turn in the plane gives
the other. Mirroring handles the pair \(-2,1\).

To locate these boxes, draw the closed braid on an annulus with
the two outer blocks at opposite angular positions. Take a disk
on the inside containing the two \(a\)-boxes and the intervening
first strand. The two portions of that strand join the first ports
of the boxes around the two sides of the disk. In a rectangle
these are precisely the two horizontal joining arcs of
\(V(p)+V(r)\), since the second box is turned through a half turn.
The two free ports on one edge go to the \(b^m\) box, those on the
other edge to the \(b^n\) box. The exterior disk on the sphere gives
the same construction on \(V(u),V(v)\) using the fourth strand.
Both disks are viewed by orientation-preserving changes of coordinates.
Consequently the diagram is a cyclic stack of four two-string
tangles, in order
\[
              V(p)+V(r),\qquad H(m),\qquad V(u)+V(v),\qquad H(n).
\]
Here the middle boxes are quarter turned because the ports on
each **side** meet one disk. Closing the stack joins the two
top ports to the corresponding bottom ports outside it.

By (8) the first and third tangles become opposite vertical full
twists. A vertical full twist can slide through any two-string
tangle by turning its ball through a full turn around the vertical
axis, fixing the external ends. Cancel the two twists. Stacking the
remaining horizontal boxes gives \(H(m+n)=H(1)\). Its closure is
the unknot. This proves the theorem.
