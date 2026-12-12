# Equal-sign four-braid detection without central powers

Use \(a,b,c\) in order, and \(B=b^{-1}\).
We extend the [equal-sign obstruction](four-strand-equal-sign.md)
to arbitrary positive run lengths when both three-braid representatives
have zero central exponent. In this case the two pieces separately
use the alternating signs \(a,B\). The whole braid may include either
sign of the first generator.

**Theorem (paper proof with a short integer certificate).** Let \(g,h\)
be words in \(a,B\) beginning and ending with \(B\), each with at least
two occurrences of \(B\). For all integers \(i,k\), if
\[
                          g a^i c h a^k c
\]
closes to a knot with Jones polynomial one, the knot is trivial. More
precisely, up to cyclic permutation and reading the whole word backwards,
the only possibilities are
\[
                    B^3 c\, B^n a^{n+2} B\, a^{-1} c,\quad n\ge1 .
\]
The case with both last letters negative follows by mirroring all signs.
Outside powers of \(a\) before and after each piece are allowed by
commutativity with \(c\) and cyclic permutation.

## Two equations at the integral point

Use \(w\) for total writhe, and write \(g,h\) with \(u,v\) positive
letters and \(m,n\) negative letters respectively. Thus
\[
          e_g=u-m,\quad e_h=v-n,\quad w=e_g+e_h+i+k+2 .
\]
Assume the knot and Jones hypotheses, so \(w\in\{-5,-3,-1,1,3,5\}\).
At \(y=1\) write
\[
       M_g=\begin{pmatrix}a&b\\ q&d\end{pmatrix},\qquad
       M_h=\begin{pmatrix}A&B\\ Q&D\end{pmatrix}
\]
using lower and upper case for matrix entries in the calculations.
Both lower left entries are positive and odd, hence at least three,
as in the [exchange argument](four-strand-exchange.md#the-two-tangles).
Put
\[
  x_0=\frac aq+\frac DQ,\quad z_0=\frac dq+\frac AQ,\quad
  s=\frac1q+\frac1Q,\quad \sigma=(-1)^{(w+1)/2},\qquad
  \delta_w=\begin{cases}-8&w=-3,\\8&w=5,\\0&\text{otherwise}.\end{cases}
\]
We will use
\[
 \boxed{(1+2x_0+2k)(1+2z_0+2i)=(1+2s)^2-\frac{2\sigma}{qQ}}             \tag{9}
\]
and
\[
 \boxed{\frac{q+4-a-d-e_g}{q+1}+\frac{Q+4-A-D-e_h}{Q+1}
              = i+k+3+\frac{\delta_w}{(q+1)(Q+1)}.}                    \tag{10}
\]

Here is the derivation. Equation numbers (1)–(8) refer to the
[equal-sign note](four-strand-equal-sign.md). Divide (1) by
\(p(1-y)\) and specialize at one. As in (4) of the
[exchange note](four-strand-exchange.md#a-reciprocal-equation),
the first two terms give
\[
              -Q(a+d-2)-q(A+D-2)-(i+k)qQ .
\]
The third gives \(-2(\tau(1)-2)\), where direct multiplication using
both unit determinants gives
\[
       \frac{\tau(1)}{qQ}
           =(x_0+k)(z_0+i)-\frac1{q^2}-\frac1{Q^2}.
\]
The sum is \(\sigma\), giving (9). In particular the product on the
left of (9) is strictly greater than one.

For (10), differentiate (2) at one. Its right side has derivative
\(\delta_w\) by substitution. For the left use \(G_g(1)=q+1\)
and \(2G_g'(1)=(e_g+1)q-a-d+4\) by the exchange calculation, and
likewise for \(h\). The exponent of reflection is
\(w+1=e_g+e_h+i+k+3\), giving (10).

## Degree and leading coefficient restrictions

The degree intervals of the two \(D\) polynomials of (1) are
\([-m,u],[-n,v]\), with both extreme coefficients one. Thus the
interval for \(G_gG_h\) in (2) is
\([-(m+n),\,\max(2,u)+\max(2,v)]\).
We can assume \(u\le v\) by cyclic permutation. If \(v\ge3\), the
highest degrees in the two products on the left of (2) must match.
Indeed the first has degree at least five, above the degree of the
right side unless \(w=5\). In that case the reflected product has
degree at least ten, above seven. It follows that
\[
             \max(2,u)+\max(2,v)=w+1+m+n,\qquad
             i+k=\max(0,2-u)+\max(0,2-v)-3 .                           \tag{11}
\]
The lowest coefficient of \(G_gG_h\) is one, so the highest must be
one as well. This excludes \(u=2\), which would give coefficient two.

We next show that when \(u,v\ge3\) or when \(u\le1,\ v\ge4\), the
outside powers satisfy
\[
 \begin{array}{c|c|c}
       u&i&k\\\hline
       \ge3&-1&-2\\
       1&-1&-1\\
       0&0&-1
 \end{array}                                                          \tag{12}
\]
We may interchange \(i,k\) by reversing the entire word and both
pieces, then cycling. Reversal preserves the closure up to forgetting
orientation by a half turn in space about a horizontal axis in the
diagram plane.

To check (12) put \(x=1/y,\ P=1-x+x^2,\ R=1+x^2\), and use
\(C_g,T_g,H_g,E_g\) as in the
[four coefficients](four-strand-equal-sign.md#the-four-coefficients).
Set \(\alpha=x^{u-2},\ \beta=x^{v-2},\ b_0=i+k+3,\ U=u+v\).
After scaling (5) by \(x^{U+2}\), its left side is
\[
             P^2(1+x)\big(x^{-i-1} C_g T_h+x^{-k-1}T_g C_h\big).
\]
Its right side, through the required order, is
\[
       R\big[R H_g H_h+x(\alpha H_h+\beta H_g)+P\alpha\beta\big]
           +O(x^j),\quad
       j=\begin{cases}2&u\ge3,\\1&u=1,\\0&u=0.\end{cases}              \tag{13}
\]
For details the scaled bracket on the right before using (2) is
\(P x^{-b_0}E_g E_h+xH_g H_h-(1-x)^2(\alpha H_h+\beta H_g)\).
Equation (2) gives
\[
 x^{-b_0}E_g E_h=(H_g+\alpha)(H_h+\beta)-x^U\Xi+O(x^{4-b_0}).
\]
The scaled \(K\) has order at least \(U-4\), and \(x^U\Xi\) has
order at least \(U-4\) except when \(w=5\), where (11) gives
\(U-7\ge3-b_0\). This verifies the errors in (13). Use
\(P+x=R,\ P-(1-x)^2=x\) to obtain the displayed main term.

The leading terms on the right are \(1,2,x^{-1}\) respectively.
All four series \(C,T,H,E\) start at one. Comparing the leading
powers and using (11) proves (12). In the first row comparison
through the linear terms also gives
\[
                   C_g T_h/(H_g H_h)=1+O(x^2),
\]
since \(P^2(1+x)=1-x+O(x^2)\).
By (6) the last run of \(g\) and the first run of \(h\) have length
at least two.

## At least three positive letters in each piece

The two end-run bounds give \(d/q,A/Q\le1/2\), so \(z_0\le1\).
Also \(0<x_0<2\). By (9) and the first row of (12),
\[
                       (3-2x_0)(1-2z_0)>1.
\]
Both factors must be positive, since if both were negative their
absolute values would be at most one. Hence \(z_0<1/3\), and
\(x_0<(1-3z_0)/(1-2z_0)\), in particular \(x_0+z_0<1\).

The two specified end runs actually have length at least three.
For a final run of length \(b'\) we have \(q=b'd+q_0\) with
\(0<q_0<d\), by the preceding positive shear. Thus \(d/q<1/3\)
forces \(b'\ge3\), and similarly at the other end. In particular
\(m,n\ge4\). By (11) of the
[exchange detection proof](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial),
\[
                   q\ge m+u(m-1),\qquad Q\ge n+v(n-1).
\]
Thus \(q,Q\ge13\) and \(e_g/q,e_h/Q<1/3\).
The first summand in (10) is greater than \(2/3-(a+d)/q\)
and similarly for the second. Their sum exceeds
\(4/3-x_0-z_0>1/3\), while the right side is at most
\(8/14^2\). This excludes the first row.

## One positive letter against at least four

Write \(g=B^r a B^s\), so \(m=r+s,\ q=m+rs,\ a+d=m+2\).
Here \(s\) in the exponents denotes a run length. By (10) and (12),
\[
                    A+D-Q-2=2-e_h-\delta_w/(q+1)\le4-e_h .
\]
On the other hand (9) gives
\[
           (2x_0-1)(2z_0-1)
              =\big(1+2/q+2/Q\big)^2-2\sigma/(qQ)>1 .
\]
Both factors are positive since neither is less than \(-1\).
Taking the arithmetic mean, we get
\[
              x_0+z_0>2+2/q+2/Q-1/(qQ).
\]
Indeed squaring \(1+2/q+2/Q-1/(qQ)\) gives a strict lower bound
for the product. Since all quantities are multiples of \(1/(qQ)\),
we may replace the strict inequality by a weak one and drop the
final subtraction. Rearranging gives
\[
           Qrs/q\ \le\ A+D-Q-2\ \le\ 4-e_h\ \le\ n.
\]
As \(q/rs=1+1/r+1/s\le3\), this forces \(Q\le3n\).
Yet \(Q\ge n+v(n-1)\ge5n-4\), which is greater than \(3n\)
for \(n>2\). For \(n=2\), equality would require \(Q=6\), even.
This excludes the second row.

## A pure negative power against at least four positive letters

Now \(g=B^q,\ i=0,\ k=-1,\ e_h=w+q-1\).
Write \(F=Q-D>0\) and \(t_0=A+D-Q-2=A-F-2\).
Equations (10) and (9) respectively give
\[
        t_0=3-w-q-\frac{\delta_w}{q+1},\qquad
        (q+2)t_0=2q(A-B)-\sigma .                                     \tag{14}
\]
For the latter, the two factors in (9) are
\(1+2/q-2F/Q,\ 1+2/q+2A/Q\). Use \(AF+1=(A-B)Q\)
from the determinant. In particular \(A-B\) is a positive integer,
so \(t_0>0\). The first equation then gives \(q\le7\), using
\(q+1\mid8\) when the correction is nonzero.
The positive integral possibilities in the first equation give
\[
\begin{array}{c|c|c|c}
 q&w&t_0&((q+2)t_0+\sigma)/(2q)\\\hline
 3&-5&5&13/3\\
 3&-3&5&4\\
 3&-1&1&1\\
 5&-5&3&11/5\\
 7&-5&1&5/7
\end{array}
\]
The last column must be integral. Its value four would give
\(4Q=F(F+7)+1\), impossible by parity. Thus \(q=3,w=-1\),
\(A=F+3,\ A-B=1,\ Q=F^2+3F+1\). These entries are precisely those
of \(B^F a^{F+2}B\), uniquely recovered by the continued fraction
of \(Q/A\) with an odd number of runs. This is the claimed family.

## Short positive runs

It remains to check \(0\le u\le v\le2\), or \(u\le1,\ v=3\).
Equation (11) still determines \(m+n\) except when both positive
lengths are at most two and \(w=-5\). Indeed for \(v\le2\) the
highest degree of the first product in (2) is four. It exceeds the
degree on the right except at \(w=5,-5\), and at \(w=5\) the second
product has degree at least ten. At \(w=-5\) the second product can
have degree at most four, giving \(m+n\le8\).

The [integer certificate](../scripts/four-strand-equal-sign.py)
places the \(u,v\) positive letters strictly between the two end
letters of the respective pieces, retaining odd \(q,Q\).
There are 472 matrix pairs including the possible writhes. For each,
\(i+k=w-2+m+n-u-v\) is fixed. Test (10), then solve (9) by
the quadratic formula over the integers. This handles arbitrarily
large opposite powers without a search bound. Running
`python3 scripts/four-strand-equal-sign.py` gives just
\[
            g=B^3,\quad h=B a^3 B,\quad w=-1,\quad
            (i,k)\in\{(-1,0),(0,-1)\}.
\]
These are the first family member and its reversal.

## Why the family is trivial

In the cyclic word \(B^3 c\, B^n a^{n+2}B\, a^{-1} c\), the
neighboring projections to \(a,b\) and \(b,c\) each have four
cyclic runs. At the middle generator \(b\), only three slots between
successive occurrences contain either neighbor. In order they
contain \(c\), the positive \(a\) run, and \(a^{-1}c\).
Thus the [three occupied slots case](jones-four-run-reduction.md#which-words-are-covered)
applies with no restriction on multiplicities. It gives the
unknot under our knot and unit-Jones hypotheses.
