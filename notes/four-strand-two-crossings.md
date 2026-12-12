# Jones detection with at most two occurrences of an end generator

**Theorem (paper proof with exact certificates).** A knot represented
by a four-braid with at most two occurrences of the last generator
(counting both signs) and Jones polynomial one is trivial.
The same applies to the first generator, to any braid conjugate,
and to the mirror. There is no bound on the other letters.

In particular any four-braid counterexample has at least three
occurrences of **each** end generator in **every** conjugate word.
A full half turn of the punctured disk interchanges the end generators.
The [power quotient test](four-strand-power-quotient.md) gives
congruences for the end runs even with arbitrarily many crossings.
The [middle-generator proof](four-strand-middle-twice.md) extends
the same conclusion to the remaining generator by a parity argument.
In fact, the middle generator must occur in at least
[three cyclic runs](four-strand-middle-powers.md).

With no last crossing the permutation fixes the last strand. With one,
cycle and destabilize, then apply [three-strand detection](three-strand-automatic-detection.md).
For two of opposite signs apply [exchange detection](four-strand-exchange-detection.md).
For equal signs mirror as needed to make both positive.
Use \(a,b,c\) in order, \(B=b^{-1}\), \(Z=(ab)^3\).
Cycle to \(g c h c\), and use
\(G_g=D_g+y^2,\ G_h=D_h+y^2\) of the
[equal-sign trace calculation](four-strand-equal-sign.md).
Here is the division of the proof.

1. The absolute lower left entries \(q,Q\) at \(y=1\) are odd.
   If either equals one, use the [unit-entry theorem](four-strand-equal-sign-unit-entry.md).
2. If the exponent intervals of \(D_g,D_h\) both contain 2 strictly,
   apply the [interior theorem](four-strand-equal-sign-interior.md).
3. For product span \(W=\operatorname{span}(G_gG_h)\ge18\), apply the
   [endpoint theorem](four-strand-equal-sign-endpoints.md), which
   includes the [exterior case](four-strand-equal-sign-exterior.md).
4. Span 17 is impossible. Equation (2) of the trace calculation forces
   the sum of the extreme degrees to be \(w+1\) whenever \(W>12\),
   since the right side is anti-reciprocal of span at most twelve
   or zero. The writhe \(w\) is odd, so \(W\) would be even.
5. The remaining small spans are treated below.

## Short spans

Use the [alternating representatives](four-strand-exchange-detection.md#representatives-and-the-two-ends-of-the-polynomial)
after moving the outside powers to write
\[
                        Z^m g_0 a^i c Z^{m'} h_0 a^k c .
\]
The two positive shear words \(g_0,h_0\) use \(a,B\), begin and end
with \(B\), and have lengths \(N,M\) respectively. The outside
powers have no effect on \(G_g,G_h\). Use \(g=Z^m g_0\) and
\(h=Z^{m'}h_0\) below.

For the first piece let \(V\) be the number of positive letters,
\(u=3m+V,\ l=u-N,\ \epsilon=(-1)^m\).
Before cancellations the extremes of \(G_g\) are
\(\min(l,2),\max(u,2)\). The [endpoint table](four-strand-equal-sign-endpoints.md#end-coefficients-at-2)
gives the exact changes.

* At \(u=2,\epsilon=-1\), subtract one from the maximum, or two
  if \(N-V=2\).
* At \(l=2,\epsilon=-1\), add one to the minimum, or two if \(V=0\).

In either event \(N\ge7\). Otherwise the span is at least \(N\ge3\).
Thus the single-piece span is always at least three. As spans add,
when \(W\le16\) both spans are at most thirteen. Consequently
\[
               N\le15,\qquad N-13\le3m+V\le17 ,
\]
including the two possible lost degrees. The same holds for \(h\).

The [certificate](../scripts/four-strand-two-crossings.py) places
the \(V\) letters among the \(N-2\) internal positions and uses
the indicated inequalities and exact span rules for the center.
Take the two spans in increasing order, including ties. Discard
the pairs already covered by step 2. At \(y=1\) compute
\[
    P_g=\epsilon q+1,\qquad
    L_g=\epsilon((e_g+1)q-a-d)+4,\qquad e_g=l+u
\]
using the unsigned diagonal entries \(a,d\). These are \(G_g(1)\)
and \(2G_g'(1)\), respectively. Test the derivative of (2),
\[
             L_g P_h+L_h P_g=(w+1)P_g P_h+\delta_w ,
\]
for the six possible writhes and impose the extreme degree
sum when \(W>12\). This gives 2313 rows. Each has fixed
\(i+k=w-2-e_g-e_h\), so solving the quadratic (11) in the
[interior proof](four-strand-equal-sign-interior.md#conventions-and-reflection)
gives a total of 76 exact trace tests. No cutoff on \(i,k\) is needed.

After testing the [two Burau traces](four-strand-unitary-obstruction.md#the-two-blocks)
there are nineteen classes up to cycling and reversing the word.
The representatives in the table are the **whole pieces** \(g,h\),
including centers, in \(g a^i c h a^k c\).

| \(g\) | \(h\) | \((i,k)\) | \(w\) | range |
|---|---|---|---|---|
| \(B^3\) | \(B^n a^{n+2} B\) | \(0,-1\) | \(-1\) | \(1\le n\le4\) |
| \(B^3\) | \(Z B^{n+2} a^n B\) | \(0,-1\) | \(1\) | \(0\le n\le4\) |
| \(B a B^r\) | \(Z B a^{r-2}B^2\) | \(-1,-1\) | \(1\) | \(2\le r\le6\) |
| \(B a B^r\) | \(Z B a^r B^2\) | \(-1,-1\) | \(3\) | \(1\le r\le5\) |

The first row is the [alternating family](four-strand-equal-sign-alternating.md).
The second reduces by [moving the center to the end](four-strand-equal-sign-exterior.md#the-power-families).
The last two use the [single first generator reduction](four-strand-equal-sign-exterior.md#the-remaining-family-destabilizes),
valid also for \(r=2,\ w=1\), where \(a^{r-2}=1\).
Thus all nineteen cases give the unknot, proving the theorem.

## Reproduction

Run the following scripts from the repository root. They check
the finite arithmetic used along this proof path. The arguments
reducing the infinite cases to the certificates are paper proofs.

```sh
python3 scripts/four-strand-exchange.py
python3 scripts/four-strand-equal-sign.py
python3 scripts/four-strand-equal-sign-interior.py
python3 scripts/four-strand-equal-sign-unit-entry.py
python3 scripts/four-strand-equal-sign-exterior.py
python3 scripts/four-strand-two-crossings.py
```
