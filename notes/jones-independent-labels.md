# Individual Jones detection with independent labels through genus three

**Theorem (paper).** Suppose the distinct nonzero crossing
labels of a knot diagram are linearly independent in the
[binary Seifert formula](jones-seifert-flow.md), and all their
signed totals are nonzero. If the diagram genus is \(1,2\)
or \(3\), then the Jones polynomial is **different from one**.

The [sign and determinant argument](jones-independent-signs.md)
extends this result through genus five and gives a restriction
at every genus. The [local coefficient tables](jones-independent-six.md)
extend detection through genus six.

In particular this applies in genus three with six independent
labels of arbitrary nonzero totals, including a diagram after
the [geometric erasures](jones-seifert-flow.md#simplifying-the-actual-knot)
if the hypotheses hold there. This is a result about individual
knots. There is no assumption of constancy along a twist family.

The proof uses a two-variable expression with the same two
specializations as in [HOMFLY reconstruction](jones-homfly-lift.md).
Everything here follows from the ordinary binary Jones formula.
We do not need to identify the expression with a link invariant
away from the two specializations.
The [common-divisor argument](jones-common-divisor.md)
extends the lift to dependent labels when the complementary
smoothing has one circle, giving a factor of degree \(d+1\)
for a common divisor \(d\ge2\) of the signed totals.

## A formal lift of the ordinary Jones expression

There are exactly \(2g\) labels, since they span. Use them as
the coordinate covectors. The signed totals are even, say
\(2n_i\), since every cycle has even length and there is a
cycle supported on each individual label class. Thus the
second form \(\Omega\) of the Seifert calculation equals
the nondegenerate intersection form \(J\). Put \(A=J^{-1}\)
in these coordinates. It is the interlacement matrix on
one representative per label. For a subset \(S\) of labels
put
\[
  2r(S)=\operatorname{rank} A_{SS},\quad
  \nu(S)=|S|-2r(S),\qquad [n]_x=\frac{1-x^n}{1-x}.
\]
Negative \(n\) are allowed throughout. Define
\[
 F(x,u)=\sum_{S\subseteq [2g]}
       (xu)^{r(S)}(1-x)^{\nu(S)}
       \prod_{i\in S}[n_i]_x\prod_{i\notin S}x^{n_i}.
                                                                    \tag{1}
\]
For \(a=x+x^{-1}-2,\ U=t+t^{-1}-2\), we have
\[
                    F(x,a)=1,\qquad F(t^2,U)=V_K(t).
\]
The first follows from \(xa=(1-x)^2\) by multiplying out
the factors \(x^{n_i}+(1-x^{n_i})\).
For the second, \(S\) is the set of omitted labels. The
restriction of \(J\) to the complementary coordinate space
has nullity \(\nu(S)\). Indeed \(J\) carries its radical
bijectively onto the covectors supported on \(S\) taken by
\(A\) to that complementary space. Thus the exponent of
\(D=2+t+t^{-1}\) in the state formula after division by
\(D^g\) is \(-r(S)\). Now \((1-t^2)^2/D=t^2 U\), proving
the second equality.

Consequently, if \(V_K=1\),
\[
             F=1+(a-u)(a-u^2-4u)R                              \tag{2}
\]
for a polynomial in \(u\) over the integral Laurent ring.
For instance divide \(F-1\) by \(a-u\), then divide by the
second factor. A remainder linear in \(u\) must vanish since
\(1,U\) are linearly independent over \(\mathbb Q(t^2)\).
The coefficient of \(u^g\) in (1) is
\[
                         F_g=x^g\prod_i[n_i]_x\ne0,
\]
because only the full matrix has rank \(2g\). This already
contradicts (2) if \(g=1,2\).

## The coefficient just below the top

Write \(F_k=[u^k]F\). Use the simple graph with adjacency
matrix \(J\), i.e. the **inverse** of the representative
interlacement matrix. Call its edge set \(E\). Put
\(f_i=x^{n_i}/[n_i]_x\). For \(g\ge2\) one has
\[
        x F_{g-1}/F_g =
              (1-x)\sum_i f_i + \sum_{ij\in E} f_i f_j .         \tag{3}
\]
Indeed deleting one index leaves nullity one, by the
complementary nullity identity. Deleting two gives a
nonsingular matrix exactly at an edge of \(J\). These
are all the subsets contributing in (1).

In genus three (2) forces \(R=F_3\) and
\[
         F_2=(4-a)F_3,\qquad F_1=-5aF_3.
\]
Thus (3) has right side \(6x-x^2-1\). This forces three
incompatible graph tests.

* Let \(P=\{i:n_i>0\}\). As \(x\to\infty\),
  \(f_i/x\to1\) on \(P\) and zero elsewhere. Divide (3)
  by \(x^2\) and take the limit to get
  \(|E(P)|-|P|=-1\), counting induced edges.
* Let \(N=\{i:n_i<0\}\). As \(x\to0\), \(f_i\to-1\)
  on \(N\) and zero elsewhere. Thus \(|E(N)|-|N|=-1\).
* At \(x=1\), \(f_i=1/n_i\). Hence
  \[
                 4=\sum_{ij\in E}\frac1{n_i n_j}.
  \]
  The first two tests give just four same-sign edges,
  each contributing at most one. Every opposite-sign
  edge would contribute strictly negatively. So there are
  **no edges across the sign partition**.

Now \(J\) is block diagonal for that partition. Hence so
is its inverse \(A\). At \(x=1\), (1) gives
\[
                 F_1(1)=\sum_{i<j:\ A_{ij}=1} n_i n_j>0 .
\]
Indeed only nonsingular pairs contribute, all products are
positive and there is at least one pair by invertibility.
But \(F_1=-5aF_3\) gives \(F_1(1)=0\), a contradiction.

The use of inverse matrices in the two different coefficient
tests is essential. No unproved assertion about the signs of
Seifert matrix entries is involved.

[Lean](../Proofs/JonesIndependentLabels.lean) checks the
specialization and factor identities, the exponent arithmetic
and the final edge-count inequality after clearing a common
denominator. The construction of (1), the limit arguments
and the block diagonal conclusion are on paper.
