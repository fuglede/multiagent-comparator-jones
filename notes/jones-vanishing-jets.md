# No finite Taylor jet at minus one detects the unknot

**Theorem (paper proof with a fixed bracket calculation).**
For every \(r\ge1\) there are knots of determinant one with
\[
 V_K(t)=1+c(t+1)^r+O((t+1)^{r+1}),\qquad c\ne0,
\]
with either prescribed sign of \(c\). In particular, even knowing
an arbitrarily long fixed list of derivatives at \(-1\), including
the determinant, cannot detect the unknot. These examples have
provably nonconstant Jones polynomial. The construction uses connected
sums. The [four-braid commutator construction](four-strand-cyclotomic-jets.md)
also settles the question for prime knots, even for simultaneous finite
jets at any finite collection of roots of unity.

There is also a cancellation statement. For every determinant-one
knot \(K\) and every \(N\ge1\), there exists a knot \(J\) such that
\[
                    V_{K\#J}\equiv1\pmod{(t+1)^{N+1}}.
\]
Thus the jets of determinant-one knots form a **group** under multiplication
in the truncated Laurent ring. The knot \(J\) may depend on \(N\).

The starting point is a negative example for the sign in the
[second-order cut](jones-arborescent-curvature.md#the-cut-identity).
Pairing it with a positive piece gives an integer line of fillings
with \(\kappa=-24n\). This realizes every possible value of \(\kappa\)
at determinant one. More importantly the higher logarithmic coefficients
have *strictly increasing degrees* as polynomials in the filling parameter.

## Two explicitly specified pieces

Use \(z=-A^4=e^h,\ t=-z^{-1},\ s=e^{h/2}-e^{-h/2}\) and write
\(x=(a,b)\) for bracket \((a,ib)\) up to phase, with
\(\beta=a+sb\). Both \(a,\beta\) multiply under horizontal sum.
See the [rational filling formula](jones-rational-fillings.md).
Write \(T\) for adding the crossing of raw bracket \((A^{-1},A)\)
and \(S\) for a quarter turn.

For the negative piece start with the grid tangle \(D\) below.
Its design comes from the figure-eight quotient tangle in
[Kotelskiy, Watson and Zibrowius, Table 1](https://arxiv.org/pdf/2105.06308#page=45).
We only need the diagram. The following port description fixes the
mirror convention and allows a check without any topological identification.

* Draw a two-by-four grid of crossings, numbered \(0,1,2,3\) across
  the top and \(4,5,6,7\) across the bottom. Label the ports of each
  crossing \(N,E,S,W\) clockwise. Connect vertical neighbors and
  horizontal neighbors, omitting the edge from \(1E\) to \(2W\).
  The exposed left and right ends are the four tangle endpoints.
* Connect \(4S\) to \(5S\), \(6S\) to \(7S\) below the grid and
  \(0N\) to \(3N\) by an exterior arc above. Insert crossing 8
  in the gap between 1 and 2, using ports \(NW,NE,SE,SW\)
  connected respectively to \(1N,2N,2W,1E\).
* At even crossings the smoothing joining the first two and last
  two listed ports has weight \(A\). At odd crossings it has
  weight \(A^{-1}\). The other smoothing has the reciprocal weight.

Use the tangles
\[
 X=T^{-4}D,\qquad Y=T^{-6}S\big((-1/2)+(1/3)\big),
 \qquad W=X+Y.
\]
The two fractions in parentheses denote rational tangles.
Here are their raw horizontal and denominator brackets.

| Piece | Raw horizontal coefficient | Denominator bracket |
| --- | --- | --- |
| \(X\) | \(-A^{15}-A^{-9}-A^3+A^{-1}+A^{-13}\) | \(-A^{-9}\) |
| \(Y\) | \(-A^{13}-A+A^{-3}\) | \(-A^{-15}\) |

For a reproducible calculation, smooth the nine crossings of \(D\).
A state with \(j\) weights \(A^{-1}\) and \(k\) internal circles
contributes \(A^{9-2j}(-A^2-A^{-2})^k\) to its boundary matching.
Apply the four inverse twists by horizontal multiplication. For
\(Y\) use the same multiplication and interchange the two raw entries
at a rotation. The [exact script](../scripts/tangle-vanishing-jets.py)
performs this single 512-state sum and checks the resulting identity.

Remove the denominator monomials from both columns, so \(\beta_X=\beta_Y=1\).
The first coordinates are now
\[
 a_X=z^6+1-z^3-z^2+z^{-1},\qquad a_Y=-z^7+z^4+z^3 .
\]
They start \(1+12h^2+O(h^3)\) and \(1-12h^2+O(h^3)\), respectively.
Since \(b=(1-a)/s\), both classical columns are \((1,0)\), and
their indices \(m=b_1\) are \(-12,+12\). In particular \(f(X)=-25\)
and \(f(Y)=23\). Gluing \(X\) to a quarter turn of \(Y\) gives
\(\kappa=-288\) by the cut formula, since the two denominator fillings
have monomial brackets. A universal nonnegative cut correction is false.

## Exact Jones polynomial on a line of fillings

Let \(K_n\) be the numerator closure of \(W+(1/n)\), for every
integer \(n\), with \(1/0=\infty\). Now \(a=a_Xa_Y,\ \beta=1\).
The classical column of \(W\) is \((1,0)\), so the pairing with
\((n,1)\) has value one. In particular these closures are knots.
The [quotient formula](jones-rational-fillings.md#normalizing-the-filling-line)
specializes to
\[
 G_n(z)=1+P(z)(z^n-1),\qquad
 P(z)=\frac{(z^2-z+1)(1-a_Xa_Y)}{(z-1)^2}.
\]
The apparent denominator cancels. In ascending powers the coefficients
of \(P\) are
\[
                  (1,1,1,0,-1,-2,-2,-2,-1,0,1,2,1,1).
\]
In particular \(P(1)=P(-1)=0,\ P'(1)=P'(-1)=12\).

The quotient \(G_n\) differs from the normalized Jones polynomial
by a signed monomial, since both removed denominator brackets and
the numerator bracket of \(1/n\) are monomials. Both polynomials are
Laurent in \(z\), so the exponent difference in \(z\) is integral.
At \(t=1\), or \(z=-1\), the normalized polynomial has value one
and first derivative zero. The same value holds for \(G_n\), and
\(zG'_n(z)\) there is zero for even \(n\), 24 for odd \(n\).
Consequently the exact answer is
\[
        V_{K_n}(-z^{-1})= z^{-24(n\bmod 2)}\,G_n(z).        \tag{1}
\]
The parity correction is essential for the first derivative.

At \(z=e^h\) the quadratic logarithmic coefficient in (1) is \(12n\).
Thus the squared modulus at \(h=i\theta\) has \(\kappa=-24n\).
Conversely, for any determinant-one knot, the
[cyclotomic divisibility](jones-rational-fillings.md#the-index-is-a-multiple-of-twelve)
gives \(V(-1)=1,\ 24\mid V'(-1)\) and \(48\mid V''(-1)\).
For the last assertion write \(V-1=(t+1)B(t)H(t)\) with \(B\)
the product of the other factors in that divisibility. Then
\(B(-1)=24,\ B'(-1)=-96\). Hence
\(\kappa=V'(-1)^2+V'(-1)-V''(-1)\) is a multiple of 24 as claimed.

## Arbitrary order

Write
\[
            v_j(K)=[h^j]\log V_K(-e^{-h}),\qquad j\ge1.
\]
These are rational for determinant-one knots. They add under connected
sum and change by \((-1)^j\) under mirroring. Since \(t+1=h+O(h^2)\),
the first nonzero \(v_j\) is exactly the first nonconstant Taylor
coefficient in \(t+1\).

By (1), \(v_1(K_n)=-24(n\bmod2)\). For \(j\ge2\),
\(v_j(K_n)=p_j(n)\) is a polynomial with
\[
       \deg p_j=j-1,\qquad [n^{j-1}]p_j=\frac{12}{(j-1)!}.   \tag{2}
\]
Indeed \(P(e^h)=12h+O(h^2)\). The term of degree \(k\) in the formal
logarithm of \(1+P(e^h)(e^{nh}-1)\) has at least \(k\) powers of \(h\)
from \(P\) alone. Its \(h^j\) coefficient has degree at most \(j-k\)
in \(n\), giving the asserted leading term from \(k=1\).

We construct two knots for each \(r\), with \(v_i=0\) for \(i<r\)
and with opposite nonzero signs at \(r\). For \(r=1\) take \(K_1\)
and its mirror. In the induction we first allow nonnegative rational
multiplicities of summands, clearing denominators at the end.
Scale the earlier pairs so that their first nonzero entries are \(+1,-1\).

For \(r\ge2\) take \(n\) even of large absolute value. If \(r\) is
even, choose the sign of \(n\) to get the desired sign at order \(r\)
by (2). If \(r\) is odd, use \(n>0\) and mirror if needed.
All entries below \(r\) are \(O(|n|^{r-2})\). Cancel these entries
in increasing order. At position \(i\) use the opposite member of
the earlier pair starting at \(i\), with multiplicity equal to the
absolute current entry. This preserves all positions already cleared.
All these multiplicities remain \(O(|n|^{r-2})\) by induction on \(i\),
since the correction vectors are fixed. The resulting change at \(r\)
is therefore \(O(|n|^{r-2})\), which cannot cancel the desired leading
term of degree \(r-1\). Clearing denominators now gives an actual
connected sum with the required leading coefficient. This proves
the theorem, including nontriviality by the nonzero coefficient.

For the group assertion, apply the same triangular cancellation
through order \(N\) to the vector of a given \(K\). Clear denominators
to get \(d\) copies of \(K\), \(d\ge1\), and a connected sum \(L\)
of the correction knots, with total jet zero in log coordinates.
Take \(J\) to be \(L\) summed with \(d-1\) copies of \(K\).
Exponentiating recovers the claimed Laurent congruence.

## Small examples and verification

For even \(n\) the first three possibly nonzero logarithmic coefficients
are
\[
 p_2=12n,\qquad p_3=6n^2+180n,\qquad p_4=2n^3+18n^2+942n .
\]
Thus \(K_n\#K_{-n}\) has first term \(12n^2h^3\) for nonzero even
\(n\). For \(B_n=K_{2n}\#K_{-n}\#K_{-n}\), take the connected sum
of \(B_n\) and its mirror. The first three orders vanish and order
four is \(24n^2(n+9)\). The choices \(-10,10\) give opposite signs.

The script checks full Laurent quotients for five sample fillings
against direct brackets, as well as (1)'s normalization data,
the small examples and both signs through order six. Its function
**certificates** returns integer multiplicities keyed by filling
parameter and mirror sign. It bounds all correction costs by absolute
coefficient sums and chooses an even \(n\) directly. Even the large
fillings are evaluated by formal moments, without constructing
large diagrams. The arbitrary-order argument above is a paper proof.
Matching every *fixed finite* jet with knots depending on the order
does not give a single nontrivial knot with \(V=1\).
