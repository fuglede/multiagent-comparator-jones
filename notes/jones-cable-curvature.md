# Curvature of torus knots, their 3-cables, and a negative example

These notes extend [the arborescent paper](../papers/jones-arborescent.tex)
beyond the arborescent class. Throughout, \(\kappa(K)\) is the coefficient
of \(\theta^2\) in \(|V_K(-e^{-i\theta})|^2\) and \(L=2\lambda_2\) as in the
paper. [The check](../scripts/jones-cable-curvature.py) runs with
`python3 -S` in under a second.

**Status.** Parts (0) and (2) and the torus case of (3) are paper proofs
with exact symbolic certificates. Part (1) is a paper argument that has
not been reviewed. The general form of (3) is a conjecture with numerical
evidence. The negative example is an exact calculation. Nothing here is
checked in Lean.

## Theorem E

Let \(p,q\) be odd and coprime. Then

\[
\kappa(T(p,q))=\frac{(p^2-1)(q^2-1)}{4}=48\,L(\Sigma(2,p,q)). \tag{0}
\]

Let \(K\) be a knot of determinant one and \(q\) odd and prime to \(3\).
Write \(C=C_{3,q}(K)\), with \(q\) measured against the Seifert framing.

1. \(Y_C=\Sigma_2(C)\) is the standard splice of \((Y_K,\tilde K)\) and
   \((\Sigma(2,3,q),J)\), where \(\tilde K\) lifts the branch set and \(J\)
   is the exceptional fibre of multiplicity \(q\). Hence
   \[L(Y_C)=L(Y_K)+\tfrac{q^2-1}{24}+a_2(\tilde K),\qquad
   \Delta_{\tilde K}(t^2)\doteq\Delta_K(t)\Delta_K(-t).\]
2. There is an integer \(E(K)\), defined below, with
   \[\kappa(C)=\kappa(K)+2(q^2-1)-4E(K).\]
   For arbitrary determinant, \(\kappa(C)=\kappa(K)+2D^2(q^2-1)-4D\,E(K)\)
   with \(D=\Delta_K(-1)\).
3. If \(K=T(a,b)\) with \(a,b\) odd and coprime, then \(E(K)=-12a_2(K)\)
   and \(\kappa(C)=48\,L(Y_C)\).

So the lower bound \(48L\le\kappa\) of Theorem B is attained far outside
the arborescent class. Torus knots other than \(T(2,n)\), \(T(3,4)\),
\(T(3,5)\) are not arborescent, and cables are prime satellites, so by
Bonahon–Siebenmann ([Futer–Guéritaud, Thm 1.5](https://arxiv.org/abs/math/0610775))
none of these knots is arborescent. Their covers are graph manifolds, so
by Section 7.2 of the paper each cover also covers an arborescent knot,
with a different involution and strictly larger \(\kappa\) unless the
cover is a sum of Poincaré spheres.

## Proofs

**(0).** At \(t=-w\), \(w=e^{-i\theta}\), the numerator of the torus knot
formula is \((1-w^{p+1})(1-w^{q+1})+w^{p+q}(1-w^2)\). Up to a unimodular
phase,
\[V(-e^{-i\theta})\doteq\frac{2i\sin\alpha\theta\,\sin\beta\theta}{\sin\theta}
+e^{-i\gamma\theta},\quad\alpha=\tfrac{p+1}2,\ \beta=\tfrac{q+1}2,\ \gamma=\tfrac{p+q}2.\]
So \(\kappa=(2\alpha\beta-\gamma)^2-\gamma^2=((pq+1)^2-(p+q)^2)/4\).
Lemma 7.1 with multiplicities \((2,p,q)\) gives the same value of \(48L\).

**(1)** *(paper argument, to be reviewed).* The meridian of \(K\) meets
\(C\) three times, so the companion torus lifts to one torus. Outside it
lies the two-fold cyclic cover of the exterior of \(K\), which is the
exterior of \(\tilde K\) in \(Y_K\). Inside, the cover of the pattern
solid torus is \(\Sigma(2,3,q)\) minus a neighbourhood of the lift \(J\)
of the core of the complementary solid torus, which is the fibre of
multiplicity \(q\). A Seifert surface of \(K\) lifts to two copies, so the
lift of the longitude is the preferred longitude of \(\tilde K\). A
meridian disc of the pattern torus meets \(C\) in three points and lifts
to a connected surface bounded by the lifted meridian in the complement
of \(J\). So the gluing is the standard splice. The exterior of \(J\) is
Seifert fibred over the disc with multiplicities \(2,3\), so
\(\Delta_J=\Delta_{T(2,3)}\) and \(a_2(J)=1\). Then apply
[Massuyeau–Moussard, Ex. 4.5](https://arxiv.org/abs/2001.03358) as in (6.3)
of the paper.

**(2).** Let \(J_N\) be the normalized coloured Jones polynomial with
\(J_2=V\) and \(q=t\). Since \(\psi^3(V_2)=V_4-V_2\), the Rosso–Jones
cabling formula for the zero-framed companion gives
\[V_C(t)=t^{-q}\,(t+t^{-1})J_4(K;t)-t^{-2q}\,V_K(t).\]
The script checks this convention against an independent Temperley–Lieb
value, \(\kappa(C_{3,31}(T(3,5)))=2352\). Habiro's expansion
\(J_N=\sum_k C_k(q)\prod_{j\le k}\{N+j\}\{N-j\}\), with \(C_k\in\mathbb Z[q^{\pm1}]\),
gives at \(q=-e^{-i\theta}\)
\[J_4-V=-E\,\theta^2+O(\theta^3),\qquad E=12\,C_1(-1)+48\bigl(C_2(-1)+4C_3(-1)\bigr),\]
because \(\{m\}\) vanishes to first order at \(q=-1\) exactly when \(m\) is
even. For odd \(q\), \(t^{-q}=-e^{iq\theta}\), so
\(|V_C|=|(t+t^{-1})J_4+e^{iq\theta}V|\). Substituting
\((t+t^{-1})J_4=-2\cos\theta\,(V-E\theta^2)\) and expanding to second order
gives the formula.

**(3), torus case.** Morton's formula gives \(J_4\) and \(V\) for
\(T(a,b)\) as finite sums of powers of \(q^{1/4}\). The exponents are
polynomials in \(a,b\) and the phases depend only on \(a,b\bmod 8\).
[The script](../scripts/jones-cable-curvature.py) expands both at
\(q=-e^{x}\) as power series whose coefficients are polynomials in
\(a,b\). In each of the 16 odd residue classes it verifies
\[J_4-V=-\tfrac12(a^2-1)(b^2-1)\,x^2+O(x^3)\]
as an identity of polynomials. With \(x=-i\theta\) this is
\(E=-12a_2(T(a,b))\). Since \(\Delta_K(t)\Delta_K(-t)=\Delta_K(t^2)\) for
these knots, \(a_2(\tilde K)=a_2(K)\). Then (0)–(2) give
\[\kappa(C)=48L(Y_C)=\tfrac14(a^2-1)(b^2-1)+2(q^2-1)+2(a^2-1)(b^2-1).\]
The script also compares the two sides exactly in 1960 cases.

## The general companion (conjecture)

For determinant one, the cabling law is equivalent to
\[E(K)=-12\bigl(G'(-4)+4a_2D\bigr),\qquad G'(-4)=\sum_{k\ge1}c_kk^2(-1)^{k+1},\]
for \(\Delta_K=c_0+\sum_{k\ge1}c_k(t^k+t^{-k})\). Equivalently
\[\kappa(C_{3,q}(K))-48L(Y_C)=\kappa(K)-48L(Y_K)+240\bigl(a_2(K)-a_2(\tilde K)\bigr).\]
This identity is the first-order term of a Melvin–Morton-type expansion
at \(q=-1\):
\[\sum_{k\ge0}C_k(K;-1)\,c^{\lceil k/2\rceil}s^{\lfloor k/2\rfloor}
=\frac{\Delta_K(-x)}{\Delta_K(x^2)},\qquad s=x-2+x^{-1},\ c=s+4.\]
The left side is the limit of \(J_N(-e^{h})\) as \(N\to\infty\) through
even values with \(Nh=\log x\). From the known Habiro coefficients the
expansion holds to all orders for the trefoil and the figure-eight. Both
sides equal \(-(3+s)/(1+S)\) and \((5+s)/(1-S)\) with \(S=s(s+4)\). The
first-order consequence also matched exactly in a separate
Temperley–Lieb computation of 3-cables on 9 and 12 strands. That
computation is not part of this repository. It covered the following
companions:

| Companion | \(\kappa(K)\) | \(a_2\) | \(a_2(\tilde K)\) | \(\kappa(C)-\kappa(T(3,q))\) |
| --- | --- | --- | --- | --- |
| \(T(3,5)\), \(q\in\{\pm1,\pm5,\pm7,11,13,29,31,35,37\}\) | 48 | 8 | 8 | 432 |
| \(T(3,7)\), \(q\in\{1,41,43\}\) | 96 | 16 | 16 | 864 |
| \(\sigma_1\sigma_2^2\sigma_1^2\sigma_2^7\) (det 1, Lehmer \(\Delta\)), \(q\in\{1,31,35,37\}\) | 216 | 12 | −6 | 4248 |
| 4-braid `3,2,-1,2,-1,-3,2,2,-1,-2,-3,-3,2,-1,2`, \(\Delta=1\) | 2208 | 0 | 0 | 2208 |
| 4-braid `2,1,1,-2,1,3,3,3,2,2,3,3,2` | 3312 | 8 | 20 | 1392 |

The same computation checked the arbitrary-determinant formula in (2),
with \(E\) predicted by the expansion, on ten 3-braid companions with
\(|D|\) between 3 and 17.
[Garoufalidis–Wheeler](https://arxiv.org/abs/2603.01619) construct loop
expansions at roots of unity, which may already contain this statement.

## A determinant-one knot with \(\kappa=-288\)

Remove the first crossing from the closed braid \((\sigma_1\sigma_2)^7\)
of \(T(3,7)\). The resulting tangle \(X\) has column \((1,0)\) at zero
and index \(m(X)=-12\). By Lemma 6.1 its cover is the exterior of a knot
in \(S^3\) with \(a_2=-1\), consistent with the figure-eight knot. Its
rational fillings of determinant one include the unknot, \(T(3,7)\) with
\(\kappa=96\), and a knot with \(\kappa=216\). This matches (2.5) with
\(m=-12\): \(\kappa(K_n)=156n^2-60n\). Glue \(X\) to \(ST^6S\) applied to
the trefoil tangle \((-1/2)+(1/3)\), in the conventions of the script.
The result is a 24-crossing knot of determinant one with \(\kappa=-288\).
Both caps have \(\kappa=0\), so this agrees with Lemma 2.1. By Theorem D
its cover has \(L=-1\). Hence \(\kappa\ge0\) and \(\kappa\ge48L\) both fail
for general determinant-one knots, and \(L\) is negative on some integral
homology spheres that are not graph manifolds.

## Open

* The expansion at \(q=-1\) for general companions, and with it Conjecture:
  \(\kappa\ge48L\) when \(\Sigma_2 K\) is a graph manifold, with equality
  exactly for sums of iterated torus knots.
* Cables with \(p\ge5\). The same Habiro argument needs \(\psi^p\) and
  \(J_{p+1},J_{p-1},\dots\) at \(t=-1\).
* An independent check of the splice description in (1).
