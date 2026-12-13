# A uniform splitting lemma for sums of powers of algebraic functions

The [application to Jones polynomials](jones-large-twisted-powers.md)
needs a bound independent of the braid word and the twist count.
In particular, the coefficients multiplying the powers can be
monomials of **arbitrarily large degree**. The argument works with
ratios of roots. This avoids charging ramification of a common
factor that drops out of a relation.

## Statement

Work over \(\mathbb C(q)\). Let \(\mathcal A\) be a finite
Galois-stable set of at most \(D\) nonzero algebraic functions,
each a unit over \(\mathbb C[q,q^{-1}]\) in the sense that it and
its inverse are integral over this ring. For example take all
distinct eigenvalues of any finite collection of invertible
Laurent matrices with Laurent inverses. Take \(L\ge3\) terms
\[
             f_i=q^{b_i}\alpha_i^n,\qquad
             b_i\in\mathbb Z,\quad\alpha_i\in\mathcal A .
\]
One may repeat functions and exponents freely.

**Lemma (paper proof).** Suppose \(n\) is a positive integer and
\[
                   n>4(L-1)(L-2)D^4.                               \tag{1}
\]
Every constant-coefficient linear relation on the \(f_i\) is
a sum of relations between proportional terms. Equivalently, if
\(\sum c_i f_i=0\) then in each class modulo multiplication by
a nonzero complex constant, the terms of this sum already add
to zero.

The proof bounds the two sides of the same growth estimate.
It uses only local expansions, discriminants and Wronskians.

## Branches and orders

Take a finite splitting field over \(\mathbb C(q)\) containing
\(\mathcal A\) and use its Galois group \(\Gamma\). An order at
a point of the sphere always uses the base coordinate, so that
\(\operatorname{ord}_0 q=1\). Locally clear monodromy by taking
a root of the coordinate. The single-valued algebraic branches
there are meromorphic by the polynomial root bound, as in the
[five-strand proof](five-strand-wronskian.md#orders-and-reciprocal-spectra).
At each point choose one set of branches, then average the orders
of conjugates over \(\Gamma\), denoting this average by \(\mathbb E\).
The average does not depend on the choice. For a nonzero function
\(u\) the sum over the sphere of its average orders is zero, by
taking the rational norm \(\prod_{\sigma\in\Gamma}\sigma u\).
In particular, if every conjugate has order zero everywhere,
then \(u\) is constant. Indeed its minimal polynomial coefficients
are rational functions with no poles.

Call a minimal dependent sublist over **constants** a circuit.
Any dependence is a linear combination of circuit dependences,
by subtracting a multiple of one within its support to remove an
index and then inducting. In a circuit every deletion is a basis
for its span.

If there are no circuits, we are done. Otherwise let \(R\) be
the maximum, over pairs \(i,j\) in a common circuit and the two
points \(a=0,\infty\), of
\[
     \mathbb E\left|\operatorname{ord}_a\sigma(f_i/f_j)\right|.
\]
It suffices to prove \(R=0\), since the units have no other
zeros or poles.

## Only branch points of ratios matter

For these same pairs take the raw ratios \(\rho=\alpha_i/\alpha_j\),
including all conjugates. The union contains at most \(D^2\)
functions. Let \(B\) be the number of points in \(\mathbb C^\times\)
where at least one of these ratios branches. We claim
\[
                           nB\le4D^4 R .                             \tag{2}
\]
Take one Galois orbit of ratios of size \(d\), with representatives
\(\rho_1,\ldots,\rho_d\). For a pair defining the orbit put
\(b=b_i-b_j\) and \(u_k=q^b\rho_k^n\). At either end the sum of
absolute orders of the \(u_k\) is at most \(dR\) by transitivity.
The discriminant \(H=\prod_{k<l}(\rho_k-\rho_l)^2\) is nonzero
and Laurent. At each end \(a\),
\[
 n\operatorname{ord}_a H
 \ \ge\ -2(d-1)\sum_k|\operatorname{ord}_a u_k|
            -d(d-1)b\operatorname{ord}_a q .
\]
This follows by bounding a difference by the smaller order
and then using \(\min(x,y)\ge-|x|-|y|\).
The shift terms cancel between the ends. Therefore \(H\) has at
most \(4d(d-1)R/n\) zeros counted with multiplicity off the ends.
Every branch point of the orbit there is among these zeros
since distinct roots are locally analytic. Sum over the disjoint
orbits, using \(\sum d\le D^2\), to get (2).

## Logarithmic differentiation of a circuit

Fix a circuit of size \(s\) and put \(r=s-1\).
Let \(W_i\) be the Wronskian of the \(r\) functions other than
\(f_i\) in that circuit, using the derivation \(D_q=q\,d/dq\)
and derivative orders from 0 to \(r-1\). The Wronskians are
nonzero and proportional by constants. For nonvanishing, as in
the [Wronskian budget](five-strand-wronskian.md#wronskian-budget),
pass to a basis of distinct orders at an ordinary nonzero point
and take the leading Vandermonde. Consider the function
\[
                        Z_i=W_i/\prod_{k\ne i} f_k,
\]
with products restricted to this circuit. It lies in the same
field since implicit differentiation preserves the field.
Multiplying all columns' functions by a common function leaves
\(Z_i\) unchanged, by the triangular Leibniz rule on the rows.

Off the ends, divide every function first by \(f_i\).
The resulting ratios are units and have no branch points outside
the \(B\) points of (2). Thus \(Z_i\) has no poles elsewhere off
the ends. At each of the \(B\) points its order is at least
\(-r(r-1)/2\), since each application of \(D_q\) costs at most
one order there. The same holds for every conjugate.

At the two ends the derivation cannot lower order. For any
\(j\) in the circuit we get, for every choice of branches,
\[
                 \operatorname{ord}_a Z_i\ge
             \max(0,\operatorname{ord}_a(f_i/f_j)).
\]
Indeed use \(W_i\) for the first bound and the proportional
\(W_j\) for the second. Apply the norm identity to both \(Z_i,Z_j\).
Their orders are nonnegative at both ends, and at either end the
sum of orders dominates the absolute order of \(f_i/f_j\). Hence
\[
                        R\le(L-1)(L-2)B .
\]
Together with (1),(2) this gives \(R=0\), proving the lemma.

The proof did not require a bound on the degree of the splitting
field, simplicity of all eigenvalues, or a bound on \(b_i\).
Counting branch points for each whole matrix instead of ratios in
circuits would lose the comparison (2).
