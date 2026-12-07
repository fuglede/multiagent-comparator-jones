# Four-strand trace specialization at q = 4

The explicit trace window uses the variable \(X=A^2\) and the four
consecutive exponents starting at \((-w-3)/2\), where \(w\) is the
writhe of a four-strand knot word. Each of the five hook polynomials
has the form

\[
D(X)=\frac{4-4^{-1}}{\prod_h(4^h-4^{-h})}
      \prod_{c}(4^cX-4^{-c}),
\]

with content exponents and hook lengths as follows.

| Shape | Content exponents | Hook lengths |
|---|---|---|
| 4 | 1, 2, 3 | 4, 3, 2, 1 |
| 31 | 1, 2, −1 | 4, 2, 1, 1 |
| 22 | 1, −1, 0 | 3, 2, 2, 1 |
| 211 | 1, −1, −2 | 4, 1, 2, 1 |
| 1111 | −1, −2, −3 | 4, 3, 2, 1 |

The window multiplies the first three hook terms by \(4^w\), with
block coefficients \(1,T_3(1/16),T_2(1/16)\). It multiplies the last
two by \((-1/4)^w\), with block coefficients \(T_3(16),1\). The
definition of `traceCoefficients` states this expression directly in
the repository's Burau conventions.

Lean verifies the folded reciprocity at the two parameters and the
normalization and Jones values at \(X=16,1/16,256,1/256\). With unit
Jones, all four values are one. Sparse geometric interpolation and
the four-sample interpolation argument are proved separately. When
\(-3\le w\le 3\), the exponent window contains zero, so the four
samples also force value one at every positive rational \(X\).

Lean factors the value at \(X=1\) minus one as

\[
-\frac{256}{70161}(S-17/4)(S-4097/64),\qquad S=4^w+4^{-w}.
\]

For a knot the writhe is odd. The possibilities \(w=\pm1\) and
\(w=\pm3\) give the two roots in the factorization. The fixed-parameter
test only excludes words outside the existing unknot writhe bound.
The results concern the explicit trace expression and its evaluations.

The three modules compiled with Lean 4.36.0 using checked main-branch
dependencies and passed separate `leanchecker` replays. The audited
public theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

```sh
lake build +Proofs.FourStrandTraceCertificate:olean
lake env leanchecker Proofs.SparseGeometricEvaluation
lake env leanchecker Proofs.FourStrandFoldedParameterInverse
lake env leanchecker Proofs.FourStrandTraceCertificate
```
