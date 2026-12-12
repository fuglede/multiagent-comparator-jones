# An end power in a quotient of the four-strand braid group

Write \(a,b,c\) in order and let
\[
            \Gamma_d=B_4/\langle\!\langle a^d\rangle\!\rangle,
                   \qquad d\ge2.
\]
Thus every conjugate of a standard generator has order dividing
\(d\) there. This includes \(b,c\).

**Theorem (paper proof with a cyclic Laurent certificate).** Let
\(\beta\) be a four-braid closing to a knot with unit Jones polynomial.
Mirror to positive writhe \(w=1,3,5\). If its image in \(\Gamma_d\)
is conjugate to \(g c^n\) for any three-braid \(g\) on the first
three strands, then the following restrictions hold.

| \(w\) | allowed \(n\bmod d\) |
|---|---|
| 1 | \(1,-1\) |
| 3 | \(1\) |
| 5 | \((d,n\bmod d)=(2,1),(3,2),(6,5)\) only |

The exponent and writhe in this table are signed **after** mirroring.
The hypothesis is a word identity in the quotient. There is no
requirement that the braid be conjugate to such a word in \(B_4\).

For example, select any occurrence of a run of \(c\)'s with net
exponent \(n\). If the other runs have a common divisor \(d\ge2\),
erase those runs to get the required identity. Some consequences are

* The exponents of all the end runs have gcd one. This holds for
  either end of every conjugate word, by a half turn of the disk.
* At writhe five the other runs cannot have common divisor four,
  five or any common divisor greater than six, regardless of \(n\).
* In a presentation \(g_1 c^m g_2 c^n\) with both \(g_i\)
  arbitrary three-braids and \(|m|\ge|n|\ge2\), writhe one or three
  forces \(|m|=|n|+1\). Writhe five forces \(|m|\le6\).
  The earlier [two-crossing result](four-strand-two-crossings.md)
  handles the different situation \(|m|=|n|=1\).

The same test applies after deleting powers of arbitrary conjugate
half twists, including twists involving the other generators.
The [twist-splitting theorem](four-strand-twist-splits.md) combines
the two orders \(|m|,|n|\) with a rigidity argument to bound their
size in terms of the trace of \(g_1 g_2\).

## Eliminating the unknown three-braid

Use \(y=-t,\ \rho=y+y^{-1},\ H=1-\rho,\ j=-(w+1)/2\),
\(T=(1-y)(-y)^j\), with a bar for inversion of \(y\).
At any nontrivial \(d\)-th root \(y\), both Burau blocks factor
through \(\Gamma_d\). Indeed each generator matrix satisfies
\((X-I)(X-y I)=0\), and the roots are distinct.
We can therefore compute the [four-strand trace](four-strand-unitary-obstruction.md#the-two-blocks)
on \(g c^n\), keeping the target \(T\) of the original braid. If
\(\tau\) denotes the reduced Burau trace of \(g\) and \(z=y^n\),
the identity is
\[
                         (\tau-\rho)(H+z)=T .                          \tag{1}
\]
To see this, both sides of the claimed trace factorization are
affine in \(z\) before imposing unit Jones. For \(n=0\) the
standard and folded traces are \(1+\tau,\tau\). For \(n=1\)
use positive stabilization, which multiplies the loop-restored
trace after removing the vertical factors by \(1-y^{-1}\).
Equivalently the [equal-sign calculation](four-strand-equal-sign.md#removing-the-trace)
gives the stabilized trace \((1-y)(\tau-\rho)/t\).
Thus the two values are \((\tau-\rho)(H+1)\) and
\((\tau-\rho)(H+y)\). This proves (1).

The writhe of \(g\) is \(w-n\bmod d\). Three-strand reciprocity
gives \(\tau=y^{w-n}\bar\tau\), for example by the
[diagonal calculation](four-strand-exchange.md#a-reciprocal-equation).
This identity specializes even at singularities of a basis change,
as it holds for Laurent polynomials. Also \(\bar T=-y^w T\).
Multiply the conjugate of (1) by \(y^w/z\) and eliminate \(\tau\).
We obtain
\[
  F_w(y,z)=\rho(z-y^w)(H+z)(H+z^{-1})
                 +T\big(zH+1+y^{2w}(H+z)\big)=0 .                     \tag{2}
\]
No division by \(H+z\) is used. At \(y=1,\ z=y^n\) this equation
holds automatically. Consequently
\[
                       F_w(y,y^n)=0\bmod (y^d-1) .                     \tag{3}
\]
Here all \(d\) roots are used, including the imprimitive ones.

## Writhe one or three

Direct expansion gives
\[
           z F_w(y,z)=\rho H(z-y)^2(z-y^{w-2})
                         \qquad (w=1,3).
\]
At a primitive \(d\)-th root the scalar can vanish only for
\(d=4,6\). Otherwise this gives the first two rows immediately.
At \(d=4\) use the root of order two, which forces \(n\) odd.
The [fixed-line determinant derivative](four-strand-fourth-classes.md#a-single-end-run-modulo-fourth-powers)
then excludes \(n=-1\bmod4\) for writhe three.
At \(d=6\) use orders two and three together to get precisely
the required restrictions.

There is also a trace test. Let \([d]_y=1+y+\cdots+y^{d-1}\).
In the ordinary residues the following congruences hold:
\[
\begin{array}{c|c|c}
 w&n\bmod d&\tau\bmod [d]_y\\ \hline
 1&1&1+\rho\\
 1&-1&y\\
 3&1&y
\end{array}
\]
Indeed at every nontrivial root substitute \(z=y\) or \(y^{-1}\)
in (1), where the corresponding factor is \(1-y^{-1}\) or
\(1-y\). This gives a condition on the three-braid left after
the powers are removed.

## Writhe five

Write (2) as
\[
              F_5=A z^2+Cz+B-y^5 A z^{-1},\qquad A=\rho H,
\]
where
\[
        B=A-y^5\rho(1+H^2)+T(1+y^{10}H),\qquad C=-y^5\bar B .
\]
The support of \(A\) consists of five exponents in \([-2,2]\),
that of \(B\) of eleven in \([-3,9]\), and that of \(C\) of
eleven in \([-4,8]\).

Suppose \(d>12\). The eleven exponents of \(B\) are distinct
modulo \(d\). At most ten can meet the terms involving \(A\).
Thus for (3) at least one must meet a term of \(C y^n\).
We may take \(-11\le n\le13\) after changing \(n\) by a multiple
of \(d\). For every such \(n\) the whole support lies in
\([-24,28]\). If \(d>52\), (3) requires an exact Laurent identity.
Such an identity would persist modulo \(y^7-1\).

The [certificate](../scripts/four-strand-power-quotient.py) adds
the coefficients in each residue class for \(2\le d\le52\),
\(0\le n<d\), and leaves the displayed table together with
\((4,1),(4,3)\). The
[fixed-line determinant derivative](four-strand-fourth-classes.md#a-single-end-run-modulo-fourth-powers)
excludes both fourth-order cases. In particular
there is no solution for \(d=7\), excluding every \(d>52\) as
well. It also checks the factorizations for the other two writhes
with \(z\) an independent variable. Run
`python3 scripts/four-strand-power-quotient.py`.
