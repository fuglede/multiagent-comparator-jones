# Two more scalar blocks in the power test

Assume the hypotheses on a **base** \(b\) from the
[large power test](jones-large-twisted-powers.md).
Thus \(b\) induces an \(N\)-cycle, has writhe \((N-1)r\),
\(\gcd(r,N)=1\), and its traces satisfy (2) there.
These are finite conditions independent of a power exponent.
Put
\[
           U=b^N F^{-r},\qquad S_j=M_j(U)=t^{-rj(N+1-j)}M_j(b)^N .
\]
This pure braid has all linking numbers zero by the
[derivative calculation](jones-power-linking.md). In particular
\(S_j(1)=I,\ S_j'(1)=0\), with derivatives in \(t\).

**Theorem (paper proof with an exact signature certificate).**

* At \(N=6\), \(S_3=I\) in the five-dimensional fully paired block.
* At \(N=7\), \(S_1=S_2=I\). This includes the 14-dimensional
  block with two pairs. The other 14-dimensional block satisfies
  \[
                 S_3+S_3^{-1}=c(t)I,\qquad
             c\in\mathbb Z[t,t^{-1}],\quad c(t)=c(t^{-1}).
  \]
  Either \(S_3=I\), or there is a point on the unit circle with
  \[
            t+t^{-1}<-(1+\sqrt5)/2,\qquad |c(t)|>2.                  \tag{1}
  \]

In particular at seven strands any nonperiodic braid passing the
test would be a witness to nonfaithfulness of the two-pair block
together with Burau, via the nonidentity braid \(U\).
We do not infer that \(U=1\) from the matrix conditions.

## Zero sums in individual spectra

We use the [grouping in the finite test](jones-large-twisted-powers.md#the-finite-test).
Group eigenvalues of \(M_j(b)\) over an algebraic closure by
their common \(N\)-th power. In each group the eigenvalues sum
to zero for \(j\ge2\). Their ratios are \(N\)-th roots of unity.
For \(j=1\) the same holds after adjoining an extra \(t^r\).

All characteristic polynomial coefficients are integral Laurent
polynomials in \(t\). Indeed the state matrices are integral in
\(q,q^{-1}\), and the [parity conjugation](jones-power-residues.md#the-laurent-equation-in-characteristic-p)
fixes each coefficient under \(q\mapsto-q\).
The matrices are diagonalizable on a circle arc near \(q=1\)
in all the blocks used below. To see the unitarity, glue states as
in the [block formula](jones-powers-blocks.md), with
\(d=-q-q^{-1}\) and zero for loss of free ends. For \(|q|=1\)
the real symmetric Gram matrix defines a Hermitian form.
A cap is self-adjoint by gluing, and the two crossing signs are
adjoints and inverses. Definiteness on an arc follows from the
signatures below for width seven. For width six with three pairs
the leading minors, starting with size one, in the order used below
are
\[
 d^3,\quad d^4(d^2-1),\quad d^5(d^2-1)^2,\quad d^4(d^2-1)^4,
 \quad d^5(d^2-1)^4(d^2-2).
\]
In each case an identity on the arc is a Laurent identity.

## Six strands

Any zero sum of sixth roots splits into opposite pairs and equilateral
triples. Remove every opposite pair. For the three remaining
directions \(1,\omega,\omega^2\) with \(\omega^3=1\ne\omega\)
use signed multiplicities. They must be equal, giving the triples.
With five eigenvalues this gives exactly one pair and one triple.
Consequently
\[
        \det(XI-M_3(b))=(X^2-a)(X^3-b_0).
\]
The two parameters are Laurent over the integers by the separate
coefficients of \(X^3\) and \(X^2\). Their product is a Laurent unit,
so both are signed monomials. At 1, the permutation spectrum is
the spectrum on triples of six points minus that on pairs, by the
[subset character calculation](jones-powers-blocks.md#the-cycle-traces-at-1).
The orbits have lengths \(6,6,6,2\) on triples and \(6,6,3\) on
pairs. Thus \(a(1)=1,\ b_0(1)=-1\).

Write \(a=t^u,\ b_0=-t^v\). The eigenvalues of \(S_3\) are
\(t^{3u-12r}\) twice and \(t^{2v-12r}\) three times.
All first derivatives vanish since \(S_3-I=O((t-1)^2)\)
in every entry. Hence \(u=4r,\ v=6r\). All eigenvalues equal 1,
so diagonalizability on the arc gives \(S_3=I\).

## Seven strands

For a prime width each zero sum of phase ratios consists of copies
of the full set of roots of unity by the prime cyclotomic polynomial.
This gives \(S_1=I\) by the general theorem. In each of \(j=2,3\)
the list has size 14, hence splits into two regular heptagons:
\[
          \det(XI-M_j(b))=(X^7-a)(X^7-b_0).
\]
The eigenvalues of \(S_j\) are \(u,v\), each seven times, allowing
coincidence. Their product is 1, since \(ab_0=\det M_j(b)\)
and the determinant of a crossing is
\((-t)^{b_{5,j-1}}\), where \(b_{5,1}=4,\ b_{5,2}=5\).
Their sum
\[
                c=t^{-rj(8-j)}(a+b_0)
\]
is integral Laurent by the coefficient of \(X^7\). The matrix
identity \(S_j+S_j^{-1}=cI\) holds by diagonalizability on the arc.
It gives \(c(1)=2\) and
\[
        (c-2)I=(S_j-I)^2 S_j^{-1}=O((t-1)^4).                       \tag{2}
\]
Reciprocity follows by form preservation on the arc, since the
inverse and direct traces agree.

At any regular point of the circle where the Gram form has
nonzero signature, \(|c|\le2\). Otherwise the roots of
\(X^2-cX+1\) are distinct real reciprocals off the circle.
Their seven-dimensional eigenspaces are totally isotropic by
form preservation. This requires inertia \((7,7)\).

If \(|c|\le2\) everywhere on the circle, the sum of squares of
the integer coefficients of \(c\) is at most 4 by integration.
Together with symmetry and \(c(1)=2\), this leaves only 2 or
\(t^l+t^{-l}\). The second case with \(l\ne0\) contradicts
(2) by the second derivative. Thus \(c=2\), giving \(S_j=I\)
using the arc once more.

## The signature certificate

Use \(d>0\) for the table. Negating \(d\) flips all signatures
for \(j\) odd, leaving the even row unchanged. Put \(x=d^2\)
and \(z_\pm=(3\pm\sqrt5)/2\).

| Block | \((0,z_-)\) | \((z_-,1)\) | \((1,2)\) | \((2,z_+)\) | \((z_+,3)\) | \((3,4)\) |
|---|---:|---:|---:|---:|---:|---:|
| \(j=2\) | −2 | 2 | 4 | 4 | 12 | 14 |
| \(j=3\) | 0 | −2 | 4 | 12 | 14 | 14 |

Run `python3 -S scripts/seven-strand-power-forms.py` to verify
the [exact calculation](../scripts/seven-strand-power-forms.py).
It orders the states lexicographically by the list of right endpoints
in decreasing order. The first five three-pair states have the
last point free and give exactly the width-six minors above.
For each block it constructs the gluing matrix over \(\mathbb Z[d]\).
Fraction-free elimination computes the successive leading principal
minors \(D_k\), starting with \(D_0=1\). Each step takes the two-by-two
minors involving the leading pivot and divides by the preceding
pivot, the bordered determinant identity. Each division is checked
exactly. All minors factor entirely into
\[
             d,\quad x-1,\quad x-2,\quad x-3,\quad x^2-3x+1 .
\]
Thus on each displayed interval we can count the signs of the
diagonal entries \(D_i/D_{i-1}\) after symmetric elimination.
Negating \(d\) acts as claimed since the parity of the power of
\(d\) in \(D_i\) is \(ij\bmod2\).

The two-pair row is never zero on these intervals, so continuity
extends \(|c|\le2\) to the entire circle and proves \(S_2=I\).
For three pairs the only missing interval has \(d^2<z_-\),
equivalent to (1)'s bound since \(d^2=2+t+t^{-1}\). If \(|c|\)
exceeds two anywhere, it does so on an open arc and hence also
at a regular point in this interval. This proves the theorem.
