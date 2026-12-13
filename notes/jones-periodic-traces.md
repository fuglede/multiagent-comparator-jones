# Repeated tangles and annular Jones detection

Take a knot diagram \(D\) in an annulus and \(D_n\) its connected
\(n\)-fold lift, with the [cover convention](jones-periodic-annulus.md).
Write \(W\) for the number of intersections with one radial cut.
Assume \(n>1\) and \(D_n\) is a knot. The cut strands can have
arbitrary orientations. We will not require the tangle between
cuts to be a braid, or even to give invertible matrices.

Even \(W\) is excluded for Jones one by the
[winding theorem](jones-periodic-annulus.md). Take odd \(W=2r+1\)
and write \(B_j\), \(0\le j\le r\), for the normalized bracket
matrices of the cut tangle in the [usual blocks](jones-powers-blocks.md).
Set
\[
 b_j=\binom Wj-\binom W{j-1},\quad
 B=\max_j b_j,\quad D_0=1+\sum_j b_j,\quad L=2D_0,
 \qquad
 H=\max\{2(L-1)(L-2)(2B^2-1),\,4(W+1)B^2\}.
\]

**Large periods (paper proof).** For \(n>H\), Jones one is
equivalent to
\[
       \operatorname{tr} B_j^n=0\quad(j<r),\qquad
       \operatorname{tr} B_r^n=1.                                  \tag{1}
\]
Thus the **full annular bracket of the lift** must equal that of
a core circle, over the integers. In particular its winding number
is one, and for \(W>1\) the top through coefficient of the **base**
must vanish identically. The bound is independent of crossings.

**Divisible periods (paper proof).** Choose a prime \(\ell>\sum b_j\).
Let \(n\) be a multiple of
\[
       M=\operatorname{lcm}(1,2,\ldots,B)\cdot
                 \operatorname{lcm}_{1\le f\le B}(\ell^f-1).
\]
There is no lower bound involving \(H\) here. Then the following
are equivalent.

* \(V_{D_n}=1\).
* The characteristic polynomials of the **base tangle** are
  \[
       X^{b_j}\ (j<r),\qquad X^{b_r-1}(X-1)\ (j=r).                  \tag{2}
  \]
* Every positive lift \(D_k\), including \(D\) itself, is a knot
  with annular bracket equal to the core circle.

In fact the first condition implies winding one even without
assuming any of the other lifts are connected. This second proof
only compares leading terms at the two ends of the Laurent
variable, using a finite residue field to prevent cancellation.

For [three intersections](jones-periodic-three.md) the stronger
equivalence already holds at every \(n\ge4\), with
no divisibility condition. The [prime power extension](jones-periodic-sparse-spectra.md)
at higher widths trades a restriction on the number of nonzero
eigenvalues for much smaller period thresholds.

At the [determinant evaluation](jones-annular-determinant.md),
condition (1) at a single power forces the core annular polynomial
on the base and stabilization of its specialized block matrices
after just \(r\) copies for \(r\ge1\).

**Topological test.** At any period \(n>1\) the lifted knot is
trivial exactly when \(D\) is a core in the solid torus, meaning
isotopic to a core in the complement of the axis. To see the
nontrivial direction, if the lift is trivial it has an invariant
spanning disk by [Edmonds' theorem, stated as Theorem 8.4.3 here](https://faculty.etsu.edu/gardnerr/Knot-Theory/Notes-Livingston/Livingston-Knot-8-4.pdf#page=2).
For the quotient surface of genus \(g\) with \(h\) intersections
with the axis, Riemann–Hurwitz gives \(0=ng+(n-1)(h-1)/2\).
There is at least one intersection since the winding is coprime
to \(n\). Hence the quotient is a disk pierced just once by the
axis. Shrinking its boundary along the disk to a small meridian
proves the assertion. Conversely lift a core isotopy.

Consequently **any noncore pattern satisfying (2) gives
counterexamples at every period greater than one**. One can
also read (2) as an equivalent version of the full detection
question when \(W\) varies. A nontrivial ordinary knot with Jones
one tied locally into a core would already satisfy (2) at \(W=1\).
The open issue is excluding noncore patterns or finding one.
The results give tests on a single copy without constructing any
of the large lifts.

## The annular trace

Cut the diagram and use its bracket in the Temperley–Lieb algebra
on \(W\) strands, giving each interior circle weight
\(\delta=-A^2-A^{-2}\) and including the scalar
\((-A^3)^{-w(D)}\). Its action on states with \(j\) pairs is \(B_j\),
a matrix over \(\mathbb Z[A^{\pm1}]\). The action for the lift
is \(B_j^n\) because writhe multiplies by \(n\). Define polynomials
\(S_0(z)=1,\ S_1(z)=z,\ S_{a+1}=z S_a-S_{a-1}\).
The normalized annular bracket with essential circle variable \(z\)
is
\[
                 P_{D_n}(A,z)=\sum_{j=0}^r S_{W-2j}(z)
                                      \operatorname{tr}B_j^n .      \tag{3}
\]
Indeed annular closure is a trace. Use the same triangular trace
test as for the [ordinary closure](jones-powers-blocks.md#the-closure-trace).
On a product of \(k\) disjoint caps the closure gives
\(\delta^k z^{W-2k}\), and the block traces are
\(\delta^k b_{W-2k,j-k}\). The claimed equality on these tests
is the expansion \(z^a=\sum_j b_{a,j}S_{a-2j}(z)\), from the
recurrence or the up/down path count. This proves (3). Since the
\(S_i\) are monic of different degrees, \(P_{D_n}=z\) is
equivalent to (1).

Set \(q=A^{-2}\) and \([a]=q^{a-1}+q^{a-3}+\cdots+q^{1-a}\).
Substituting \(z=\delta\) makes \(S_{W-2j}(z)=-[W+1-2j]\) since
\(W\) is odd. The ordinary Jones-one equation becomes
\[
                 \sum_j[W+1-2j]\operatorname{tr} B_j^n=[2].         \tag{4}
\]
All signs on the left are positive. This uses the common writhe
normalization inside the matrices, irrespective of how many
strands point backwards.

## Separation for large periods

Multiply (4) by \(q-q^{-1}\) and expand each trace in eigenvalues
\(\alpha\) of its single-copy matrix, with multiplicity. Omit
zero eigenvalues. Including 1 for the right side, the equation
uses at most \(L\) terms
\[
                          A^e\alpha^n ,
 \qquad e=\pm 2(W+1-2j)\quad\text{or}\quad e=\pm4 .
\]
Each ratio of eigenvalues has degree at most \(B^2\) by adjoining
both roots. The [splitting lemma for nonunits](jones-ratio-wronskian.md)
applies with \(t=A\) and \(E=B^2\). Thus each proportionality
class of terms already sums to zero with its signs.
If two terms are proportional, the order at zero of their eigenvalue
ratio is \((e'-e)/n\). Its denominator is at most \(B^2\) by
local monodromy. Since \(|e-e'|\le4(W+1)\), we must have \(e=e'\).
Grouping just by this exponent now gives (1). The converse
follows from (4). At \(A=1\) use the
[winding specialization](jones-periodic-annulus.md#the-annular-polynomial)
to conclude that the winding is one. When \(W>1\) the first
matrix has size one, so (1) gives \(B_0=0\) already on the base.

## No cancellation for divisible periods

First take any nonempty list \(c_i\) of fewer than \(\ell\)
nonzero algebraic numbers of individual degrees at most \(B\).
Then
\[
                        M\mid n\quad\Longrightarrow\quad
                             \sum_i c_i^n\ne0.                     \tag{5}
\]
Choose a valuation above \(\ell\) on their common number field,
normalized by \(v(\ell)=1\), using the
[prime ideal valuation, Milne, chapters 3 and 7](https://www.jmilne.org/math/CourseNotes/ANT.pdf).
Write \(\min v(c_i)=h/e\) in lowest terms with \(e>0\). Then
\(e\le B\), since for a root of a rational polynomial at least
two terms must tie in least valuation. For each minimizing index
\(c_i^e/\ell^h\) is a unit of degree at most \(B\). Its residue
is nonzero of degree \(f\le B\) over \(\mathbb F_\ell\), by
reducing a primitive integral polynomial for that unit. The
polynomial remains nonzero and the residue is a root.
Since \(\ell^f-1\mid n/e\), the residue of its \((n/e)\)-th
power is 1. Divide the sum in (5) by \(\ell^{hn/e}\) and reduce.
The answer is the number of minimizing indices, nonzero as claimed.

At either \(A=0\) or \(A=\infty\), take a common choice of algebraic
branches for all nonzero eigenvalues in (4). Their leading
coefficients are nonzero algebraic numbers of degrees at most
\(B\). Indeed substitute a leading monomial into the characteristic
polynomial and take the terms of least order. The coefficient
satisfies a nonzero polynomial of degree at most the matrix size,
with integer coefficients. Each bracket weight in (4) has leading
coefficient one. There is at most one leading term per eigenvalue
occurrence, so (5) forbids cancellation at the lowest order on
the left.

The right side has order \(-2\) at either end. Every nonzero
eigenvalue in block \(j\) must therefore satisfy
\[
              n\operatorname{ord}_a\alpha
                 \ \ge\ 2(W-2j)-2,\qquad a=0,\infty .             \tag{6}
\]
It has no other poles by integrality over the Laurent ring.
For \(j<r\) both bounds are strictly positive. All conjugates
satisfy them, contradicting the norm identity for any nonzero
eigenvalue. For \(j=r\) all eigenvalues are constant, since
all minimal polynomial coefficients are rational functions
without poles.

It remains to identify the constants. From (3) on \(D\) itself
the only possibly nonzero term is a constant multiple of \(z\).
By the winding specialization at \(A=1\) this requires
\(\lambda=1\), with coefficient one. Now every \(D_k\) is a
knot of winding one. The same specialization applied to all
powers gives \(\sum_{\alpha\text{ in } B_r}\alpha^k=1\) for
all \(k\ge1\). Vandermonde inversion on the distinct nonzero
values including 1 gives exactly one nonzero entry, equal to 1.
This proves (2). Conversely (2) gives \(P_{D_k}=z\) for every
\(k\) by (3), and again winding one gives connectedness. This
finishes the proof.

### A smaller multiplier

One may replace \(M\) by
\[
               M'=\operatorname{lcm}_{ef\le B}\ e(\ell^f-1).
\]
In the proof of (5), take the polynomial for a minimizing \(c_i\)
and use the terms tied for least valuation. Their exponents are
all congruent modulo \(e\). After extracting the smallest power
of \(c_i\) among those terms and a power of \(\ell\), their
residues therefore give a nonzero polynomial over \(\mathbb F_\ell\)
in the residue of \(c_i^e/\ell^h\), of degree at most
\(\lfloor B/e\rfloor\). All untied terms have positive valuation
after this division. Thus the residue degree satisfies \(ef\le B\),
which suffices.
