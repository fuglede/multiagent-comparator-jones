# Large powers modulo full twists at every braid width

**Theorem (paper proof).** Fix \(N\ge2\) strands, and set
\[
  D=1+\binom{N}{\lfloor N/2\rfloor},\qquad L=2^N+2,\qquad
  H_N=\max\{4(L-1)(L-2)D^4,\ 5N^4D^3\}.
\]
Take any \(N\)-braid \(b\), integer \(m\), and integer \(n>H_N\).
Suppose \(\beta=F^m b^n\) closes to a knot, where \(F\) is the
positive full twist. Thus \(b\) induces an \(N\)-cycle and
\(\gcd(n,N)=1\). There is **no** bound on \(m\) or the word length.

The [sharper splitting lemma](jones-ratio-wronskian.md) permits
replacing \(4(L-1)(L-2)D^4\) in this cutoff by
\(2(L-1)(L-2)(2D^2-1)\). Indeed each eigenvalue ratio has
degree at most \(D^2\), and the rest of the proof uses only
the second part of the cutoff. For ordinary powers the
[annular method](jones-periodic-annulus.md) gives a much smaller
arithmetic bound and excludes every proper power at even width.

Write \(M_j\) for the [Temperley–Lieb blocks](jones-powers-blocks.md)
in the variable \(q=A^{-2}\), \(t=q^2\), with \(M_1\) reduced
Burau and \(b_{N,j}=\binom Nj-\binom N{j-1}\) the block sizes.
Then \(V_{\hat\beta}=1\) if and only if there are integers
\(r,\epsilon\) with
\[
  \epsilon=\pm1,\qquad nr+Nm=\epsilon,\qquad
  w(b)=(N-1)r,                                                      \tag{1}
\]
and, for every positive \(k\) coprime to \(N\),
\[
 \operatorname{tr}M_1(b^k)=-t^{rk},\qquad
 \operatorname{tr}M_j(b^k)=0\quad(2\le j\le\lfloor N/2\rfloor).        \tag{2}
\]
For each block it suffices to check \(k=1+N\ell\) for
\(0\le\ell\le b_{N,j}\). These tests concern only the base braid.

Consequences include the following.

* Unit Jones forces the **total writhe** to be \(\epsilon(N-1)\)
  and \(n\mid(Nm-\epsilon)\). In particular all ordinary powers
  (\(m=0\)) and all cases \(n>N|m|+1\) in this range are excluded.
* Once (1),(2) hold, **every** \(F^{m'}b^{n'}\) with \(n'>0\)
  and \(n'r+Nm'=\pm1\) closes to a unit-Jones knot, even at small
  exponents. Thus a single large exponent forces whole progressions.
* At \(n>H_N\), a unit-Jones example is an unknot exactly when
  \(b\) is periodic modulo the center. A nonperiodic base passing
  the test would give counterexamples of braid index exactly \(N\).
* For prime \(N\), (2) forces \(M_1(b)^N=t^{Nr}I\).
  The [five-strand theorem](five-strand-wronskian.md) proves
  more at that width, including a much smaller cutoff.

The general challenge stays open. In particular, proving that
a nonperiodic base cannot pass the test would have to address the
kernel of the generic Jones representation, as explained below.

## Splitting the coefficient relation

Define \(h_j=2j(N-j+1)\), \(w=w(b)\), and let \(\alpha\) run
over the eigenvalues of \(M_j(b)\) with multiplicity. For each
such occurrence use all the labels
\[
              (\alpha,h_j,e),\qquad
          e=N-2j,N-2j-2,\ldots,-N+2j.
\]
Include one additional block denoted by \(*\), with one eigenvalue
\(\alpha_*=q^{-w}\), \(h_*=-N(N-1)\), and labels \(e=1,-1\).
Give the extra block sign minus, all others sign plus. By the
[closure trace](jones-powers-blocks.md#the-closure-trace),
Jones one says that the signed sum of the following monomial
multiples of powers vanishes:
\[
                       q^{e+hm}\alpha^n.                             \tag{3}
\]
The number of distinct possible base functions is at most \(D\),
by telescoping the dimensions. They are Galois-stable algebraic
units over the Laurent ring. The number of terms is \(L\) by
the dimension identity in the closure calculation at \(q=1\).

By the [uniform splitting lemma](jones-power-wronskian.md), the
sum vanishes within each class of proportional terms in (3).
Fix branches and let \(v_\alpha\) be the order of \(\alpha\) at
zero. Its denominator is at most \(D\), by the local monodromy
cycle of this eigenvalue.

Take the top term \(q^N\) from \(j=0\). A proportional partner
is necessary. It comes from some other block since the powers
of \(q\) in block zero are distinct. With its data \(\alpha,h,e\),
\[
   N=e+hm+nv_\alpha,\qquad
   m=n\mu+\delta,\quad \mu=-v_\alpha/h,\quad \delta=(N-e)/h.           \tag{4}
\]
In particular \(h\ne0,\ |h|\le N^2,\ |\delta|\le2\), and the
denominator of \(\mu\) is at most \(DN^2\).

Now take **any** two proportional terms in (3), writing differences
of their labels as \(\Delta e,\Delta h,\Delta v\).
Their equal orders give
\[
       n(\Delta v+\mu\Delta h)=-(\Delta e+\delta\Delta h).
\]
The right hand side is bounded in absolute value by
\(2N+4N^2\le5N^2\). The expression in parentheses on the left
has denominator at most \(D^3N^2\). By the second bound in \(H_N\)
both sides vanish. Thus
\[
 \Delta e+\delta\Delta h=0,\qquad
     q^{h\mu}\alpha\ \text{and}\ q^{h'\mu}\alpha'
                     \ \text{are proportional}.                    \tag{5}
\]
Indeed their \(n\)-th powers are proportional, which suffices.
All rational powers can be taken on a common cover.

## Recover the shift and the individual traces

Group the **eigenvalue occurrences** by proportionality of
\(q^{h\mu}\alpha\). This keeps all labels of an occurrence together.
Take a branch at 1 with the rational powers of \(q\) equal to 1
there. Write \(\xi_\alpha\) for the value of the eigenvalue at 1.
For the usual blocks these values are \(N\)-th roots of unity by
the permutation action, and \(\xi_*=1\). Within each group the
functions \(q^{h\mu}\alpha/\xi_\alpha\) are identical, since their
ratios are constant with value 1.

By (5) no proportionality class of terms of (3) is split between
groups. Hence the signed sum in each group vanishes. Divide by the
common function to the \(n\)-th power. In the resulting identity
each ordinary block contributes
\[
     P_j\sum_{\alpha\text{ in group and block }j}\xi_\alpha^n,\qquad
       P_j=q^{h_j\delta}[N+1-2j],
\]
and the group containing \(*\) has the additional term
\(-P_*\), \(P_*=q^{-N(N-1)\delta}[2]\).
Sum these identities over groups. The
[cycle traces](jones-powers-blocks.md#the-cycle-traces-at-1)
on the \(n\)-th power are \(1,-1,0,\ldots\). We obtain
\[
                 [N+1]-q^{2N\delta}[N-1]=q^{-N(N-1)\delta}[2].       \tag{6}
\]
After possibly inverting \(q\), assume \(\delta\ge0\). The right
side has highest exponent at most 1, so the top exponents on the
left must agree. This gives \(\delta=1/N\), hence in the original
variable \(\delta=\epsilon/N\) with \(\epsilon=\pm1\).

There is only one linear relation up to scalar among all the
\(P\)'s, namely (6). Indeed for the positive shift the largest
exponents of \(P_j,\ j\ge1\), are
\[
                         N-2j(j-1)/N,
\]
strictly decreasing and all greater than \(2-N\), the largest
exponent of \(P_*\). For the negative shift use inversion. Thus
the group of \(j=0\) contains \(*\), its coefficient sum for
\(j=1\) is \(-1\), and every other ordinary coefficient sum for
\(j\ge1\) in every group is zero.

Put \(r=-N\mu\). The extra eigenvalue satisfies
\(q^{-w-N(N-1)\mu}=1\), so \(w=(N-1)r\), and (4) gives
\(nr+Nm=\epsilon\). In fact \(r\) is integral. At least one eigenvalue
in \(M_1\) is \(\xi t^r\) since the sum in the group of 1 is
\(-1\). This block is defined over \(\mathbb C(t)\). If \(r\) has
reduced denominator \(l\), then the characteristic polynomial
contains all \(l\) continuations obtained by multiplying this
eigenvalue by \(l\)-th roots of unity. At 1 all values must be
\(N\)-th roots, so \(l\mid N\). Also \(l\mid n\), and
\(\gcd(n,N)=1\) gives \(l=1\).

For every \(k\) coprime to \(N\) the same group sums of phases
hold with exponent \(k\), by the cyclotomic automorphism sending
\(\zeta_N^n\) to \(\zeta_N^k\). Restoring the common functions
within each group gives (2). For prime \(N\) no nonempty subset
of the nontrivial \(N\)-th roots sums to zero, by the prime
cyclotomic polynomial. Thus the whole Burau spectrum is the
nontrivial roots times \(t^r\), which gives the claimed matrix
identity by simplicity.

Conversely, assuming (1),(2), it follows that
\(\operatorname{tr}M_1(\beta)=-t^\epsilon\) and all higher traces
vanish. Substituting these into the closure trace gives Jones one
by (6). This direction works for **all** \(n>0\) provided the
base is an \(N\)-cycle, since (1) ensures \(\gcd(n,N)=1\).

## The finite test

For \(j\ge2\) take the eigenvalue list of \(M_j(b)\). For \(j=1\)
adjoin one extra value \(t^r\) to the Burau list. We need the sum
of the \(k\)-th powers in each list to be zero. At \(k=1+N\ell\)
it is
\[
        \sum_{\lambda} \alpha_\lambda(\lambda)^\ell,\qquad
        \alpha_\lambda=\sum_{x^N=\lambda} x ,
\]
where \(\lambda\) runs through the distinct \(N\)-th powers in
the list and the inner sum uses list multiplicities. There are
at most \(b_{N,j}+1\) values. The specified checks imply by
Vandermonde inversion that all \(\alpha_\lambda=0\). Within each
sum the ratios to one chosen entry are \(N\)-th roots of unity.
The same cyclotomic argument now gives vanishing at all positive
\(k\) coprime to \(N\). This test uses no eigenvalue computation,
since the initial power sums are just matrix traces.

## Certifying nontriviality

Write \(\omega\) for the fractional Dehn twist coefficient with
\(\omega(F)=1\). We recall why **a nonperiodic \(N\)-braid has
coefficient of reduced denominator at most \(N-1\)**.

* For a pseudo-Anosov disk braid, the denominator divides the
  number of prongs at the boundary. This number is at most \(N-2\).
  Indeed collapse the boundary to a point on a sphere. The prong
  formula \(\sum(2-p_i)=4\) gives this bound since the \(N\)
  marked points contribute at most one each and interior
  singularities have nonpositive contributions. Equivalently
  use the boundary crown area calculation of
  [Ito–Kawamuro, Definition 4.4 and proof of Proposition 4.12](https://arxiv.org/pdf/1208.1559#page=19).
* For a reducible nonperiodic braid, use its outer component
  and replace each outermost reduction disk by a marked point.
  The boundary coefficient is unchanged by its definition on
  the outer component. This gives fewer than \(N\) marked points
  since a reduction disk contains at least two. The outer action
  is pseudo-Anosov or periodic modulo the boundary twist. In
  the latter case the denominator is at most the new point
  count by the [periodic braid classification](https://www.numdam.org/article/AMBP_2011__18_1_15_0.pdf),
  since the two rotations on \(s\) strands have powers \(s\)
  and \(s-1\) equal to the full twist.

By (1), \(r\) is coprime to \(N\). For nonperiodic \(b\),
the fractions \(\omega(b)\) and \(r/N\) therefore differ by
at least \(1/(N(N-1))\). Homogeneity and the full twist rule give
\[
 |\omega(\beta)|=\left|\epsilon/N+n(\omega(b)-r/N)\right|
                  \ \ge\ n/(N(N-1))-1/N .                          \tag{7}
\]
For \(n>H_N\) this exceeds \(N-1\), hence the closure realizes
braid index \(N\) by [Feller–Hubbard, Theorem 1.1 and §2](https://arxiv.org/pdf/1708.04998#page=2).
This is also true at \(N=5,n>150\) once (1) is established.
For periodic \(b\), the \(N\)-cycle excludes a rotation fixing a
strand. Thus \(b\) is conjugate to \((\sigma_1\cdots\sigma_{N-1})^r\)
by writhe, and (1) makes \(\beta\) conjugate to one signed rotation.
Its closure is the unknot.

## The remaining test without a power parameter

At a fixed \(N\ge2\) the following two statements are equivalent.

1. Jones one detects the unknot among all \(F^m b^n\) with
   \(n>H_N\).
2. Every \(N\)-cycle braid \(b\) of writhe \((N-1)r\) with
   \(\gcd(r,N)=1\) satisfying the finite test for (2) is periodic.

Indeed, given \(b\) in the second statement, take arbitrarily large
\(n\equiv r^{-1}\pmod N\), then set \(m=(1-nr)/N\).
If \(b\) is nonperiodic this gives counterexamples by (7).
In particular the test provides a sufficient counterexample
criterion involving only a **single base braid**. The first large
example need never be expanded.

A nonidentity element of the common kernel of the \(M_j\)'s would
imply failure of both statements. The kernel is normal, pure by
\(M_1(1)\), and has zero writhe by the Burau determinant. Write
\(\delta_N=\sigma_1\cdots\sigma_{N-1}\). By
[Ito's unboundedness theorem](https://arxiv.org/pdf/1402.2028#page=2)
one can choose a kernel element \(u\) so that \(b=\delta_N u\)
lies above \(F^2\) in the Dehornoy ordering. Its coefficient is
at least 2 by homogenizing the order, so it cannot be periodic
with this writhe. Its matrices agree with those of \(\delta_N\),
which satisfy (2) at \(r=1\). Indeed their \(N\)-th powers
are the full-twist scalars, so each spectrum is the spectrum at
1 times \(q^{h_j/N}\). This proves the claimed implication.

At general widths (2) allows sums of eigenvalues that cancel
within higher blocks. The proof does not identify this finite
trace test with membership of a braid power in the common kernel.
At width five that identification is available by the separate
[Wronskian argument](five-strand-wronskian.md).

## Smaller tests and Lean verification

In the [finite test](#the-finite-test) one may replace the step
\(N\) by its radical \(R=\prod_{p\mid N}p\). The powers tested
are coprime to \(N\) in either case. The proof with \(R\)-th
powers in place of \(N\)-th powers works because the coprimality
conditions are identical. In fact one can test \(1+R\ell\) for
**any** consecutive range of as many \(\ell\)'s as list entries.
The distinct values \(\lambda\) are nonzero, so shifting the
Vandermonde multiplies each column by a unit. Negative exponents
can be replaced by positive opposites for the vanishing test.
Under \(q\mapsto q^{-1}\) the spectrum is inverted by the cap
pairing, as in the [five-strand duality argument](five-strand-wronskian.md#orders-and-reciprocal-spectra).
The argument uses the gluing Gram matrix on the corresponding
state space, with zero when gluing loses free ends. The extra
entry \(t^r\) also inverts.

When \(N\) is a power of a prime \(p\), put \(P(z)=\prod(1-xz)\)
for each list including the extra entry in block one.
The condition is simply \(P\in\mathbb C(q)[z^p]\).
Indeed for \(P=\sum c_i z^i\) Newton's identities read
\[
             k c_k=-\sum_{j=1}^k c_{k-j}\sum_x x^j .
\]
If all the traces through the list length vanish away from
multiples of \(p\), induction gives the same vanishing for the
coefficients. The converse follows by solving for the last power
sum, at **all** orders. It even suffices to check positive powers
not divisible by \(p\) up to half the list length, rounded down.
The list length is divisible by \(p\) since
\((1+X)^N\equiv1+X^N\bmod p\) and the first list has length \(N\).
By reciprocity \(c_{d-i}(q)=c_d(q)c_i(q^{-1})\) for a list of
length \(d\), so the lower half of the coefficient tests implies
the upper half.

Two Lean modules cover the finite algebra on arbitrary eigenvalue
lists.

* [JonesPowerGroups](../Proofs/JonesPowerGroups.lean), theorem
  `finite_progression`, proves each group sum vanishes from the
  initial \(1+N\ell\) tests under multiplicative cancellation.
  It eliminates one unwanted eigenvalue power at a time and
  permits repetitions in the list.
* [JonesPowerSums](../Proofs/JonesPowerSums.lean) proves Newton's
  identity `newton` in a commutative ring and `finite_test` under
  cancellation by positive integers. The step \(p\) here can
  be any natural number.

The representations, cyclotomic step, duality shortening,
Wronskian argument, and topological conclusions are paper proofs.

## Checking one base braid

The [exact checker](../scripts/jones-power-test.py) takes the width
and signed, one-based Artin indices in multiplication order. For
example,

```sh
python3 -S scripts/jones-power-test.py 5 1 2 3 4
python3 -S scripts/jones-power-test.py 4 1 2 2 2 3 -2 -2
python3 -S scripts/jones-power-test.py --self-test
```

The first base passes and is periodic. The second fails the [linking test](jones-power-linking.md) at
distance one, even though this base itself closes to an unknot
by destabilizing the conjugated third crossing. A failed test
rules out the **large twisted powers**. It makes no claim about
a small exponent.

The script uses sparse Laurent arithmetic and the shortened tests.
For a passing base it compares \(b^N\) with \(F^r\) on the free
generators using the [faithful Artin action, §1.3](https://www.numdam.org/article/AMBP_2011__18_1_15_0.pdf#page=10).
If they differ, it gives the first differing generator and a
power and twist for independent verification. This power only
needs to exceed \((N-1)(N(N-1)+1)\), by (7) and the all-exponent
sufficiency of (1),(2). The bound \(H_N\) is used for necessity.
Block dimensions and free word sizes can grow quickly, so the
checker is intended for individual inputs.

The self-test checks both signs of rotation up to conjugacy and
all nontrivial full-twist traces in widths two through seven.
It also checks the [Bigelow insertion](../Proofs/FiveStrandBigelowInsertion.lean).
Both Burau tests pass on that input and the first test of the
other block fails with leading term \(-q^{72}\). These are
implementation checks separate from the proofs.

For exponents with a [large prime divisor](jones-power-residues.md)
there is a second, independent writhe argument. Its threshold for
a prime divisor is just \(N+1\), and it bounds ordinary powers by
\(\operatorname{lcm}(N-1,N+1)\) without a large-divisor assumption.

At [six and seven strands](jones-small-power-blocks.md) the test
forces additional full-twist matrix identities by combining the
linking calculation with a signature bound.
