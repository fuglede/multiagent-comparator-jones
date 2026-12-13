# Large prime divisors force extremal writhe at every width

**Theorem (paper proof).** Let \(N\ge2,\ n>0,\ m\in\mathbb Z\).
Let \(F\) be the positive full twist on \(N\) strands. Suppose
\(\beta=F^m b^n\) closes to a knot with normalized Jones polynomial
one. Assume \(d=p^a\mid n\) is a positive power of a prime, with
\(d>N+1\).

* Always \(Nm\equiv\epsilon\pmod d\) for a sign \(\epsilon=\pm1\).
* If \(d\) is **prime**, a **power of two**, or **greater than
  \(N(N+1)\)**, then
  \[
                 w(\beta)=\epsilon(N-1).                           \tag{1}
  \]
  Moreover for the [standard blocks](jones-powers-blocks.md),
  coefficientwise in \(\mathbb F_p[t,t^{-1}]\),
  \[
  \begin{split}
      \operatorname{tr} M_1(b^{n/d})&=-t^{(\epsilon-Nm)/d},\\
      \operatorname{tr} M_j(b^{n/d})&=0
                   \quad (2\le j\le\lfloor N/2\rfloor).
  \end{split}                                                       \tag{2}
  \]

For ordinary powers there is a bound with no large-divisor
hypothesis at all. If \(m=0\), **every prime power \(d\mid n\)
divides \(N-1\) or \(N+1\)**. In particular
\(n\mid\operatorname{lcm}(N-1,N+1)\).
For \(d=2^a\ge8\) in this assertion, even \(2d\mid N-1\)
or \(2d\mid N+1\).

The [annular argument](jones-periodic-annulus.md) strengthens
the ordinary-power conclusion. The width must be odd and
\(2pd\) must divide one of \(N-1,N+1\) for every \(d=p^a\mid n\).
It also covers patterns running both ways around a rotation axis.

This complements the [Wronskian theorem](jones-large-twisted-powers.md).
It gives a much lower threshold for many exponents. The price is
that the extra block information is in characteristic \(p\).

## The Laurent equation in characteristic p

Use \(q=A^{-2},t=q^2\) as in the
[block calculation](jones-powers-blocks.md).
Each matrix trace is Laurent in \(t\). To see this give a state
the parity of the sum of the left endpoints of its pairs. A
nonloop cap transition with nonzero output changes this parity.
For consecutive left endpoints it replaces the second by its
former mate, at odd distance. For consecutive right endpoints
it replaces a former left endpoint by its mate. For a right then
a left it moves one left endpoint by one place. With a free end
it either moves a left endpoint by one place or replaces it by
its mate. A left then a right must already be paired. Thus
\(q\mapsto-q\) acts by diagonal conjugation, since only the
nonloop transitions have an odd power of \(q\).

The permutation of \(b\) is an \(N\)-cycle and \(\gcd(n,N)=1\).
Write
\[
  W=w(\beta),\qquad h=(N-1-W)/2,\quad
  a_j=j+j(N-j+1)m,\quad l_j=N+1-2j,\quad
  X_j=t^{a_j}\operatorname{tr} M_j(b^n).
\]
Thus \(h\) is integral and \(X_0=1\). Multiplying the closure
equation by \(q^N\) gives
\[
   \sum_{j=0}^{\lfloor N/2\rfloor}
         X_j (1+t+\cdots+t^{l_j-1})=t^h(1+t).                         \tag{3}
\]
In characteristic \(p\) we have
\(X_j=t^{a_j}(\operatorname{tr}M_j(b^{n/d}))^d\), by triangularizing
over an algebraic closure and applying Frobenius. In particular its
support lies entirely in the residue \(a_j\bmod d\).

Reduce (3) further modulo \(t^d-1\). In this quotient the \(d\)-th
power evaluates the base trace at 1. The
[cycle traces](jones-powers-blocks.md#the-cycle-traces-at-1)
on \(b^{n/d}\) are \(1,-1,0,\ldots\). We obtain
\[
     1+t+\cdots+t^N
       = t^{1+Nm}(1+t+\cdots+t^{N-2}) + t^h(1+t).                    \tag{4}
\]
If \(d>N+1\), the left side covers \(N+1\) distinct residues.
On the right there are exactly \(N+1\) terms, so each residue
on the left must occur once, even in characteristic two. The two
intervals on the right tile the proper interval on the left.
Consequently the pair \((1+Nm,h)\) modulo \(d\) is either
\((2,0)\) or \((0,N-1)\). This proves the first assertion.

## A graph on the ends of the intervals

By replacing \(m,b\) with \(-m,b^{-1}\) if necessary take
\(Nm\equiv1,\ h\equiv0\pmod d\). The inverse braid preserves
unit Jones and interchanges the two tilings. On returning to the
original signs, the traces invert the parameter by the cap
pairing duality in the [finite tests](jones-large-twisted-powers.md#smaller-tests-and-lean-verification).

Return to the full Laurent equation in characteristic \(p\),
**without** reducing modulo \(t^d-1\), and multiply by \(1-t\).
Each nonzero \(X_j\) contributes at residues \(a_j\) and
\(a_j+l_j\), with nonzero Laurent polynomials there. Relabel a
residue \(x\) by \(N(N+1)-Nx\bmod d\). This is bijective. For
\(P_i=i(i+1)\) the resulting incidence table is

| Term | First label | Last label |
|---|---:|---:|
| \(X_0\) | \(P_N\) | \(P_0\) |
| \(X_1\) | \(P_{N-1}\) | \(P_0\) |
| \(X_j,\ j\ge2\) | \(P_{N-j}\) | \(P_{j-1}\) |
| right side | \(P_N\) | \(P_{N-1}\) |

We use the following property of the modulus:
\[
      0\le i<k\le N,\quad P_i\equiv P_k\pmod d
                   \quad\Longrightarrow\quad i+k=d-1 .              \tag{5}
\]
For a prime, factor the difference as \((k-i)(k+i+1)\);
the first factor is too small, and \(k+i+1<2d\).
For a power of two one factor is odd, with the same conclusion.
For \(d>N(N+1)\) there are no collisions. Thus all three
hypotheses of the theorem give (5).

Suppose there are \(u>0\) nonzero \(X_j\) for \(j\ge2\). Their
\(2u\) endpoint indices form a subset \(E\) of \([1,N-2]\)
with no repetitions before taking residues. In the table they
are paired with index sums \(N-1\), hence
\[
                              \sum E=u(N-1).
\]
An active endpoint cannot occur alone in its residue, by the
Laurent equation. By (5) its only possible other index is
\(d-1-i\). This is never 0. The special indices \(N,N-1\)
have distinct residues from each other and 0, by the three
original residues \(0,2,N+1\).
Thus the endpoints in \(E\) pair up with sum \(d-1\), except
possibly for partners at \(N\) or \(N-1\). Either both special
partners occur or neither does, by parity, and each occurs at
most once.

If neither occurs, then \(u(N-1)=u(d-1)\), impossible.
If both occur, add the two special indices before summing:
\[
       u(N-1)+2N-1=(u+1)(d-1),\qquad
                   N=(u+1)(d-N).
\]
But \(d-N>1\) and \(\gcd(d-N,N)=1\). This proves that every
higher block trace is zero modulo \(p\).

In the original residue zero there are now just the terms
\(1=t^h\), so \(h=0\) as an integer, proving (1).
In residue two we get \(X_1=-t^2\). Taking the unique Frobenius
roots gives (2). The bound on (5) matters. For example at
\(N=7,d=9,m=4\), block three has \(a_3=63,l_3=2\) and can use
exactly the same two residues as the right side when \(h\equiv0\).
The graph argument alone would not isolate \(h\).

## Small prime powers and the ordinary power bound

For **any** \(d=p^a\mid n,\ a\ge1\), equation (4) multiplied
by \(1-t\) gives equality of the following residue multisets,
with multiplicities at first only modulo \(p\):
\[
        \{0,N+Nm,h+2\}=\{N+1,1+Nm,h\}.                               \tag{6}
\]
For \(p\ge5\) this is actual equality of multisets. For \(p=3\)
the only possible exception is two triples of equal entries in
different residues. That would give \(Nm\equiv-N\) on the left
and \(Nm\equiv N\) on the right, impossible by coprimality.

Consequently for any odd prime power divisor \(d\) at least one of
\[
           N\equiv\pm1\pmod d,\qquad Nm\equiv\pm1\pmod d              \tag{7}
\]
must hold. Indeed 0 matches \(N+1\), \(1+Nm\), or \(h\).
In the last case the remaining entry 2 matches \(N+1\) or
\(1+Nm\). For \(m=0\) only the first alternative of (7) survives.

Finally take \(m=0,\ d=2^a\). Then \(N\) is odd, \(w(b)\) is
even and \(h\equiv (N-1)/2\pmod d\). For \(d=2\) there is
nothing to show. For \(d\ge4\), (6) in characteristic two requires
the symmetric difference of \(\{0,1\}\) and \(\{N,N+1\}\) to be
\(\{h,h+2\}\) modulo \(d\). In particular the first two pairs meet,
forcing \(N\equiv\pm1\pmod d\). If \(d\ge8\), then \(h\) must
be 0 for the positive residue and \(-1\) for the negative residue,
since \(4\not\equiv0\pmod d\). This proves the claimed extra factor
of two. Applying the results to each maximal prime power in \(n\)
gives the least common multiple bound.

## Lean verification

* [JonesPowerResidues](../Proofs/JonesPowerResidues.lean) proves
  `no_endpoints` for a list of distinct active indices with
  their block partners and a distinct meeting in each residue.
  It derives the parity and the two incompatible endpoint sums
  by reflecting the list. `prime_rule`, `power_two_rule` and
  `large_rule` prove (5) in the three stated cases. The first
  takes the prime divisor property for products.
* [JonesOrdinaryPower](../Proofs/JonesOrdinaryPower.lean)
  uses just the multiplicity equations in (6) at residues 0 and
  1 when \(m=0\). For any prime, the equation at 0 implies
  \(d\mid N+1\), \(d\mid h\), or \(p=2,\ d\mid h+2\).
  The equation at 1 handles the third case by parity.
  `ordinary` and `ordinary_two` give the two divisibility
  conclusions, with the appropriate congruences for \(2h\).

The trace formula, characteristic-\(p\) reduction, tiling step
and passage to these arithmetic hypotheses are paper arguments.
No sampling of braids or of prime powers enters the proof.
