# Coefficient divisibility from one period

For an annular knot of winding one write \(M_j\) for the normalized
bracket matrix with \(2j+1\) free ends, with \(j=0\) the **lowest**
block. Consider a connected cyclic lift of period \(n>1\) with
Jones polynomial one. Suppose that on the base

* each \(M_j\) has at most two nonzero eigenvalues, counted with
  multiplicity,
* \(M_j\) is nilpotent for \(j\ge n\).

Write \(b_j,c_j\) for the first two elementary symmetric functions,
with \(c_j=0\) if there is at most one nonzero eigenvalue, and put
\[
                       D=\det(1-M_0)=1-b_0+c_0 .
\]
These are integral Laurent polynomials in \(t\), and
\(b_j(1)=[j=0],\ c_j(1)=0\), by the
[annular trace and winding formulas](jones-periodic-traces.md#the-annular-trace)
on all powers. Below divisibility by an integer means divisibility
of **every coefficient**. The strongest consequence is a
[single candidate period](#one-candidate-from-two-copies) in
the case of one eigenvalue per higher block. This holds even
when no prime power divisor of the period exceeds the highest
active index.

## Two results

**Even periods with two eigenvalues per block.** Let \(n=2m\).
Assume the indices with \(c_j\ne0\) are distinct modulo \(m\).
This is automatic for cut width at most \(n+1\), since the top
block is scalar when the width is \(2m+1\). Then
\[
 \begin{split}
     b_j&\equiv[j=0],\qquad c_j\equiv0 \pmod 2 \quad\text{for all }j,\\
                       2^{m+1-v_2(n)}&\mid D .
 \end{split}                                                       \tag{1}
\]
In fact the index restriction need only hold on the \(c_j\)
surviving modulo two.

**One eigenvalue per higher block.** Suppose now \(c_j=0\)
for \(j>0\). Call a prime \(p\mid n\) eligible if **any** of the
following holds:
\[
 \begin{gathered}
  p=2,\qquad n\text{ odd},\qquad M_{n/2}\text{ nilpotent for even }n,\\
  p\text{ odd and }2^{p-1}\not\equiv1\bmod p^2,\qquad
  p\text{ odd and }-1\text{ is not an }n\text{-th power in }\mathbb F_p .
 \end{gathered}
\]
For every eligible prime,
\[
 \begin{split}
       b_j&\equiv[j=0],\qquad c_0\equiv0 \pmod p,\\
                       p^{n-v_p(n)}&\mid D .                       \tag{2}
 \end{split}
\]
In particular a prime is always available, regardless of which
indices occur. If all primes dividing \(n\) are eligible then
\(\operatorname{rad}(n)^n/n\) divides \(D\). In this second
result \(D=0\) identically already implies the base has exactly
the core spectra, by distinct leading degrees as shown below.

For example, the [first-weight proof](jones-periodic-sparse-spectra.md)
at seven or nine intersections leaves period six uncovered for
these sparse spectra. Here both primes are eligible even with
nonzero blocks at **both** indices two and three. We get
\(7776\mid D\) and divisibility by six of all \(b_j-[j=0]\)
and \(c_0\). Thus a noncore spectrum at this period costs a
coefficient of magnitude at least 7776 in a polynomial computed
from one and two copies. Rigidity at six remains open for these
spectra when the divisibility test succeeds.

Both arguments below are paper proofs. They use the leading
degree **after reduction modulo a prime square**. Individual high
terms can disappear modulo the prime even though they are decisive
at the next digit.

## The even case

Use \(P_m(B,C)\) for the sum of the \(m\)-th powers of the roots of
\(X^2-BX+C\), and \(U_j=t^j+t^{j-2}+\cdots+t^{-j}\).
Set \(T_j=P_m(b_j,c_j)\). The Jones equation reads
\[
                   \sum_j U_j(T_j^2-2c_j^m)=1 .                   \tag{3}
\]
Use either end of the Laurent variable, writing degree for growth
there and \(-\infty\) for the degree of zero. Bars denote reduction
modulo two. Put
\[
 A_j=j+2\deg\bar T_j,\qquad C_j=j+m\deg\bar c_j,\qquad
                  L=\max_j\{A_j,C_j\}.
\]
We have \(L\ge0\) since \(T_0(1)=1\). In (3) modulo four the
squares are unchanged if their bases are replaced by any lifts of
their mod-two reductions. For the other terms lift \(\bar c_j\)
arbitrarily as well. Choose lifts with unchanged degree.

Suppose \(L>0\). At most one \(C_j\) attains \(L\) by the
index assumption. If no \(A_j\) does, the leading coefficient
in (3) is two modulo four, impossible. But for **each** \(A_j=L\)
we have
\[
                     2\deg\bar T_j\ge m\deg\bar c_j.
\]
It follows that \(\deg\bar T_j=m\deg\bar b_j\). Indeed, apart
from \(b_j^m\) the terms have shape \(b_j^{m-2k}c_j^k\).
The pure \(c_j\) term for even \(m\) has coefficient \(\pm2\),
zero here. If \(2\deg\bar b_j<\deg\bar c_j\), every remaining
term gives strict inequality the other way. In the case of
equality of these input degrees the displayed inequality excludes
any drop. In the case of strict dominance by \(\bar b_j\) the
leading term is unique.

Thus \(L\equiv j\bmod n\) for every maximizing \(A_j\).
Since \(0\le j<n\) there is just one. This time the coefficient
at \(L\) is odd, also impossible. So \(L=0\) at both ends.
It follows that all higher \(\bar c_j,\bar T_j\) vanish, and
\(\bar c_0,\bar T_0\) are constants, respectively 0 and 1 by
evaluation at one. Thus \(\bar b_j^m=[j=0]\), which proves the
mod-two part of (1). In particular this works even when the
unreduced matrix actually has a pair of eigenvalues with opposite
\(m\)-th powers.

## Odd primes with scalar higher spectra

Let \(p\) be an odd prime dividing \(n\), \(m=n/p\).
Put \(T=P_m(b_0,c_0),\ C=c_0^m\). We have
\[
                    P_p(T,C)+\sum_{j>0} U_j b_j^n=1 .             \tag{4}
\]
Bars now mean reduction modulo \(p\). If any higher \(\bar b_j\)
survives, choose an end where one grows, possible since each
vanishes at one. Then
\[
             L=\max_{j>0}(j+n\deg\bar b_j)>0
\]
is achieved at a unique index \(j\), since \(0<j<n\). Modulo
\(p\) we have \(\bar T^p\) in the first term of (4), so
\(H=\deg\bar T=L/p\). In particular \(p\mid j\) and \(H\)
is **not** a multiple of \(m\). The trace recurrence now gives
\[
                          \deg\bar C\ge 2H .
\]
Otherwise \(\bar b_0^m\) would strictly dominate all other terms
of \(\bar T\), since the degree of every monomial is bounded
by \(m\max(\deg\bar b_0,\tfrac12\deg\bar c_0)\).

In (4) modulo \(p^2\) one may again replace all inputs \(T,C,b_j\)
by lifts of their reductions with unchanged degrees. For the
trace this follows from
\[
             P_p(T,C)=T^p+p\sum_{k=1}^{(p-1)/2}
                                  d_k T^{p-2k} C^k,
         \qquad d_{(p-1)/2}=(-1)^{(p-1)/2},
\]
by the [quadratic recurrence coefficients](jones-periodic-three-weight.md#start-with-one-prime).
If \(\deg\bar C>2H\), the last term strictly dominates every
other one and has nonzero coefficient modulo \(p^2\), impossible.
Thus
\[
                  m\deg\bar c_0=2H,\qquad
            j=n/2,\qquad m\text{ even},\quad\deg\bar c_0\text{ odd}.
\]
Indeed \(2j\) must be divisible by \(n\). Hence
\(2\deg\bar b_0<\deg\bar c_0\), as strict dominance by
\(\bar b_0\) would again give a multiple of \(m\).

Write \(a,c\) for integral lifts of the leading coefficients
of \(\bar b_j,\bar c_0\). We can use \(2(-c)^{m/2}\) as
the lift of the leading coefficient of \(\bar T\).
Both leading roots for the outer recurrence are now
\((-c)^{m/2}\). The leading coefficient of (4) modulo \(p^2\)
therefore gives
\[
                         a^n+2(-c)^{n/2}=0\bmod p^2 .
\]
In particular 2 must be a \(p\)-th power of a unit modulo \(p^2\),
so \(2^{p-1}=1\bmod p^2\) by Fermat and binomial expansion.

There is one more restriction. The higher sum in (4) modulo \(p\)
has only exponents divisible by \(p\). Collect it first in the
basis \(t^e+t^{-e}\) for \(0<e<n\), with coefficients
\[
                  g_e=\sum_{i\ge e,\ i\equiv e\bmod2}\bar b_i^n
                                  \ \in\mathbb F_p[t^{\pm n}].
\]
For \(p\nmid e\) the residues \(e,-e\) modulo \(n\) force
\(g_e+t^{-n}g_{n-e}=g_e+t^ng_{n-e}=0\), hence \(g_e=0\).
The two residues are distinct, since \(p\mid n/2\) in the only
remaining case. At \(j=n/2\) take the difference between
\(g_{j-2}\) and \(g_{j+2}\), using zero outside the index range.
Both are zero, so \(\bar b_{j-2}^n=-\bar b_j^n\). This forces
\(-1\) to be an \(n\)-th power modulo \(p\), by leading
coefficients. We have excluded all eligible cases.

Consequently for any eligible odd \(p\) the higher terms vanish
modulo \(p^2\) and \(\bar T=1\). Now \(T^p\equiv1\bmod p^2\),
so the displayed recurrence gives \(\sum d_k\bar C^k=0\).
This is a nonzero polynomial relation over the finite field,
forcing \(\bar C\) constant and thus zero by evaluation at one.
Again \(\bar b_0=1\).

## From one digit to many digits

Work in the \(p\)-adic completion of the integral Laurent ring,
equivalently with compatible Laurent polynomials modulo \(p^k\).
At the lowest block the two roots \(\lambda,\mu\) lift 1 and
0 uniquely from modulo \(p\) by their unit derivatives. At each
step divide the residual by the current power of \(p\) and solve
the resulting linear equation modulo \(p\). At \(t=1\) the
specialized roots are exactly 1 and 0.

Write \(v_p\) for the largest common power exponent dividing
the coefficients, allowing infinity. It adds on products since
the mod-\(p\) Laurent ring is a domain. We have
\[
      v_p(D)=v_p(1-\lambda),\qquad
      v_p(1-\lambda^n)=v_p(1-\lambda)+v_p(n).
\]
For the latter formula raising to an exponent prime to \(p\)
leaves the valuation unchanged by the geometric sum. For an
odd prime each \(p\)-th power adds one by binomial expansion.
At two, each factor \(1+\lambda^d\) has valuation exactly one
by reduction and evaluation at \(t=1\).

In the scalar higher case all \(b_j^n\) for \(j>0\), as well
as \(\mu^n\), are divisible by \(p^n\). Thus the trace equation
gives (2). In the general even case use (3). Each monomial
of \(T_j\) for \(j>0\) has at least \(\lceil m/2\rceil\)
factors divisible by two. At even \(m\) the sole term with just
\(m/2\) factors has the additional coefficient two. Thus
\(T_j^2-2c_j^m\) is divisible by \(2^{m+1}\), as is \(\mu^{2m}\).
This proves (1).

Finally if \(D=0\) in the scalar higher case, the lowest roots
are \(1,c_0\). In \(c_0^n+\sum U_j b_j^n=0\) all nonzero terms
have distinct top degrees modulo \(n\). Thus they all vanish.
This proves the claim about core spectra.

## One candidate from two copies

Continue with at most one nonzero eigenvalue in every higher
block. Put \(J=\max\{j>0:b_j\ne0\}\), using 0 for an empty set.

**Theorem.** From just the annular polynomials of one and two
copies, either we recognize the core spectra, or there is
**at most one candidate** for a period \(n>\max(1,J)\) with
Jones one. Testing that candidate in the trace equation suffices.
This statement assumes the spectral bounds. To check the bounds
themselves one can use the single-copy characteristic polynomials.

To compute the inputs, the first two block traces give \(b_j\)
and \(b_j^2-2c_j\) by triangularity. Let
\[
  g=\gcd(\text{all coefficients of }c_0,b_1,b_2,\ldots),\qquad
  d=\min(\operatorname{ord}_{t=1}c_0,\ \min_{j>0}\operatorname{ord}_{t=1} b_j).
\]
Ignore zero polynomials. If there are no inputs to this gcd,
the equation is simply \(b_0^n=1\), requiring \(b_0=1\).
Otherwise \(d>0\). We can also exclude \(D=0\) by the final
argument above. By (2) we must have \(g>1\).

For **every** prime \(p\mid g\), including those not dividing
\(n\), there is an exact equality
\[
                      v_p(D)=n v_p(g)-v_p(n).                     \tag{5}
\]
Indeed \(b_0^n\equiv1\bmod p\) implies \(b_0\equiv1\bmod p\).
Use the same lifted roots as above. Write \(k=v_p(g)\), divide
\[
               1-\lambda^n=(c_0/\lambda)^n+\sum_{j>0} U_j b_j^n
\]
by \(p^{kn}\) and reduce modulo \(p\). The right side becomes
\[
        \overline{(c_0/p^k)}^{\,n}+
                       \sum_{j>0} U_j\overline{(b_j/p^k)}^{\,n}.
\]
It is nonzero since at least one summand survives and the top
degrees of the surviving summands are distinct modulo \(n\).
The valuation formula on the left gives (5). In particular
the polynomial obtained by dividing \(D\) by \(p^{kn-v_p(n)}\)
cannot vanish modulo \(p\).

There is also a test at \(t=1\):
\[
        \operatorname{ord}_{t=1}D\ge nd,
      \qquad\text{with equality whenever } n\text{ is even}.       \tag{6}
\]
Use the roots with values 1 and 0 over the real power series at
one. The same displayed identity applies with \(\mu=c_0/\lambda\).
Its left side has the order of \(D\) by the geometric sum and
\(1-\mu\) being units. Every term on the right has order at
least \(nd\). At even \(n\) the terms attaining that order have
strictly positive leading coefficients, since \(U_j(1)=j+1\).

If two different periods \(m<n\) pass the tests, the smaller one
must be odd by (6). Hence every prime factor of \(m\) divides
\(g\) by eligibility. For each \(p\mid g\), equation (5) gives
\[
               v_p(n)=v_p(m)+(n-m)v_p(g).
\]
Thus \(m g^{n-m}\mid n\), impossible since
\(m\,2^{n-m}\ge m(1+n-m)>n\).

**Computing the candidate.** The even candidate is
\(\operatorname{ord}_{t=1}D/d\) if it is an even integer.
For the odd candidate let \(h\) be the largest divisor of the
coefficient gcd of \(D\) supported on primes dividing \(g\).
It can be extracted by repeated gcds with \(g\). Then (5) and
eligibility give \(h=g^n/n\) for any odd hit. This expression
is strictly increasing for integers \(n\ge2,\ g\ge2\), so use
binary search. Impose \(n>\max(1,J)\), (5), (6), and for odd
\(n\) the requirement that all its prime factors divide \(g\).
The preceding argument leaves at most one integer. Even the
prime checks in (5) can use just the single equality
\(h\,n_g=g^n\), where \(n_g\) is the part of \(n\) supported
on primes of \(g\).

This extends the [uniqueness of the two small exceptions](jones-periodic-three-weight.md#the-exact-alternatives-for-proper-periods)
to every cut width under the spectral assumptions. The
[first-weight theorem](jones-periodic-sparse-spectra.md) rules
out the candidate altogether for many periods.
