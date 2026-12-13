# First derivatives recover every cyclic linking number

**Proposition (paper proof).** Suppose the permutation \(C\) of
the \(N\)-braid \(b\) is a single cycle. Let \(T_j(t)\) be the
trace of \(b\) in the [standard block with \(j\) pairs](jones-powers-blocks.md).
Set \(T_0=1\). For \(1\le h\le\lfloor N/2\rfloor\) and any strand
\(x\), the linking number in the pure braid \(b^N\) is
\[
   \lambda_h(b)=\operatorname{lk}_{x,C^h x}(b^N)
                 =-\left.\frac{d}{dt}\sum_{j=0}^h T_j(t)\right|_{t=1}.
                                                                         \tag{1}
\]
The left side is independent of \(x\) since conjugation by \(b\)
preserves \(b^N\) and rotates the labels.

The [power test](jones-large-twisted-powers.md) at \(k=1\) thus
requires **every** pair of strands in \(b^N\) to have linking number
\(r=w(b)/(N-1)\). Equivalently the pure braid \(b^N F^{-r}\)
must have zero pairwise linking numbers. This is a linear test
on the signed crossings once the permutation is known.

There is also a consequence at much smaller exponents. Under the
[prime-divisor theorem](jones-power-residues.md), whenever (2)
of that theorem applies, every linking number of \(\beta^N\)
is congruent to \(\epsilon\) modulo **\(pd\)**, one more power
of the prime than the divisor \(d=p^a\) being used.

## Computing the derivative

Work with \(t=q^2\) near \(t=1,q=1\). Let \(M\) be the direct
sum of the blocks through \(h\) and let \(\rho\) be its
specialization on the symmetric group. For every pure braid \(u\)
we have
\[
      M(u)'(1)=\sum_{x<y}\operatorname{lk}_{xy}(u)
                         (I-\rho((xy))).                            \tag{2}
\]
Indeed a squared generator acts by
\((I+qE_i)^2=I+(q-q^3)E_i\), whose \(t\)-derivative is
\(-E_i(1)=I-\rho((i,i+1))\).
The derivative is additive on pure braids and equivariant under
conjugation since pure braids specialize to the identity.
Conjugates of squared generators generate the pure group, since
adding the square relations to the Artin presentation gives the
symmetric group. Linking numbers have the same transformation rules
and a positive generator square contributes one on its pair.

Since \(\rho(C)^N=I\), differentiation and cyclicity give
\[
              N\operatorname{tr} M(b)'(1)
                  =\operatorname{tr}(\rho(C)M(b^N)'(1)).
\]
By the [subset character calculation](jones-powers-blocks.md#the-cycle-traces-at-1),
\(\operatorname{tr}\rho\) counts fixed \(h\)-subsets.
There are none for \(C\). The permutation \(C(xy)\) splits
the cycle into two, with lengths the two directed distances
between \(x,y\). Each directed distance equal to \(h\) gives
one fixed subset. Thus the sum against linking numbers in (2)
counts exactly the \(N\) ordered pairs \((x,C^h x)\). When
\(2h=N\) each unordered pair contributes twice, as it should.
This proves (1).

## The extra prime factor

Write \(a=b^{n/d}\). The residue theorem and (1) imply
\[
              \lambda_h(a)\equiv(\epsilon-Nm)/d\pmod p
\]
for every distance. The calculation uses the integral \(t\)
derivative, so it works at two as well. Since
\(\beta^N=F^{mN}(a^N)^d\), any fixed pair has linking number
\(mN+d\operatorname{lk}_{xy}(a^N)\), proving the claim.

## Direct evaluation and conjugation

During one traversal of \(b\), count a crossing of strands \(x,y\)
with its sign in a bucket indexed by their **smaller cyclic distance**
in the final permutation. Let the totals be \(s_h\).
On concatenating \(N\) copies, the cyclic group rotates each
pair in its orbit. Every crossing contributes once on each pair
of a full orbit and twice on each pair in an orbit of size \(N/2\).
Consequently
\[
                 \lambda_h(b)=
          \begin{cases}s_h/2&2h<N,\\ s_h&2h=N.\end{cases}
\]
The [single-braid checker](../scripts/jones-power-test.py)
uses this formula before the Laurent computations.

Uniform linking permits a useful change of representative.
Suppose \(\gcd(r,N)=1\) and \(\lambda_h(b)=r\) for all \(h\).
Conjugate to make the permutation that of the \(r\)-th power of
the rotation, \(D=(\sigma_1\cdots\sigma_{N-1})^r\). Now
\(b=uD\) with \(u\) pure. The vector of linking numbers of
\(b^N D^{-N}\) is the cyclic sum of the vector of \(u\) under
the induced action on unordered pairs. Its vanishing says exactly
that the coordinates sum to zero on every orbit. Any integer vector
of sum zero on a cycle is \(v-Cv\) for an integer vector \(v\),
by taking partial sums. Realize \(v\) by a product of conjugates
of signed generator squares. Conjugating \(b\) by this pure braid
(with the inverse on the left) leaves \(u'D\) where \(u'\)
has **all** linking numbers zero. The test therefore lets one
remove the entire pairwise linking part of the perturbation
before studying higher terms.
