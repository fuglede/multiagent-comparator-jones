# Large twisted powers on five strands and the Jones kernel

**Theorem (paper proof).** Let \(F=(\sigma_1\sigma_2\sigma_3\sigma_4)^5\).
For \(n>150\), any \(m\in\mathbb Z\), and any five-braid \(b\),
suppose
\[
                        \beta=F^m b^n
\]
closes to a knot. Write \(B,C\) for the reduced Burau and
one-through-strand matrices over \(\mathbb Q(t)\), of sizes four and
five respectively. Then \(V_{\hat\beta}=1\) if and only if, for
some \(\epsilon=\pm1\),
\[
             \beta^5 F^{-\epsilon}\in
                  K=\ker B\cap\ker C .                              \tag{1}
\]
In this case \(w(\beta)=4\epsilon\). The cutoff is independent of
the word length **and** of the number of full twists.

Consequently, for **every** fixed \(n>150\) coprime to five,
unknot detection in this family (allowing all \(b,m\)) is
equivalent to \(K=1\). If the common kernel is nontrivial, even
at a single such exponent there are counterexamples of arbitrarily
large genus. This does not decide faithfulness or general detection.

The key is to view the trace equation as a relation between ten
algebraic functions. A Wronskian bounds growth at zero and infinity
by ramification of the eigenvalues of the **base** braid. The
discriminants bound this ramification in terms of the same growth
rates without the factor \(n\). The argument below proves the
needed function estimates directly.

## The ten functions

The permutation of \(b\) is a five-cycle and \(5\nmid n\).
The [power residue theorem](../Proofs/FiveStrandPrimePowerTwists.lean)
`powerExponent_dvd_thirtySix_or_writhe_abs_four_of_unitJones_fullTwisted_power`
gives \(|w(\beta)|=4\), since \(n\nmid36\). For negative writhe
take the inverse braid (mirror with orientation reversed),
replacing \(m,b\) by \(-m,b^{-1}\). This preserves unit Jones.
Put \(w=w(b)\), so
\[
                       nw+20m=4.                                    \tag{2}
\]
In particular \(w\) is even and \(5\nmid w\).

Use the [five-strand Laurent convention](five-strand-second-block.md).
Denote the eigenvalues of \(B(b),C(b)\) by \(\lambda_i\)
and \(\eta_j\). The determinants are \(t^w,t^{2w}\) since a
positive crossing has eigenvalue \(-t\) once and twice, respectively,
and all other eigenvalues 1. The [full twist](five-strand-full-twist.md)
acts by \(t^5,t^8\). The Jones equation with \(s=t+t^{-1}\) is
\[
           s^2-1+s\,t^{5m}\sum_i\lambda_i^n+
                         t^{8m}\sum_j\eta_j^n=t^{-2}.
\]
Thus the following functions sum to zero. Call the two sets of
five terms packets.
\[
 \begin{split}
  f_0&=1+t^2,\qquad
  f_i=(1+t^2)t^{5m-1}\lambda_i^n\quad (1\le i\le4),\\
  g_j&=t^{8m}\eta_j^n\quad(0\le j\le4).
 \end{split}                                                        \tag{3}
\]

At \(t=1\) the representations factor through the symmetric group
since every generator squares to the identity there. For \(B\)
we have the four nontrivial fifth roots of unity on the subspace
of coordinate sum zero. For \(C\) the trace on \(b^n\) is zero
by the equation at 1. The only rational relation on the five
fifth roots is a multiple of their sum, so each occurs exactly
once. Thus both spectra of \(b\) are simple at 1. Take analytic
branches there, indexing so the two packets of (3) have values
\(2\zeta^i,\zeta^j\) for \(\zeta=e^{2\pi i/5}\).

**No identically zero subsum splits a packet.** At 1, each
coefficient of \(\zeta^i\) in a subsum is \(2a_i+b_i\), with
\(a_i,b_i\in\{0,1\}\). If all these integers agree then all the
\(a_i\)'s agree, and all the \(b_i\)'s agree.

## Orders and reciprocal spectra

At any nonzero finite parameter the eigenvalues are finite and
nonzero by integrality over the Laurent ring of both the matrices
and their inverses. Off the finitely many discriminant zeros they
are locally analytic. Around any exceptional point, including
0 and infinity, a cycle of length \(l\) in local monodromy is made
single-valued by taking an \(l\)-th root of the local coordinate.
On this cover the root is meromorphic across the missing point.
Indeed the polynomial root bound gives at most a pole's growth
and hence a Laurent expansion with finite principal part.
Use orders measured in the original coordinate, so members of a
cycle have the same order, in \(\frac1l\mathbb Z\). In particular
**the multiplicity of an order times that order is an integer**.

List the growth exponents at infinity of \(\lambda,\eta\) as
\[
       a_1\le\cdots\le a_4,\qquad c_1\le\cdots\le c_5 ,
\]
where the exponent is minus the order, so \(\sum a_i=w\) and
\(\sum c_j=2w\). The multisets of orders at **zero** are exactly
these lists too. Here is the duality argument. In the two blocks
the matrices at \(t^{-1}\) are similar to the inverse transposes
at \(t\), with the same simultaneous change of basis for every
generator within a block. For Burau use the tridiagonal matrix
with diagonal \(1+t\), superdiagonal \(-1\), subdiagonal \(-t\),
as in the [four-strand form](four-strand-burau-lattice.md).
Each generator identity follows from its single changed row.

For \(C\), before the diagonal grading change let \(z^2=t\).
A crossing is \(I+zE\) with \(E\) the elementary cap operation
at loop weight \(d=-z-z^{-1}\). Its inverse is \(I+z^{-1}E\)
since \(E^2=dE\). In the five states consisting of two cups
and one free strand, pair two states by gluing and giving weight
\(d\) for each closed loop. This Gram matrix is nonsingular over
\(\mathbb Q(z)\), with diagonal \(d^2\) and off-diagonal entries
of degree at most one in \(d\). Moving a cap across the join
gives its transpose with respect to the pairing, so \(E\) is
self-adjoint. This proves duality under \(z\mapsto z^{-1}\).
Transposing the state convention or changing the diagonal grading
preserves the assertion. Consequently the multisets of orders
at the two ends of each packet of (3) are opposite, except that
every \(f\) has an extra order \(-2\) at infinity.

Write
\[
 A=a_4-a_1,\quad L=c_5-c_1,\quad S=\max(A,L),\qquad
 G_B=\sum_{i<j}(a_j-a_i),\quad G_C=\sum_{i<j}(c_j-c_i).
\]
In particular
\[
 G_B=3A+(a_3-a_2)\le4A,\qquad
 G_C=4L+2(c_4-c_2)\le6L.                                           \tag{4}
\]

We can pair the expansions at the two ends **label by label**.
Indeed \(\overline{\lambda_i(1/\bar t)}=\lambda_i(t)^{-1}\)
near 1 by the duality and the distinct unit eigenvalues there,
and similarly for \(\eta\). Continue along any path from 1 to
infinity off the exceptional points and along its image under
\(t\mapsto1/\bar t\) to zero. The order comparison now uses the
same basis labels in (3). The sorted lists above need not use the
indexing at 1.

## Wronskian budget

Let \(r\le9\) be the dimension over **constants** \(\mathbb C\)
of the span of (3). For any basis from the list take the determinant
\(W\) with columns the basis functions, rows obtained by applying
\(D^k=(t\,d/dt)^k\) for \(0\le k<r\).
It is nonzero. For example, take linear combinations giving distinct
orders of vanishing at 1 by successive elimination of Taylor coefficients.
The leading Wronskian coefficient there is the product of their initial
coefficients times the Vandermonde in those orders, using the monic
falling factorials of degrees \(0,\ldots,r-1\).
All basis choices give constant multiples of \(W\).

Monodromy permutes the ten functions and hence acts with finite
order on their span. Its determinant is a root of unity, so a
positive power of \(W\) is single-valued and meromorphic on the
sphere, hence rational. Consequently the sum of orders of \(W\)
is zero, counting fractional orders as above.

At a finite nonzero point \(p\), let \(e_p\) be the sum of \(l-1\)
over all cycles on the two spectra. We claim
\[
 -\operatorname{ord}_p W\le (r-3/2)e_p\quad (r\ge2),\qquad
                   \sum_p e_p\le2(G_B+G_C).                           \tag{5}
\]
For the first inequality diagonalize the finite-order local monodromy
on the space of functions. Invariant columns are holomorphic, even
after applying \(D\). For a cycle of length \(l\) the other characters
have initial orders at least \(k/l\), \(1\le k<l\), by their
expansions on the cover. Each can lose at most \(r-1\) orders by
differentiation. The span is a quotient of the permutation space,
so one can bound all possible pole losses by including every such
character, even if some are absent. Their sum of bounds per cycle
is \((l-1)(r-1)-(l-1)/2\). For \(r=1\) there are no poles at
nonzero finite points.

For the second inequality use the two nonzero discriminants.
Within a cycle of length \(l\), pair differences of roots vanish
to order at least \(1/l\), so their squares contribute at least
\(l-1\) in all. Other pairs have nonnegative orders. The discriminant
of \(B\) has largest exponent at most \(2\sum_{i<j}a_j\) and
smallest exponent at least \(2\sum_{i<j}a_i\), by comparing each
pair at infinity and zero. Its total multiplicity of zeros on
\(\mathbb C^\times\) is therefore at most \(2G_B\). Apply the same
argument to \(C\).

At 0 and infinity \(D\) never lowers order. Put \(v_i\) equal
to the order at zero of the term with label \(i\), using all
ten labels, and write \(v(I)=\sum_{i\in I}v_i\). Since \(W\)
can use different bases at the two ends,
\[
 \operatorname{ord}_0 W+\operatorname{ord}_\infty W
 \ \ge\ \max_{I\ {\rm basis}}v(I)-\min_{I\ {\rm basis}}v(I)-10 .       \tag{6}
\]
The cost 10 allows all five factors \(1+t^2\).

The difference of the two extrema is at least the range of
\(v_i\) in **either** packet. To prove this, build a basis greedily
in decreasing order of \(v_i\), and another in increasing order.
At each cut between distinct weights, let \(H\) be the labels above
and \(J\) those below. The difference in the two counts of chosen
labels above the cut is
\[
                \operatorname{rank} H+\operatorname{rank} J-r .
\]
This is the dimension of the intersection of their spans. It is
positive whenever the cut splits either packet, since the partial
sum on \(H\) is nonzero and is the negative of that on \(J\).
Multiply these nonnegative differences by the gaps at the cuts
and sum. This proves the claimed range bound, including ties.
If \(r=9\) every proper cut has positive intersection dimension
since (3) is then the only relation up to scaling.

Within each packet the range is at least \(nA\) or \(nL\),
respectively. Combining (5),(6) with the sum of orders gives
\[
  nS\ \le\ \max_{I}v(I)-\min_{I}v(I)\
      \le\ \max(0,2r-3)(G_B+G_C)+10 .                              \tag{7}
\]
If \(r=9\) we may replace \(nS\) on the left by the range over
**all ten** labels.

## Excluding all positive spreads

For an entire spectrum of spread zero and mean growth \(h\),
its roots are the roots at 1 multiplied by \(t^h\).
Indeed the \(j\)-th elementary coefficient is Laurent with
maximum exponent at most \(jh\) and minimum at least \(jh\).
It must equal its value at 1 times \(t^{jh}\), or vanish if
\(jh\) is nonintegral. Compare the characteristic polynomials
on a cover near 1.

If \(A=0\), we have \(h=w/4\) and the first packet of (3)
sums to zero by (2). Apply the Wronskian argument to the second
packet alone. Its rank is at most four, no proper nonempty subsum
vanishes, and there is no cost 10 in (6). Thus \(nL\le5G_C\le30L\)
and \(L=0\).

Now suppose \(A>0\). Then \(A\ge2/3\). To see this only the
partitions of four into order multiplicities matter. Two distinct
singleton orders are distinct integers. For multiplicities \(1,3\),
the singleton is an integer and three times the gap is a nonzero
even integer by \(\sum a_i=w\). For \(2,2\), twice the gap is
even. This covers all partitions.

By (4),(7), \(r\le8\) would give \(nS\le130S+10\le145S\).
Thus \(r=9\). The slack in the two discriminant bounds must satisfy
\[
  4(S-A)+6(S-L)+
   (a_2-a_1+a_4-a_3)+2(c_2-c_1+c_5-c_4)
      =10S-G_B-G_C < 2/3 .                                        \tag{8}
\]
Indeed \(150S<nS\le15(G_B+G_C)+10\).

This forces double extreme orders on both sides.

* For \(B\), if either extreme occurs just once, a neighboring
  distinct singleton is separated from it by at least 1. In
  the remaining partitions \(1,3\), \(3,1\), or \(1,2,1\),
  the two outside gaps sum to \(A\ge2/3\). Thus the multiplicities
  are \(2,2\) and \(A\) is a positive integer.
* For \(C\), either outside gap is less than \(1/3\). A positive
  such gap would be between a singleton and an order of multiplicity
  at least four, since the singleton is integral. This requires
  a \(1,4\) split with gap \(1/4\), contradicting \(6(S-L)<2/3\)
  since \(S\ge1\). So both extremes have multiplicity at least two,
  and are distinct by (8). Then \(L\) is a multiple of \(1/6\).
  Since \(A\) is integral, \(A\ne L\) would already cost at least
  \(4/6\) in (8).

Consequently \(A=L=S\) is a positive integer. The two Burau
extremes are symmetric about \(w/4\). The midpoint \(p\) of
the other extremes is half-integral. For multiplicities \(2,1,2\)
use the integral gap \(L\) and \(2c_1\in\mathbb Z\). For a split
\(2,3\) or \(3,2\), the integral gap forces both endpoints to be
integers. Therefore
\[
                         |p-2w/5|\ge 1/10 ,
\]
using \(5\nmid w\). By (2) the two packets of orders at zero
have intervals of length \(nS\), with midpoints
\(0\) and \(8/5+n(p-2w/5)\), respectively. The extra term \(f_0\)
has order zero. The range over both packets is at least
\(nS+n/10-8/5\). But the right side of (7) is at most \(150S+10\).
This is impossible for \(n>150\). Thus **both spreads are zero**.

## From the spectra to braids

When both spreads vanish, the eigenvalues on \(\beta\) are the four
nontrivial fifth roots times \(t\), and all five fifth roots times
\(t^{8/5}\), by (2). Both spectra are simple, so
\[
                 B(\beta)^5=t^5 I,\qquad C(\beta)^5=t^8 I .
\]
This gives (1), with the opposite sign upon taking inverses.

Conversely, for **any** five-braid knot satisfying (1), the Burau
determinant gives \(w(\beta)=4\epsilon\). Invert if necessary.
After dividing by \(t\) and \(t^{8/5}\) respectively, the matrices
have fifth power the identity. Their spectra near 1 are therefore
constant, with multiplicities determined by the five-cycle. For
completeness the trace of \(C(1)\) on a five-cycle is zero even
without assuming Jones one. Evaluate on
\(\delta=\sigma_1\sigma_2\sigma_3\sigma_4\), which closes to the
unknot, and use conjugacy in the symmetric group. Thus the original
two traces are \(-t,0\), giving Jones one by the trace formula.

If \(K=1\), equation (1) gives \(\beta^5=F^\epsilon\) in the braid
group. The [conjugacy theorem for periodic roots, Proposition 6.3](https://www.numdam.org/article/AMBP_2011__18_1_15_0.pdf)
makes \(\beta\) conjugate to \(\delta^\epsilon\), an unknot.

If \(K\ne1\), fix **any** positive \(n\) coprime to five.
Choose \(j,m\) with \(jn+5m=1\). The common kernel is normal and
pure by the specialization of \(B\) at 1. By
[Ito, Theorems 2 and 3](https://arxiv.org/pdf/1402.2028#page=2),
for any large integer \(N\) there is \(k\in K\) above
\(\delta^{-j}F^N\) in the Dehornoy ordering. Set \(b=\delta^j k\).
Then \(b>F^N\) and \(F^m b^n>F^{m+nN}\), by left invariance
and centrality of \(F\). This last braid has the permutation and
both matrices of \(\delta\), hence closes to a knot with unit
Jones. Its genus is at least \(m+nN\) by Ito, giving the converse
and the arbitrary genus assertion. In particular a matrix identity
alone cannot be substituted for the needed braid identity without
addressing the kernel.


## Verification boundary

[FiveStrandWronskian](../Proofs/FiveStrandWronskian.lean) checks
the arithmetic proof that both spreads vanish. It measures orders
in sixtieths, since all local cycle lengths are at most five. At
each strict gap, the sum of orders up to the gap is integral in
the original units by the cycle rule. These conditions and the
determinants define `Four` and `Five`. The two crossed bounds in
`Estimate` allow \(8/5\) for the displacement at either sign of
the total writhe. The other bounds are (7) for rank at most eight
or nine and the five-term estimate when \(A=0\).

The theorem `unitJones_no_spread` takes the knot and coefficient
hypotheses and spectral data with these explicit estimates.
It derives the required writhe arithmetic and concludes that
both spreads vanish. The construction of the data and the
Wronskian estimates are paper proofs. The matrix and braid
conclusions above are also outside this Lean statement.

## Nonperiodic bases

The [general nontriviality bound](jones-large-twisted-powers.md#certifying-nontriviality)
also applies here for every \(n>150\). Indeed the zero-spread
Burau spectrum of \(b\) has the nontrivial fifth roots times
\(t^{w/4}\). The reduced denominator of \(w/4\) divides five,
since continuation around zero preserves this spectrum and thus
multiplies the phases by a fifth root. Hence \(r=w/4\) is integral
and \(nr+5m=\epsilon\) in the original signs. Consequently any
nonperiodic base passing (1) at \(n>150\) already gives a
counterexample of braid index five.
