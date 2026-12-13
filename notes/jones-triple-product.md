# An additive Jones test for products of triple twists

Use the [bridge matchings](jones-torelli.md) \(M,S\) on \(2m\)
points giving the unknot, \(m\ge3\). On the \(M\) side apply,
in any order, conjugates of powers \(F^{2k_j}\), where
\(F=(\sigma_1\sigma_2)^3\) and \(k_j\ne0\). The conjugators
are arbitrary boundary braids and may move all \(2m\) points.
Write \(K\) for the knot obtained by gluing to \(S\).

Call a factor coherent if the selected triple consists of three
ends of the same parity in the original diagram, and mixed
otherwise. This is the orientation test on the unknot since
the orientation signs alternate and every inserted conjugate
is pure. Write \(\eta_j=1\) for coherence and 0 otherwise.

**Theorem (paper proof).** Suppose all \(k_j\) have the same sign.
At **three bridges**, if
\[
           \sum_{\eta_j=1}|k_j|>\sum_{\eta_j=0}|k_j|,
\]
then \(V_K\ne1\). This allows arbitrarily many overlapping twists.
In case of equality, Jones one would require the one-twist
value at a primitive sixth root to be \(-1\) for every factor.

At **any bridge number**, if the \(k_j\) are even, have the same
sign, and at least one triple is coherent, again \(V_K\ne1\).
In fact the signed sum of the coherent \(k_j\) must vanish for
Jones one when all \(k_j\) are even.

These follow from necessary equations which apply also to
arbitrary signs. At three bridges the [Torelli reduction](jones-torelli.md)
puts *every* Jones-one candidate in the product form, with
no guarantee on the signs or on coherence.

## One twist per conjugator

For each \(j\) use the original unknot and put in just **one**
positive full twist with that conjugator, omitting all other
factors. Let \(W_j(t)\) be the resulting knot polynomial.
Put \(\partial=t\,d/dt\) and \(\omega=e^{\pi i/3}\).
Then
\[
   \partial V_K(t)=3\sum_j k_j(4\eta_j-1+W_j(t)),
                          \qquad t=-1,\ \omega .                  \tag{1}
\]
If all \(k_j\) are even then also
\[
                       \partial V_K(i)=12\sum_j k_j\eta_j.        \tag{2}
\]
For the proof use the transported three-through projector \(P_j\)
in the [normal form equation](jones-torelli.md#the-jones-equation-on-this-normal-form).
Each factor is
\[
           t^{12k_j\eta_j}\big(I+(t^{-6k_j}-1)P_j\big)
\]
with \(P_j\) regular at the three points in question, since its
only possible denominator is \(1+t+t^{-1}\). At either point of
(1) all factors become identity. On differentiating the product
and gluing to \(S\), each contribution is
\(12k_j\eta_j-6k_j Y_j\), where \(Y_j=\ell(P_jM)\).
As \(t^3=-1\), the [one-twist formula](jones-triple-twist.md#two-channels-and-two-evaluations)
gives \(W_j=1-2Y_j\). This proves (1).

At \(i\) all factors again become identity when every \(k_j\)
is even. In the annular cut around the \(j\)-th twisting disk
the projected contribution is \(Y_j=(t+t^{-1})a_j\) with
\(a_j\) Laurent, regardless of bridge number. Indeed cut out
the ball carrying the three parallel strands and regard the
entire rest of the knot as a six-ended tangle. Thus \(Y_j(i)=0\),
giving (2).

## Why three bridges improve the bound

At any width the possible \(W_j(\omega)\) are
\[
                         1,-1,\ \pm i\sqrt3,\ 3,-3 .              \tag{3}
\]
In fact the mod-three Fox action of one full twist differs
from identity by rank at most two. It acts on a triple of
colors by reflection about their alternating sum, fixing the
constant line. Conjugation preserves this rank bound.
Starting from the complementary matching color spaces of
the unknot, the intersection dimension modulo constants is
therefore at most two after insertion. Use the
[Lickorish–Millett formula](https://web.math.ucsb.edu/~millett/Papers/1986Millett6LickorishCommMathHelv.pdf)
for the mod-three coloring dimension, or its double branched
cover interpretation.

For \(m=3\) we claim that \(-3\) is **impossible**. In the
coordinates of the chosen cut let \(u,v\) be the straight
coefficients of the two rational tangles, in phase-free
coordinates. By the rank-one gluing formula,
\[
                     |Y_j(\omega)|^2=|u|^2|v|^2 ,
\]
since \(t+t^{-1}=1\) at \(\omega\). Each squared norm is at
most three. Indeed the full vector has norm squared
\(\delta^2=3\) by reflected cancellation. The through line
has weight one, and the other block has a positive definite
form since \(G\) in the [gluing calculation](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings)
has eigenvalues \(-\sqrt3\pm1\), both negative. In that block
\(\operatorname{tr}(B^\dagger B)\) is a sum of squares in a
basis orthonormal for \(-G\).

Furthermore each squared norm is of the form \(x^2+xy+y^2\)
for integers \(x,y\). Indeed the powers of \(q\) in any one
matching coefficient have a common parity. Each nontrivial
cap reconnection changes the parity of the number of cycles
in gluing to the target matching, and contributes an odd
power of \(q\). A crossing preserving an existing cap only
contributes an even power. Equivalently, all matchings pair
odd ends with even ends, and reconnecting multiplies this
bijection by one transposition. Thus up to a phase the value
is in \(\mathbb Z[\omega]\). The norm cannot be two since it
is a square modulo three. It lies in \(\{0,1,3\}\).

If \(W_j(\omega)=-3\) then \(Y_j(\omega)=2\), requiring product
of squared norms four. This is impossible. Hence each real part
in (3) is at least \(-1\) at three bridges. The coherent terms
in (1), after removing the common factor three and the common
sign, contribute at least \(2|k_j|\) each, and the mixed terms
at least \(-2|k_j|\). This proves both the strict bound and
the equality condition.

At any bridge number the same bound works if none of the
one-twist determinants is divisible by nine. More generally
for an all-coherent collection of one sign, every \(W_j(\omega)\)
would have to equal \(-3\) by (1),(3) for the result to have
Jones one.

## Checks

The [script](../scripts/jones-triple-product.py) reads pairs of
an integer \(k_j\) and a list of signed twists in execution
order. It reports (1) at both roots, in the basis \(1,\omega\)
at the sixth root, and (2) when applicable.

~~~sh
python3 -S scripts/jones-triple-product.py '[[7,[2,4,3]],[-1,[2,3]]]'
python3 -S scripts/jones-triple-product.py --self-test
~~~

For this input the derivative at \(-1\) is zero but the other
one is \(42+42\omega\). The self-test compares to direct
Laurent differentiation at three, four and five bridges.
In the test itself the exponents \(k_j\) enter linearly, so
the cost of expanding their powers is avoided.
