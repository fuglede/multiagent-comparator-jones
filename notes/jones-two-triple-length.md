# Bounding the number of powers in all Jones-one words on two circles

Take a three-bridge sphere for the unknot, with tangles \(M,Z\).
Let \(A,B\) be **any** two circles separating three points from
three. Fix a positive integer \(p\). Use as letters \(p\) full
twists about either circle and their inverses. Apply an arbitrary
word to \(M\), closing against \(Z\). Call each nonzero power of
one letter in the freely reduced word a syllable. Thus the
length here counts alternations plus one and does not charge
for the magnitude of an exponent.

**Theorem (paper proof).** Suppose the two partitions of the
six points differ and \(p\ge2\). There is an effective
classification of **all** Jones-one words.

* If the two through coefficients on either side both vanish
  identically, every word gives Jones one.
* Otherwise the syllable length of every Jones-one word is
  bounded explicitly by the original two circles and tangles.
  All solutions are represented by two finite alternating
  templates with the exponent tuples ranging over a finite
  union of integral affine lattices on each template.

The same assertions hold for any \(p\ge1\) and any partitions
when \(C\ge9\) below. This includes examples with single full
twists. Neither rational tangle needs a zero coefficient.
In particular the bound works for the [Torelli generators](jones-torelli.md)
on two distinct partitions, with arbitrary signs and conjugators.
It is a bound for **fixed twisting circles**. It does not bound
the number of different circles needed in that normal form.

The first alternative follows immediately from the
[two-circle equation](jones-two-triple-twists.md#a-two-dimensional-calculation),
since a zero implies mixed orientations. Hereafter exclude that
case. The key input is a necessary equation at a cube root which
retains information about the order of the twists even when both
signed exponent sums are zero.

## From the first variation to two shears

Use \(q=A_{\rm bracket}^{-2},\, t=q^2,\ S=t+t^{-1},\, D=1+S\).
As before \(P_i=p_i\pi_i\), and set
\[
  N=D\pi_A(p_B),\quad \zeta=e^{2\pi i/3},\quad
  \epsilon=(t-t^{-1})|_{q=\zeta}=\zeta^2-\zeta,\quad
  \beta=p\epsilon N(\zeta),\quad C=|\beta|^2,\quad \lambda=\sqrt C.
\]
We have \(N\) integral Laurent and \(N(1)=\pm1\) for distinct
partitions by [the permutation calculation](jones-periodic-triple-twists.md#at-one-and-at-every-prime).
Then \(N(\zeta)\ne0\) since \(\Phi_3(1)=3\), giving
\(C=3p^2|N(\zeta)|^2\ge12\) for \(p\ge2\). In general assume
\(C\ge9\).

Take the two through coordinates of each of \(M,Z\). Use
crossing-phase-free vectors throughout. Divide each pair by its
largest common power of \(\Phi_3(q)\), and evaluate at \(q=\zeta\).
Write the results as \(u=(u_A,u_B)\) and \(v=(v_A,v_B)\), and put
\[
                 U=(u_A,\beta u_B/\lambda)^t,\qquad
                 V=(v_A,\beta v_B/\lambda)^t .
\]
They are nonzero and the magnitude of each nonzero coordinate
is at least one, since before the phase change these are
Eisenstein integers.

A syllable on \(A\) acts by
\(1+(t^{-3pk}-1)P_A\). On the two through coordinates the first
becomes \(t^{-3pk}\) times itself and the second acquires the
first times \(\bar N(t^{-3pk}-1)/D\). The quotient at the
chosen point is \(p k\epsilon\) by differentiation. All these
entries are Laurent, and division by a common factor commutes
with the action. Similarly for \(B\). Thus in the scaled coordinates
the matrices are
\[
               T_A(k)=\begin{pmatrix}1&0\\-\lambda k&1\end{pmatrix},
       \qquad T_B(k)=\begin{pmatrix}1&\lambda k\\0&1\end{pmatrix}.
\]
The two off-diagonal entries before scaling were
\(-\bar\beta k\) and \(\beta k\).

For a word \(W\) put \(T_W\) for its product, and \(K(W)\)
for its signed exponent sum over the coherent circles only.
A coherent circle selects three ends with like orientations.
Let \(b=\langle Z,M\rangle(\zeta)\), a unit of modulus one
since the original closure is the unknot. Write \(x\wedge y\)
for a two by two determinant. Then Jones one implies
\[
        \bar V\wedge T_W U=\bar V\wedge U+2\lambda b K(W).         \tag{1}
\]
To see this telescope \(W-I\) in (2) of the two-circle note,
in execution order. With \(X_j\) the vector just before step
\(j\), the exact equation is
\[
 (t^{-6pK(W)}-1)\langle Z,M\rangle
   = S\sum_j(t^{-3pk_j}-1)\overline{\pi_{i_j}(Z)}\pi_{i_j}(X_j).
\]
If there is any coherent circle, its coordinate on each input
is a sign at one, so neither common cyclotomic factor is needed.
If both circles are mixed, the left side is zero and we can
cancel the two common factors, conjugating the one from \(Z\).
Divide out the common first-order zero at \(\zeta\) and use
\(S(\zeta)=-1\). This gives
\[
       \sum_j k_j\bar V_{i_j}(T_{\rm before\ j}U)_{i_j}
                               =-2b K(W).
\]
The scaling phase cancels on each coordinate pair. Taking
determinants of the successive increments proves (1).

## Reducing the endpoints

Reduce each of \(U,V\) separately. Whenever a power of one
shear decreases the magnitude of the coordinate it changes,
use a minimizing integer power. This requires only rounding
the real part of a ratio. Stop when no decrease is possible.
The sum of squared magnitudes decreases in nonnegative integers,
so the procedure terminates. Write \(U'=T_R U,\ V'=T_L V\)
for the reduced endpoints. If a shear reads coordinate \(x\)
and changes \(y\), reduction implies
\[
                  |\operatorname{Re}(y/x)|\le\lambda/2
                            \quad (x\ne0).                        \tag{2}
\]
Replace \(W\) by \(L W R^{-1}\). Since the real shears have
determinant one, the left side of (1) is unchanged when using
these new endpoints and word.

In the freely reduced new word trim an input syllable if its
read coordinate on \(U'\) vanishes, and similarly at the output
using \(V'\). This costs at most one syllable per end since the
read coordinates alternate. It leaves the determinant unchanged.
Such a letter is necessarily mixed. Indeed on a coherent cut
the corresponding tangle, even after the pure twists used for
reduction, still has three through strings. Its coefficient is
a sign at one and cannot vanish at \(\zeta\).

For the remaining word \(J\), of length \(n\), (1) becomes
\[
    \lambda\,\bar V'\wedge T_J U'=D_0+2C b K(J),\qquad
    D_0=\lambda\,\bar V\wedge U+2C b(K(R)-K(L)).                  \tag{3}
\]
If \(K(W)=0\) is known, simply drop **both** charge terms in
(3), leaving \(D_0=\lambda\,\bar V\wedge U\). This holds for
mixed circles, and often follows from the
[linear tests](jones-triple-product.md) for even \(p\).

## The bound

Let \(f(X)\) be the smaller magnitude of the **nonzero**
coordinates of \(X\), taking the only magnitude if just one
is nonzero. Assume \(n\ge2\). At the first step, (2) gives
a new coordinate of magnitude at least \(\lambda |k_1|/2\)
times the magnitude of the read coordinate. At subsequent
steps the read coordinate is the one just changed, and the
old other coordinate divided by it has magnitude at most
\(2/\lambda\). Thus each new multiplier is at least
\[
           \lambda |k_j|-2/\lambda
                        \ge(\lambda-2/\lambda)|k_j|.
\]
This maintains the ratio bound since \(\lambda\ge3\).

At the final step take the determinant with \(\bar V'\).
Relative to the product of the two read coordinates, its
magnitude is that of the difference of the final and target
ratios. The final ratio has real part of magnitude at least
\(\lambda |k_n|-2/\lambda\). The target ratio has real part
of magnitude at most \(\lambda/2\) by (2). This leaves a
factor at least \((\lambda/2-2/\lambda)|k_n|\). Combining,
\[
 |\lambda\,\bar V'\wedge T_J U'|
   \ \ge\ \frac{\lambda(C-4)}4 f(U')f(V')
       (\lambda-2/\lambda)^{n-2}\prod_j|k_j| .                   \tag{4}
\]
The right side of (3) has magnitude at most
\(|D_0|+s\sum_j|k_j|\), with \(s=2C\), or \(s=0\) when the
charge terms were dropped. Since every \(|k_j|\ge1\),
a necessary condition is
\[
 \frac{\lambda(C-4)}4 f(U')f(V')(\lambda-2/\lambda)^{n-2}
                              \ \le\ |D_0|+s n.                 \tag{5}
\]
The left side grows by a factor at least \(7/3\), the right
by at most \(3/2\) unless identically zero. Stop at the first
failure \(n_0\ge2\). Including the endpoint reductions gives
the promised bound
\[
  \operatorname{length}(W)\le n_0-1+
   \operatorname{length}(R)+\operatorname{length}(L)
               +[U'\text{ has a zero}]+[V'\text{ has a zero}].
\]

For a bound \(r\), take the two alternating strings of labels
of length \(r\). Integer syllable exponents, now allowing zero,
represent every required word. The [twist-locus algorithm](jones-twist-loci.md)
on the two templates classifies every solution. One can
interpolate with ordinary full twists at counts zero and one,
then scale the slopes by \(p\). This proves the theorem.
One can also decide if every solution is freely trivial by
free reduction with **affine functions** as exponents on each
returned lattice. A surviving list of nonzero affine functions
can all be made nonzero simultaneously, since finitely many
proper rational hyperplanes cannot cover the integer parameter
lattice. Free triviality implies actual triviality of the knot.
The converse is not required.

## Examples and checks

The [checker](../scripts/jones-two-triple-length.py) uses
\(M=(12)(34)(56), Z=(16)(23)(45)\) and \(b=1\). Supply each
circle by a boundary preparation, to be undone after twisting
on 123. Terms in output words are in execution order.
Use the default step two or set the number of full twists per
letter. All comparisons in (5) are exact. Optional interpolation
is exponential in the returned bound, so is intended for small
bounds. The bound calculation itself expands no word in the
two twists.

~~~sh
python3 -S scripts/jones-two-triple-length.py --step 1 '[3,2,4,-3]' '[2,-5,4,3]'
python3 -S scripts/jones-two-triple-length.py --step 1 --solve '[3,2,4,-3]' '[2,4,3]'
python3 -S scripts/jones-two-triple-length.py --self-test
~~~

For the first pair the through coordinates on \(M\) are
\((-q^3,-q)\), and on \(Z\) they are
\((q-q^{-1},q^5-q^3)\). Both circles are mixed. Here \(C=84\),
\(|D_0|=30\), the reductions are empty and no axis occurs.
Inequality (5) already fails at two. Since every individual
projected pairing is nonzero, a nonzero power of a single
letter changes Jones by the [one-twist formula](jones-triple-twist.md).
Thus **every nonempty freely reduced word gives Jones different
from one**, with no restrictions on powers.

In the second pair \(B\) is coherent, \(C=57\),
\(|D_0|^2=372\), and the bound is two. On the two templates
the exact interpolation returns only \((0,0)\), giving the
same detection conclusion. For this computational step the
self-test checks both solutions together with the derivative
formula against direct Laurent calculations on fixed small
examples, including powers with either sign. For even steps
the script also checks linear constraints on the two signed
totals at \(-1\) and a primitive sixth root. Two independent
constraints alone exclude nonempty reduced solutions of length
less than four, since each occurring label must occur twice.
