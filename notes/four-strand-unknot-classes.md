# A finite list of four-braid unknots at each folded trace

**Theorem (paper proof).** For fixed writhe \(w\) and fixed integral
folded trace \(\tau\), there are only finitely many conjugacy classes
of four-braids closing to the unknot. Below is a list of representatives
given by binary quadratic forms and divisors. It is exhaustive, and
every representative closes to the unknot. It can contain repetitions.

This gives a way to **certify nontriviality** in the Jones problem.
Given a four-braid knot with Jones polynomial one, mirror to \(w=1,3\)
by the [writhe theorem](four-strand-fifth-axis.md) and compute the one
integer \(\tau\). If the list is empty the knot is a counterexample.
Otherwise the only remaining nontriviality test is ordinary braid
conjugacy against this finite list. At writhe three **every unknot
admits a positive destabilization up to conjugacy**. At writhe one
every unknot with \(\tau\le2\) admits a destabilization as well.

## The list

Use \(a,b,c\) in order, uppercase letters for inverses, and \(p\)
for folding \(c\) to \(a\). Let \(M\) act on three-braids by
\[
        L=M(a)=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
        R=M(b)=\begin{pmatrix}1&0\\-1&1\end{pmatrix}.
\]
Thus \(\tau=\operatorname{tr}M(p(\beta))\) is the folded trace
at \(t=-1\). Mirroring preserves it since it conjugates these
matrices by \(\operatorname{diag}(1,-1)\). It is even for knot
closures, as the folded permutation is an odd permutation of
three letters, acting modulo two by a transvection.

### Stabilizations

For each row take the **primitive** integer solutions \((x,y)\)
of the given equation, with the indicated size bound on
\(l=x^2+y^2\). Choose any three-braid \(P\) such that \(M(P)\)
has first column \((x,y)^t\) up to sign. It exists by the Euclidean
algorithm. Include
\[
                             D P c^\epsilon P^{-1}.                    \tag{1}
\]

| \(w\) | \(D\) | \(\epsilon\) | Equation | Bound |
|---|---|---|---|---|
| 3 | \(ab\) | 1 | \(x^2-xy+y^2=1-\tau\) | \(l\le2(1-\tau)\) |
| 1 | \(ab\) | −1 | \(x^2-xy+y^2=\tau-1\) | \(l\le2(\tau-1)\) |
| 1 | \(aB\) | 1 | \(x^2-xy-y^2=\tau-3\) | \(5l^2\le9(\tau-3)^2\) |

In each row, for right side \(k\), keep just one solution per residue
\(xy^{-1}\bmod |k|\). The residue is zero for \(|k|=1\).
In particular \(w=3\) requires \(\tau\le0\), and no prime congruent
to 2 modulo 3 can divide \(1-\tau\). Indeed a primitive solution
would give a root of \(X^2-X+1\) in the residue field, impossible
at two and otherwise requiring an element of order six away from
three.

### Additional representatives at writhe one and \(\tau>2\)

For \(n\ge1\) take
\[
              G=B^n a B,\qquad J=b^{n+1} A b.
\]
Independently allow reading either word backwards. For
\(\epsilon=\pm1\), put \(W=c^\epsilon a^{z-\epsilon}\).
Include the braid
\[
                                G W J W^{-1}.                          \tag{2}
\]
To find all \(n,z\), put \(s=1\) if \(G\) was not reversed and
\(s=-1\) if it was. Set \(m=\tau-2>0\). Use one of the following
factorizations.

* If both words have the same reversal choice, put \(v=2s z+1\)
  and use
  \[
                 4m=((2n+1)v-3)((2n+3)v-3).                            \tag{3}
  \]
  Each ordered signed factor pair determines \(v\) by subtracting
  and halving, then \(z\) and \(n\).
* If just one was reversed, use
  \[
                     m=z\big((2n+1)(2n+3)z-3s\big).                    \tag{4}
  \]
  Each signed divisor \(z\) determines at most one \(n\) since
  \((2n+1)(2n+3)+1=(2n+2)^2\).

Discard nonintegral solutions and \(n<1\). At \(w=1,\tau=2\)
the **entire** list can instead be replaced by \(A c b\).

The [generator](../scripts/four-strand-unknot-classes.py) implements
these rules, also for negative writhe by mirroring. For example,

```sh
python3 scripts/four-strand-unknot-classes.py 3 -6
python3 scripts/four-strand-unknot-classes.py 1 4
```

give two and six representatives respectively, before testing
conjugacy. No braid length cutoff enters the list.

## Why these are the only families

By the Birman–Menasco reduction theorem, a four-braid unknot
admits a destabilization or an exchange move up to conjugacy.
See [Birman–Brendle, Theorem 5 in the local version](../background/papers/birman-brendle-braids/paper.txt)
and the [exchange move description on page 3 of *Obstructions to trivializing a knot*](https://arxiv.org/pdf/math/0206283#page=3).
Only the first move is needed.

After a destabilization we have a three-braid unknot. Such a braid
is conjugate to \(ab,(ab)^{-1}\) or \(aB\) by the
[three-strand reduction](three-strand-burau-reduction.md).
At positive four-strand writhe this gives exactly (1), with the
conjugator in the three-strand subgroup. Conversely all these
braids destabilize to those unknots.

An exchange presentation has form \(g c^\epsilon h c^{-\epsilon}\),
with \(g,h\) three-braids. We use the following specific parts of
the earlier exchange proofs, since detection alone would not
give the needed classification.

* When either integral lower left entry has absolute value one,
  the [unit-entry argument](four-strand-exchange.md#when-one-absolute-value-is-one)
  shows that the corresponding piece is \(a^i b^\delta a^j\)
  with \(\delta=\pm1\). Indeed central exponents other than
  \(0,-1\) are excluded there. Cycling and commuting \(a\) through
  \(c\) leaves a conjugate containing
  \(c^{-\epsilon}b^\delta c^\epsilon=b^\epsilon c^\delta b^{-\epsilon}\)
  with no other \(c\). Thus the original braid admits a direct
  destabilization.
* Otherwise the [classification in (7)](four-strand-exchange-detection.md)
  forces \(w=1\) and the pieces \(G,J\) above up to outside powers
  of \(a\) and swapping the pieces. Swapping just changes the choice
  of \(\epsilon\). The outside powers sum to zero by writhe, so moving
  them through the \(c\)'s gives (2) for some integer \(z\).

Conversely all words (2) close to unknots. To check this direction,
use the two rational tangles in the
[closing argument](four-strand-exchange-detection.md#closing-the-surviving-tangles),
allowing the extra outside powers of \(a\). In the
[exchange notation](four-strand-exchange.md#the-two-tangles), the
parameters of \(G,J\), before outside powers, are
\[
 \lambda=-(2n+1),\quad\mu=2n+3,\quad
 \tau_G-2=n+1,\quad \tau_J-2=n+2 .
\]
The lower entries are odd, so each piece moves the third strand.
Their product with the indicated exchange crossings moves both
3 and 4 and sends 3 into \(\{1,2\}\). It is odd and hence a
four-cycle. The determinant of the knot is
\[
        |\mu(\tau_G-2)+\lambda(\tau_J-2)|
             =|(2n+3)(n+1)-(2n+1)(n+2)|=1.
\]
Indeed the first-order expansion giving (4) in the exchange note
evaluates the Jones polynomial at minus one up to sign before
assuming Jones one. Opposite outside powers give cancelling
corrections to this expression. The closure is a rational knot
of determinant one, hence the unknot.

## Deriving and reducing the quadratic forms

Set \(J_0=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\)
and \(v=(x,y)^t\). The integral fold of (1) is
\[
                   M(D)(I+\epsilon v v^t J_0).
\]
Taking the trace gives the three equations. Changing the lift
of \(v\) up to sign multiplies \(P\) on the right by a power
of \(a\) and a power of \(Z=(ab)^3\), since the projective kernel
is generated by \(Z\). The former commutes with \(c\), the latter
can be removed by conjugating the whole word since it commutes
with \(P,D\). Left multiplication of \(P\) by \(D^j\) also only
conjugates (1). Thus \(v\) may be replaced by \(\pm M(D)^j v\).

For the positive definite form the size bound is immediate.
For the indefinite form put \(E=M(aB)\) and minimize \(l\) in
the orbit of \(E\). Then
\[
  0\le(\|Ev\|^2-l)(\|E^{-1}v\|^2-l)
       =(4x^2+6xy+y^2)(x^2-6xy+4y^2)
       =9(x^2-xy-y^2)^2-5l^2 .
\]
This proves the finite bound for the third row.

To justify the residue reduction write
\(k=x^2-xy+\delta y^2\) with \(\delta=\pm1\). It is nonzero for
primitive solutions. Also \(y\) is coprime to \(k\), and
\(h=xy^{-1}\bmod |k|\) satisfies \(h^2-h+\delta=0\).
Let \(\theta^2-\theta+\delta=0\), using the larger root in the
real case. Two solutions for the same \(k,h\) give a quotient
\((x-y\theta)/(x'-y'\theta)\) in \(\mathbb Z[\theta]\).
Indeed multiplying by the conjugate of the denominator gives
two coefficients divisible by \(k\), by the common residue
and its quadratic equation. The quotient has norm one.

For \(\delta=1\) the six norm-one elements are the six powers
of \(\theta\), as is seen from the positive definite equation
with \(k=1\). Multiplication by \(\theta\) acts by \(M(ab)\).
For \(\delta=-1\) the norm-one units are \(\pm\theta^{2j}\).
A positive one can be placed in \([1,\theta^2)\) by a power
of \(\theta^2\), where its trace belongs to \([2,3)\), forcing
it to be one. Multiplication by \(2-\theta=\theta^{-2}\) acts
by \(M(aB)\). This proves the claimed conjugacy reduction.
In particular each row needs at most \(2^{\omega(|k|)}\)
representatives, where \(\omega\) counts distinct primes.
Away from the discriminant the roots are simple and lift uniquely.
At the ramified prime the discriminant \(-3\) or 5 has valuation
one, allowing one root modulo that prime and none modulo its square.

## The apparent infinite family at trace two

For (2) folding turns \(W\) into \(a^z\). Without reversal the
two integral matrices of \(G,J\) are
\[
  \begin{pmatrix}2&1\\2n+1&n+1\end{pmatrix},\qquad
  \begin{pmatrix}2&-1\\-2n-3&n+2\end{pmatrix}.
\]
Reversal swaps the two diagonal entries. Taking the trace of
\(M(G)L^z M(J)L^{-z}\) gives (3) and (4). In the same reversal
case the expanded trace is
\[
       (2n+1)(2n+3)z^2+s(4n^2+2n-3)z+n^2-n+2 .
\]
The quadratic coefficient exceeds the absolute linear coefficient
by \(6n+6\), so this is at least two with equality only if \(z=0,n=1\).
In the other case (4) gives the same inequality, with equality
precisely when \(z=0\). For \(n=1\) reversing \(G\) makes no
difference. Thus only opposite choices at \(z=0\) need attention.

Take \(G=B^n a B,\ J=b A b^{n+1}=G^{-1}b\). Set
\(u=c a^{-1}\), \(v=b u b^{-1}\), \(d=u^{-1}v\). The
[fold kernel relations](four-strand-bounded-arcs-converse.md#the-free-kernel-of-folding)
give the conjugation actions
\[
      a:(u,d)\mapsto(u,u^{-1}d),\qquad
      b:(u,d)\mapsto(u d,d).
\]
In particular \(G u G^{-1}=P=u d^{-n-1}u d^{-n}\).
The braid (2) is \(P^\epsilon b u^{-\epsilon}\).
Cycling in the two cases gives
\[
\begin{array}{c|l}
 \epsilon=1 & d^{-n-1}u d^{-n} b\\
 \epsilon=-1 & u d^n u^{-1}d^{n+1}u^{-1}b
                  \ \sim\ d^{n+1}u^{-1}d^{n+1} b .
\end{array}
\]
For the last cycling use \(u^{-1}b=b d u^{-1}\).
Since \(b\) fixes \(d\), either word is conjugate to
\(u^\epsilon d^k b\) for some integer \(k\), and hence to
\(u^\epsilon b\) by conjugation by powers of \(b\) and cycling.
The half turn interchanging \(a,c\) interchanges these two classes.
Reading the whole word backwards gives the other reversal choice
with opposite \(\epsilon\), up to cycling. Reversal preserves
conjugacy and sends \(u b\) to \(b u\), so again we obtain the
class of \(u b=A c b\).

Finally the two stabilization rows at \(w=1,\tau=2\) give the
same class. For \(D=ab\) take \(P=1\), obtaining \(abC\) conjugate
to \(u^{-1}b\). For \(D=aB\) take \(P=aba\), obtaining a conjugate
of \(b A c\). This proves the trace-two assertion and finiteness
in every case.

## Consequences for Jones detection

At writhe three, \(\tau=0\) gives just \(abc\), and \(\tau=-2\)
also gives a single class since the norm has just one root
modulo three. At writhe one, \(\tau=-2\) again gives a single
class, now from the ramified prime five. Thus in each of the
[nonhyperbolic fold cases](four-strand-unitary-obstruction.md#the-other-folded-images)
there is precisely one unknot conjugacy class for its writhe and
integral trace. The list still requires a proof that a unit-Jones
braid actually belongs to it, or a braid with Jones one for which
membership fails.
