# Detecting the unknot in arborescent knots at the second order

**Theorem (paper proof).** Let \(K\) be an arborescent knot. Define
\(D=|V_K(-1)|\) and \(\kappa\) by
\[
 |V_K(-e^{-i\theta})|^2=D^2+\kappa(K)\theta^2+O(\theta^4).
\]
If \(D=1\), then **either \(K\) is the unknot or \(\kappa(K)\ge48\)**.
The bound is attained by the pretzel with slopes \(-1/2,1/3,1/5\).
In particular, unit Jones detects the unknot in this class, with no
bounds on the branching, twist sizes or rational denominators.

The [crossing number theorem](jones-crossing-bound.md) expands
the cut identity over all paths in the tree. It gives the sharp
bound \(c(K)\le5\kappa(K)/24\) at determinant one.

The [rational filling test](jones-rational-fillings.md) allows
additional four-ended pieces in the same induction and gives a
finite candidate rule for fillings of an arbitrary tangle.
The [parallel insertion formula](jones-parallel-curvature.md)
extends detection to trees with many knotted parallel pieces,
including ones that admit a trivial rational filling.

For \(V_K(t)=\sum_j v_j t^j\) the coefficient is the integer
\[
 \kappa(K)=\left(\sum_j j(-1)^j v_j\right)^2
                  -V_K(-1)\sum_j j^2(-1)^j v_j .
\]
This follows by multiplication with the conjugate. It is unchanged by
mirroring or multiplying by a signed monomial. It adds under connected
sum of determinant-one knots by multiplicativity of the Jones polynomial
(also immediate by joining bracket states along a marked arc).

Here arborescent has its Conway meaning. Make a finite expression out
of rational tangles by horizontal sums, quarter turns and half twists
of adjacent ends, and glue to a rational tangle. This includes vertical
sums by rotation. See [Sikora, §§2, 5–6](https://arxiv.org/pdf/2005.08162)
for the conventions and [Kauffman and Lambropoulou](https://arxiv.org/abs/math/0202186)
for rational tangle classification. We use both numerator and denominator
closures. A rational tangle of reduced slope \(p/q\), \(q\ge0\), is
called proper here if \(q\ge2\).

The key is to **cut** a determinant-one gluing into two determinant-one
rational fillings. An exact identity for \(\kappa\) keeps the
contributions of both fillings and gives a positive correction for a
cut between two reduced trees. The only nonsplit base case that needs
an estimate is a cyclic sum of three proper rational tangles.

## Bracket coordinates at determinant one

Set
\[
 z=-A^4=e^h,\quad A^2=i e^{h/2},\quad
 s=e^{h/2}-e^{-h/2},\quad \delta=-A^2-A^{-2}=-is .
\]
We use Taylor series at \(h=0\) and evaluate along \(h=i\theta\).
Then \(s=i\theta+O(\theta^3)\) and \(A^{-4}=-e^{-i\theta}\).
Divide out common phases, which have modulus one along this arc.
In particular the writhe factor disappears from squared moduli.

Write the bracket column in horizontal and vertical matchings as
\((a,ib)\), and use \(x=(a,b)^{\mathsf T}\) below. Representatives
can be chosen with real Taylor coefficients in \(s\). Indeed the
horizontal and vertical tangles are \(e_1,e_2\) up to phase, and the
quarter turn and positive horizontal twist have representatives
\[
 S(a,b)=(b,-a),\qquad T(a,b)=(e^{-h/2}a,\ a+e^{h/2}b).
\]
These follow by swapping matchings and adding the crossing of bracket
\((A^{-1},A)\), respectively. A twist at the opposite end has the same
bracket action. Rotation gives the other adjacent choices. Inverses
supply the opposite signs. At zero these moves act by unimodular integer
matrices, and on a rational tangle \(x_0=\pm(q,p)^{\mathsf T}\).

Write \(x\oplus y\) for the column of the sum with \(y=(c,d)^{\mathsf T}\).
The [two-matching multiplication and closure](bracket-tangle-pairing.md)
give
\[
 x\oplus y=(ac,ad+bc+sbd)^{\mathsf T},\qquad
 P(x,y)=ad+bc+s(bd-ac)=x^{\mathsf T}L y,\quad
 L=\begin{pmatrix}-s&1\\1&s\end{pmatrix}.
\]
Here \(P\) is the numerator bracket of the sum divided by \(i\), with
one circle valued at one. Thus \(P(x,e_2)=a+sb\) is the denominator
bracket. Both \(a\) and \(\beta=a+sb\) multiply under sums.

The column at zero is integral. Modulo two the three matchings of
endpoints are represented by \((1,0),(0,1),(1,1)\) for horizontal,
vertical and diagonal. A closed component gives \((0,0)\). This rule
follows by checking the two moves and the sum at \(s=0\). In particular
two vertical children create a closed component, and \(P_0\) is odd
exactly when the closure is a knot. This will ensure knothood for
auxiliary fillings.

## A boundary invariant and its sign

Let subscripts denote coefficients in powers of \(s\). Put
\[
 f(x)=2(a_0 b_1-a_1 b_0)-a_0^2-b_0^2 .
\]
It is the limit of the [Hermitian form](jones-tangle-tree.md)
\[
 F(x)=\frac{|\beta|^2-(1+s^2)|a|^2}{s^2}
\]
along the unit arc, by conjugation \(s\mapsto-s\). Hence common phases
do not matter. Substitution of \(S,T\) preserves \(f\), and every
rational tangle has \(f=-1\). With \(H_x=a_0^2\) one has
\[
 f(x\oplus y)=H_x f(y)+H_y f(x)+H_x H_y.                 \tag{1}
\]
This follows by the sum rule above, or by multiplying the two
characters in the definition of \(F\) and taking the limit.

Call a tree reduced if each child that is a rational leaf at an
addition is proper there. Call it nontrivial if it has an addition.
**Inside a knot, every nontrivial reduced tree has \(f\ge23\).**
For two proper inputs (1) gives
\((q_1^2-1)(q_2^2-1)-1\). At most one denominator is even, since
even denominator means vertical matching. Thus the product is at
least \(3\cdot8\). Attaching a proper \(p/q\) to a nontrivial tree
gives \(q^2 f(x)+(q^2-1)H_x\), preserving the bound. At a join of
two nontrivial trees the children cannot both be vertical modulo two.
Thus \(H_x+H_y\ge1\), and (1) again preserves the bound. Boundary
operations after any addition are unrestricted.

## The cut identity

Suppose \(P_0(x,y)=\pm1\). Change a common sign to get \(+1\).
We can arrange simultaneously
\[
                         x_0=e_1,\qquad y_0=e_2.            \tag{2}
\]
Indeed, for \(x_0=(a_0,b_0)^{\mathsf T}, y_0=(c_0,d_0)^{\mathsf T}\),
take
\[
 g=\begin{pmatrix}d_0&c_0\\-b_0&a_0\end{pmatrix}\in SL_2(\mathbb Z).
\]
It sends \(x_0\) to \(e_1\) and \(L_0^{-1}(g^{-1})^{\mathsf T}L_0\)
sends \(y_0\) to \(e_2\). Write \(g\) as a word in \(S_0,T_0\)
by the Euclidean algorithm. Lift that word to the boundary moves
\(S,T\) on the first column and apply at each step the inverse
move on the second. Both generators satisfy \(M^{\mathsf T}L=LM\),
so this preserves \(P\) exactly and realizes (2). For this calculation
only the bracket equality is needed. Each transformed side still
admits a rational filling in the original coordinates.

In the new coordinates let \(K_x,K_y\) be the fillings with brackets
\(P(x,e_2),P(e_1,y)\), up to phase. Both are knots of determinant one.
The point of (2) is the exact factorization with remainder
\[
 P(x,y)-P(x,e_2)P(e_1,y)=(1+s^2)bc=b_1c_1s^2+O(s^3).
\]
A series \(1+us+vs^2+O(s^3)\) contributes \(u^2-2v\) to
\(\kappa\). Since \(f(x)+1=2b_1\) and \(f(y)+1=-2c_1\), this proves
\[
 \boxed{\displaystyle
 \kappa(K)=\kappa(K_x)+\kappa(K_y)
                   +\frac{(f(x)+1)(f(y)+1)}{2}.}            \tag{3}
\]
In particular a cut between two nontrivial reduced trees contributes
**at least 288** in addition to the two smaller curvatures.

## Induction on additions

Count binary sums, treating rational tangles as leaves and boundary
operations as free. Induct on this count for a tree with a rational
filling, assuming determinant one throughout.

* At count zero move the boundary operations of the filling across
  the gluing sphere to obtain the denominator closure of a rational
  tangle. Its determinant is \(q\), so the tangle is integral. Its
  denominator closure untwists to a circle.
* At any sum absorb an integral child as boundary twists. An infinity
  child caps the two near ends of its sibling, leaving a long arc
  tied into one strand of infinity. Its closure is the denominator
  closure of the sibling. An extra closed component would contradict
  knothood. Cutting off that long arc gives a connected sum of two
  knots with fewer additions, one obtained by replacing the sum by
  infinity. Both determinants are one by multiplicativity. Apply
  induction and add the two curvatures. If both are unknots so is
  their connected sum.

We may now assume a nontrivial reduced expression. Move the final
boundary operations onto the rational filling \(C\). The knot is
the numerator closure of \(X+Y+C\) with the three boxes in cyclic
order. We can group either adjacent pair, including the pair across
the closing arcs, without interchanging boxes.

* For \(C=\infty\) the denominator closure of \(X+Y\) splits as
  the connected sum of their denominator closures. Proceed as above.
* For integral \(C\) and a rational child, combine the two into a
  rational filling of the other child. If both children are nontrivial,
  include the integral twist in one side and cut between them.
* For proper \(C\) and a nontrivial child, cut between that child
  and the sum of the other child with \(C\). Both sides are nontrivial
  reduced trees. If the chosen child has \(m>0\) sums and the other
  has \(n\), the sides have \(m\) and \(n+1\) sums, both less than
  \(m+n+1\).

At each indicated cut (3) and induction give \(\kappa\ge288\).
Only the cyclic sum of three proper rational tangles remains. We
prove the sharp estimate for this case next.

## Two estimates for a rational tangle

For slope \(t=p/q\), \(q>0\), use the analytic ratio
\(R=\beta/a=1+s b/a\) near \(h=0\). Define the real coefficients
\(C,\ell,W\) by
\[
 \log R=t h+C h^2+\ell h^3+O(h^4),\qquad
 |a|^2=q^2(1-W\theta^2+O(\theta^4)).
\]
The logarithm has constant term zero and the linear coefficient follows
from the classical column. Since \(f=-1\), comparing the coefficient
of \(\theta^2\) in \(|R|^2\) gives \(C=(1-q^{-2})/2\).
A twist multiplies \(R\) by \(e^h\) and preserves \(|a|\) on the arc,
so \(\ell,W\) are invariant under integral shifts. We need
\[
                  |\ell|\le q/12,\qquad
                  0\le W\le(q-1)^2/4.                       \tag{4}
\]

**Cubic coefficient.** For \(p\ne0\) the rotated ratio is
\(R_S=1-s^2/(R-1)\). Using
\((e^u-1)^{-1}=u^{-1}-1/2+u/12+O(u^3)\) and
\(s^2=h^2+h^4/12+O(h^6)\) gives
\[
 R_S=1-\frac h t+\left(\frac C{t^2}+\frac12\right)h^2
   +\left(\frac{\ell}{t^2}-\frac{C^2}{t^3}
                     -\frac{t}{12}-\frac{1}{12t}\right)h^3+O(h^4).
\]
Taking its logarithm gives
\[
 \ell_S=\frac{\ell}{t^2}
         +\frac{-C^2+C-1/3}{t^3}+\frac{5}{12t}-\frac t{12},
 \qquad
 q^2\ell-p^2\ell_S=\frac{q^4+p^4-5q^2p^2+3}{12pq}.          \tag{5}
\]
For \(q=1\) the log is just \(p h\). Otherwise shift so that
\(1\le |p|\le q/2\). The numerator in (5) has absolute value at
most \(q^4\), since \(p^4+3\le5q^2p^2\) and
\(5q^2p^2\le5q^4/4\). Rotation reduces the denominator to \(|p|\).
If \(|p|=1\), then \(\ell_S=0\) and (4) follows. Otherwise induction
gives
\[
             12 q^2|\ell|\le q^3/|p|+|p|^3\le(1/2+1/8)q^3 .
\]

**Height.** After a shift take \(0<p<q\), with the integral case
immediate. In coordinates \((a,e^{-h/2}b)\), the two moves
\(T, ST^{-1}S\) have representatives
\[
           (a,c)\mapsto(a,a+zc),\qquad
           (a,c)\mapsto(a+zc,zc)
\]
up to common phases. Starting from \((1,1)\) these reach \((q,p)\)
at \(z=1\) by reversing the subtractive Euclidean algorithm.
Each subtraction decreases the maximum by at least one, so at most
\(q-1\) moves suffice. Rational tangle classification identifies
this construction with the given slope. Thus up to phase \(a\) is
a polynomial in \(z\) with nonnegative integer coefficients summing
to \(q\), of degree at most \(q-1\). On dividing these coefficients
by \(q\) we get a probability distribution on the exponents. Expansion
of its characteristic function times its conjugate shows that \(W\)
is its variance. The mean square distance from \((q-1)/2\) bounds
this variance by \((q-1)^2/4\).

For slope \(1/n\) with signed integer \(n\ne0\), (5) and the uniform
distribution from \(1+z+\cdots+z^{|n|-1}\) give
\[
         \ell=\frac{n^4-5n^2+4}{12n^3},\qquad
         W=\frac{n^2-1}{12}.                                \tag{6}
\]
Negative slopes follow also by mirroring, which replaces \(R(h)\)
by \(R(-h)\) and preserves the height.

## The cyclic triple

Write
\[
 Q=q_1q_2q_3,\quad E=\sum_i p_i/q_i,\quad U=\sum_i q_i^{-2},
 \qquad L_3=\sum_i\ell_i,\quad W_*=\sum_i W_i.
\]
At zero the numerator pairing gives \(D=|QE|\). Hence \(E=\pm1/Q\)
and the denominators are pairwise coprime. Order them increasingly
for the estimates, so they are at least \(2,3,5\) respectively.

Write \(P\) for the phase-adjusted numerator bracket. With
\(d=-s^2=4\sin^2(\theta/2)\) and \(r=1-d\), the two characters give
\[
              sP=\prod_i\beta_i-r\prod_i a_i.
\]
Write \(\prod_i R_i=B e^{i\phi}\), with \(B\) real positive near zero.
Then
\[
 B=1-(3-U)\theta^2/2+O(\theta^4),\qquad
 \phi=E\theta-L_3\theta^3+O(\theta^5)
\]
and
\[
 |P|^2=\frac{\prod_i |a_i|^2}{d}
                 \left((r-B)^2+2rB(1-\cos\phi)\right).
\]
The coefficient of \(\theta^4\) inside the parentheses is
\((1-U)^2/4-2EL_3-E^4/12-(5-U)E^2/2\).
Using \(d=\theta^2-\theta^4/12+O(\theta^6)\) and \(Q^2 E^2=1\)
now yields
\[
 \kappa= Q^2(1-U)^2/4-2Q^2 E L_3-(5-U)/2
                     +1/12-1/(12Q^2)-W_* .                 \tag{7}
\]

Apply (4), writing the sums below over the three unordered pairs.
Since \(U<1\), every term of this lower bound is minimized at the
componentwise lower limits \(2,3,5\). Thus
\[
 \frac{\kappa}{Q^2}\ge
 \frac{(1-U)^2}{4}
 -\sum_{j<k}\frac1{6q_jq_k}
 -\sum_{j<k}\frac1{4(q_jq_k)^2}
 -\frac5{2Q^2}
 \ \ge\ \frac{67321}{3240000}>\frac1{50}.
\]
For \(Q\ge49\) this gives \(\kappa>48\).

The only pairwise coprime triples with \(Q<49\) are \((2,3,5)\) and
\((2,3,7)\). Indeed without 2 the product is at least \(3\cdot4\cdot5\),
and with 2 but without 3 it is at least \(2\cdot5\cdot7\).
For a fixed sign of \(QE\), reduction modulo \(q_i\) fixes each
numerator modulo \(q_i\), since \(p_i Q/q_i\equiv QE\pmod{q_i}\).
Integral shifts preserving \(E\) leave (7) unchanged. Simultaneous
mirror takes care of the other sign. Substitution of (6) into (7) gives

| Slopes | \(QE\) | \(\kappa\) |
| --- | ---: | ---: |
| \(-1/2,1/3,1/5\) | \(1\) | \(48\) |
| \(-1/2,1/3,1/7\) | \(-1\) | \(216\) |

This finishes the induction. In the first row the positive coefficient
also proves nontriviality, so the bound is sharp.

## Checks and scope

[TangleSecondOrder](../Proofs/TangleSecondOrder.lean) checks the scalar
jet algebra, including the generators, simultaneous normalization at
zero, (1), (3), the three bounds for the tree induction and the
correction of 288. [TangleRationalBound](../Proofs/TangleRationalBound.lean)
checks (5) given the cubic log relation, its induction step for (4),
the lower bound from (7) given the scalar estimates, and the two small
values by rational arithmetic. The hypotheses on the columns come from
the diagram argument. The Taylor expansions, the height variance bound,
the identification of the small triples and the topology are paper
proofs. There is no claim of
a Lean proof of the general braid statement in Challenge.lean.

Run the [independent bracket checks](../scripts/tangle-second-order.py)
with Python 3. They multiply raw Laurent polynomials in \(A\), cancel
the framing by multiplying by the reciprocal, and extract \(\kappa\)
from the resulting terms in \(A^4\). They check the two sharp-range
triples, a larger pretzel, a mixed rational example and the following
cuts. Put \(u=(-1/2)+(1/3)\) as a tangle sum, \(x=T^{-6}S u\),
\(y=S x\). The numerator closure of \(u\) is a rational knot of
determinant one, hence an unknot. Up to signs \(x_0=e_1,y_0=e_2\)
and \(f(x)=f(y)=23\). The fillings in (3) for \(x,y\) are unknots,
so \(\kappa=288\) for their gluing. For \(x+x,y\) the first filling
splits into two unknots and \(f(x\oplus x)=47\), giving 576.

For general four-ended pieces the algebraic factorization behind (3)
still holds. Its correction can be negative, even when both rational
fillings have monomial brackets. The [negative example and cancellation
construction](jones-vanishing-jets.md) show that no fixed finite number
of derivatives at minus one suffices for arbitrary knots.
