# All rational attachments to the parallel of a knotted arc

Let \(J\) be a knot and \(T_J\) the two longitudinal strands
of its zero-framed long-knot parallel. Allow **any rational
change of boundary coordinates** before testing the
[handcuff graph](jones-handcuff.md). Write \(J_n\) for the
zero-framed colored Jones polynomial in **dimension** \(n\),
normalized to one on the unknot, so \(J_2=V_J\). Set
\[
 P=J_3,\quad Q=J_5,\quad
 h=t+t^{-1},\quad d=h+1,\quad e=h^2+h-1.
\]

**Theorem.** A generic zero is possible only at slope **zero**
in the original parallel coordinates. It occurs precisely when
\[
                     h+(h^2-1)P=eQ.                              \tag{1}
\]
For a nontrivial companion this would give a **counterexample
to ordinary Jones detection**, even if \(V_J\ne1\).

Here are necessary tests using only the ordinary Jones and
Conway polynomials of the companion, with \(a_j\) denoting
the Conway coefficients.
\[
 \begin{split}
   (h-2)^2(h+1)e&\mid V_J-1,\\
   a_2&=0,\qquad V_J(e^x)=1+75a_4 x^4+O(x^5).                  \tag{2}
 \end{split}
\]
In particular \(V_J\) must be 1 at primitive fifth roots,
and \(V_J(-1)\equiv1\bmod16\). There is also a complete
parameterization below of the constraints from (1) on the
first four Habiro coefficients. Realization by a nontrivial
knot remains open here.

The reductions are on paper. The [Lean module](../Proofs/JonesHandcuffParallel.lean)
checks the scalar identities, including the elimination with
one explicit cancellation hypothesis.

## From all slopes to one

The [channel scalars](jones-handcuff-sums.md#multiplication-and-the-two-ends-of-the-degree-range)
of \(T_J\) are
\[
                               (1,P,Q).
\]
Indeed transport the fusion of the two color-two projectors
along the framed arc. In each summand this is the long knot
colored by the corresponding single projector \(f_0,f_2,f_4\).
Closing and dividing by its quantum dimension gives the
normalized scalar. In particular it matters that the framing
of the parallel is zero.

We use [Habiro's expansion, in the conventions of Garoufalidis
and Kashaev, (2)](https://people.mpim-bonn.mpg.de/stavros/publications/descendants.colored.jones.pdf#page=4).
Putting \(z_n=t^n+t^{-n}\), it is
\[
   J_n=1+\sum_{k=1}^{n-1} H_k\prod_{j=1}^k(z_n-z_j),
             \qquad H_k\in\mathbb Z[t^{\pm1}].
\]
Replacing \(t\) by its inverse throughout does not affect the
claims. Write
\[
 \begin{aligned}
 D&=H_3+(z_5-z_4)H_4,\\
 U_3&=H_1+(z_3-z_2)H_2,\\
 U_5&=H_1+(z_5-z_2)(H_2+(z_5-z_3)D).
 \end{aligned}
\]
Now \(P=1+h(h^2-4)U_3\) and
\(Q=1+h(h^2-4)(h^2-1)U_5\). Thus at the
[Gaussian specialization](jones-handcuff-unique.md)
\[
      B=1,\qquad C=-8(H_1(i)+2H_2(i)) \in 8\mathbb Z[i].
\]
The term \(C\) uses the **divided** difference \((P-Q)/h\).

Apply \(m=\operatorname{Im} C\) twists. By the affine formulas
the centered data are \((1,\operatorname{Re}C)\), both real.
For real data the set of specialized zero slopes is invariant
under negation. Indeed conjugation commutes with the turn and
inverts every twist, corresponding to reflection on slopes.
By [uniqueness](jones-handcuff-unique.md#the-gap) only 0 and
infinity can be fixed, and the first coordinate excludes infinity.
The test at 0 is a quarter turn, giving first coordinate
\(-\operatorname{Re}C\). Hence if the real part vanishes the
only specialized zero in the **original** coordinates is
\(-m\), otherwise there is none.

For the generic zero at that candidate the middle row of
\(F R^m\) would give
\[
            h+(h^2-1)t^{-m}P-e t^{-3m} Q=0
\]
since \(m\) is even. At \(t=1\), \(P=Q=1\) and their first
derivatives vanish directly from the expansion. Differentiating
gives \(3(-m)-5(-3m)=0\), hence \(m=0\). Conversely (1)
is exactly the test at 0 after clearing \(dh\).

At 0 the two lobe closures each close one strand of the parallel,
so they cobound an annulus with core \(J\). If a sphere splits
them, intersect it transversely with this annulus. Some circle
of intersection is essential on the annulus since the two
boundary components are separated. Such a circle is isotopic
to the core and lies on a sphere, forcing \(J\) to be trivial.
Thus a nontrivial companion satisfying (1) gives a nonsplit zero
and the [two-box construction with local knots](jones-handcuff.md)
applies. For the unknot at 0 the graph is split.

## Exact elimination

Put
\[
  Z=H_2+(z_5-z_2)D,\qquad
  b=h(h-2)(h^2-2),\qquad c=h^3-h^2-3h+1.
\]
The left minus right side of (1) factors as
\[
        -h(h^2-4)(h^2-1)(h+2)\big((h-1)U_5+b Z\big).
\]
Indeed \(U_5-U_3=(z_5-z_3)Z\), with
\(z_5-z_3=(h+2)b\) and \(e-1=(h+2)(h-1)\).
Cancel the displayed nonzero Laurent factor. Since
\(b=1+(h-1)c\), taking \(W=U_5+cZ\) gives
\[
 \begin{aligned}
    U_5&=bW,\qquad U_3=e b W,\qquad Z=-(h-1)W,\\
    H_2&=-(h-1)W-(z_5-z_2)D,\\
    H_1&=(h-2)e\big((h^3-h-1)W+(z_5-z_2)D\big).                 \tag{3}
 \end{aligned}
\]
Conversely choosing \(W,H_3,H_4\) freely and taking \(H_1,H_2\)
from (3) satisfies (1) formally. Thus Habiro integrality through
these colors alone permits nonzero solutions. For example take
\(W=1,\ H_3=H_4=0\). Such formal coefficients are **not**
a knot construction.

With \(S=h(h^2-4)b W\), the two colors are \(P=1+eS\),
\(Q=1+(h^2-1)S\). The color-four channel after the turn
is \((h-dP+Q)/(dh)=-hS\), so a realized example with
\(W\ne0\) would certify nonsplitting purely by the bracket.
When \(W=0\) the annulus argument still applies.

Now \(V_J-1=(h-2)(h+1)H_1\) gives the divisibility in (2).
Since \(h-2=x^2+O(x^4)\) at \(t=e^x\), (3) gives
the coefficient \(3\cdot5\cdot5 W(1)\) of \(x^4\).
To identify \(W(1)\), use the [Melvin–Morton–Rozansky theorem,
as stated by Garoufalidis and Lê, Theorem 2](https://arxiv.org/pdf/math/0503641#page=2).
In the coefficientwise limit of \(J_n(e^{x/n})\) each factor
\(z_n-z_j\) tends to \(y=e^x+e^{-x}-2\) for fixed \(j\).
Only finitely many summands affect each coefficient since each
factor has order at least two. Thus
\[
   \sum_{k\ge0} H_k(1)y^k
     =1/\Delta_J(e^x)=1/(1+a_2 y+a_4y^2+\cdots).
\]
By (3), \(H_1(1)=0,\ H_2(1)=-W(1)\), proving (2).
For example when \(\Delta_J=1\) the ordinary Jones difference
must vanish through order four.

## Excluding all semi-adequate companions

**Corollary.** For any nontrivial knot with an A-adequate
or B-adequate diagram, no rational attachment to its parallel
has zero handcuff bracket.

Mirror if necessary to assume A-adequacy. Let \(k\) count
negative crossings, \(w\) be the writhe, and \(v\) count
all-A circles. For dimension \(N+1\) the negative of the
least \(t\)-degree of the normalized polynomial is
\[
                  L_N=\frac{k N^2+(v-1-w)N}{2}.
\]
Here is the degree argument to fix normalizations. In the
blackboard \(N\)-parallel of the diagram the all-A resolution
consists of \(N\) copies of the old state and is still adequate.
In each crossing grid the A-smoothings connect the nested
parallel arcs of the two resolved bends. The two sides of any
smoothing either follow neighboring copies of one state circle
or follow the two distinct original state circles. Thus the
leading \(A\)-degree with ordinary circle value \(\delta\) is
\(N^2\#\text{crossings}+2Nv\). Changing the first smoothing
loses four degrees and subsequent changes never increase the
bound. Closing the \(N\)-strand projector gives the monic
Chebyshev combination of parallels, whose smaller parallels
have strictly smaller degree. This combination also follows
by tensoring with a single strand, which changes the projector
index by \(+1\) or \(-1\). Subtract \(w N(N+2)\) for framing
and \(2N\) for the dimension, and use \(t=A^{-4}\). This
gives the claimed formula.

Write \(p=L_2,\ q=L_4\). Then \(q=2p+4k\). For (1) the
maximum of \(1,2+p,2+q\) must occur at least twice.
If \(2+q=1\) this contradicts parity. If \(2+p=1\) and
\(2+q\le1\) then \(k=0\). For \(k=0\) the all-A state is
the Seifert state and \(p=-2g\) for the genus of the Seifert
surface of this diagram, excluding \(p=-1\). Finally
\(p=q\ge-1\) forces \(p=-4k\), hence \(k=p=0\).
The surface then has genus zero and one boundary component,
proving triviality. The [Lean degree comparison](../Proofs/JonesHandcuffParallel.lean)
checks exactly this tie argument.

## A check beyond the specialization

The [direct diagram test](jones-handcuff-unique.md#from-a-diagram-to-the-full-polynomial-test)
includes the parallel of \(T(2,3)\#T(2,-5)\).
It has \(B=1,\ C=0\) and hence passes the specialization at
slope 0. Both summands have alternating diagrams whose sum
is adequate, and the full middle polynomial is indeed nonzero.
