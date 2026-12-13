# Ordinary Jones detection with many knotted parallel pairs

Here we work with the **ordinary Jones polynomial of the output
knot**. A piece \(T_J\) is the pair of longitudinal strands in
the zero-framed parallel of a long knot \(J\). It has the
horizontal pairing. Let \(P_J\) be the dimension-three colored
Jones polynomial of \(J\), normalized to one on the unknot.
Define two numbers from the **ordinary** Jones polynomial of
the companion by
\[
 V_J(e^x)=1+v_2 x^2+v_3 x^3+O(x^4),\qquad
                   m=-8v_2,\qquad w=24v_3 .
\]
Equivalently \(m=24a_2\) for the quadratic Conway coefficient.

**Theorem.** Build a knot by arbitrary horizontal sums and
rational boundary changes, starting with rational tangles and
any number of pieces \(T_J\) satisfying
\[
                      m>0,\qquad 2|w|<m(m-1).                   \tag{1}
\]
Close by a rational filling. Then the ordinary Jones polynomial
detects the unknot in this class. In fact at determinant one,
either the knot is trivial or
\(\kappa=[\theta^2]|V(-e^{-i\theta})|^2>0\).

* Trefoils of either sign satisfy (1), with \(m=24\),
  \(|w|=144\). So does any nonempty connected sum of these.
  More generally one can use sufficiently many connected
  summands of any fixed knot with positive \(a_2\), since the
  left side grows at most linearly and the right side quadratically.
* **One extra piece** with \(m=w=0,\ P_J\ne1\) is allowed
  for Jones detection, though the strict curvature assertion
  need no longer hold. For example take a trefoil and a
  figure-eight in connected sum, then sum that knot with its
  mirror. The quadratic Conway coefficients cancel and the
  cubic Jones coefficients cancel. Its dimension-three
  polynomial is nontrivial by the adequate degree formula
  [used for parallels](jones-handcuff-parallel.md#excluding-all-semi-adequate-companions)
  at both extremes, or just by additivity of spans and the
  trefoil calculation below.

We also give an **exact simultaneous insertion formula** for
an arbitrary determinant-one base knot with any number of
marked pairs. Its mixed terms have a fixed sign for companions
with the same sign of \(a_2\). The formula does not require
a tangle tree.

These are paper arguments using [the arborescent theorem](jones-arborescent-curvature.md).
The [Lean module](../Proofs/JonesParallelCurvature.lean) checks
the changes of curvature and index, the strict integer inequality
and the polynomial identity for the extra piece. The skein,
finite type, matrix and geometric arguments are separate.

## Comparing two expansion points

For **every** knot \(J\),
\[
                   P_J(-e^x)=1+8v_2 x^2+24v_3 x^3+O(x^4).       \tag{2}
\]
To see this use the color-two crossing identity
\(R-R^{-1}=(t-t^{-1})(E-I)\) in the
[ordinary diagram trace](jones-handcuff-unique.md#regularity-and-parity-for-arbitrary-tangles).
In the zero-framed normalization absorb the writhe corrections
\(t^{\pm2}\) at the individual crossings. The difference
between positive and negative crossings is still divisible by
\(t+1\), in either orientation. The final normalization divides
by \(d=t+1+t^{-1}\), a unit at \(-1\). Thus the alternating
sum over \(k\) independent crossing changes vanishes through
order \(k-1\). In particular the coefficient of order \(j\)
is an unframed finite type invariant of order at most \(j\).
The ordinary expansion at one has the same filtration by its
skein relation, as does the Conway polynomial at zero.

The dimensions of the successive unframed quotients in
degrees \(0,1,2,3\) are \(1,0,1,1\), respectively. See
[Bar-Natan, dimension table for the weight systems](https://www.math.utoronto.ca/drorbn/papers/OnVassiliev/OnVassiliev.pdf#page=34).
Both expansions are 1 for the unknot. Mirroring fixes the
quadratic term and negates the cubic. Therefore it suffices to
compare on a trefoil with nonzero \(v_2,v_3\). On the positive
two-strand closure with three crossings we have
\[
 V=t+t^3-t^4,\qquad
 P=t^6(t^6-d t^3+e t^{-3})/d,\qquad
                  e=t^2+t+1+t^{-1}+t^{-2}.
\]
The latter is the trace of the cube with channel dimensions
\(1,d,e\), corrected for writhe. The ordinary coefficients are
\(-3,-6\), the color-two coefficients at minus one are
\(-24,-144\), and \(a_2=1\). This proves (2) and the conversion
for \(m\). In particular \(m,w\) are integers.

## The exact effect of replacing one horizontal pair

Use the [ordinary tangle coordinates](jones-arborescent-curvature.md#bracket-coordinates-at-determinant-one)
\(t=-e^{-h},\ s=2\sinh(h/2),\ \delta=-is\). Write \(X=(a,b)\)
for the raw bracket \(aI+i bE\), allowing a common phase.
The two multiplicative characters are \(a\) and \(a+sb\).
For a parallel the first is \(P_J\), by inserting the two-strand
projector, and the second is 1, by transporting a cap along
the framed arc. Thus choose representatives
\[
 T_J=(P_J,(1-P_J)/s),\qquad
         a=1-ms^2+O(s^3),\quad b=ms+ws^2+O(s^3).
\]
The zero-framed convention concerns the parallel as a band.
Any common phase from the framing of individual strings has
been removed. Its classical column \((1,0)^t\) is unchanged
from the horizontal pair, so the determinant of **any**
closure is unchanged by the replacement.

Denote the remaining tangle by \(Y=(c,d')\), with coefficients
indexed in powers of \(s\). The bracket pairing is
\[
          \mathcal P(X,Y)=a d'+bc+s(bd'-ac).
\]
If the original knot \(K\) has determinant one, choose the
sign with \(d'_0=1\). Put \(n=c_0\) and
\[
                f(Y)=2(c_0d'_1-c_1d'_0)-c_0^2-(d'_0)^2 .
\]
Denote the new knot by \(K_J\). Subtracting the old bracket
gives exactly
\[
      \mathcal P(T_J,Y)-\mathcal P(I,Y)=(1+s^2)b c .             \tag{3}
\]
For a series with constant one, curvature is the square of
the linear term minus twice the quadratic term. Consequently
\[
 \boxed{\quad\kappa(K_J)-\kappa(K)=
           m(m-1)n^2-2w n+m(f(Y)+1).\quad}                        \tag{4}
\]

## Simultaneous insertions in any diagram

Let \(K\) be any knot of determinant one with disjoint marked
horizontal pairs indexed by \(j\). Use
[the symmetric resolution matrix](jones-marked-determinants.md)
\(L\) of the marked diagram and write \(n_j=L_{jj}\).
Let \(Y_j\) be the tangle outside the \(j\)-th marked ball
before **any** of the insertions. Insert \(T_{J_j}\) at each
mark, writing \(m_j,w_j\) for the corresponding coefficients.
Then the resulting knot \(K'\) has determinant one and
\[
\begin{aligned}
 \kappa(K')-\kappa(K)={}&
  \sum_j\big(m_j(m_j-1)n_j^2-2w_j n_j+m_j(f(Y_j)+1)\big)\\
  &+2\sum_{j<k}m_jm_k L_{jk}^2.                                 \tag{5}
\end{aligned}
\]
In particular for \(m_j>0\) the total change is at least the
sum of the changes obtained by making each insertion alone.

To prove this fix \(j,k\) and make the \(k\)-th insertion
first. Every classical column and hence every \(n_j\) remains
unchanged. In the tangle \(Y_j\) the change of its linear
column is
\[
                      m_k(n_{jk},n_k)^t ,
\]
where \(n_{jk}=[z_j z_k]D\) in the marked polynomial.
Indeed the change in box \(k\) at first order is just \(m_k\)
times the second basis vector. The coordinates of the resulting
exterior column at zero are obtained by pairing with the second
and first basis vectors at \(j\), in that order, since the
classical gluing matrix exchanges coordinates. The common sign
is fixed by the original constant one. A change of common
phase adds a multiple of the original column at first order
and has no effect on \(f\). Thus \(f(Y_j)\) increases by
\(2m_k(n_j n_k-n_{jk})=2m_k L_{jk}^2\), using (3) of the
matrix note. These first-order changes add independently.
Summing (4) proves (5).

## Equality in a tree

For any tangle tree in the theorem, with just the companions
satisfying (1), we claim the following for an output with
primitive classical column.
\[
 \begin{gathered}
                          f\ge-1,\\
     f=-1\ \Longrightarrow\ \text{rational up to tying
             local knots of determinant one}.                  \tag{6}
 \end{gathered}
\]
The condition holds at every subtree since boundary actions
are unimodular at zero and the sum is integral bilinear.
In a determinant-one knot each exterior \(Y\) is such a tree.
One can root the expression at any chosen leaf, since a
numerator closure of three horizontal summands can be read
cyclically from any of them, and boundary moves transfer across
the gluing sphere. Reversing the view of a box may also
rotate or reflect a diagram, which preserves the allowed
class and the hypotheses on \(m,|w|\).

Here is the induction for (6). Boundary operations preserve
\(f\). Rational tangles have \(f=-1\), and local knots of
determinant one do not change it since the first-order
contribution of their common scalar cancels. A new leaf has
\(f=2m-1\ge47\). Use the
[sum identity](jones-arborescent-curvature.md#a-boundary-invariant-and-its-sign)
\[
      f(X\oplus Y)=H_X f(Y)+H_Y f(X)+H_X H_Y,
                    \qquad H_X=a_0^2,\ H_Y=c_0^2 .
\]
Two children with \(f\ge23\) give \(f\ge23\) since
\(H_X+H_Y\ge1\) by primitivity. With a proper rational
child and the other satisfying \(f\ge23\), its denominator
squared is at least four and again the result is at least 23.
For two proper rational children the result is
\((H_X-1)(H_Y-1)-1\ge23\), since at least one denominator is
odd. Integral children are boundary twists up to local knots.
A cap child leaves caps with a possible local knot from the
other child, and primitivity forces the resulting local
factors to have determinant one. These cases prove (6),
including the stronger bound 23 in the other alternative.

Now remove one parallel leaf. Its replacement by \(I\) gives
a determinant-one knot with fewer such leaves. By (1),
\[
 m(m-1)n^2-2w n>0\qquad (n\in\mathbb Z\setminus\{0\}).
\]
Thus (4) is nonnegative, with equality only if \(n=0\)
and \(f(Y)=-1\). In this case (6) makes \(Y\) the caps with
possible local knots, since its column is \((0,1)^t\).
The parallel followed by a cap retracts along the band,
leaving the local knots unchanged. Hence the removal preserves
the knot type in the equality case. Induct down to the
[arborescent curvature theorem](jones-arborescent-curvature.md).
This proves the strict assertion.

## One additional piece invisible to curvature

Suppose \(m=w=0\) at this piece, with \(P_J\ne1\). If the
output has Jones one, removing this piece leaves determinant
one and curvature zero by (4). The preceding theorem makes
the resulting knot an unknot. Thus the quotient of the
brackets before and after removal is a phase monomial.
By (3) it equals 1 through first order at \(t=1\) because
\(P_J(1)=1,\ P_J'(1)=0\), \(s\ne0\) there, and the denominator
bracket is a unit. The assertion on \(P_J\) follows directly
from the [cyclotomic expansion](jones-handcuff-parallel.md#from-all-slopes-to-one).
That monomial must therefore be identically one. By (3)
we get \(c=0\) identically. Thus \(n=0,\ f(Y)=-1\) and (6)
again gives caps with local knots. The extra piece retracts.
This last step needs (6) for the entire exterior, which is why
only one such extra piece is allowed here.

## Independent diagram checks

~~~sh
python3 -S scripts/jones-parallel-curvature.py
~~~

The [script](../scripts/jones-parallel-curvature.py) uses two
four-strand diagrams of the unknot, with three marked gaps.
It contracts all eight marked resolutions in each example
by ordinary bracket operations. It checks the three square
identities and the squared identity for the order-three
principal minor. It computes \(f(Y_j)+1\) from the bracket
ratio \((c+s d')/(d'-s c)\), whose derivative in \(s\) at
zero is \(1+(n_j^2-f(Y_j)-1)/2\).

It then checks (4) and (5) against actual insertions of
zero-framed parallels of two-strand torus knots. For the
second example the diagonal entries are \((-3,-7,-7)\) and
the squares in order \(12,13,23\) are \(9,16,9\). The three
companions have braid exponents \(-3,3,3\), giving output
curvature \(96216\). These checks use no knot search.
