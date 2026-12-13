# At most one zero slope, detectable at a single specialization

For **any** two-string tangle the middle fusion channel of
its color-two bracket can vanish generically at **at most
one** rational slope. In fact already its value at \(t=i\)
can vanish at most once. There is a descent to find this
candidate in logarithmically many coordinate changes, with no
search over slopes. The generic polynomial must still
be tested at the candidate.

This sharpens the [three-vector bound](jones-handcuff-slopes.md)
using arithmetic of actual tangles. Consequently **two zeros
cannot be used to construct a counterexample**. The criterion
of [one nonsplit zero](jones-handcuff.md) remains open. A single
generic zero with nonzero color-four channel would suffice.

## Regularity and parity for arbitrary tangles

Use \(h=t+t^{-1}\), \(d=h+1\), \(e=h^2+h-1\) and the raw
bracket of the blackboard-framed two-strand cables with \(f_2\).
Use the **ordinary diagram trace** in this section, so a
color-two circle has value \(d\). Denote the two-input two-output
channel scalars by \(u_0,u_1,u_2\). The raw colored crossing and
its inverse, identity and the turnback on the two cables have
the following scalars in order of increasing intermediate color.
\[
 \begin{array}{c|ccc}
        &0&2&4\\ \hline
   R    &t^2&-t&t^{-1}\\
   R^{-1}&t^{-2}&-t^{-1}&t\\
   I    &1&1&1\\
   E    &d&0&0
 \end{array}
\]
For \(R\) this restores the highest-channel scalar \(A^4=t^{-1}\)
in the [half-twist formula](jones-handcuff-sums.md#multiplication-and-the-two-ends-of-the-degree-range).
Thus there is the skein identity
\[
                     R-R^{-1}=(t-t^{-1})(E-I).                  \tag{1}
\]
The three orthogonal channels span the endomorphism space, so
checking there suffices.

Every colored two-string diagram, allowing closed components
as well, is a Laurent linear combination of \(I,E,R\).
Indeed order and traverse the components from chosen ends or
base points. Switch crossings to make earlier visits overpasses,
using (1) at each switch. Both resolutions have fewer crossings,
so induction applies. The resulting descending diagram has only
separated trivial circles and elementary arcs with at most one
crossing between them, up to framing. One sees this by separating
successive components in height and straightening each descending
arc. The inverse crossing reduces by (1), a circle costs \(d\)
and a unit framing twist costs \(t^{\pm2}\).

It follows that \(u_0,u_1,u_2\) and \((u_1-u_2)/h\) are
integral Laurent polynomials in \(t\), since the last expression
is \(-1\) on \(R\) and zero on \(E,I\). Moreover
\[
                              u_0(i)=\pm1.
\]
To see this, switching a crossing in any closed diagram at
\(t=i\) leaves its value unchanged. Glue (1) against the rest,
whose scalars we denote by \(w_j\). The two traces are
\(d w_0\) and \(w_0+d w_1+e w_2\), equal at \(i\) since
\(w_1=w_2,\ d=1,\ e=-1\) there. Unlink by crossing changes
and use the framing rule. Now close the original tangle against
\(E\) to evaluate \(d u_0\).

Thus the Gaussian data
\[
         B=(u_1/u_0)(i),\qquad C=((u_1-u_2)/(h u_0))(i)
\]
of the [affine test](jones-handcuff-gaussian.md) always exist
and are Gaussian integers. For a crossing change in the open
tangle, (1) shows that the three raw data \(u_0,u_1,(u_1-u_2)/h\)
change by multiples of \(2i\) at \(i\), even after division
by \(h\) in the last expression. Indeed the two resolutions
themselves satisfy the Laurent integrality just proved. Reduce
modulo \(2\mathbb Z[i]\) and change to the elementary arcs.
Since framing factors and \(u_0(i)\) are signs, this gives
\[
       (B,C)\equiv
       \begin{cases}
           (0,0)&\text{caps},\\
           (1,0)&\text{identity pairing},\\
           (i,1)&\text{crossed pairing}.
       \end{cases}                                               \tag{2}
\]

One more bit gives a stronger result. At \(i\), \(u_0\) is
**unchanged** by switching any crossing, by the closed trace
calculation. Thus the change of \((B,C)\) modulo four is
\(2i\) times the difference of the two resolved pairs in
(2). Signs from the normalizing units do not matter in this
difference modulo two. For a self-crossing both resolutions
have the same pairing, even when a circle is produced, so
the change is zero modulo four. At a crossing between the two
arcs the resolutions have the other two endpoint pairings.
Starting with the elementary tangles gives the full table
\[
\begin{array}{c|c|c}
 &\text{change mod }4 &\text{possible } (B,C)\bmod 4\\ \hline
 \text{caps}&(2+2i,2i)&(0,0),\ (2+2i,2i)\\
 \text{identity}&(2,2i)&(1,0),\ (-1,2i)\\
 \text{crossed}&(2i,0)&(i,1),\ (-i,1).
\end{array}                                                     \tag{2a}
\]
Framing factors cancel in the normalized pair. In particular
**\(B=0\) implies \(C\in4\mathbb Z[i]\)**. For a through
pairing the two possible residues are exactly the appropriate
integer twists modulo four.

## The gap

Use the tangle-side slope convention. A test at \(w\) moves
\(w\) to infinity, then tests \(u_1\) there. Relative to the
reflected test vectors \(Y_r\) of the
[earlier note](jones-handcuff-slopes.md) this labels a finite
test by \(w=-r\). Indeed transposing the word in the diagonal
translation and symmetric turn reverses its order. Relative
to the inverse word this reverses every translation sign, which
is conjugation by slope negation. Infinity is unchanged.

Suppose a specialized zero has been moved to infinity. In
the [affine coordinates](jones-handcuff-gaussian.md#excluding-every-slope-by-one-inequality)
we have \(X=B=0,\ Y=-iC\). Under (3) there, any change testing
a different slope has \(q\ne0\) and first coordinate
\[
                            X'=-iuq C+\alpha .
\]
The two-sided [translation estimate](jones-handcuff-gaussian.md#a-uniform-translation-estimate)
is
\[
               0.45 |q|\le|\alpha|\le1.9 |q|.
\]
If \(C=0\) use the lower bound. Otherwise \(|C|\ge4\) by (2a),
so use the upper bound. In either case
\[
        |X'|\ge 0.45|q|>0,\qquad |X'|\ge 2.1|q|\quad(C\ne0).                   \tag{3}
\]
This proves uniqueness. In particular the second-zero alternative
left by the degree proof is excluded even for non-arborescent
tangles.

## Locating the only possible slope

Given the data in any coordinates, let
\(N=|X|\) and \(G=\operatorname{Im}(\overline X Y)\).
If \(N=0\), return infinity in these coordinates. If
\(|G|>1.9N\), return no candidate. Indeed a finite candidate
\(p/q\) with \(q>0\) in lowest terms must satisfy
\[
             |pX+qY|\le1.9q,\qquad 9q\le20N.                     \tag{4}
\]
The first follows from the translation bound applied in the
forward direction, taking imaginary parts after division by
\(qX\) for the area test. The second follows from (3) for the
inverse change, with the same absolute off-diagonal entry.

Apply \(R^m\) with \(m\) nearest to \(\operatorname{Re}(Y/X)\).
This centers that real part in \([-1/2,1/2]\), leaving \(N,G\)
unchanged. If \(N\ge4\), turn by \(F\) and repeat. The new
norm is bounded by
\[
                 N'\le1+|Y_{\rm centered}|
                         \le1+\sqrt{N^2/4+1.9^2}<N .
\]
For \(N\ge6\) the last bound is even below \(4N/5\). Since
\(N^2\) is integral this takes \(O(1+\log(1+N))\) coordinate
changes, counting an integer twist power as one change.

In fact **the same step works down to zero**. If the norm
fails to decrease, return no candidate. To see why, assume a
zero exists with \(0<N<4\). At the zero write the data as
\((0,C_0)\).

* If \(C_0\ne0\), (3) gives \(q=1\). After removing the
  integer slope the data are \(F(0,C_1)=(1-C_1,C_1)\)
  with \(C_1\) a unit multiple of \(C_0\). Here
  \(|Y/X|=1/|1-C_1|\le1/3\), so the centering removes exactly
  that integer and the turn gives norm zero.
* If \(C_0=0\), the data are those of the rational tangle of
  the candidate slope. For \(q\ge9\), (3) gives \(N>4\).
  The [small rational check](../scripts/jones-handcuff-gaussian.py)
  already needed for the arborescent bounds gives \(N\ge4\)
  for \(3\le q\le8\). At \(q=1\) centering gives the identity
  and the turn reaches zero. At \(q=2\), the data for \(1/2\)
  are \((2+2i,-2i)\) and \(\operatorname{Re}(Y/X)=-1/2\).
  Either nearest integer centers the slope at \(1/2\) or
  \(-1/2\), so the turn gives an integer of norm 1.

Undo the recorded coordinate changes on the returned infinity
to obtain the slope in the original coordinates. The algorithm
uses only exact integers and fractions. The [Lean inequalities](../Proofs/JonesHandcuffSlope.lean)
verify the gap and large-norm decrease given the analytic bounds.
The skein argument and small-norm reduction are on paper.

~~~sh
python3 -S scripts/jones-handcuff-gaussian.py --self-test
python3 -S scripts/jones-handcuff-gaussian.py '"987/1597"'
python3 -S scripts/jones-handcuff-gaussian.py '["sum","1/2","1/3"]'
~~~

The [script](../scripts/jones-handcuff-gaussian.py) exposes the
function **locate** also for data given directly as two integer
pairs. The examples return \(987/1597\) and no candidate,
respectively. The first is a split example. Finding a specialized
zero does not establish a generic zero or nonsplitting.

## From a diagram to the full polynomial test

The [diagram evaluator](../scripts/jones-handcuff-tangle.py)
takes **one** arbitrary two-string tangle. Starting with two
inputs, read the events in order. Integers are signed Artin
generators on the current strands. A cup inserts two adjacent
strands at the specified position, a cap joins and removes
two. Positions start at 1. End with two outputs. A separate
pairing calculation rejects any closed component.

Double every strand in the blackboard framing. Use the ordinary
bracket in \(q=A^{-2}\), \(t=q^2\), with loop
\(\delta=-q-q^{-1}\). At a positive doubled crossing use
generators \(2,1,3,2\) on the four local strands, each acting
by \(I+qE_j\), with total phase \(q^{-2}\). Invert \(q\)
for negative crossings. This uses the
[ordinary matching operations](../scripts/jones-periodic-three.py).
The contraction cost can grow exponentially with the maximum
number of live strands.

It suffices to project the four **outer** pairs. Every strand
of the original tangle reaches the boundary, and a projector
travels along a doubled arc by isotopy. Of the ordinary planar
matchings on the eight outer ends only three avoid a turn
within a pair. With zero-based indices around the boundary
their partner lists are
\[
  I=(7,6,5,4,3,2,1,0),\quad E=(3,2,1,0,7,6,5,4),\quad
  M=(7,2,1,4,3,6,5,0).
\]
Projecting leaves their three coefficients unchanged because
every correction has a turn at a boundary pair. Write the
coefficients as \(a,b,\delta c\). For a single positive doubled
crossing direct smoothing gives \((t^{-1},t,-\delta)\).
Comparison with \(I,E,R\) in the table above gives
\[
           u_0=a+d(b+c),\qquad u_1=a+hc,\qquad u_2=a.
\]
Thus \(c\) is Laurent in \(t\), and \((B,C)=(a,c)/u_0\)
at \(i\). After locating the only candidate, apply the
[generic matrices](jones-handcuff-sums.md#multiplication-and-the-two-ends-of-the-degree-range)
to move that slope to infinity, testing the middle polynomial
for exact vanishing. Clearing \(dh\) at each turn is legitimate
**only in the generic calculation**, since \(h(i)=0\).

~~~sh
python3 -S scripts/jones-handcuff-tangle.py --self-test
python3 -S scripts/jones-handcuff-tangle.py '[["cup",2],1,1,3,["cap",2]]'
python3 -S scripts/jones-handcuff-tangle.py '[["cup",2],1,1,-3,-3,-3,["cap",2]]'
~~~

The two diagrams have respectively a generic zero at \(2/3\)
and no specialized zero. The self-test also includes the
zero-framed parallel of the sum of the \((2,3)\) and \((2,-5)\)
torus knots. Its specialized data are \((1,0)\), yet its
candidate at 0 **fails** the full polynomial test. For a generic
zero, a nonzero color-four channel certifies nonsplitting.
If both channels vanish the topology still has to be checked.
