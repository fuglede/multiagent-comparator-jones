# Leading coefficients of cyclic lifts from ordinary linking numbers

Let an annular knot \(D\) have winding one and meet a radial cut
in \(W=2r+1\) points, \(r\ge1\). Take a positive integer \(h\)
such that the stack of \(h\) copies of the cut tangle has just
**one geometrically through string**. This concerns the pairing
of endpoints, allowing arbitrary knotting. One can always take
\(h=r\) by the [matching argument](jones-annular-determinant.md#stabilization-without-a-dimension-sized-exponent).
Often \(h=1\) already works.

Here is a test with **no bounds on the ranks or spectra** of the
generic bracket matrices. Only an \(r\)-by-\(r\) integer matrix
is needed for the new leading coefficient. In particular it uses
no repeated polynomial powering in the period.

## The matrix and the formula

Orient the through string of the stack from input to output.
Follow the seam in the cyclic closure of the stack from its
output end. The string travels alternately along an input arc
and an output arc until it returns to the through string. Label
these arcs in that order
\[
                  B_1,A_1,B_2,A_2,\ldots,B_r,A_r .
\]
Each joins two points on its own face. With orientations from
this path, let \(L_{ab}\) be half the signed crossing sum
between \(A_a\) and \(B_b\) in the stack. Equivalently close
them off separately above and below and take their linking
number. These are integers. Put
\[
       J_{ba}=[b\le a],\qquad F=-LJ,\qquad \tau_k=\operatorname{tr}F^k.
\]
Write \(M\) for the normalized **single-copy** standard bracket
matrix with one free strand. At \(t=1\) it has one simple
eigenvalue 1 and all others zero by
[stabilization](jones-annular-determinant.md). Write
\(\lambda(x)\) for that analytic eigenvalue at \(t=e^x\).
Use \(P\) for the [normalized annular bracket](jones-periodic-traces.md#the-annular-trace)
with essential circle variable \(z\), with the bracket parameter
\(A=e^{-x/4}\).

**Theorem (paper proof).** For every \(k\ge1\),
\[
 \frac{P_{D_{hk}}(A,z)}{z}
    =\lambda(x)^{hk}+\big(z^2-2+(-2)^k\big)\tau_k x^k
                                               +O(x^{k+1}).        \tag{1}
\]
In particular, at ordinary closure,
\[
           V_{D_{hk}}(e^x)=\lambda(x)^{hk}
                        +\big(2+(-2)^k\big)\tau_k x^k+O(x^{k+1}).
                                                                    \tag{2}
\]
Moreover **each nonzero eigenvalue of \(F\) has multiplicity
divisible by \(h\)**. In particular when \(2h>r\) there is
an integer \(w=\operatorname{tr}F/h\) with \(\tau_k=h w^k\).

## Tests for Jones one

Let \(D_0(t)=\det(I-M)\), using the subscript just in this note
to distinguish the polynomial from the annular knot. The following
tests use only the single-copy polynomial and the linking matrix.

* If \(V_{D_{hk}}=1\), then
  \[
       \operatorname{ord}_{t=1}D_0\ge k,\qquad
       hk\,[(t-1)^k]D_0=(2+(-2)^k)\tau_k.                         \tag{3}
  \]
  Indeed \(D_0=(1-\lambda)\) times an analytic unit of value 1,
  since all other eigenvalues vanish at 1. Apply (2), using
  \(e^x-1=x+O(x^2)\).
* For \(k\ge2,\ \tau_k\ne0\) the order in (3) must be **exactly**
  \(k\). Hence if such a period succeeds then no larger period
  that is a multiple of \(h\) succeeds. If all moments from the
  second on are nonzero there is just one possible \(k\ge2\),
  given by that order. Infinite order then excludes all of them.
  This applies for example if \(2h>r\) and \(\operatorname{tr}F\ne0\).
  When \(h=1\) it applies to **all proper periods** if \(F\)
  has nonnegative entries and a positive diagonal entry, since
  the corresponding constant walk contributes to every trace.
* Already the integer divisibility \(hk\mid(2+(-2)^k)\tau_k\)
  can be checked without \(M\). If the *annular* bracket of a
  lift of period \(hk\) is the core bracket, \(\tau_k=0\) by
  the \(z^2\) coefficient in (1). Thus a nonzero moment excludes
  that period in the [large-period range](jones-periodic-traces.md)
  even for ordinary Jones one. If all lifts have Jones one then
  \(F\) is nilpotent, since (3) gives infinite order and all
  moments from the second on vanish. For the last implication
  apply the Vandermonde matrix to the distinct nonzero eigenvalues.
* Taking \(h=r\) and \(w\ne0\) leaves only one possible proper
  multiple \(rk\) with \(k\ge2\), requiring
  \(k[(t-1)^k]D_0=(2+(-2)^k)w^k\). Periods not divisible by the
  chosen \(h\) are outside (1). In particular there is no
  conclusion here that every period must be a multiple of \(h\).

## The two-dimensional tensor at one

Write \(q=A^{-2}\), and use the binary tensor convention with
cup and cap
\[
    |10\rangle-q^{-1}|01\rangle,\qquad
    \langle01|-q\langle10| .
\]
Call their product \(E\). A positive crossing before scalar
phases is \(I+qE\) and the negative is \(I+q^{-1}E\).
At \(x=0\) both are the ordinary swap \(P\). The specialized
cup and cap are alternating tensors. For
\(g=\operatorname{diag}(\eta,\eta^{-1})\) and
\(z=\eta+\eta^{-1}\), the trace weighted by \(g^{\otimes W}\)
is annular closure by the [binary trace calculation](jones-annular-determinant.md#a-tensor-at-zero-loop-value).

Write \(T(x)\) for the normalized tensor of the **stack**
of \(h\) copies. At zero its value is
\[
                        T(0)=uv,\qquad vu=I_2 .
\]
Here \(u:\mathbb C^2\to(\mathbb C^2)^{\otimes W}\) inserts the
output arcs and \(v\) contracts the input arcs, with the scalar
sign absorbed in one of them. Indeed the only other strand
runs straight through after permuting ends, and composition
\(vu\) follows the unique seam path. It gives the identity up
to a sign by straightening, with the sign fixed by the winding
specialization \(P_{D_h}(1,z)=z\). Both maps intertwine the
diagonal actions of \(g\). Put \(Q=I-uv\).

There is one simple eigenvalue 1 in each of the two occupation
degrees \(r,r+1\) at zero. Both continue as \(\lambda(x)^h\).
For example compare the coefficients of \(\eta^{\pm1}\)
in the weighted trace of every positive power with the
[standard block expansion](jones-periodic-traces.md#the-annular-trace).
The polynomials \(S_j(z)\) there have weights
\(\eta^j,\eta^{j-2},\ldots,\eta^{-j}\), each once. Thus each
of these occupation degrees has exactly the combined nonzero
spectrum of the standard blocks of the stack, by Newton identities.
The lowest block supplies the only eigenvalue near 1.

Let \(Q(x)\) project onto the complementary spectral cluster
near zero, so \(Q(0)=Q\). This projector is analytic, for instance
by a resolvent contour separating the two clusters, and commutes
with the weight and \(T(x)\). Since \(T(0)Q=Q T(0)=0\), we have
\[
      Q(x)T(x)Q(x)=x\,Q T'(0)Q+O(x^2).
\]
Consequently the coefficient we need beyond the two simple
branches is the weighted trace of \((Q T'(0) Q)^k\).

## Only crossings between the two kinds of arcs contribute

Use the three Pauli matrices \(\sigma_p\), in order
\[
 \begin{pmatrix}0&1\\1&0\end{pmatrix},\quad
 \begin{pmatrix}0&-i\\ i&0\end{pmatrix},\quad
 \begin{pmatrix}1&0\\0&-1\end{pmatrix}.
\]
Moving any one of these traceless insertions around an alternating
cup or cap gives a minus sign, by
\((\sigma_p\otimes I+I\otimes\sigma_p)\,\mathrm{cup}=0\)
and the dual identity. On each \(A_a\) choose the output leg
oriented forward along the through direction. Similarly on \(B_b\)
choose its forward input leg. Use superscripts \(A_a,B_b\) for
insertions on those boundary tensor factors, and set
\[
      U_{ap}=Q\sigma_p^{A_a}u,\qquad V_{bp}=v\sigma_p^{B_b}Q .
\]
We claim
\[
                   Q T'(0) Q=-\tfrac12\sum_{a,b,p}
                                         L_{ab} U_{ap}V_{bp}.     \tag{4}
\]

First, a reference tangle with all input and output arcs separated
by a cut through just one strand gives zero on both sides.
It factors through two dimensions for all parameters, so each
differentiated term is killed on at least one side by \(Q\).
Such a reference with any given pairing can be obtained by
crossing changes and isotopy. One can also use a generic homotopy
of each strand rel endpoints to a separated embedding. The ball
is simply connected and isolated transverse double points of the
homotopy are crossing changes. Framing scalar derivatives are
killed as well.

Consider changing a negative diagram crossing to a positive one,
using the sign convention for parallel forward strands. If the
two local orientations relative to forward have product
\(\epsilon\), the respective normalized factors for positive
and negative are
\[
        (-A^3)^{-\epsilon} A(I+qE),\qquad
        (-A^3)^{\epsilon} A^{-1}(I+q^{-1}E).
\]
At zero both are \(-P\). The derivative of the positive factor
minus the negative, relative to this common value, is
\((3\epsilon+1)I/2-P\), using \(E(0)=P-I\).
The identity part is immaterial between the two \(Q\)'s.
Using \(P=(I+\sum_p\sigma_p\otimes\sigma_p)/2\) leaves
two insertions with multiplier \(-1/2\) each time the pair
of indices is fixed to \(p,p\).

At the matching, insertions on the through string can slide to
either end, while on a turn they can slide to the chosen leg
with the orientation sign. Unless there is one insertion on each
kind of turn, the composition still has an unchanged \(u\) or
\(v\) and is killed by \(Q\). For a crossing between \(A_a,B_b\)
the two signs multiply to \(\epsilon\), exactly the change in
\(L_{ab}\). This proves (4).

## The seam order and the two multipliers

On closing just the seam path,
\[
       v\sigma_p^{A_a}u=\sigma_p,\qquad
       v\sigma_q^{B_b}u=\sigma_q .
\]
Here and below the letter \(q\) as a matrix index ranges from
one to three. If \(b\le a\), the \(B_b\) insertion is reached
first along the path from the free output, so the two-insertion
composition is \(\sigma_p\sigma_q\). Otherwise it is
\(\sigma_q\sigma_p\). Subtracting the term through \(uv\) gives
\[
       V_{bq} U_{ap}=J_{ba}(\sigma_p\sigma_q-\sigma_q\sigma_p)
                   =2 J_{ba}(\delta_{pq}I-\sigma_q\sigma_p).
\]
Thus in a cyclic trace of (4) we may compose the \(V\)'s with
the next \(U\)'s, obtaining the matrix
\[
                 F\otimes(I-C),\qquad C_{qp}=\sigma_q\sigma_p
\]
on the arc index, traceless matrix index and free bit. In detail,
write \(U\) as a block row and \(V\) as a block column in (4),
with the linking matrix between them. The weight transported
through \(U\) is identity on the arc index and
\(\operatorname{Ad}(g)\otimes g\) on the other two factors.
This follows by conjugating each Pauli insertion by \(g\).

Now \(C^2=3C\), and its image consists of the columns
\((\sigma_q v)_q\) for a free bit vector \(v\).
On this image the weight has trace \(z\). Indeed conjugation
preserves the form \(\operatorname{tr}(XY)/2\) for which the
Pauli basis is orthonormal, so this column map intertwines
\(g\) with \(\operatorname{Ad}(g)\otimes g\). On the kernel the
weight has trace
\((\eta^2+1+\eta^{-2})z-z=(z^2-2)z\).
The multipliers of \(I-C\) are \(-2\) on the image and 1 on
the kernel. Taking the \(k\)-th trace gives exactly (1).
At ordinary closure \(z=-q-q^{-1}\) and \(z^2-2=2+O(x^2)\),
which gives (2).

## Multiplicities from the original cut

In (1) compare coefficients in the standard block basis
\(S_{2j+1}(z)/z\). The coefficient of \(z^2-2=S_3(z)/z\)
at order \(k\) is \(\tau_k\). Let \(B(x)\) be the single-copy
block with three free strands. At zero its value \(N=B(0)\)
satisfies \(N^h=0\), since the specialized matching at \(h\)
copies factors through one string. To see the factorization in
the diagram algebra itself, at \(q=1\) crossing changes act
identically up to the common phase. Change to a separated
tangle, whose action on states with three free strands is zero.

Write \(E=B'(0)\). The coefficient just extracted is therefore
\[
  \tau_k=[x^k]\operatorname{tr} B(x)^{hk}
   =\operatorname{tr}\left(\sum_{i=0}^{h-1} N^i E N^{h-1-i}\right)^k
   =h\operatorname{tr}(E N^{h-1})^k .
\]
In a cyclic product any increase of \(i\) at the next factor
gives \(N^h\) and vanishes. Thus only constant choices of \(i\)
survive. Equality of all positive power sums proves the
multiplicity claim, for instance by the Vandermonde matrix on
the union of the two nonzero spectra. For \(2h>r\) there is
room for at most one distinct nonzero root, of multiplicity
\(h\) if present. It is rational by the trace, and integral
since \(F\) is an integer matrix.

## Examples and checks

Use the [script](../scripts/jones-annular-linking.py) with events
in execution order. Wires are counted from one. The second
command starts at width five and takes \(h=2\). The final
argument requests \(k=3\), hence tests the coefficient at period
six.

~~~sh
python3 -S scripts/jones-annular-linking.py --self-test
python3 -S scripts/jones-annular-linking.py 5 '[["cup",6],1,2,3,4,5,5,-4,-3,-2,-1,["cap",1]]' --layers 2 --power 3
~~~

Here \(L=-I_2\), so \(F=J,\ \tau_k=2\) for all \(k\).
Jones one at period six would require order exactly three
and cubic coefficient \(-2\) in \(D_0\). The example illustrates
the formula, and is already excluded by the ordinary determinant
of the base. The code computes the required coefficient and
does not assume that it is attained.

For the comparison tests the script also computes the standard
block traces independently by Laurent diagram contraction,
including the writhe phase. It checks every block through order
\(k\) at widths three, five and seven on fixed examples. In
the lowest block write \(T_j=\operatorname{tr}M^{hj}\).
To avoid computing the analytic branch, test
\[
                 T_k^{k+1}-T_{k+1}^k
            =(k+1)(-2)^k \tau_k x^k+O(x^{k+1}).
\]
The checks include a nondiagonal matrix with two different
nonzero eigenvalues, the two-layer example above and a
two-layer example whose entire linking matrix vanishes.
The general tensor proof and geometric interpretation of the
indices are paper arguments.
