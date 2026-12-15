# Short paths around a cycle and determinant-one knots of linear size

**Construction (paper).** For every \(k\ge2\) there is a knot
with a diagram of genus \(2k\) and at most \(12k+8\) crossings
such that
\[
           V_K(-1)=1,\qquad
           V_K(e^z)=1+3(-2)^k z^{k+1}+O(z^{k+2}).               \tag{1}
\]
Every twist string has two or four crossings. The knots are
nontrivial and pairwise distinct by the exact order. Thus the
determinant and the first \(k\) derivatives at one can miss
a nontrivial knot with only linearly many crossings.

The construction uses a second basis for the
[cycle of squares](jones-cycle-squares.md). It gives a
detection theorem for arbitrary lengths, even with cancellations
of the terms of largest degree. We determine what happens when
the shortest contributing path goes halfway around the circle
or farther.

## The path test

Use the notation of the [two-by-two transfer](jones-cycle-squares.md#the-transfer).
The cycle has even length \(r\ge4\), and all \(3r\) signed
half-lengths \(n_i,p_i,q_i\) are nonzero integers. Put
\[
       a_i=n_i+p_i,\qquad b_i=n_i+q_i,\qquad
       \Delta_i=n_i^2-a_i b_i,\qquad N=\prod_i n_i .
\]
An active vertex has \(a_i\ne0\) or \(b_i\ne0\).
Go forward from any \(i\) with \(b_i\ne0\) to any \(j\)
with \(a_j\ne0\). Count **positive** distances in base edges,
using \(r\) for a return to the same vertex. Let \(d\) be
the minimum, or infinity if there are no such paths.
Write \(N_{ij}\) for the product of the \(n\)'s strictly
inside this path.

**Theorem (paper).** For Jones one it is necessary that
\[
        \boxed{\quad d<r/2,\qquad
        \sum_{i\to j:\,\mathrm{length}=d} b_i a_j N_{ij}=0 .\quad} \tag{2}
\]
In particular a counterexample needs at least three active
vertices, and at least two shortest paths. Two different
shortest paths of length less than \(r\) have disjoint edge
sets. Indeed if the start of one were strictly inside the
other it could reach the latter's end sooner. Distinct paths
of the same length also have distinct starts and distinct
ends. With only two active vertices a shortest path strictly
shorter than half the cycle would therefore be unique.

## Exact coordinates

Write \(y_i=t^{2n_i}, u_i=t^{2p_i}, v_i=t^{2q_i}\),
\(D=2+t+t^{-1}\), \(h=D-1\). In the trace of (2) in
the transfer proof, rotate the initial matrix to form
the factors \(W T_i/D\). Use the ordered basis
\((1,0)^t,(h,-1)^t\). The new factors are
\[
       M_i=\begin{pmatrix}1& B_i\\ A_i& R_i\end{pmatrix},
       \quad A_i=(t^{2a_i}-1)/D,\qquad B_i=h(1-t^{2b_i}),
\]
\[
       \lambda_i=-\frac{u_i v_i(1-y_i)(1+h y_i)}{D},
       \qquad C_{ij}=B_i A_j,\qquad R_i=\lambda_i+C_{ii}.
                                                                    \tag{3}
\]
This follows by multiplication, with \(\det M_i=\lambda_i\).
The full component factor is
\[
       V=\operatorname{tr}\prod_i M_i + E,\qquad
       E=(D-2)D^{-r/2}\prod_i u_i v_i(1-y_i).                     \tag{4}
\]

In the trace, a transition from 0 to 1 at \(i\) followed
by a transition back at \(j\) gives the weight
\(C_{ij}\prod_{i<l<j} R_l\), with the product in cyclic
order. Several disjoint runs give the product of their
weights. The two constant states give \(1,\prod_i R_i\).

Here are the first terms at \(t=e^z\) and the limiting
values at \(t=-1\). Although \(A_i\) separately can have
a pole, \(C_{ij}\) is regular.
\[
\begin{array}{c|c|c}
  & t=e^z & t=-1\\ \hline
 C_{ij} & -3b_i a_j z^2+O(z^3) & -4 b_i a_j\\
 \lambda_i & 2 n_i z+O(z^2) & 4 n_i^2\\
 R_i & 2 n_i z+O(z^2) & 4\Delta_i\\
 E & 2 N z^r+O(z^{r+1}) & -2(-1)^{r/2}2^r N
\end{array}                                                       \tag{5}
\]
For the last column set \(t=-e^z\) and use \(D=-z^2+O(z^4)\).

A run of length \(d\) thus costs order \(d+1\). When
\(d\le r-2\), the first possible correction is
\[
      [z^{d+1}](V(e^z)-1)=
                 -3\cdot 2^{d-1}\sum_{i\to j:\,\mathrm{length}=d}
                                      b_i a_j N_{ij}.           \tag{6}
\]
All earlier positive orders vanish. When \(d\ge r\) there
is no nonconstant trace state and the correction in degree
\(r\) is \((2^r+2)N\ne0\). For \(d=r-1\) the terms in
(6) must be added to this last coefficient.

## The linear-size family

Take \(r=2k\). Give every vertex the triple \((1,-1,-1)\)
except at \(0,k\). Use the following triples there.
\[
\begin{array}{c|c|c}
 &0& k\\ \hline
 k\text{ even}&(1,-2,-2)&(1,-1,1)\\
 k\text{ odd}&(1,-2,-2)&(1,-2,-2)
\end{array}
\]
By the [chord construction](jones-square-detours.md#diagrams-and-checks)
this is a knot diagram of genus \(r\). The initial triples
use six crossings each. The two changes add four crossings
in total when \(k\) is even and eight when \(k\) is odd.

Here \(\Delta_0=0\) and
\(b_0a_k+b_k a_0=-2(-1)^k\). The only possible nonconstant
states are the two runs between 0 and \(k\). By (5) their
total at \(-1\) is \(2(-1)^k4^k\), canceling \(E(-1)\).
The all-ones state vanishes there. Equation (6) gives
exactly (1).

## Two opposite shortest paths

It remains to exclude Jones one for \(r/2\le d<r\).
For \(d\le r-2\), (6) requires at least two shortest paths.
By disjointness the only case to consider is \(d=r/2\)
with opposite paths \(i\to j,\ j\to i\). Their interiors
contain neither starts nor ends since either would shorten
one of the paths. Thus precisely \(i,j\) are active, both
with nonzero \(a,b\).

Use the [local degree table](jones-cycle-squares.md#the-two-largest-degrees)
and its [rule for removing runs](jones-cycle-squares.md#removing-runs-of-equal-private-lengths-at-a-tie).
Write \(r=2k\) and choose the end of the Laurent polynomial
so that at least \(k-1\) of the \(2k-2\) interior vertices
have positive central weight \(n\), mirroring if necessary.
Let \(u\) be their count and \(v=2k-2-u\) the remaining
interior count. Remove the \(u\) double ties. Each of the
other \(v\) interior vertices has a unique best local choice
11 with weight \(2|n|\). These choices are forced at maximum
degree, regardless of neighboring bits.

At either active vertex a tie in this direction must have
\(p=-q,\ n<-|p|\). Indeed no opposite pair involving \(n\)
is possible since \(a,b\ne0\). The weight maximizers are
then 00 and 11. The singletons have weight at most \(-1\)
and net degree at most \(-1\), whereas 00 always has degree
zero. At an untied vertex all the local weight maximizers
have the same bonus and a nonmaximizer strictly lowers the
score, as proved in the local degree argument.

We check that the maximum survives the signed sum, then
compare degrees. Suppose first \(v>0\). Every tied active
vertex has at least one incident bit pointing towards it
from an interior 11. Thus 00 is a best choice, since the
bonus one for 11 is offset by at least one pair. First
compute the maximum with all such ties set to 00. Every
maximizer so obtained has the same number of paired edges,
hence the same sign.

The only way also to use 11 at a tied vertex without a loss
is when the other neighbor points a zero towards it. This
neighbor must be the other active vertex across an entire
deleted run, of length \(k-1\). On that edge 00 has leading
multiplier \(k\). Changing the tied vertex to 11 gives
opposite sign with multiplier one. If both endpoints are
tied, either may change but changing both loses a degree.
Consequently the grouped leading multiplier is at least
\(k-2\), or \(k-1\) with at most one tie. For \(k=2,v>0\)
we have \(u=v=1\) so we may choose either direction. By
the [Laurent end theorem](jones-cycle-squares.md) a putative
solution has a tie at some active vertex in one of the
directions. Choose its **other** direction. This ensures
at most one current tie and a positive grouped multiplier
also for \(k=2\).

Let \(H,L\) be the degrees of the trace numerator and the
other summand in the local degree argument, retaining the
original denominator \(D^r\). The maximum gives
\[
           H\ge u+4v>r,\qquad H-L\ge 3u-k-1 .                  \tag{7}
\]
Indeed \(u+v=r-2\), and every removed triple contributes one
to the degree from its factor \(D\) and at least two more
to the difference since its 11 weight is \(-n\). At the
remaining vertices use the local maximum weight, which is
at least the 11 weight, and the total bonus minus paired
edge count is nonnegative. Subtract \(k+1\) for the other
summand. The second bound is positive for \(k\ge3\).
For \(k=2\) the chosen untied vertex has \(p=-q,\ n>|p|\)
and its maximum weight exceeds the 11 weight by \(|p|\).
This adds at least two to the second bound. Thus the
highest term excludes Jones one.

Finally if \(v=0\), both edges in the shortened cycle have
00 multiplier \(k\). The second bound in (7) is strictly
positive. If both local maximum weights are zero, the top
score after removing the factor \(D^u\) is zero with no
ties and one with a tie. In the latter case use 11 at just
one tied vertex, with no paired edge, so no signs cancel.
If both local maximum weights are positive there are no
ties and the score is at least four. If just one is
positive, its maximizing choice is nonempty. Use 00 at
the other vertex to get score at least three. In case of
a tie there the same grouping as above gives multiplier
at least \(k-1\), since the other vertex is untied.
In every case the maximum survives and differs from
\(r-u=2\). This finishes the case of opposite paths.

## A path of length \(r-1\)

Write the path as \(i\to j\). Its interior vertices are
inactive. The reverse path has length one and is forbidden,
so \(a_i b_j=0\). By reversing cyclic order and exchanging
the two private weights at every vertex if necessary,
take \(b_j=0\). This relabeling interchanges starts and
ends and preserves the component. Use the abbreviations
\[
  a=n_i,\quad b=n_j,\quad U=b_i,\quad V'=a_j,\quad W=a_i,
  \quad X=N_{ij},\quad \Delta=a^2-UW .
\]
Now (4) reads
\[
    V-1=\left(\prod_{\ell\ \mathrm{inside}}\lambda_\ell\right)
                    (C_{ij}+R_i\lambda_j)+E .                  \tag{8}
\]

First suppose an interior \(|n_\ell|\ge2\). The factor
\(1+h t^{2n_\ell}\) of \(\lambda_\ell\) has a root off the
unit circle. Indeed for \(n_\ell>0\) it is a real monic
polynomial with constant coefficient one, and is not
reciprocal by comparing the linear and next-to-leading
coefficients. Roots all of modulus one would be invariant
as a multiset under inversion by conjugation. Negative
\(n_\ell\) just takes reciprocals. At such a root all
terms in (8) are regular, the product vanishes and \(E\)
is nonzero, a contradiction.

Thus every interior \(|n_\ell|=1\). At \(t=\mathrm i\)
each interior \(\lambda_\ell\) vanishes, and \(D=2\).
The order of \(E\) there is one for \(D-2\) plus one
per even endpoint half-length \(a,b\), hence at most
three. This excludes \(r-2>3\), leaving only \(r=4\).

Write the two interior lengths as \(x,y\in\{1,-1\}\)
and put \(X=xy,\ S=x+y\). Vanishing of the fourth
coefficient in (5)–(6) gives \(2UV'=3ab\). At \(-1\)
equation (8) gives
\[
  256X^2\Delta b^2-64X^2UV'-32Xab=0,
  \qquad m b\Delta=a,\quad
  m=\begin{cases}2&X=1,\\4&X=-1.\end{cases}                    \tag{9}
\]
To see the last contradiction we use degree five. The
relative linear terms after extracting the lowest powers
of \(z\) in (5) are as follows.
\[
\begin{array}{c|l}
 \text{factor}&\text{relative linear coefficient at } t=e^z\\ \hline
 C_{ij} & U+V'\\
 \lambda_\ell & 2(p_\ell+q_\ell)+5n_\ell/2\\
 R_i & 2(p_i+q_i)+5a/2-3UW/(2a)\\
 E &\sum_\ell(2(p_\ell+q_\ell)+n_\ell)
\end{array}
\]
These follow by expanding (3) and (4), using \(D=4+O(z^2)\).
The contributions of \(C_{ij}\), \(R_i\lambda_j\) with
their interior factors, and \(E\) at degree four, divided by
\(Xab\), are \(-18,16,2\). Thus the relative contribution
of the interior factors can be subtracted from all three,
leaving an interior correction of \(-3S/2\) in the last
row only. The coefficient at degree five divided by
\(3Xab\) becomes
\[
               6(U+V')+12W-18a-10b+8\Delta/a-S .
\]
By (9) vanishing forces
\[
                       -10b+8/(mb)-S\in6\mathbb Z .
\]
Mirror to take \(b>0\). Since \(S\) is even, \(8/(mb)\)
must be an even integer. For \(m=2\) we get \(b=1,2\),
for which \(-10b+8/(mb)\) equals \(-6,-18\), respectively.
Yet \(S=\pm2\). For \(m=4\) we get \(b=1\) and \(S=0\),
giving \(-8\). All contradict divisibility by six.

For example, the triples
\[
      (2,1,-1),\ (1,-1,-1),\ (1,-1,-1),\ (1,2,-1)
\]
give \(V(-1)=1\) with \(V(e^z)=1+96z^5+O(z^6)\).
Here the fourth coefficient really does vanish.

## Reproducing the tests

The [script](../scripts/jones-cycle-arcs.py) finds all shortest
paths by going backwards round the cycle twice, keeping the
next available end. It checks (6) against the full transfer,
the opposite-path cancellations and the fourth and fifth
coefficients in the last case. For (1) it also compares
with the integral lift directly on the expanded crossing
word for \(k=2,3,4,5,6,9,10\).
The [Lean module](../Proofs/JonesCycleArcs.lean) checks the
change of basis after clearing denominators, the numerical
degree inequalities in (7), the coefficient arithmetic for
(1) and (9), and the last residue contradiction. The path
expansion, Laurent comparison and diagram arguments are on paper.

~~~sh
python3 -S scripts/jones-cycle-arcs.py --self-test
python3 -S scripts/jones-cycle-arcs.py --family 6
python3 -S scripts/jones-cycle-arcs.py --family 6 --gauss
python3 -S scripts/jones-cycle-arcs.py -- 2,1,-1 1,-1,-1 1,-1,-1 1,2,-1
~~~
