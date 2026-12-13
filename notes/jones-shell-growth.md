# Arbitrary pieces between large twists on three ends

Cut a knot diagram into a six-end input \(X\), a sequence of
tangles \(B_i\) between nested six-punctured spheres, and a
six-end closing tangle \(Z\). Use fixed rectangular charts on
the spheres. A piece \(B_i\) has six inner and six outer ends.
It can have maxima, minima and local knots. In execution order
insert
\[
             X,F^{a_0},B_1,F^{a_1},\ldots,B_n,F^{a_n},Z,
             \qquad n\ge1 ,
\]
where \(F\) twists the first three of the six ends once fully.
Assume the closure is a knot for zero twist counts. It remains
one for every choice of counts, with the same orientations on
the pieces.

**Theorem (paper proof, growth estimates checked in Lean).**
Use these sufficient conditions on the pairings.

* In \(X,Z\) all three strings cross between the two triples.
* In each \(B_i\) all six strings connect the inner to the
  outer sphere, and the induced permutation takes the first
  triple to a set meeting both triples.

Let \(c_0\) count crossings of \(X\), \(c_i\) those of \(B_i\)
and \(c_*\) those of \(Z\), using diagrams compatible with
the cuts. Put
\[
    g_0=(c_0+c_*+2)2^{c_0+c_*},\qquad
    g_i=10(c_i+c_*+2)2^{c_i+c_*}\quad (1\le i\le n).
\]
Then the following **local** conditions, with either sign at
each position, suffice for Jones different from one:
\[
         |a_{i-1}|\ge 12g_{i-1}g_i\quad(1\le i\le n),
           \qquad |a_n|\ge 12g_n .                               \tag{1}
\]
In particular a fixed finite set of intervening pieces has a
uniform threshold for arbitrarily long sequences. There is no
assumption that the untwisted knot is the unknot, or that its
bridge number is three.

A sharper version below uses only evaluated matrices and one
derivative, and weakens the pairing conditions. The crossing
bound is intentionally coarse. For short words of braids one
can also use the [two extreme degrees](jones-full-twist-gaps.md),
or [the sharper return bound](jones-triple-returns.md) for
other triple twists as the intervening pieces.

## The evaluated maps

Set \(q=A_{\rm bracket}^{-2},\ t=q^2,\ D=1+t+t^{-1},\
S=t+t^{-1},\ \delta=-q-q^{-1}\). At a cut use the five matching
coordinates with the last coefficient \(\pi\) that of three
straight strands. Act on a matching by gluing in the piece and
expanding its bracket, with each detached circle multiplying by
\(\delta\). For the closing row \(\ell\) coming from \(Z\), use
one circle worth one. This is the ordinary state expansion, also
for pieces containing caps and cups.

Include the orientation correction on each piece: a crossing
whose phase-free action is \(1+q^e E\), \(e=\pm1\), with oriented
sign \(w\), has scalar \(-q^{(3w-e)/2}\). These scalars refer
to the fixed knot orientations, even when testing a matching
column. Write \(B_i\) also for the resulting matrix and \(X\)
for the input vector. At \(q=\zeta=e^{2\pi i/3}\), the loop
has value one. At every crossing the sum of its two normalized
weights is one, since \(1+\zeta^e=-\zeta^{-e}\). Thus the entries
of \(X\) sum to one, each column of \(B_i\) sums to one, and
\(\ell\) is the all-ones row there.

The normalized full twist to power \(a\) acts by
\[
     L(a)=t^{6\eta a}(1+(t^{-3a}-1)p\pi),\qquad
     Dp=(-\delta,1,1,-\delta,D)^t ,
\]
where \(\eta\) is the coherence indicator at that cut. See the
[gluing identity](jones-full-twist-gaps.md#the-term-of-minimum-twist-degree)
and [twist formula](jones-triple-twist.md#two-channels-and-two-evaluations).
As a rational function \(\ell(p)=S v\) where \(v\) is Laurent:
reflect \(Z\) to use it as input and take the straight coefficient,
with the corresponding crossing phases. With
\(\epsilon=\zeta^2-\zeta,\ w_0=(Dp)(\zeta)=(-1,1,1,-1,0)^t\)
we have
\[
         L(a)(\zeta)=1+\epsilon a w_0\pi .
\]
In particular this preserves the sum of coordinates.

Hereafter evaluate everything at \(q=\zeta\) **after** taking
any indicated derivative \(\partial=t\,d/dt=(q/2)d/dq\). Put
\[
   u_0=|\pi X|,\quad V=|v|,\quad n_i=|\pi B_i w_0|,\quad
   d_i=\partial(\ell B_i-\ell).
\]
The sharp hypotheses are just \(u_0,V,n_i\ne0\). They are then
each at least one, being absolute values of Eisenstein integers.
Use maximum norm on columns, its induced maximum row sum on
matrices, and sum of magnitudes on rows. For (1) it suffices to
choose \(g_j\ge1\) satisfying
\[
 \begin{split}
   6g_0 u_0 &\ge\max(\|X\|_\infty,|\partial(\ell X)|/(3V)),\\
   g_i n_i &\ge\max(\|B_i\|_\infty,\|d_i\|_1/(3V)).
 \end{split}                                                     \tag{2}
\]
In fact the resulting polynomial satisfies
\[
          |\partial V_K(\zeta^2)|\ \ge\
                \prod_{j=0}^n |a_j|\prod_{i=1}^n n_i .            \tag{3}
\]

## Growth without differentiating vectors

For a partial vector \(x\) before a twist keep
\[
          u=|\pi x|,\qquad
          m=\max(\|x\|_\infty,|\partial(\ell x)|/(3V)).
\]
In particular \(\ell x=1\) at the evaluation point. For an
exponent of magnitude \(a\), the absolute change in
\(\partial(\ell x)\) caused by that twist is at most
\(6a+3aVu\), and at least \(3aVu-6a\). Indeed the term
from the phase is \(6\eta\) times the signed exponent and
the other term has magnitude \(3aVu\) by \(\ell(p)=Sv\).
No derivative of \(x\) enters the increment.
Next, with \(\tilde x=L(\pm a)x\),
\[
         \partial(\ell B_i\tilde x)-\partial(\ell\tilde x)
                                  =d_i\tilde x ,
\]
since \(\ell B_i-\ell\) vanishes at the evaluation point.

Write \(g=g_{i-1},\, g'=g_i,\, N=n_i\), and \(u',m'\) for
the resulting values after \(B_i\). Assuming \(u\ge1\),
the two updates give
\[
 \begin{split}
  u'&\ge N(\sqrt3\,a u-g'm),\\
  m'&\le m+3au+g'N(m+\sqrt3\,a u).
 \end{split}
\]
Indeed \(\|\tilde x\|_\infty\le m+\sqrt3\,au\), and the main
term of the new straight coefficient comes from \(B_i w_0\).

Initially \(m\le6gu\) by (2). Given this inequality, (1) gives
\(2g'm\le a u\). Consequently \(u'\ge Nau\) and
\(m'\le6g'u'\), using \(3/2\le\sqrt3\le7/4\). This proves the
invariant. At the final twist \(u\ge12,\ m\le6g_nu\),
so \(a=|a_n|\ge12g_n\) gives
\[
       |\partial V_K|\ge3aVu-6a-3Vm\ge au.
\]
Together the estimates give (3). The [Lean module](../Proofs/JonesShellGrowth.lean)
verifies this scalar argument over a linearly ordered commutative
ring, from the two update bounds with the rational estimates
for \(\sqrt3\), and the last bound divided by \(V\).

## The diagram-only conditions

At \(q=1\), crossing changes preserve the raw crossing matrices
since \((1+E)^2=1\). For the nonvanishing tests, overall phases
are immaterial. Inner-to-outer strings in the sphere times an
interval can be changed to a permutation braid by crossing
changes: homotope each to a prescribed path with the same ends
in this simply connected shell, using a generic homotopy with
isolated double points. The analogous argument applies in the
two balls. Hence the [permutation calculation](jones-periodic-triple-twists.md#at-one-and-at-every-prime)
at one makes all the tested quantities signs before absolute
values. Their integral Laurent representatives cannot vanish
at \(\zeta\) since \(\Phi_3(1)=3\).

At the cube root each state has magnitude one. Thus
\(\|X\|_\infty\le2^{c_0}\) and
\(\|B_i\|_\infty\le 5\cdot2^{c_i}\).
For a closed evaluation with \(c\) crossings and at most
\(d\) original circles the derivative has magnitude at most
\(2^c(5c/2+d-1)\). Indeed the absolute \(q\)-exponent outside
the loop factor is at most \(3c\), each smoothing can increase
the number of circles by at most one, and
\(|\partial\delta|=\sqrt3/2\le1\). The original circles here
include any loops formed by attaching the testing matching.
For \(\ell X\) and \(\ell\) there are at most three before
smoothing, and for \(\ell B_i\) at most six, by counting arcs
between the spheres and using that there are no detached components
inside the pieces of a knot. With \(c=c_i+c_*\) this bounds
\(\|d_i\|_1\) by \(10\cdot2^c(5c/2+5)\). These estimates
give (2) for the crossing-count choices above.
