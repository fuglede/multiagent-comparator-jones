# Varying both rational attachments to one exterior tangle

Fix an arbitrary two-string tangle \(T\). Horizontally add
the rational tangle of **any finite slope** \(x=p/q\), then
make **any rational handcuff test** \(y\) on the sum. We
exclude sums with closed components. All slopes here are
tangle-side slopes as in the [uniqueness theorem](jones-handcuff-unique.md).
Simultaneously adding the same integer to \(x,y\) does not
change vanishing, by moving the integer twists across the sum.

**Theorem.** Suppose the first [Gaussian coordinate](jones-handcuff-gaussian.md)
\(B\) of \(T\) is a unit. Either its generic color-two channel
vector is proportional to that of an integer twist, or there
are only **finitely many** pairs giving a zero, up to simultaneous
translation. In the first case the twist \(k\) is determined,
and the zeros are exactly \(y=x+k\). In the second case there
is an explicit denominator bound from a single expansion at
\(t=i\). Moreover **any generic zero in the second case would
disprove Jones detection**.

The hypothesis covers the zero-framed parallel of **every
knotted arc**. For this class we also prove that no nontrivial
adequate companion admits a zero with **either** attachment
varying. For more general tangles a separate area estimate
gives finiteness whenever \(\operatorname{Re}(\bar B C)\ne0\).

These are paper arguments with [Lean checks](../Proofs/JonesHandcuffAttachments.lean)
of the product, first variation, norm bounds and degree ties.
The [script](../scripts/jones-handcuff-attachments.py) calculates
the bounds and can check any one summand without enumerating
slopes.

## The area estimate

Use the [affine test](jones-handcuff-gaussian.md#excluding-every-slope-by-one-inequality).
Write \(N=|B|\), \(S=\operatorname{Re}(\bar B C)\),
\(G=-N^2-S\), \(L=19/10\). Add subscripts \(x\) on the
rational summand and primes on the sum. The product formula
gives
\[
           N'=NN_x,\qquad G'=N^2G_x-S N_x^2 .
\]
An attachment zero requires \(|G'|\le L N'\), and the
summand itself has a zero at \(x\), hence \(|G_x|\le L N_x\).
Since \(N_x\ge9q/20>0\), this gives
\[
       |S|N_x\le L N(N+1),\qquad 9|S|q\le38N(N+1).              \tag{1}
\]
For \(S\ne0\) the possible denominators are bounded, and for
each \(x\) at most one \(y\) is possible by uniqueness. For
\(B=0\) only \(y=\infty\) can work and the middle channel
vanishes there precisely when it already vanishes for \(T\),
by [rational full support](jones-handcuff-rational.md).
This leaves \(N>0,\ S=0\). The argument below addresses
\(N=1\). It does not settle finiteness for \(N>1,\ S=0\).

## The unit case

Suppose \(N=1\). By [the residues modulo four](jones-handcuff-unique.md#regularity-and-parity-for-arbitrary-tangles)
there is an integer \(k\bmod4\) with
\[
                  B=i^k,\qquad C\equiv-ik B\bmod4 .
\]
In particular \(T\) runs across and every finite summand is
allowed. Then \(S\) is a multiple of four. Since \(N_x\ge1\),
(1) forces \(S=0\). Put \(m=\operatorname{Im}(C/B)\).
The tangle \(R^m T\) has Gaussian data \((1,0)\), exactly
the identity. Thus already at \(i\) the **only** possible
attachment to the original sum is
\[
                                y=x-m.                            \tag{2}
\]
For this test one may instead center \(T\) and test at \(x\).
Let \((1,P,Q)\) be the channel scalars of \(R^m T\), divided
by their first coordinate. If \(P=Q=1\), this proves the
integer-twist alternative. Whether the tangle is geometrically
that twist with local knots is a separate question.

Suppose henceforth \((P,Q)\ne(1,1)\). A generic zero must
have **nonzero color-four channel** after moving the test to
infinity. Otherwise the whole product would be proportional
to the rational vector of slope \(x\), since that vector maps
to the caps. Every coordinate of this vector is nonzero.
Multiplying it by \((1,P,Q)\) could preserve its line only
for \(P=Q=1\). Thus a generic zero gives a nonsplit graph,
and the [counterexample theorem](jones-handcuff.md) applies.

## A finite bound when the entire specialization cancels

Use \(t=i e^s,\ h=t+t^{-1}=2is+O(s^3)\). Take the first
nonzero order \(j\ge1\) of the pair
\[
           V=P-1,\qquad W=(P-Q)/h.
\]
Write their coefficients at that order as \(v,l\) respectively,
allowing one of the two to be zero. Apply a boundary word \(g\)
sending \(x\) to infinity. Its specialized first coordinate
on data \(B,C\) is
\[
            u\big(p B-iq(B+C)+iq Z(x)\big),\qquad |u|=1 ,
\]
where \(9/20\le |Z(x)|\le 19/10\) by the
[translation estimate](jones-handcuff-gaussian.md#a-uniform-translation-estimate).
On the rational input \(B_x,C_x\) this is zero.

Compare the generic normalized coordinates
\(b=u_1/u_0,\ c=(u_1-u_2)/(h u_0)\) before and after multiplying
the rational summand by \((1,P,Q)\). They change to
\[
                b(1+V),\qquad c+c V+b W-h c W .
\]
Thus the differences at order \(j\) are
\((B_xv,C_xv+B_xl)\). The word \(g\) acts by a regular
map in these coordinates near \(i\) at each step. Indeed
the normalized first scalar before dividing again is 1 at
\(i\) at a turn, and identically 1 at a twist, by the
[collision formulas](jones-handcuff-gaussian.md#three-coordinates-at-a-collision).
Since the two inputs agree below order \(j\), their output
difference at order \(j\) is given by the derivative **in the
two input coordinates** of the specialized affine action.
All terms just from varying \(t\) cancel. In particular the
first-coordinate difference is
\[
   u\big(p B_xv-iq((B_x+C_x)v+B_xl)\big)
              =-iuq\big(Z(x)v+B_xl\big).
\]
The output for the original rational vector has identically
zero middle scalar. Consequently a generic zero for the sum
requires **both** \(v,l\ne0\) and
\[
         -\frac{l}{v}=\frac{Z(x)}{B_x}
                   =1+\frac{C_x}{B_x}+ix,\qquad
                  9q |l|\le38 |v| .                             \tag{3}
\]
The bound follows from \(9q/20\le |B_x|\) and
\(|Z(x)|\le19/10\). This proves the claimed finiteness.
The exact equality in (3) is invariant under adding an integer
to \(x\). It contains phase information in addition to the norm
bound. For example its right side at \(0,1/2,1/4\) is respectively
\(1,1/2,i/4\).

For computation one can clear the common \(u_0\) first. It
is nonzero at \(i\) and rescales \(v,l\) equally. For a Laurent
polynomial \(\sum a_k t^k\) the derivatives at \(s=0\) are
\(\sum k^j a_k i^k\). Division by \(h\) uses the derivative
one order higher and the factor \(1/(2i(j+1))\) when the
common factorial is suppressed. No truncation depth needs
to be chosen in advance.

## Parallels of knots

For the [zero-framed parallel](jones-handcuff-parallel.md)
of a knot \(J\), \(B=1\) and \(C\in8\mathbb Z[i]\).
Thus any zero requires \(C=im\) with \(8\mid m\). In
the notation of this note
\[
                        P=t^{-m}J_3,\qquad Q=t^{-3m}J_5.
\]
If \(P=Q=1\), differentiation at one gives \(m=0\) and
both normalized colored Jones polynomials are trivial. For
a nontrivial \(J\) this would already give a nonsplit zero
with \(x=0\) by the annulus argument.

**Corollary.** For a nontrivial **adequate** \(J\) there is no
generic zero for any \(x,y\). If \(C=0\) or if the companion
is positive or negative, semi-adequacy suffices.

For integral \(x\), move the twists to \(y\) and apply
[the one-attachment corollary](jones-handcuff-parallel.md#excluding-all-semi-adequate-companions).
Otherwise take the A-adequate direction first. Write \(p_0\)
for the negative least degree of \(J_3\) and \(k\) for the
number of negative crossings in that diagram. The corresponding
degree of \(J_5\) is \(2p_0+4k\). In the test for the centered
tangle the rational summand has slope \(x\) and the reflected
test vector has slope \(-x\). For these two factors the three
relative outward degrees are \(0,0,-1\) by the
[nonintegral degree lists](jones-handcuff-sums.md#first-comparison),
since the ceilings add to 1 and the floors to \(-1\).
Thus the maximum of
\[
               0,\qquad p_0+m,\qquad 2p_0+4k+3m-1
\]
must occur twice. The last number is odd so it cannot tie
zero. We must have \(p_0+m\ge0\) and
\((p_0+m)+4k+m\le1\). If \(k=0\), then \(p_0=-2g\)
for a Seifert surface of genus \(g\ge1\). This would require
\(m\ge2\) and \(m\le1\). Hence \(k>0\) and \(m<0\).

In the B-adequate direction the same argument applies to
the mirror with \(-m\), forcing \(m>0\). The contradiction
proves the adequate case, allowing even different diagrams for
the two directions. When \(m=0\) either direction already
suffices. For a positive diagram the all-A state is the Seifert
state and is adequate since at a crossing the two Seifert arcs
are parallel and coherently oriented and cannot belong to the
same simple oriented Seifert circle. Thus the \(k=0\) argument
applies, and similarly by mirroring a negative diagram.

## Small checks

~~~sh
python3 -S scripts/jones-handcuff-attachments.py --self-test
python3 -S scripts/jones-handcuff-attachments.py '[1,1]' --slope 1/3
python3 -S scripts/jones-handcuff-attachments.py '[["cup",2],1,3,["cap",2]]' --slope 0
~~~

For the integer twist the test offset is 2. For the half-slope
the area bound gives denominator at most 11, and summand zero
gives test \(1/2\). The parallel of \(T(2,3)\#T(2,-5)\)
from the [diagram checks](jones-handcuff-unique.md#from-a-diagram-to-the-full-polynomial-test)
has \(B=1,C=0\) and is excluded for **every** summand by the
expansion test alone.

The self-test also constructs formal inputs with known solutions
at six slopes. If the middle row of the generic test on the sum
is \(a+bP+cQ\), with a common denominator cleared, then
\(a+b+c=0\). Take \(P=1+h^r c,\ Q=1-h^r b\) for \(r\ge2\).
This gives a formal zero and the script recovers (3) and checks
the nonzero last channel independently. No realization by
actual tangles is asserted.
