# Finite separation by exact fundamental-color evaluations

For a braid $b$, let $[L,H]$ be the certified exponent interval of
`Jones.CoefficientSupport.exponentInterval b`, which contains 0. For a state
with bracket exponent $s$, writhe $w$, and $m$ loops beyond the first, the
two endpoints of the state's interval are $s-3w-2m$ and $s-3w+2m$. Taking the
minimum and maximum over these endpoints and 0 bounds $J_b(A)-1$.
A whole bounded family can use any single interval containing those of its
members. [Support proof](../Proofs/JonesCoefficientSupport.lean)

Multiplication of $J_b(A)-1$ by $A^{-L}$ gives a polynomial of degree at most
$H-L$. At nonzero evaluation points this multiplication preserves zeros.
Consequently $H-L+1$ distinct exact values equal to 1 force equality of every
Laurent coefficient to the unit polynomial. The Lean proof uses synthetic
division without solving a linear system. It also proves a comparison
criterion for two integer Laurent polynomials on a common interval.
[Evaluation proof](../Proofs/TQFTEvaluationSeparation.lean)

## Sampling in the BHMV convention

For $r\geq 3$ take the even BHMV parameter $p=2r$ and the primitive
$2p$-th root $A_r=\exp(\pi i/(2r))$. The color-one object is available
among the colors $0,\ldots,r-2$ and is the ordinary banded strand. Distinct
$r$ give distinct multiplicative orders $4r$, so the consecutive values
$r=3,\ldots,H-L+3$ supply enough points. In the Jones variable these give
$t_r=A_r^{-4}=\exp(-2\pi i/r)$, also distinct. The Lean count uses the
$A$-exponent interval, so it applies without a supplementary assertion
about which powers of $t$ occur.
[BHMV §1.D on colored links and §2 on the universal ring](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bhmv.pdf)

The $S^3$ skein evaluation in BHMV takes the empty link to 1. Use the same
ambient structure in numerator and denominator of the vacuum-normalized
$S^3$ evaluation. The fundamental zero-framed unknot value is
$\delta_r=-A_r^2-A_r^{-2}$, so for a knot with framing $f$ the matching
unknot value is $\delta_r(-A_r^3)^f$. In particular $f=w$ for the blackboard
framing of the braid diagram. Dividing the fundamental vacuum-normalized
value by that matching unknot scalar gives $J_b(A_r)$. At these levels,
$A_r^2-A_r^{-2}\ne0$ and $\delta_r\ne0$. Indeed $\delta_r=0$ would imply
$A_r^4=-1$ and then $A_r^8=1$, contrary to order $4r\geq12$. The curl
factor is invertible because $A_r\ne0$. More generally the quantum
integer with index $j$ in the range $1\leq j<r$ is nonzero, since its
numerator vanishes only when $r$ divides $j$.
[BHMV §2 and Lemma 3.2](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/bhmv.pdf)

Lean proves nonvanishing of the dimension and the quantum-integer
denominator from the primitive-root order. The framed version of the
interpolation theorem takes the BHMV comparison with the Jones evaluation
as an explicit hypothesis. It checks equality against the framed unknot
directly without performing division in the proof.

## What separation supplies

A fixed finite level set cannot separate unrestricted Laurent polynomials.
If $M$ is the product of those levels, $A^{4M}$ has value 1 at each of their
sampling points. Lean checks the common positive exponent. This is a
polynomial example, with no assertion that it is the Jones polynomial of
a knot.

For each fixed braid, agreement at every fundamental level is equivalent
to agreement of the entire fundamental polynomial. A route through
higher colors, cabling, or surgery would need a further implication from
the unit fundamental polynomial to the required invariants, along with
a detection theorem for those invariants. A proof using only the
fundamental polynomial still needs the geometric implication from that
polynomial to Markov equivalence to the unknot.
