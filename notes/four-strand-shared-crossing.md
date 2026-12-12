# Every arc must cross its image at least twice

**Theorem (paper proof with exact certificates).** Suppose the closure
of a four-braid is a knot with Jones polynomial one. If some embedded
arc between distinct punctures and its image meet in at most one
interior point after isotopy and transverse perturbation, the closure
is unknotted. Common endpoints do not count.

The [disjoint](four-strand-one-pair.md), [adjacent](four-strand-adjacent-arc.md)
and [four-endpoint crossing](four-strand-crossing-arc.md) theorems
handle all but one configuration of the endpoint sets. Both endpoints
cannot be shared since the permutation is a four-cycle. Here we prove
the remaining case, a single common endpoint and one crossing.
The argument uses no Burau faithfulness conjecture or theorem.

The [bounded-intersection theorem](four-strand-bounded-arcs.md)
uses the same norm to prove finiteness of the possible matrices
up to braid conjugation at every fixed intersection bound.

The new step is a **Gram determinant**. The Jones trace and one
arc pairing determine the squared norm of an integral Laurent polynomial.
That polynomial measures how the stabilizer of the arc acts between
two fixed vectors. Its span turns out to count the internal powers
of a reduced word, even though its coefficients are unknown.

## Two placements

The two segments from the common endpoint to the crossing make a
simple loop. Both tails are on the same side of this loop, since
opposite rays at the crossing are on the same arc. An empty loop
allows removal of the crossing. If the loop contains just the two
free endpoints, the pair lies in a three-puncture disk, handled by
the [middle-power theorem](four-strand-middle-power.md#one-crossing-in-a-three-puncture-disk).
This leaves two cases, named for the punctures strictly inside
the loop.

| case | inside | \(g\) sending the first standard arc to its partner | fold |
|---|---|---|---|
| single | the unused puncture | \(c b^2 c^{-1} a b\) | \(a b^3\) |
| all | both free endpoints and the unused puncture | \((bc)^3 b\) | \(Z b\) |

As usual \(a,b,c\) are the consecutive positive generators, and
\(Z=(ab)^3\) in the fold. Each row specifies the configuration up
to a disk homeomorphism and reflection. To see uniqueness, match
the loops, marking the common vertex, the crossing and the allocation
of the two loop edges to the two arcs. Match the two tails at the
crossing. The cyclic order agrees after a possible reflection.
Extend over a regular neighborhood and then the complementary regions,
matching the remaining puncture and the outer boundary.

For the first representative start with arcs \(12,23\), using
\(ab\) to map the first to the second. The arc \(c(23)\) joins
\(2,4\) and its interior can be taken disjoint from both. Twist
the second arc once around a thin disk about \(c(23)\). In the
twisting annulus one radial segment winds once across the other.
The loop is contained in the disk and can enclose only puncture four.
For the second representative start with \(12,b(12)\) sharing
puncture one. Twist the second about the disk containing \(2,3,4\),
again giving one crossing in a collar. Here the two incoming arcs
in the exterior can be taken parallel from their shared endpoint
to the collar. Their loop either encloses the whole inner disk
or encloses no puncture.

In both descriptions the crossing is essential. The first-arc
pairing \((1-y)(B_g)_{11}-(B_g)_{21}\), \(y=-t\), is respectively
\[
           H_g=y^3+y^2+y,\qquad 1-y^4-y^3 .                    \tag{1}
\]
Neither is a signed monomial. For arcs sharing an endpoint with
disjoint interiors the pairing is a signed monomial, by placing
them as \(12,23\). Left and right first-arc stabilizers multiply
the pairing by Laurent units, by their action on the first line.
This proves the claimed placements.

After conjugation and possible mirroring we thus have
\[
 \beta=g a^h W(c,\omega),\qquad \omega=b a^2 b,\quad U=c\omega .
\]
Keep the writhe \(w\) signed. Let \(n,M\) be the exponent sums of
\(c,\omega\) in \(W\). Put \(\ell=h-M,\ N=n-M,\ k=\ell+N\).
The fold is conjugate to \(Z^m b^j a^d\), where

| | \(j\) | \(m\) | \(d=w-j-6m\) |
|---|---|---|---|
| single | 3 | \(M\) | \(k+1\) |
| all | 1 | \(M+1\) | \(k\) |

The [middle-power](four-strand-middle-power.md#the-folded-restrictions)
and [adjacent-arc](four-strand-adjacent-arc.md#normalize-the-arcs)
fold calculations apply respectively, including their mirrors for
negative writhe. In particular \(w=\pm1,\pm3\).
For \(j=1\) the exceptional pairs \((w,d)\) with \(0\le d\le4\)
are \((1,0),(3,2),(-3,2),(-1,4)\). In the other cases
\(|2(m+[d>4])-w|=1\). These rules give 23 inputs in total.
Each determines the standard trace \(T\) via the folded trace
\[
 T_f=(-1)^m y^{3m}\left(y^d+y^j-y[d][j]\right),\qquad
 [i]=(y^i-1)/(y-1),
\]
and the [unit Jones trace equation](four-strand-trace-formula.md).

## An integral norm determined by one pairing

This part applies to **any** four-braid. Use \(B=B_\beta\) and
the Burau form
\[
    G=\begin{pmatrix}l&-1&0\\y&l&-1\\0&y&l\end{pmatrix},
       \qquad l=1-y,\qquad \det G=l(1+y^2).
\]
Write \(H=e_1^t G B e_1,\ J=e_1^t G B^2 e_1\), and use a star
for the involution \(y\mapsto1/y\), with transpose for matrices.
Since \(B^*GB=G,\ G^*=-y^{-1}G\), the backward pairing is
\(-yH^*\). Cayley–Hamilton with determinant \(y^w\) and reciprocal
trace \(T^*\) gives
\[
                J=TH-y^w l T^*-y^{w+1}H^*.                    \tag{2}
\]
For \(f=\det[e_1,B e_1,B^2 e_1]\), taking the determinant of
the Gram matrix gives
\[
 \boxed{
 f f^*=\frac{l^3+2ylHH^*+ylJJ^*-yH^2J^*+y^2(H^*)^2 J}{l(1+y^2)} .
 }                                                               \tag{3}
\]
In fact the first row is \((l,H,J)\), and the other rows are
\((-yH^*,l,H),(-yJ^*,-yH^*,l)\).
The quotient must be integral Laurent and nonnegative everywhere
on the unit circle. This sign condition holds even on the arc
where the Hermitian form is indefinite. The greatest exponent in a
nonzero norm \(f f^*\) is the span of \(f\).

[FourStrandArcGram](../Proofs/FourStrandArcGram.lean) checks (3)
after clearing the denominator. The theorem
`Jones.TL₄.ArcGram.gram_norm` works over any commutative ring with
parameters \(t,t_i\) satisfying \(t t_i=1\), using \(t=-y\).
In particular one can take the Laurent ring itself. The companion
`second_eq` checks (2) over the rationals for \(t\ne0,-1\) using
the existing Cayley–Hamilton theorem. Both use the actual word
action on columns, without assumptions on the closure.

## Bound the remaining shift

By the [disk calculation](four-strand-one-pair.md#the-disk-stabilizer),
\(H=(-1)^M y^L H_g\) with \(L=\ell+2M\). Let \(J_+\) be (2)
with \(H\) replaced by \(H_g(-1) H_g(y)\). At \(y=-1\) this
replacement pairing is one, \(T=-1\) and \(J_+=-4\). Define
\[
       E=\sum_{i:\,(-1)^i [y^i]J_+<0} i^2 |[y^i]J_+|.
\]
For all inputs \(0<E\le1416\), by exact arithmetic.
For \(L\ne0\) choose \(y=-e^{i\theta}\) with \(\theta=0\) or
\(\pi/|L|\) so that \((-1)^M y^L=H_g(-1)\).
Then \(J=J_+\) at that point. If \(4L^2\ge10E\) and \(|L|\ge3\),
\[
 \Re J\le-4+\theta^2 E/2<-2
\]
by \(\cos x\ge1-x^2/2\) and \(\pi^2<10\).
Yet \(G/l\) is positive definite for \(|\theta|<\pi/2\), so
Cauchy–Schwarz for \(e_1,B^2 e_1\) gives \(|J|\le |l|\le2\).
The same estimate holds at the semidefinite endpoint by continuity.
In fact the least \(E\) in the table is 37. Thus \(|L|<60\) and
\(4L^2<10E\) for every surviving shift.

The [certificate](../scripts/four-strand-shared-crossing.py) tests
(3) for exact division and nonnegativity at \(y+y^{-1}=x/16\)
for integers \(-32\le x\le32\). It uses the two-term recurrence
for \(16^i(y^i+y^{-i})\) with integer coefficients. Sixteen rows
survive. In all of them the norm is nonzero and its degree is
at most thirteen.

## The span counts an open word

Use the orthogonal splitting into \(e_1\) and the plane with basis
\(e_3,(1,1+t,t)^t\). Let \(v,z\) be the plane parts of \(g e_1\)
and \(g^{-1}e_1\), respectively, both multiplied by \(l\).
Explicitly the column \(x\) gives \((l x_3+y x_2,x_2)^t\).
Let \(S\) be the plane action of \(W\) divided by \(t^{2M}\).
The [stabilizer reduction](four-strand-one-pair.md#two-degree-counts)
gives
\[
 S=C^p R C^{i_1}R\cdots C^{i_{r-1}}R C^q,\quad
 C=\operatorname{diag}(y,1),\quad
 R=\begin{pmatrix} y+1+y^{-1}&-(1+y)(1+y^2)\\
                    (1+y)/y^2&-y-1-y^{-1}\end{pmatrix}
\]
with \(r\) involutions, \(r=M\bmod2\), internal \(i_j\ne0\),
and all exponents summing to \(N\). For \(r=0\) take just \(C^N\).

Up to a signed monomial,
\[
                     f=\det(Sv,z)/l .                          \tag{4}
\]
Indeed replace the three columns of \(f\) by
\(e_1,B e_1,B^{-1}e_1\) using an overall \(B^{-1}\) and a cycle.
In the plane the last two columns are \(v/l,S^{-1}z/l\) up to
units. The determinant of the basis change is \(-l\) and
\(\det S\) is a unit.

Here is the degree calculation for (4). At infinity measure degree
after multiplying the first coordinate by \(y^{-2}\). At zero
measure degree in \(1/y\) after multiplying the first coordinate
by \(y^{-1}\). In these rescaled coordinates the leading matrix
of \(R\) at **both** places has degree one and coefficient
\(\left(\begin{smallmatrix}1&-1\\1&-1\end{smallmatrix}\right)\).
Call a vector balanced if both coordinates are nonzero and of equal
degree at each place. Denote by \(h\) of such a vector the sum of
these two common degrees. A nonzero power \(C^i\) followed by \(R\)
takes a balanced vector to another one with \(h\) increased by
\(2+|i|\), since the input to \(R\) has a unique dominant coordinate.

For both placements, \(R C^q v\) and \(R C^{-p} z\) are balanced
for every \(p,q\). Their \(h\)'s are as follows.

| case | \(V(q)=h(RC^qv)\) | \(Z(p)=h(RC^{-p}z)\) |
|---|---|---|
| single | 1 if \(q=0\), else \(4+|q|\) | 2 if \(p=0\), else \(3+|p|\) |
| all | 4 if \(q=1\), else \(5+\max(q-1,0)+\max(-q-3,0)\) | 4 if \(p=0\), else \(5+\max(-p-4,0)+\max(p,0)\) |

For detail, the input degrees of the two coordinates at infinity
and at zero, before applying the power, are

| case | vector | infinity | zero |
|---|---|---|---|
| single | \(v\) | \(3,3\) | \(-1,-1\) |
| single | \(z\) | \(0,0\) | \(1,1\) |
| all | \(v\) | \(3,4\) | \(-4,-1\) |
| all | \(z\) | \(-4,0\) | \(3,3\) |

Add the power to the first degree at infinity and subtract it
at zero. For unequal degrees the new common degree is one plus
their maximum. For ties, direct multiplication checks the first
table, also done by the certificate.

For \(r\ge2\) take \(R C^{-p}\) across the determinant in (4),
using \(\det R=-1\). This leaves the balanced vector \(R C^{-p}z\)
on the right. From the other end start at \(R C^qv\) and apply
the internal powers and the remaining \(r-2\) involutions.
The last \(C^{i_1}\) makes the left vector unbalanced at each place,
so one term dominates in the determinant. Returning to the original
coordinates adds two degrees at infinity and subtracts one at zero,
exactly offsetting division by \(l\) in (4). Hence
\[
 \operatorname{span} f=Z(p)+V(q)+2(r-2)+\sum_{j=1}^{r-1}|i_j|
                      \ \ge\ 3r-2 .                            \tag{5}
\]
For \(r=1,\ p=0\) there is just the candidate \(q=N\).
For \(r=1,\ p\ne0\) the identical determinant calculation with
\(C^p R C^q v,z\) gives \(V(q)+1+|p|\) in the single case,
and \(V(q)+3+\max(p,-4)+\max(-p,0)\) in the all case.
The possible tie at infinity for \(p=-4\) in the latter case
does not cancel. The two leading coefficients of \(z\) are
\(-1,1\), whereas those of \(R C^qv\) are equal even for \(q=1\).

## From degree data to detection

For each of the sixteen rows the certificate recovers the powers
using the prescribed sum, parity and span. For span \(D\), (5)
gives \(r\le(D+2)/3,\ |p|\le D+4,\ |q|\le D+3\) when \(r\ge2\).
For \(r=1\) use the same bound on \(p\) and set \(q=N-p\).
Restore \(W\) by replacing \(R\) by \(U\), \(C\) by \(c\), and
multiplying by the central \(U^{M-r}\) in the first-arc stabilizer.
The final filter is equality to \(T\) by direct three-dimensional
Burau multiplication. Run

~~~sh
python3 scripts/four-strand-shared-crossing.py
~~~

The script prints the rows and all 23 surviving exponent lists.
The following reductions are checked directly by Artin relations.
For the single case write \(g=c b^2 c^{-1}ab\). The list of
powers includes \(p,q\) at its two ends when \(r>0\).

* For \(r=0\) the word already has length at most eleven.
* For \(M=-1\) the list is \((0,N)\). Use
  \(gU^{-1}=c b^2 c^{-1} a^{-1} b^{-1} c^{-1}\) and cycle the
  leading \(c\) to obtain \(b^2 c^{-1} a^{-1} b^{-1} a^h c^N\)
  of length at most eleven.
* For \(M=1\) the list is \((0,N)\). Use
  \(gU=c b a b a^3 c b\), cycle \(c\) and use
  \(c b c^i=b^i c b\). This gives \(b a b a^3 b^{N+1} c b a^h\),
  which destabilizes.
* The remaining lists are \((0,i,q)\) with \(M=0\), so
  \(W=U^{-1}c^i U c^q\). If \(q=0\), conjugate by \(U\) and
  cycle the first \(c\) using \(U g U^{-1}=c b a c^2 b^{-1} a c^{-1}\).
  The word \(b c^2 a b^{-1} a^{h+1} c^i\) has length at most eleven.
  Otherwise \(h=2\) and
  \(\beta=c b^2 c^{-1}a^{-1} b^{-1} c^i Z c^q\).
  When \(q=-1\), cycling and using \(c^{-1} b^{-1} c^i=b^i c^{-1}b^{-1}\)
  gives \(b^2 a^{-1} b^i c^{-1} b^{-1} Z\).
  When \(i=-1\), use \(c^{-1} b^{-1} c^{-1}=b^{-1} c^{-1} b^{-1}\)
  and \(b^2 a^{-1} b^{-1}=a^{-1} b^{-1}a^2\), then cycle to get
  \(a^{-1} b^{-1} c^{-1} b^{q+1} a^2 b^{-1} Z\).
  These exhaust the rows and both words destabilize.

For the all case put \(x=c\) if \(M=-2\), and \(x=b\) if \(M=-1\).
With \(z=\beta x\beta^{-1}\) the two rows at \(M=-2\) satisfy
\(xzx=zxz\). The four representatives at \(M=-1\) satisfy \(xz=zx\).
These are actual braid relations. The certificate cancels the quotient
word by reversing negative-positive pairs, mirroring, and reversing
again. For neighbors the rule is
\(a^{-1}b\to b a b^{-1}a^{-1}\), with analogous rules for every
ordered pair. For distant letters commute, and for equal indices
cancel. Only reduction to the empty word is used.
The [half-twist criterion](four-strand-arc-pairing.md#detecting-a-signed-monomial)
therefore gives arcs with disjoint interiors. The twists are distinct
since the permutation is a four-cycle. The disjoint and adjacent
theorems apply directly.

Finally the short words and the destabilizations use the existing
[eleven-letter Lean theorem](../Proofs/FourStrandElevenDetection.lean)
and [three-strand theorem](three-strand-automatic-detection.md).
The proof reducing to these results is on paper with exact Python
certificates.
