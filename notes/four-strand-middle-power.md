# An arbitrary middle power times a two-puncture disk stabilizer

Write \(a=\sigma_1,\ b=\sigma_2,\ c=\sigma_3\) and let \(D\) preserve
the isotopy class of the first standard arc in the four-punctured disk.

**Theorem (paper proof with an integer certificate).** The Jones
polynomial detects the unknot among closures of \(b^j D\), with no
bound on \(j\) or \(D\). More precisely, if the closure is a knot
with Jones polynomial one, mirror so \(j>0\). Then \(j=1\), or
\(j\in\{3,5\}\) and the braid is conjugate to
\[
             b^j a^{-1}b^{-1}a^{-2}b^{-1} c^{\pm1}.             \tag{1}
\]
In particular no such knot has Jones polynomial one for \(|j|\ge7\).

Equivalently one can take a product of an arbitrary power of a
half twist about an arc and any braid preserving a second arc that
meets the first just at a shared endpoint. Place these arcs simultaneously
as the middle and first standard arcs. This extends the
[adjacent-arc test](four-strand-adjacent-arc.md) to some pairs
with arbitrarily many intersections. See also the
[one-crossing corollary](#one-crossing-in-a-three-puncture-disk).

The main additional constraint is **divisibility at the roots where
the power disappears**. There the three-dimensional characteristic
polynomial has to admit a prescribed eigenvalue. Even when that
polynomial factors, the first derivative of the plane trace identity
imposes another condition.

## Two equations

Even \(j\) preserves the first pair of endpoints, impossible for a
four-cycle. For \(j=1\) the first arc and its image meet just at a
shared endpoint. Henceforth \(j\ge3\) is odd. Keep the writhe \(w\)
signed. Use the [disk calculation](four-strand-one-pair.md#the-disk-stabilizer)
and the [adjacent notation](four-strand-adjacent-arc.md#separate-two-traces-using-their-reciprocal-symmetries).
In particular
\[
 D=a^h W(c,\omega),\quad \omega=b a^2 b,\quad
 \ell=h-M,\quad N=n-M,\quad k=\ell+N=w-j-6M ,
\]
where \(n,M\) count \(c,\omega\) with signs in \(W\). Put
\(y=-t,\ \epsilon=(-1)^M,\ [i]=(y^i-1)/(y-1),\ Q=[j]\).
On the orthogonal line and plane the action of \(D\) is
\(\epsilon y^{2M+\ell}\) and \(y^{2M}S\) respectively.
Write \(A=\operatorname{tr} S,\ B=\operatorname{tr}(C^{-1}R S)\).

Define
\[
    p=y^2-1+Q,\qquad \alpha=y^2-1-y(y+1)Q .
\]
The two diagonal blocks of \((y^2-1)b^j\) are \(\alpha\) and
\(p I-y^2 Q C^{-1}R\). Indeed \(b^j=I+Q(b-I)\).
For \(b\) one may use the blocks of \(ab\) from the adjacent
calculation, dividing the first block by \(y\) and leaving the
plane block unchanged.

The folded braid is \(Z^M b^j a^k\) with \(Z=(ab)^3\). Let \(T\)
denote the standard trace and \(T_0\) the trace required by
[unit Jones](four-strand-trace-formula.md) at the same writhe when
the fold is replaced by \(Z^M a^{w-6M}\). With \(s=t+t^{-1}\),
\[
\begin{aligned}
 (s+1)T_0&=(1+t)t^{-(w+1)/2}-(s^2+s-1)
            -\epsilon(y^{3M}+y^{w-3M}),\\
 T&=T_0-\epsilon y^{3M+1}[k]Q .
\end{aligned}                                                    \tag{2}
\]
Indeed the actual folded trace is
\(\epsilon y^{3M}(y^k+y^j-y[k]Q)\). Subtract the replacement
trace and use \((y-1)^2+y=-y(s+1)\).

Put \(F=(y^2-1)y^{-2M}T,\ P=F-\epsilon y^\ell\alpha\).
Taking the trace and using the two reciprocal symmetries gives
\[
  pA-y^2 Q B=P,\qquad p^* A+y^{-1}Q^* B=\epsilon y^N P^*=P_2 ,
\]
where the star inverts \(y\). Thus
\[
 \mathcal D=(1+y)y^{1-j} Q^2,\qquad
 A=\frac{y^{-1}Q^*P+y^2 Q P_2}{\mathcal D},\quad
 B=\frac{p P_2-p^*P}{\mathcal D}.                               \tag{3}
\]
Here \(\mathcal D\) is the determinant by \(Q^*=y^{1-j}Q\).

## The folded restrictions

For \(k<0\) the alternating hyperbolic center exponent is \(M\).
For \(k>0\), hence \(k\ge2\), use
\[
  a^k b^j= Z a^{k-1} b^{-2}a^{-1} b^{j-2}
       \ \sim\ Z a^{k-2} b^{-1} a^{j-2} b^{-1}.
\]
The first step uses \(Z=a^2 b a^2 b\) and \(b^{-1}ab=aba^{-1}\).
The second uses \(a^{-1}ba=bab^{-1}\). The center exponent is
\(M+1\) and there are at most two alternating pairs.

Consequently the [writhe and fold table](four-strand-unitary-obstruction.md#the-other-folded-images)
and [signature and run restrictions](four-strand-folded-signature.md)
give \(w\in\{-3,-1,1,3\}\). For \(k\ne0\) we need
\(|2(M+[k>0])-w|=1\), where the bracket here is an indicator.
The restrictions apply to either sign since mirroring a hyperbolic
fold negates its center exponent and preserves the pair count.
For \(k=0\) the only possibilities are \((w,j)=(-3,3),(-1,5)\).
In particular \(-3\le M\le2\).

## A sparse root condition

At any nonidentity \(j\)-th root \(y\) we have \(b^j=I\) on the
standard module. Thus \(T=T_0\) and \(\epsilon y^{\ell+2M}\) is
an eigenvalue. Set
\[
   L(y,z)=-y^w+\epsilon y^w T_0^* z - T_0 z^2+\epsilon z^3 .
\]
This is the characteristic polynomial evaluated at \(\epsilon z\),
using determinant \(y^w\) and the reciprocal trace for the inverse.
In all cases \(T_0\) is Laurent, and \(L(1,1)=0\) by (2).
It follows that
\[
         L(y,y^u)=0\pmod{y^j-1},\qquad u=\ell+2M .             \tag{4}
\]

Suppose \(j\ge7\). The fold restrictions give just the six pairs in
the following table and the four pairs \(M=\pm1,\ w=M,3M\).
The latter need a separate derivative argument below.

| \((w,M)\) | \((-3,-3)\) | \((-3,-2)\) | \((-1,-2)\) | \((-1,0)\) | \((1,0)\) | \((3,2)\) |
|---|---|---|---|---|---|---|
| maximum span | 42 | 24 | 28 | 8 | 8 | 24 |

Here is how the table bounds \(j\) independently of \(\ell\).
To cancel \(-y^w\) in (4), some term \(c\,y^b z^i\), \(1\le i\le3\),
satisfies \(iu+b=w\bmod j\). Substitute \(y=x^i\) in (4). Then
\[
                L(x^i,x^{w-b})=0\pmod{x^j-1}.
\]
This needs no coprimality assumption on \(i,j\).
For each pair the [certificate](../scripts/four-strand-middle-power.py)
checks that these finitely many polynomials are nonzero and computes
their maximum span, an upper bound for \(j\). Testing (4) modulo
\(y^j-1\) up to those bounds leaves just
\((j,w,M)=(9,-3,-3)\) with \(u=4,7\bmod9\) for the six pairs.

## The extra condition at a simple root of Q

Continue to suppose \(j\ge7\), with \(M=\pm1,\ w=M,3M\).
Here \(\epsilon=-1,\ T_0=-y^{2M}\). Put
\(G=y^{M+1}(y^k-1)-y^{\ell+1}\). Then
\[
 P/(1+y)=(y-1)(y^\ell-1)+QG .
\]
Substitution in (3) gives
\[
 yA=(y-1)\frac{(y^\ell-1)(1-y^{N+j-\ell})}{Q}
               +G-y^{N+2}G^*.                                  \tag{5}
\]
At a primitive \(j\)-th root \(y\), \(y^k\ne1\) since
\(w-6M\) has absolute value three or five. The numerator of
the fraction must vanish. Exactly one of \(j\mid\ell\) and
\(j\mid N+j-\ell\) holds. The original equation \(pA-y^2 Q B=P\)
at this root also forces \(A=y^\ell-1\).
Evaluate (5) with this value, using
\((y^{dj}-1)/Q=d(y-1)\) at the root for every integer \(d\).
In detail the part \(G-y^{N+2}G^*-y(y^\ell-1)\) equals
\[
 (y^{M+1}+y^{1-M-\ell})(y^k-1)-2y^{\ell+1}+y^{N-\ell+1}+y .
\]

* If \(\ell=dj\), divide out \(y^k-1\) to get
  \(d(y-1)^2=y^2+y+1\). This would give the same value of
  \(1+3/(y+y^{-1}-2)\) at all primitive roots. The roots with
  arguments \(2\pi/j\) and \(\pi-\pi/j\) give different values.
* If \(N+j-\ell=dj\), then \(y^k=y^{2\ell}\). Divide out
  \(y(y^\ell-1)\) to get
  \[
    (d-1)(y+y^{-1}-2)=y^{M+\ell}+y^{-M-\ell}.
  \]
  At the primitive root of argument \(\pi-\pi/j\) the factor
  multiplying \(d-1\) has magnitude greater than two. Thus \(d=1\),
  impossible since a power of an odd-order root cannot be \(\pm i\).

This rules out all four exceptional pairs for \(j\ge7\).

## The remaining traces

The root test (4) leaves twelve triples \((j,w,M)\), all with
\(j=3,5,9\), \(-14\le k\le12\), and \(F\) supported in \([-11,12]\).
In the numerator of \(B\) in (3) the two terms from \(F\) are
supported in
\([-19,11]\cup[N-11,N+19]\). The other terms are
\[
      -y^{N-\ell}p\alpha^*+\epsilon y^\ell p^*\alpha .
\]
They have highest degrees \(2N-k+j-1,\ k-N+j\) and lowest
degrees \(2N-k-j,\ k-N-j+1\), respectively.
If \(|N|\ge40\) they give both extremes. The span after dividing
by \(\mathcal D\) exceeds \(|N-1|\), excluding a pure \(C\)-power.
The leading coefficients of \(B\), up to a common sign, are

| | \(j=3\) | \(j=5,9\) |
|---|---|---|
| \(N\ge40\) | \(2\) | \(1,-1\) |
| \(N\le-40\) | \(1,1,-3,2\) | \(1,1,-1,0\) |

Indeed for the top four terms one can divide just the highest
block by \(\mathcal D\), using \(p=y+2y^2+y^3+\cdots+y^{j-1}\)
and \(\alpha=-(1+y)(1+y^2+\cdots+y^j)\).
The first row contradicts the top sign or the nonnegative next
coefficient. The second contradicts the
[four-coefficient formula](four-strand-crossing-arc.md#a-forbidden-string-of-four-coefficients).
With a single long exponent the quadratic coefficient is
\(1-[r=2]-D\) and the cubic is at most \(-[r=2]-[r=3]-3D+2\).
A single involution also fails by its explicit trace.

For \(|N|\le39\), test (4), exact division in (3) and the same
trace conditions as in the one-crossing calculation. Use exponent
sums \(N,N-1\) and involution parities \(M,M+1\) for \(A,B\).
The [script](../scripts/four-strand-middle-power.py) checks that
both counts are at most two whenever both traces survive the
coefficient tests, then compares the full traces. Run

~~~sh
python3 scripts/four-strand-middle-power.py
~~~

The only rows have \(M=-1,\ \ell=0\) and
\[
 (j,w,N)=(3,-3,0),(3,-1,2),(5,-1,0),(5,1,2).
\]
In each, \(W\) has cyclic form \(r c^N\) and \(\omega W\) has
cyclic form \(c^{N-1}\), with \(r\) representing \(U=c\omega\)
modulo \(U^2\). Apply the [relative conjugation argument](four-strand-adjacent-arc.md#recover-the-relative-conjugation)
to \(X=\omega W\) and the inverse multiplier \(\omega^{-1}\).
Here \(N-1\ne0\), and conjugating \(W\) by powers of \(\omega\)
is allowed since \(a^2\omega\) commutes with \(b^j,a\).
Restoring the total \(U\)-exponent gives \(W=\omega^{-1}c^{N-1}\)
and \(h=-1\), proving (1). The certificate checks these words by
direct Burau multiplication. Their lengths are nine or eleven, so
[the Lean eleven-letter theorem](../Proofs/FourStrandElevenDetection.lean)
finishes the proof. The reduction and root arguments are on paper.

## One crossing in a three-puncture disk

Suppose an arc and its image share one endpoint and meet minimally
at one interior crossing, and their union lies in a disk containing
just the three endpoints as punctures. Their two segments from the
shared endpoint to the crossing make a simple loop. The other two
rays at the crossing are on the same side of this loop, and must
be inside it since an empty loop would allow removal of the crossing.

There are just two ordered configurations in this disk, exchanged
by reflection. Indeed match the loops and their two interior tails
in the order specified at the crossing, extend over the remaining
disk inside and then across the exterior. Both configurations are
realized by the first arc and its image under \(b^{\pm3}\).
Take the half twists in a round disk about punctures two and three,
with the first arc entering along a radius. The image winds through
angle \(\pm3\pi\) across a collar, meeting the original radius once
in the interior after separating the common initial segment. This
intersection is essential. The [folded pairing](four-strand-arc-pairing.md#the-exact-minimum-at-minus-one)
has absolute value three at minus one, whereas for disjoint interiors
at one common endpoint it is one, by placing the pair as the first
and second arcs. In this comparison multiplying the placement braid
on either side by a first-arc stabilizer only changes the sign of
the lower left entry, since its fold at minus one is a signed upper
unitriangular matrix. The theorem therefore applies with \(j=\pm3\).
