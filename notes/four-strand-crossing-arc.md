# An arc crossing its image once, with four distinct endpoints

**Theorem (paper proof with an integer certificate).** Let a four-braid
close to a knot with Jones polynomial one. Suppose an embedded arc between
punctures and its image have four distinct endpoints and one transverse
interior intersection up to isotopy. The braid is conjugate, up to mirror,
to a word of length at most eleven. In particular the knot is trivial.

Together with the [disjoint](four-strand-one-pair.md) and
[adjacent](four-strand-adjacent-arc.md) cases, this raises the minimum
number of interior intersections in a four-braid counterexample to **two**
for every arc joining opposite points of the permutation cycle. For
consecutive points the previous bound is one. The
[middle-power theorem](four-strand-middle-power.md#one-crossing-in-a-three-puncture-disk)
excludes one crossing in a disk containing just the three endpoints.
These geometric bounds are unconditional. No injectivity of Burau is needed.

## Place the two arcs

Use \(a=\sigma_1,\ b=\sigma_2,\ c=\sigma_3,\ \Delta=bacbac=acbacb\).
Mirror to positive writhe. Send the pair to the first standard arc
and its image under \(b^2\Delta\). Indeed \(\Delta\) exchanges the
outer arcs and \(b^2\) twists about the middle two punctures. In
the twisting annulus the outer arcs give two radial segments, one
of which now winds once across the other. The union of any such pair
is a tree with four leaves and alternating rays at the crossing.
We can match rays in cyclic order since the individual arcs are
unoriented. Extend across a regular neighborhood and then the exterior
annulus. After this conjugation the [disk stabilizer](four-strand-one-pair.md#the-disk-stabilizer)
description gives
\[
  \beta=b^2\Delta a^h W(c,\omega),\qquad \omega=b a^2 b,\quad U=c\omega .
\]
Let \(n,M\) be the exponent sums of \(c,\omega\) in \(W\). Put
\[
 m=M+1,\quad \ell=h-M,\quad N=n-M-1,\quad
 k=\ell+N=w-3-6m,\qquad d=k+1 .
\]
The fold is \(Z^m b^2 a^d\), where \(Z=(ab)^3\) and \(d\) is odd.
For \(d<0\) the alternating hyperbolic form has center exponent \(m\)
and one pair of runs. For \(d>2\) use
\[
 a^d b^2 = Z a^{d-2} b^{-1}a^{-2}b \ \sim\ Z a^{d-2} b^{-2},
\]
by \(Z=a^2 b a^2 b\) and \(b^{-1}ab=aba^{-1}\). The center exponent
is now \(m+1\) and again there is one pair. For \(d=1\) the projective
order is two. Apply the [writhe bound](four-strand-unitary-obstruction.md)
and [folded signature and run bounds](four-strand-folded-signature.md).
The positive writhe is 1, 3 or 5. At 5 the fold must be hyperbolic
with at least three pairs. In any hyperbolic case twice the center
exponent differs from the writhe by one. This leaves
\[
        (w,m)=(1,0),(1,1),(1,-1),(3,0),(3,1),(3,2).
\]

## Separate the two plane traces

Set \(y=-t,\ \epsilon=(-1)^M\). Use the same orthogonal splitting
\(e_1\) and \(V=\langle e_3,v\rangle,\ v=(1,1+t,t)^t\) as in the
[adjacent case](four-strand-adjacent-arc.md#separate-two-traces-using-their-reciprocal-symmetries).
The stabilizer factor acts by \(y^h t^M\) and \(t^{2M}S\) respectively.
In \(S\) the letters \(c,\omega\) act by \(C,C^{-1}R\) with
\[
 C=\operatorname{diag}(y,1),\quad R=t^{-2}U|_V,\quad R^2=I,\quad
 R_{11}=-R_{22}=s=y+1+y^{-1},\quad R_{12}R_{21}=1-s^2 .
\]
Define \(X=S C^{-1},\ A=\operatorname{tr} X,\ B=\operatorname{tr}(RX)\).
The diagonal blocks of \(t^{-2}b^2\Delta\) are
\[
 \frac{t(1-t)}{1+t},\qquad
 \frac{y C^{-1}-y^2 C^{-1}R}{1+t}.
\]
For a direct check, \(t^{-2}\Delta\) takes the ordered basis to
\((-t e_3,-t^{-1} e_1,-v)\). Apply \(b^2\) using
\(b^2 e_1=e_1+t(1-t)e_2,\ b^2 e_3=e_3+(1-t)e_2,\ b^2 e_2=t^2 e_2\)
and \(e_2=(v-e_1-t e_3)/(1+t)\). The off-diagonal entries of
\(t^2 C^{-1}R\) are \(t(1-t)(1+t^2)\) and \(1-t\).

Write \(T,T_f\) for the standard and folded traces of the whole braid.
By triangular powering and the [Jones trace formula](four-strand-trace-formula.md),
with \(z=t+t^{-1}\),
\[
 T_f=(-1)^m y^{3m}\left(y^d+y^2-(y+y^2)\frac{y^d-1}{y-1}\right),\qquad
 (z+1)T=(1+t)t^{-(w+1)/2}-(z^2+z-1)-T_f .
\]
Taking the trace using the blocks gives
\[
 P=A-y B=F+\epsilon(1+y)y^\ell,\qquad F=(1-y)y^{-3-2M}T .
\]
Both \(X,RX\) are unitary over the rational function field with
involution \(*:y\mapsto y^{-1}\), with determinants
\(\epsilon y^N,-\epsilon y^N\). Thus \(\epsilon y^N P^*=A+y^{-1}B\)
and
\[
      B=\frac{\epsilon y^N P^*-P}{y+y^{-1}},\qquad A=P+yB .       \tag{1}
\]

## A forbidden string of four coefficients

The trace of a cyclic word \(R C^{k_1}\cdots R C^{k_j}\) with
\(j\ge1\) and all \(k_i\ne0\) **cannot start with**
\(1,1,-1,-1\) in descending powers after division by its leading
sign. Include zeros at missing degrees.

Here is a more precise refinement of the [two degree counts](four-strand-one-pair.md#two-degree-counts).
Denote the top four normalized coefficients by \(1,E,u,v_3\).
Call an exponent long if its magnitude exceeds one. Let \(2D\)
count the changes of sign in the cyclic list. Then \(E\) counts
the long exponents. For \(j\ge2\) we have
\[
\begin{array}{c|cc}
     & u & v_3\\ \hline
 E=0 & -D & -2D\\
 E=1 & 1-[r=2]-D & -[r=2]-[r=3]-3D+H .
\end{array}                                                     \tag{2}
\]
Here \(r\) is the magnitude of the sole long exponent in the second
row, and \(H\) counts sign changes incident to it, at most
\(\min(2,2D)\). For two vertices count the two edges separately.

To prove this, put \(x=y^{-1}\), \(f=1+x+x^2\). Choose state one
at positive exponents and two at negative exponents to obtain
the unique path of maximal degree. In the trace expansion, flip
these choices on a subset \(I\) of positions. If there are \(2D_I\)
transitions in the resulting state list, its term after division
by the leading monomial including sign is
\[
  (-1)^{|I|}x^{\sum_{i\in I}|k_i|} f^j (1-x^2/f^2)^{D_I}.
\]
Indeed each pair of off-diagonal entries contributes \(1-s^2\)
and the sign at the top is the parity of visits to state two.
Replacing the last factor by one and summing gives
\(f^j\prod_i(1-x^{|k_i|})\), hence the assertion about \(E\).
For \(E=0,1\) this product is respectively
\((1-x^3)^j,\ f(1-x^3)^{j-1}(1-x^r)\).
Through degree three the correction is
\[
     -D x^2+\left((2-j)D+\sum_{i\ {\rm short}}D_{\{i\}}\right)x^3 .
\]
A single flip gives \(D_{\{i\}}=D+1-H_i\), with \(H_i\) the number
of incident changes. Summing \(H_i\) over all vertices gives \(4D\),
proving (2). For \(E=1,\ u=v_3=-1\), one needs \(D=1,\ H=3\)
if \(r=2\), or \(D=2,\ H\ge5\) otherwise. Both are impossible.
For \(j=1\) the normalized polynomial is just \(f(1-x^{|k_1|})\),
which also excludes the string.

## A uniform cutoff

For the six input pairs, \(F\) is integral Laurent with support in
\([-9,4]\), and \(-12\le k\le4\). The numerator in (1) is
\[
 y^{N-\ell}(1+y^{-1})-\epsilon y^\ell(1+y)+
 \epsilon y^N F^*-F .
\]
The last two terms are supported in \([N-4,N+9]\cup[-9,4]\).
For \(N\ge25\) the first block is highest and the second is lowest.
For \(N\le-25\) their roles reverse. In each case the four highest
coefficients of the numerator are proportional to \(1,1,0,0\),
and its span is greater than \(|N|+2\), using \(\ell=k-N\).
Consequently \(B\) has span greater than \(|N|\) and starts with
the forbidden string after division by its sign. It cannot be the
trace of a pure \(C\)-power or of \(R\) either. Thus \(|N|\le24\).

For the remaining integers the [certificate](../scripts/four-strand-crossing-arc.py)
checks (1), first testing divisibility by \(y^2+1\). It applies
the [cyclic span and sign tests](four-strand-adjacent-arc.md#a-finite-exponent-table)
with exponent sum \(N\) in both columns and involution parities
\(M,M+1\). It checks the full trace for zero or one involution,
and applies (2) for larger counts, using \(r=\mathrm{span}-3j+1\)
when \(E=1\). Whenever both columns survive, all possible counts are
at most two. Compare the full two-involution traces as in the
adjacent case. The result is below. A dash denotes \(C^N\), and
parentheses give the cyclic list after the involutions, including
\((0)\) for \(R\) alone.

| \(w\) | \(m\) | \(N\) | \(\ell\) | \(X\) | \(RX\) |
|---|---|---|---|---|---|
| 1 | 0 | −4 | 2 | (−4) | (−3,−1) |
| 1 | 0 | −1 | −1 | (−1) | – |
| 1 | 0 | 0 | −2 | (0) | – |
| 1 | 1 | −7 | −1 | – | (−7) |
| 1 | 1 | −2 | −6 | – | (−2) |
| 1 | −1 | 1 | 3 | – | (1) |
| 1 | −1 | 2 | 2 | – | (2) |
| 1 | −1 | 6 | −2 | (1,5) | (6) |
| 3 | 0 | 0 | 0 | (0) | – |
| 3 | 0 | 1 | −1 | (1) | – |
| 3 | 1 | −5 | −1 | – | (−5) |
| 3 | 1 | −2 | −4 | – | (−2) |

## Lift and shorten

Use the formal free product \(\langle c,r\mid r^2=1\rangle\) with
\(r\) representing \(U\) modulo the central \(U^2\) in the disk
stabilizer. For \(X\) take the word \(W c^{-1}\), replacing \(\omega\)
by \(c^{-1}r\). Write its reduced form
\[
           r^i c^{k_1} r c^{k_2}\cdots r c^{k_j} r^l,\quad
          i,l\in\{0,1\},\quad k_s\ne0 .
\]
If there are no \(c\)'s we have just \(1\) or \(r\). Otherwise
exactly one of \(X,rX\) has opposite end bits, so cyclically
displays **all** \(j\) powers separated by \(j\) involutions.
The other cyclically has at most \(j-1\) involutions. Thus the
table bounds the whole reduced word, including its conjugating
part.

Cycle the final \(c\) in \(W=(W c^{-1})c\) to the front and put
\[
    g=c b^2\Delta,\qquad J=a U=c b^2 a b^2,\qquad J^2=\Delta^2 .
\]
Here \(a b a^2 b=b^2 a b^2\) by two braid moves. We can replace
each \(U\) in the lift by \(J\), leaving the overall factor
\(a^\ell\) after \(g\), since \(a\) commutes with the stabilizer.
The total exponent of \(J\) must be \(M\), so restore any missing
even power centrally. Conjugating the reduced word by \(r\) is
allowed, since \(J\) commutes with \(g\) by
\(\Delta J\Delta^{-1}=a b^2 c b^2\). This toggles both end bits.
We use
\[
 \Delta J^{-1}= b^{-1} c^{-1} a b,\qquad
 gJ^{-1}=J^{-1}g=b^{-2}a^{-1}\Delta=b^{-1} c b a b .
\]
For the first identity expand
\(b^{-2}c^{-1}b^{-2}a^{-1}\Delta\) using \(a^{-1}\Delta=bcbab\)
and \(c^{-1} b^{-1} c=b c^{-1} b^{-1}\).

* In all rows with a dash we have, up to conjugacy,
  \(g J^M a^\ell c^N\). At \(m=0\) use the formula for \(gJ^{-1}\).
  At \(m=1\) cycle \(c\) back to get
  \(b^2\Delta a^\ell c^{N+1}=b^3acb a^{\ell+1} c^{N+2}\).
  At \(m=-1\) use \(c b^2\Delta^{-1}a^\ell c^N\) and cancel a
  \(b\) using \(\Delta=acbacb\). Each length is at most eleven.
* At \(m=0,\ N=-4\) the lift is
  \(g a^2 c^p J^{-1} c^q\), with \(\{p,q\}=\{-3,-1\}\).
  This is \(c b^2 c^2 a^p b^{-1} c^{-1} a b c^q\).
  Cycling the initial \(c\) cancels one letter and leaves eleven.
* At \(m=-1,\ N=6\) the lift is
  \(g J^{-1} c^p J^{-1} c^q a^{-2}\) with \(\{p,q\}=\{1,5\}\).
  The displayed identities give
  \(b^{-2} a^{p-1} b^{-1} c^{-1} a b c^q a^{-2}\).
  The certificate replays the two short lists of local moves in
  MOVES. Each line in a list is a cyclic rotation before commuting
  \(a^{\pm1},c^{\pm1}\) or applying a signed three-letter braid
  relation at the front. The final rotation starts with an inverse
  pair, reducing thirteen letters to eleven.

Run the certificate with

~~~sh
python3 scripts/four-strand-crossing-arc.py
~~~

It also checks the writhe and the full standard Laurent trace of
all fourteen representatives before and after the reductions.
The Lean theorem [detects_for_word_length_le_eleven](../Proofs/FourStrandElevenDetection.lean)
now applies. The geometric and algebraic reduction to that theorem
is on paper.
