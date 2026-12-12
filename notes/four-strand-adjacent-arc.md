# Four-braid detection when an arc and its image meet at one endpoint

**Theorem (paper proof with a short integer certificate).** Let a
four-braid close to a knot with Jones polynomial one. Suppose some
embedded arc joining two punctures and its image have disjoint
interiors up to isotopy relative to the punctures, and share exactly
one endpoint. The braid is conjugate, up to mirror, to a word of
length at most eleven. In particular its closure is unknotted.

Together with [the disjoint case](four-strand-one-pair.md), this gives
an **unconditional** obstruction. In a four-braid counterexample every
arc between distinct punctures must intersect its image in the interior
even after minimizing intersections. Two common endpoints are impossible
because a four-cycle preserves no two-element subset. The proof does
not use Burau faithfulness.

The [arc pairing bounds](four-strand-arc-pairing.md) give an
algebraic test for the two arc configurations and an unconditional
lower bound at writhe five.
The [one-crossing theorem](four-strand-crossing-arc.md) also handles
one interior intersection when all four endpoints are distinct.

## Normalize the arcs

Write \(a=\sigma_1,\ b=\sigma_2,\ c=\sigma_3,\ \omega=b a^2 b,\ U=c\omega\)
as in the [disk calculation](four-strand-one-pair.md#the-disk-stabilizer).
Mirror to positive writhe. Move the ordered pair of arcs to the first
and second standard arcs by a homeomorphism of the punctured disk.
Indeed their union is an embedded path through three punctures. Map
a disk neighborhood of this path first, then extend over the exterior
with its one remaining puncture. Since \(ab\) sends the first arc
to the second, the conjugated braid has form
\[
                 \beta=ab\,a^h W(c,\omega).
\]
As before let \(n,M\) be the exponent sums of \(c,\omega\) in \(W\).
Define
\[
       \ell=h-M,\quad N=n-M,\quad k=\ell+N=w-2-6M,\quad
       y=-t,\quad \epsilon=(-1)^M.
\]
The fold is conjugate to \(Z^M a^{k+1}b\), with \(Z=(ab)^3\).
Write \(d=k+1\), which is even. For \(d<0\) the projective image
is hyperbolic with one alternating pair, center \(M\), after swapping
the generators. For \(d>4\) use \(Z=a^2 b a^2 b\) to rewrite the
fold up to conjugacy as \(Z^{M+1}a^{d-4}b^{-1}\). These cases must
satisfy the [signature restriction and run bound](four-strand-folded-signature.md#the-signature-fixes-the-center-up-to-two-choices).
In particular neither is possible at writhe five. For \(d=0,2,4\)
the projective types are parabolic of exponent one, elliptic of
order two, and parabolic of exponent minus one, respectively.
The [folded table](four-strand-unitary-obstruction.md#the-other-folded-images)
therefore leaves exactly the following inputs to the trace test.
\[
          (w,M)=(1,0),(1,1),(1,-1),(3,0),(3,1),(3,2).
\]

## Separate two traces using their reciprocal symmetries

Use the orthogonal basis \(e_1,e_3,v\) from the disk calculation,
where \(v=(1,1+t,t)^t\). On the first line \(a^h W\) acts by
\(y^h t^M\), and on the plane \(V=\langle e_3,v\rangle\) by
\(t^{2M}S\). Define \(C=\operatorname{diag}(y,1)\) and let \(R\)
be the matrix of \(t^{-2}U\) on \(V\). Thus \(S\) is obtained from
\(W\) by replacing \(c,\omega\) by \(C,C^{-1}R\) respectively.
We need both
\[
       A=\operatorname{tr} S,\qquad B=\operatorname{tr}(C^{-1}R S).
\]

The diagonal blocks of \(ab\) in this splitting are \(-t/(1+t)\)
and \(t^2(I-C^{-1}R)/(t^2-1)\). For example, on the plane the
block is
\[
       \frac1{1+t}\begin{pmatrix}1&t(1+t^2)\\1&t(1-t)\end{pmatrix}.
\]
These formulas follow by acting on each of the three basis columns
and splitting off the \(e_1\) component. Consequently if \(T\) is
the standard Burau trace of \(\beta\),
\[
   A-B=(1+y)F+\epsilon(y^\ell+y^{\ell-1}),\qquad
   F=\frac{(1-t^{-2})t^{-2M}T}{1+y}.                         \tag{1}
\]
Here \(T\) is already known from \(w,M\). In fact the folded trace is
\[
      T_f=\epsilon y^{3M}\left(y^d+y-y\frac{y^d-1}{y-1}\right)
\]
by triangular powering, and for \(s=t+t^{-1}\) unit Jones implies
\[
   (s+1)T=(1+t)t^{-(w+1)/2}-(s^2+s-1)-T_f .
\]

Denote substitution \(y\mapsto y^{-1}\) by a star. The two
matrices have determinants \(\epsilon y^N,-\epsilon y^{N-1}\)
and preserve the Hermitian form on \(V\). Hence
\(\epsilon y^N(A-B)^*=A+yB\). Combining with (1) gives **both**
traces individually, with \(N=k-\ell\) the only remaining freedom.
\[
\begin{aligned}
 A&=y^{N-\ell}+\epsilon y^\ell+yF+\epsilon y^{N-1}F^*,\\
 B&=y^{N-\ell}-\epsilon y^{\ell-1}-F+\epsilon y^{N-1}F^* .
\end{aligned}                                                \tag{2}
\]

## A finite exponent table

For the six inputs above, \(F\) is integral Laurent, supported in
\([-9,2]\), and \(-11\le k\le5\). Thus the correction terms on
each line of (2) lie in
\([-9,3]\cup[N-3,N+8]\). If \(|\ell|\ge24\), the two explicit
monomials are the extremes, separated from these intervals by at
least two. The spans are \(|3\ell-k|\) and \(|3\ell-k-1|\),
strictly larger than \(|N|,|N-1|\), respectively, and both
next-to-top coefficients vanish. By the
[cyclic degree count](four-strand-one-pair.md#two-degree-counts)
neither trace comes from a pure diagonal power and both spans must
be divisible by three. This is impossible for consecutive integers.

The [certificate](../scripts/four-strand-adjacent-arc.py) evaluates
(2) on the remaining 47 integer values for each input. It never
enumerates braid words. Run it with

~~~sh
python3 scripts/four-strand-adjacent-arc.py
~~~

Here are the exact filters. In a cyclic product with \(j\) involutions
and nonzero intervening exponents summing to \(b_0\), the span \(D\)
is at least \(2j+|b_0|\) and at least \(3j\). The leading coefficient
is a sign. The next coefficient divided by it counts the exponents
of magnitude greater than one, at most \(\min(j,D-3j)\). If that
count is zero then \(D=3j\) and exactly \((j-b_0)/2\) exponents
are negative. Use \(b_0=N,N-1\) and \(j\equiv M,M+1\bmod2\)
respectively. Also allow a pure \(C^{b_0}\) for even parity and
a single \(R\) of trace zero for odd parity with \(b_0=0\).

Whenever both traces pass, the remaining counts are at most two.
The final test compares the full polynomials with the traces of
\(C^i,\ RC^i,\ RC^i RC^j\), respectively
\[
    1+y^i,\quad f(y^i-1),\quad
    f^2(1+y^{i+j})+(1-f^2)(y^i+y^j),\qquad f=y+1+y^{-1}.
\]
For the last expression \(|i|+|j|=D-4\). In the table a dash
denotes a pure \(C\)-power. Parentheses list the powers following
successive \(R\)'s up to cyclic permutation.

| \(w\) | \(M\) | \(\ell\) | \(N\) | \(W\) | \(\omega W\) |
|---|---|---|---|---|---|
| 1 | 0 | −2 | 1 | – | (0) |
| 1 | 0 | 0 | −1 | – | (−2) |
| 1 | 0 | 2 | −3 | (−2,−1) | (−4) |
| 1 | 1 | −5 | −2 | (−2) | – |
| 1 | 1 | −1 | −6 | (−6) | – |
| 1 | −1 | −1 | 6 | (6) | (1,4) |
| 1 | −1 | 3 | 2 | (2) | – |
| 3 | 0 | 0 | 1 | – | (0) |
| 3 | 1 | −3 | −2 | (−2) | – |
| 3 | 1 | −1 | −4 | (−4) | – |

## Recover the relative conjugation

The two cyclic forms alone need not specify arbitrary matrices.
Here they are forms of two words differing by a **known multiplier**.
Work in the formal free product
\(\langle c,r\mid r^2=1\rangle\), where \(r\) stands for \(U\)
modulo \(U^2\), and write \(\Omega=c^{-1}r\) for the image of
\(\omega\). We only use reductions by this relation. They lift to
the disk stabilizer by restoring the central power of \(U^2\)
determined by the total exponent \(M\) of \(U\). Thus no assertion
about injectivity of a matrix representation of the free product
is needed.

Conjugating \(W\) by any power of \(\omega\) is allowed. It gives
conjugacy of the original braid by the corresponding power of
\(a^2\omega=(ab)^3\). This commutes with \(ab,a\), and its
conjugation on \(W\) equals that of \(\omega\) since \(a\)
centralizes \(W\).

We use two elementary reductions for a multiplier \(c^\eta r\)
where \(\eta=\pm1\), up to conjugating the word \(X\) by powers
of the multiplier.

* If \(X\) is conjugate to \(c^b,\ b\ne0\), and the product
  \(c^\eta r X\) cyclically has one \(r\), then \(X=c^b\) up
  to the allowed conjugation.
* If \(X\) cyclically has one \(r\), and the product cyclically
  has two, then \(X=c^q r c^{b-q}\) up to the allowed conjugation,
  where \(b\) is the sum of its \(c\)-exponents.

For the first assertion write \(X=x c^b x^{-1}\), with \(x\)
shortest in syllables after the allowed conjugations. If nonempty
it ends in \(r\). For the second, peel off matching end syllables
to write \(X=x(c^q r c^{b-q})x^{-1}\) with shortest \(x\).
If nonempty it must end in \(r\) since a power of \(c\) can be
absorbed into the parentheses. Neither inner end exponent can
then be zero, since an \(r\) at either end would cancel one of
the two neighboring \(r\)'s and shorten \(x\).

In either case if \(x=r\), left multiplication by the multiplier
leaves just a \(c\)-power which can be absorbed. A longer \(x\)
starting with \(r\) shortens by the same multiplication and merging
the next \(c\)-power. If \(x\) starts with \(c^\eta\), multiply
instead by the inverse to cancel the first two syllables. Otherwise
it starts with \(c^i\), \(i\ne0,\eta\). In the product the final
\(c^{-i}\) merges cyclically with \(c^\eta\) without disappearing.
All the \(r\)'s survive, at least three in the first case and four
in the second. Both contradict the required counts, proving the claims.

Apply these reductions to \(X=W\) or \(X=\Omega W\). In the
reverse direction the multiplier \(\Omega^{-1}=r c\) can first
be conjugated by \(c\) to \(c r\). Undoing this only changes the
free exponent \(q\) in the second form.

## Short representatives

Here we restore the central factors and use \(h=\ell+M\).

* If the \(W\) column is a dash, \(W=c^N,\ M=0\). The length of
  \(ab a^h c^N\) is at most five.
* If the \(\omega W\) column is a dash, then
  \(W=U^{M+1}\omega^{-1} c^{N-1}\).
  For \(M=-1\) this gives \(ab a^2\omega^{-1}c\).
  For \(M=1\) it gives \(ab a^h c b a^2 b c^N\).
  Move \(a^h\) through \(W\) and cycle to combine with \(a\).
  This gives length at most eleven except at \((h,N)=(0,-6)\).
  There replace \(bcb\) by \(cbc\), commute the first \(c\)
  past \(a\) and cycle to cancel a final \(c^{-1}\).
* For \((M,\ell,N)=(-1,-1,6)\), the two-exponent form has
  \(\{q,5-q\}=\{1,4\}\) since
  \(\Omega c^q r c^{6-q}\) cycles to \(r c^q r c^{5-q}\).
  Restoring \(M=-1\) gives \(W=c^q\omega^{-1}c^{5-q}\).
  Combine \(a^h\) with \(a\) as above, leaving
  \(a^{-1}b c^q b^{-1}a^{-2}b^{-1}c^{5-q}\) of length eleven.
* For \((M,\ell,N)=(0,2,-3)\), write
  \(\Omega W=c^q r c^{-4-q}\). Then
  \(\{q+1,-4-q\}=\{-2,-1\}\) by the other column.
  The braid is
  \(ab a^2\omega^{-1}c^{q+1}\omega c^{-4-q}\).
  Use \(ab a^2\omega^{-1}=b^2 a^{-1} b^{-1}\), which follows
  from \(b a^2 b^{-1}=a^{-1}b^2 a\). The resulting length is eleven.

The existing Lean theorem
[detects_for_word_length_le_eleven](../Proofs/FourStrandElevenDetection.lean)
now applies. The reduction to this theorem is a paper proof. The
top coefficient calculation uses the [checked first jets](../Proofs/FourStrandDiskDegrees.lean)
and the finite exponent table is an exact Python certificate.
As a consistency check the script also multiplies the original
three-dimensional Burau generators for all twelve recovered words
before shortening, verifying their writhes and full Laurent traces.
