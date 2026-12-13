# No zero handcuff test for a sum of proper rational tangles

Take the horizontal sum of \(b\ge2\) rational tangles of finite
nonintegral slopes, with any additional integer twisting. Use
coordinates in which the horizontal identity has slope 0 and
the pair of caps at the two sides has slope \(\infty\). One may
also apply an arbitrary rational boundary change after the sum.

**Theorem.** Every [color-two handcuff test](jones-handcuff-slopes.md)
on this tangle is nonzero. Thus these exteriors cannot supply a
counterexample by the [graph construction](jones-handcuff.md).
This includes arbitrary signs and rational denominators. Only
two summands require analysis beyond the first degree comparison.

The skein argument is on paper. The
[Lean module](../Proofs/JonesHandcuffSums.lean) checks the
degree comparisons and the polynomial identity for the case
of two summands.

## Multiplication and the two ends of the degree range

Use the [orthonormal basis](jones-handcuff-rational.md) at
\(n=2\), with the left pair and right pair joined through
color \(2i\), \(0\le i\le2\). Set
\[
             h=t+t^{-1},\qquad d=h+1,\qquad e=h^2+h-1.
\]
Write \(D_i=1,d,e\) respectively for the dimensions of the
three intermediate colors. Equivalently view a tangle as an
endomorphism on the two incoming colored strands. It acts by
scalars \(u_i\) on the three channels. The corresponding
orthonormal coordinates are \(\sqrt{D_i} u_i\), up to a common
factor. Indeed the three idempotents have squared norms \(D_i\)
under the ordinary diagram trace, and the horizontal identity
has all scalars 1. We can ignore common factors throughout.
Horizontal sum multiplies the \(u_i\)'s coordinatewise.

Write \(R\) for the translation of slope by one and \(F\) for
the quarter turn sending \(r\) to \(-1/r\). In scalar coordinates
we may take
\[
     R=\operatorname{diag}(1,-t^{-1},t^{-3}),\qquad
     F=\frac1{dh}
          \begin{pmatrix}
             h & dh & eh\\
             h & d(h-1)&-e\\
             h &-d&1
          \end{pmatrix}.                                        \tag{1}
\]
These are the half-twist and equal-color recoupling formulas
[used for the rational test](jones-handcuff-rational.md#degrees-of-the-equal-color-change-of-basis).
For another check of signs, the turn takes the cap idempotent
to \(1/d\) times identity. It is an involutive isometry for
the form with diagonal \(D_i\), so its first row is
\((1,d,e)/d\). These data and the degrees in that calculation
determine the remaining entries. In particular the 22 entry
has degree \(-2\). The quarter turn acts on slope coordinates
as \(J\) there. Equivalently it exchanges the two tree bases,
whose change of basis is proportional to the action of \(J\).
Use the scalar form for \(R,F\) only in this note.

For a rational tangle of finite slope \(x\), all \(u_i\) are
nonzero. In units of twice the \(t\)-degree, **relative to
coordinate zero**, we have
\[
   \text{highest: } -i(i+1)\lceil x\rceil,\qquad
   \text{lowest: } -i(i+1)\lfloor x\rfloor.                       \tag{2}
\]
For \(x\) integral use \(R^x\) on identity. Otherwise use the
same leading path as in the
[test-vector formula](jones-handcuff-slopes.md#degrees-seen-from-infinity),
starting at \(v_0\) instead of \(v_1\). This affects only a
common degree shift since the first and all other internal
indices of the leading path are independent of both endpoints.
Passing from orthonormal to scalar coordinates subtracts \(i\)
in the high degree. Mirroring \(t\mapsto t^{-1},x\mapsto-x\)
gives the low degree.

For the product \(U\), let \(P\) be the sum of ceilings and
\(Q\) the sum of floors including any integer twists. Thus
\(P-Q=b\) and (2) holds for the product with \(P,Q\) in
place of the individual ceiling and floor. An additional rational
boundary change can be moved into the test, so it suffices to
handle all test slopes \(r\) on this product.

## First comparison

The test at infinity gives the middle coordinate times a nonzero
factor. For a finite test the three terms of the pairing are the
orthonormal coordinates of \(U\) times those of \(Y_r\) in
[the slope calculation](jones-handcuff-slopes.md). If their
sum vanishes then the highest degree must occur at least twice.
So must the highest degree after mirroring.

For \(r\) nonintegral let \(p=P+\lceil r\rceil,\ q=Q+\lfloor r\rfloor\).
Up to common shifts the two lists of doubled high degrees are
\[
           (0,2-2p,4-6p),\qquad (0,2+2q,4+6q).
\]
Simultaneous ties require \(p=1,\ q=-1\), whereas
\(p-q=b+1\ge3\).

For \(r\) integral put \(p=P+r,\ q=Q+r\). The lists become
\[
           (-1,1-2p,1-6p),\qquad(-1,1+2q,1+6q).
\]
Ties require \(p\in\{0,1\}\) and \(q\in\{-1,0\}\).
Since \(p-q=b\ge2\), the only possibility is
\[
                         b=2,\qquad p=1,\quad q=-1.             \tag{3}
\]

## Resolving the two ties together

Move all integral powers including the test translation into one
factor. This uses the bilinear pairing, for which \(R\) is
diagonal. Take the two fractional parts \(0<x\le y<1\), in
either order since scalar multiplication is commutative. Let
\(U(x)\) denote the three channel scalars for a rational tangle
of slope \(x\), and \(\circ\) denote coordinatewise product.
In (3) the total integer power remaining after taking fractional
parts is \(-1\). The value to test is proportional to
\[
           \big(F R^{-1}(U(x)\circ U(y))\big)_1 .
\]
Use the two different descriptions
\[
      U(x)\doteq F u,\quad u=U(-1/x),\qquad
      U(y)\doteq R F v,\quad v=U(1/(1-y)).
\]
Here proportionality allows any nonzero scalar. The translation
cancels, leaving the middle coordinate of \(F(Fu\circ Fv)\).
By (1) this is \(u^t Bv\), where
\[
              B=\frac1{dh^2}
               \begin{pmatrix}
                 0 & h^2 & 0\\
                 h^2 & d(h-1)^2 & e\\
                 0 & e & de(h-1)
               \end{pmatrix}.                                   \tag{4}
\]
The three zero entries are essential. This identity follows by
multiplying the three cleared rows of (1). It is checked over
arbitrary commutative rings after clearing denominators by
**Jones.HandcuffSums.middle**.

Put
\[
             k=\lfloor 1/x\rfloor\ge1,\qquad
             l=\lceil 1/(1-y)\rceil\ge2 .
\]
By (2) the relative high degrees of \(u,v\) in **ordinary**
units are \((0,k,3k)\) and \((0,-l,-3l)\). The six terms of
(4) therefore have high degrees

| Position | 01 | 10 | 11 | 12 | 21 | 22 |
| --- | --- | --- | --- | --- | --- | --- |
| Degree | \(-l-1\) | \(k-1\) | \(k-l\) | \(k-3l-1\) | \(3k-l-1\) | \(3k-3l+1\) |

Only 10 and 21 can lead. Vanishing requires \(l=2k\).
Mirror the entire test. The ordered fractional parts are now
\(1-y,1-x\), still with total translation \(-1\). The same
argument forces
\[
         l'=2k',\qquad k'=\lfloor 1/(1-y)\rfloor,\quad
                       l'=\lceil 1/x\rceil .
\]
But \(l\le k'+1,\ l'\le k+1\), so the two equalities give
\(k+k'\le2\). This is impossible since both are at least one
and \(x\le y\) implies either \(x\le1/2\) or \(y\ge1/2\).
This completes the proof.

The product assumption is used in (2). For deeper trees a turn
of a product can acquire new leading cancellations in individual
channels. The argument does not assume that such a turned product
still has the degree profile of a rational tangle.
The [Gaussian specialization](jones-handcuff-gaussian.md)
handles arbitrary depths using a different estimate.
