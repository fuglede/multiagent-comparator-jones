# Arbitrary words in two triple twists on a bridge sphere

Take two circles \(A,B\) on a six-punctured sphere, each
separating the points three from three. Use the same letters for
positive full twists. They may intersect arbitrarily often.
Take rational three-string tangles \(M,Z\) in the two balls with
\(M\cup Z\) the unknot. Apply an **arbitrary word** of these
twists to \(M\), closing against \(Z\). This always gives a knot
since the twists are pure.

Call a circle **zero on a side** if, after putting its three ends
on top, the straight-through coefficient of the tangle on that
side vanishes. This is independent of the choices, as it means
the projection to three through strands vanishes. A cap disk in
the triple on that side suffices. Three strings crossing from one
triple to the other suffice for nonvanishing by
[specialization at one](jones-periodic-triple-twists.md#at-one-and-at-every-prime).

**Theorem (paper proof, degree inequalities checked in Lean).**
Suppose each side has at least one zero among \(A,B\). The two
zeros can be for the *same* circle. Freely reduce the word,
combining powers. Strip powers from the input end if their circle
is zero on \(M\), and from the output end if zero on \(Z\).
Then
\[
                   V=1\quad\Longleftrightarrow\quad
                   \text{the word strips to empty}.              \tag{1}
\]
There are no restrictions on signs or sizes of the powers.
In particular, when every zero here has a cap disk, **Jones
detects the unknot throughout this family**. For a concrete
sufficient hypothesis, \(A\) can have a cap disk on \(M\) and
three through strings on \(Z\), and \(B\) the reverse. Another
case has \(A\) capped on both sides and \(B\) coherent, meaning
three ends with the same orientation. The [example below](#examples-and-checks)
gives both cases.

Even without the cap implication, a nontrivial Jones-one knot in
this family would require a zero with no cap disk in the original
two tangles. This would give [single-twist counterexamples](jones-triple-twist.md#one-twist-on-an-unknot-bridge-sphere).
The theorem does not settle that implication or require it for
the Jones test (1).

Two other conclusions are independent of knot closure.

* Any two of these full twists with **distinct generic through
  projectors** generate a free group in the projective Jones
  action on six-end matchings. Distinct partitions of the ends
  guarantee distinct projectors.
* If a tangle is zero for \(A\) and nonzero for \(B\), then
  its orbit under these words is zero for \(A\) exactly on
  powers of \(A\), and never zero for \(B\). Thus in this orbit
  a single known cap for \(A\) continues to account for every
  zero at either cut.

## A two-dimensional calculation

Put \(q=A_{\rm bracket}^{-2},\, t=q^2,\ S=t+t^{-1},\, D=1+S\).
With the [six-end gluing form](jones-full-twist-gaps.md#the-term-of-minimum-twist-degree)
and involution \(q\mapsto q^{-1}\), write the two orthogonal
projections as
\[
        P_i=p_i\pi_i,\qquad
        \langle p_i,x\rangle=S\pi_i(x),\qquad \pi_i(p_i)=1 .
\]
Here \(i=A,B\). The vectors are obtained by transporting the
standard \(p\) back by the chosen boundary words, with crossing
phases removed. The full twist to power \(k\) acts, after scalar
normalization, by
\[
        L_i(k)=1+(t^{-3k}-1)P_i .
\]
With \(W\) the product of these normalized matrices in composition
order (input on the right), the knot polynomial is
\[
 V=t^{6\sum_i \eta_i K_i}\,
       \frac{\langle Z, WM\rangle}{\langle Z,M\rangle},          \tag{2}
\]
where \(K_i\) is the signed exponent sum on \(i\) and \(\eta_i\)
is one for a coherent triple, zero otherwise. This follows at
each factor by the [full twist and writhe calculation](jones-triple-twist.md#two-channels-and-two-evaluations).
Orientations at all ends stay fixed. A zero implies only one
through string in the endpoint pairing and therefore \(\eta_i=0\),
so each stripping step preserves (2). For a cap disk it also
preserves the knot. Band the disk to a small disk at the third
end in the face. The resulting disk bounded by the twisting
circle meets just one strand once, so the twist extends over
the ball preserving the strings.

Write \(h=\pi_A(p_B)\), so \(\pi_B(p_A)=\bar h\), and set
\(H=h\bar h\). The numerator \(Dh\) is integral Laurent in \(t\).
Indeed \(Dp\) has matching entries \((-\delta,1,1,-\delta,D)\)
in order \(11,12,21,22,I\), with \(\delta=-q-q^{-1}\).
The parity of each entry's \(q\)-degrees is the parity of the
change in the number of circles when paired with \(I\) instead
of pairing \(I\) with itself. A nontrivial cap reconnection
switches this parity and contributes an odd power, and a
crossing on an existing cap contributes an even power. This
proves the assertion for the last entry after transport.
At one, \(Dh\) takes values \(\pm1\) for distinct partitions
and \(\pm3\) for the same partition by the permutation calculation.
In particular \(H\ne0\).

If \(H=1\) identically then \(P_A=P_B\). For \(q\) on a small
unit-circle arc about one the form is
[positive definite](jones-positive-boundary-twists.md#projections-at-one),
so equality in Cauchy–Schwarz holds there and hence the rational
projectors agree. Conversely equal lines give \(H=1\). In this
case the zero hypotheses in (1) allow the entire word to strip.

Otherwise the plane \(E=\langle p_A,p_B\rangle\) is nondegenerate
with Gram determinant \(S^2(1-H)\), and \(W\) is identity on
\(E^\perp\). On \(E\) use the eigenbases of the two projections,
in order \(P_i,Q_i=1-P_i\). Up to rescaling the basis vectors,
the transition matrix in either direction is
\[
       T=\begin{pmatrix}c&s\\s&-c\end{pmatrix},\qquad
                   c^2=H,\quad s^2=1-H .
\]
Indeed rescale \(p_B\) by \(c/h\), call the result \(b\), and
take \((p_A,(b-cp_A)/s)\) as the first basis. The second is
\((b,(p_A-cb)/s)\). This uses a scalar extension only for
computing entries. In its own basis \(L_i(k)\) on \(E\) is
\(\operatorname{diag}(t^{-3k},1)\).

## Unique extreme paths

Measure degree by growth at \(t=\infty\), and use twice the
degree as weight. Put
\[
              d=\deg H,\qquad e=\deg(1-H).
\]
Each is at least \(-2\), since after multiplying by \(D^2\)
the numerators are nonzero reciprocal Laurent polynomials.
Either \(d=e\ge0\), or one is zero and the other nonpositive.
In particular \(|d-e|\le2\). At zero the growth degrees in
\(1/t\) are the same by reciprocity. The statement for square
roots also follows by taking absolute values along the positive
real axis near either end.

Multiply each matrix on \(E\) by \(t^{3k/2}\) for the moment.
At each nonzero syllable choose \(P\) or \(Q\), with respective
weights \(-3k,3k\). An edge between alternating bases contributes
\(d\) for equal choices and \(e\) for different choices. In a
cyclically alternating word, trace closes the path. For a matrix
entry in prescribed outside bases, fix the two outside states
and include their edges, assuming that each outside basis differs
from its neighbor. Every transition entry is nonzero.

The path choosing the larger weight at every syllable gives
the unique highest degree. Each change loses at least six and
can gain at most two on each incident edge, even if several
changes are made. Thus the leading coefficient cannot cancel.
At zero use the opposite choices.

For an open path of \(r\ge1\) syllables, add its two extreme
growth weights, at infinity and at zero. Put \(m=\max(0,d)\).
The syllables contribute at least \(6r\). Each internal edge
contributes at least \(2m-4\), and each outside edge contributes
\(d+e\ge2m-2\). The sum is at least
\[
                             2r+2m.                              \tag{3}
\]
The bound also holds upon undoing the scalar normalization,
since a monomial adds opposite shifts at the two ends. In
particular every such entry is nonzero and differs from the
corresponding no-word entry, whose sum is at most \(2m\)
(identity or one transition, allowing a zero entry).

For a cyclically alternating trace the leading weight \(L\)
is positive, since every vertex contributes at least three
and every edge at least minus two. This proves projective
freeness. Indeed the normalized matrices on \(E\) have determinant
one, so a scalar product matrix would have constant trace.
A cyclic reduction to a single nonzero power is also nonscalar.

We will need a stronger trace inequality. If \(K_A=0\) in
a cyclically alternating word with both generators, then
\[
                            L>3|K_B| .                            \tag{4}
\]
Choose \(\sigma\in\{\pm1\}\) so that \(\sigma K_B\ge0\), and
take \(\tau=-\sigma\) if \(d<0\), otherwise \(\tau=\sigma\).
For an edge incident to exponents \(a,b\) of \(A,B\), with
preferred edge weight \(w\), one has
\[
          3|a|+3|b|+2w\ \ge\ 1+2\tau a+3\sigma b .                \tag{5}
\]
Indeed if \(\sigma b<0\) the slack of \(6|b|\) pays for any
negative edge. Otherwise a negative edge requires \(\tau a<0\),
giving slack \(5|a|\). For a nonnegative edge \(3|a|-2\tau a\)
already suffices. Sum over the cycle, counting each vertex twice.
This proves (4).

[Lean](../Proofs/JonesTwoTripleTwists.lean) checks the integer
weight arguments. In namespace `Jones.TwoTriples`, `path_bound`,
`cycle_bound` and `error_pos` give strict domination,
`open_span` gives (3), and `balanced` and `free` use a list
of edges with both endpoints to check the cyclic inequalities.
The identification of the Jones action, edge lists and weights
and the rest of the knot argument are paper proofs.

## Open entries and mixed orientations

For the orbit assertion, suppose \(P_A M=0\), \(P_B M\ne0\).
The \(E\)-component of \(M\) is a nonzero vector on \(Q_A E\).
Strip any input power of \(A\). When testing for zero on \(i\),
also strip any output power of \(i\) since it scales the tested
coefficient by a unit. If anything remains, the entry from
\(Q_A\) to \(P_i\) is nonzero by the unique extreme path.
If nothing remains, the coefficient is zero precisely for \(i=A\).
This gives both orbit assertions.

Now assume the hypotheses of (1). After stripping, if the
word is nonempty each side has exactly one zero. Otherwise
either end could remove every letter. Let these zeros be
\(i\) on \(M\) and \(j\) on \(Z\). Both \(E\)-components are
nonzero, lying on the respective \(Q_i,Q_j\) lines. The
restriction of the closing functional to \(E\) is therefore
a nonzero multiple of the \(Q_j\)-coordinate.

If the phase in (2) is one, Jones one would give
\(\langle Z,(W-I)M\rangle=0\). The orthogonal complement
contributes nothing. Thus the entry from \(Q_i\) to \(Q_j\)
must equal its no-word value. This contradicts (3) since
stripping made the end bases alternate with their neighbors.
In particular this covers all words when both disks are mixed.

## The remaining coherent generator

The only remaining case has the same zero \(A\) on both sides
and a coherent \(B\) with \(K=K_B\ne0\). Write \(J\) for the
\(Q_A,Q_A\) diagonal entry of \(W|_E\), in the normalization
of (2). Let
\[
    Y=\frac{\langle Z,P_B M\rangle}{\langle Z,M\rangle},
        \qquad R=\frac{J-1}{1-H}.
\]
The two \(E\)-components lie on \(Q_A E\), and \(P_B\) has
\(Q_A,Q_A\) entry \(1-H\). Thus (2) and Jones one give
\[
                           YR=t^{-6K}-1.                         \tag{6}
\]
Here \(Y\) is a nonzero integral Laurent polynomial in \(t\)
by the [one-twist calculation](jones-triple-twist.md#two-channels-and-two-evaluations).
The rational function \(R\) has possible finite nonzero poles
only at \(D=0\). Indeed expand \(W-I\) in the factors
\((t^{-3k}-1)P_i\). A term surviving in \(J-1\) starts and ends
with \(P_B\), so its projection product gives \(1-H\) times
a nonnegative power of \(H\), using \(P_B P_A P_B=H P_B\).
Hence all nonzero roots of \(Y\) lie on the unit circle by (6).
As \(Y\) is real Laurent, \(\bar Y=\pm t^n Y\) for an integer
\(n\), by factorization into roots with multiplicities.

It follows from (6) that \(\bar R=\pm t^m R\). The expansion
above also gives
\[
                       R=t^{-3K}-1+O((t-1)^3).
\]
In fact the terms using only \(P_B\) give the first difference
exactly. Any term also using \(P_A\) uses at least three factors,
and \(H\) is regular at one. Thus \(\bar R/R=-t^{3K}+O((t-1)^2)\),
fixing both the sign and exponent. This forces
\[
                         \bar J-1=-t^{3K}(J-1).                   \tag{7}
\]

Consider the word \(L_A(-K_A) W\) with zero total \(A\)-exponent.
The other diagonal entry of \(W|_E\) is
\(\det(W|_E)\bar J=t^{-3(K_A+K)}\bar J\) by unitarity in the
orthogonal \(A\)-basis. Consequently (7) gives
\[
          \operatorname{tr}_E(L_A(-K_A)W)
                          =J+t^{-3K}\bar J=1+t^{-3K}.
\]
After determinant normalization the leading weight is \(3|K|\).
Cyclic reduction and (4) now force this word to be conjugate
to \(B^K\) in the free group. The additional output power of
\(A\) does not change Jones since it is zero on \(Z\).
Conjugation by a word of the twists simply changes the twisting
circle by a pure boundary map. It remains coherent. But a
single nonzero coherent power on the original unknot cannot
give Jones one by the [coherent exclusion](jones-triple-twist.md).
This proves (1).

## Examples and checks

Use \(M=(12)(34)(56)\), \(Z=(16)(23)(45)\). Specify a circle
by a signed boundary braid in execution order, followed by
full twists on 123, then undo the braid.

* Take \(A=(3)\), \(B=(3,2,4,3)\). The face ranks on \(M,Z\)
  respectively are \((2,3)\) for \(A\), \((3,2)\) for \(B\).
  The nonzero straight coefficients are \(q,-q^5\).
  The partitions differ and \(H=1/D^2\), attaining \(d=-2\).
  The Jones-one words are exactly \(B^b A^a\) in composition
  order, and all give the unknot.
* Take \(A\) with empty preparatory word and \(B=(2,4,3)\).
  The first has a visible cap on both sides. The second selects
  ends \(1,3,5\), all parallel. Here precisely the powers of
  \(A\) give Jones one.

The [checker](../scripts/jones-two-triple-twists.py) takes the
two preparatory words and then powers in execution order. It
computes the zero coefficients and [face ranks](jones-periodic-face-rank.md)
on the original pair only. In particular its work on the word
itself only uses free reduction and stripping.

~~~sh
python3 -S scripts/jones-two-triple-twists.py '[3]' '[3,2,4,3]' '[["B",2],["A",-2]]'
python3 -S scripts/jones-two-triple-twists.py '[]' '[2,4,3]' '[["A",4],["B",-3],["A",1]]'
python3 -S scripts/jones-two-triple-twists.py --self-test
~~~
