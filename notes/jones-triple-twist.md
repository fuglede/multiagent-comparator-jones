# Repeated Jones polynomials under full twists on three strands

Let \(K_j\) result from \(j\in\mathbb Z\) full twists on the three
strands of a knot \(K_0\) crossing a disk. Every \(K_j\) is a
knot. Write \(V_j\) for its Jones polynomial. A positive twist is
\((\sigma_1\sigma_2)^3\). There is no assumption on the tangle
outside the twisting region.

**Theorem (paper proof, arithmetic checked in Lean).**

* If all three orientations agree and two Jones polynomials
  repeat, the difference of the indices is \(2\bmod 4\) and
  **every determinant in the family is divisible by nine**.
  In particular if any member has Jones one, all the polynomials
  are distinct.
* For mixed orientations either all the Jones polynomials are
  distinct or they are all identical. In the latter case the
  annular bracket about the twisting circle is \(z V_0(t)\)
  with the [annular normalization](jones-periodic-traces.md#the-annular-trace).

This rules out obtaining a nontrivial Jones-one knot from an
unknot by any nonzero number of coherent full twists on three
strands. Below we give an exact link between the mixed case on
a three-bridge sphere and the [zero-through problem](jones-zero-through.md).

## Two channels and two evaluations

Reindex at one of the repeated terms, so \(V_n=V_0=P\)
for some \(n\ne0\). In the normalized annular bracket at the
twist cut, put \(a\) for the through coefficient and
\(Y=(t+t^{-1})a\). Thus the annular bracket is
\((z^3-2z)a+z(P-Y)\), and \(a\) is integral Laurent in \(t\).
The full twist on the three-strand diagram algebra acts by
1 and \(q^6=t^3\) on the through block and the remaining block
after removing its crossing phase. Restoring that phase and
the writhe correction gives
\[
             V_j=t^{ej}\big(P+(t^{-3j}-1)Y\big),\qquad
             e=\begin{cases}6&\text{coherent},\\0&\text{mixed}.\end{cases}
                                                                  \tag{1}
\]
Indeed the writhe contribution of a positive full twist is
6 or \(-2\) respectively, and its crossing phase is \(A^6\).

For mixed orientations equality forces \(Y=0\) and the result
follows. For coherent orientations cancel \(t^{-3n}-1\) in
the Laurent identity to get
\[
                      Y=(1+t^{-3n})P.                            \tag{2}
\]
At \(i\) the left side vanishes and \(P(i)=\pm1\), so
\(n\equiv2\bmod4\). At **both** \(t=-1\) and
\(\omega=e^{\pi i/3}\) we have \(t^3=-1\), so (1) and (2) give
\[
             V_j(t)=
              \begin{cases}P(t)&j\ \text{even},\\
                           -3P(t)&j\ \text{odd}.
              \end{cases}                                       \tag{3}
\]
Use the Jones and Lickorish–Millett special values in
[Stoimenow, Proposition 3.2](https://arxiv.org/pdf/math/0405076#page=4).
For any knot \(J\), \(N(J)=|V_J(\omega)|^2\) divides \(V_J(-1)\).
Also \(3\mid V_J(-1)\) implies \(3\mid N(J)\). Equivalently
\(N(J)=3^d\), where \(d\) is the mod-three first Betti number
of the branched double cover, whose integral first homology
has order \(|V_J(-1)|\).

Apply divisibility to \(K_1\) in (3). We get
\[
             9N(K_0)\mid3P(-1),\qquad 3N(K_0)\mid P(-1).
\]
Thus \(3\mid P(-1)\), whence also \(3\mid N(K_0)\), and
\(9\mid P(-1)\). Equation (3) propagates the obstruction to
the entire family.

[Lean](../Proofs/JonesTripleTwist.lean) checks this argument
using integral lists of Laurent terms. The twist formula is
built into the definition of a collision. After forcing even
\(n\) with the real part at \(i\), it derives (3) at \(j=1\)
by testing the collision against \(i f(i)\) on exponents
\(i\in\mathbb Z\) with \(f(i+3)=-f(i)\). The resulting
linear equation is \(6nP(f)=3nY(f)\). This avoids division at
a root of unity. The two sixth-root coordinates use the basis
\(1,\omega\), with norm \(u^2+uv+v^2\).
`Jones.TripleTwist.nine_dvd` and
`Jones.TripleTwist.determinant_one` take the classical
special-value constraints as hypotheses.

## One twist on an unknot bridge sphere

Here is a fourth assertion equivalent to the three assertions in
[the six-end theorem](jones-zero-through.md). Fix **any** integer
\(n\ne0\).

> Whenever two rational three-string tangles form the unknot,
> applying \(n\) full twists along a circle of their bridge sphere
> separating three points from three gives either the unknot
> or a knot with Jones polynomial different from one.

In fact a failure of projective bracket detection on rational
three-string tangles would give a single such unknot and circle
for which **every nonzero twist number** produces a nontrivial
Jones-one knot. They have bridge number three since rational
knots are detected. We make no assertion about pairwise
distinctness of the resulting knot types.

Place the circle between the top and bottom triples and call
the tangles \(T,R\). In the matching pairing, the contribution
\(Y\) in (1) is up to an overall phase
\[
                      (t+t^{-1})\,\overline{a(R)}\,a(T).           \tag{4}
\]
This is the orthogonal projection to the line of the through
block in the [gluing formula](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings).
Take the second tangle in reflected coordinates. If a nonzero
twist gives Jones one, the coherent case is excluded and (4)
vanishes. Assuming the zero-through rule, one tangle has a cap
disk and splits into rational sides joined by one strand. The
full twist fixes it, by rotating about this strand. Thus the
knot is unchanged.

Conversely suppose \(a(T)=0\) but there is no cap disk.
The underlying pairing has one through string, since three
through strings give coefficient of magnitude one at \(A=1\).
Write \(T=hM\) with the adjacent matching \(M=(12)(34)(56)\).
Take the complementary matching \(S=(23)(45)(61)\). Adjust
\(h\) on the input side by a symmetry of \(M\) so the inverse
image of the top triple is \(\{1,2,4\}\). This is possible
since it consists of one pair and one further end, and the
stabilizer permutes the pairs and exchanges their ends.
Now \(R=hS\) has **all three strings through**. The common
boundary map preserves the unknot \(M\cup S\). The twisting
circle \(C\) has absolute linking number one with that unknot
by the cap in \(T\). By (1) and (4) every twist gives Jones one.

To check nontriviality, drill out \(C\) in the unknot exterior.
This glues the two tangle exteriors along the two punctured
faces, with a collar removed around their common boundary.
Both faces inject in the exterior of \(T\) by the
[face rank criterion](jones-periodic-face-rank.md), and in
that of \(R\) by independence of the three meridians in
abelianization. First amalgamate along one face, then take
an HNN extension along the other. The resulting group contains
a free group of rank three. So \(C\) is not a core in the
solid torus exterior of the unknot, since drilling a core would
give \(T^2\times I\).

A nonzero full twist corresponds to nonmeridional filling
of \(C\) at slope \(\pm1/|n|\) in its disk framing. If the
twisted knot were unknotted this would be a solid torus filling.
By [Gabai's solid torus surgery theorem, quoted as Theorems 3 and 4 here](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/686C4102D5005076CCC1F8F311E749C3/S0017089500008144a.pdf/div-class-title-cyclic-surgery-on-satellite-knots-div.pdf#page=1)
a knot of absolute winding one admitting such a filling must
be a core. A genuine one-bridge braid requires larger winding,
and a closed one-strand braid is a core. This contradiction
works for every \(n\ne0\), completing the proof.

## Other consequences and checks

For any unknot with a mixed triple cut the same surgery
argument applies as soon as the circle is known not to be a
core in the unknot exterior. Thus a vanishing through coefficient
of the annular knot would give counterexamples for **every**
nonzero twist number. The two injective tangles above supply a
certificate of the required topology without identifying a link.

For the [Torelli normal form](jones-torelli.md) at three bridges,
the single-factor case with arbitrary conjugator is exactly the
type of twist just considered. The five-point twist is central
on five strands. At four bridges a five-point twist on the
sphere is also a triple twist, using the complementary disk.

The [six-end checker](../scripts/jones-periodic-three.py) with
`--face` constructs both a periodic word and a three-bridge
word if it encounters vanishing with rank three. The latter is
read on matching \(11=M\) and closed against \(22=S\), using
all six boundary ends. The precomposition by a symmetry of
\(M\) uses the [pair reordering routine](../scripts/jones-power-test.py)
shared with the Torelli normalizer. The self-test verifies the
pairing, complementary rank and bracket on example preparations
of both signs. No rank-three vanishing input is known here.
