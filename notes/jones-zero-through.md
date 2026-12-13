# One coefficient on six ends

Number six points clockwise beginning at the top left of a
rectangle. Write \(a(T)\) for the coefficient of **three straight
through strands** in the Kauffman bracket of \(T\). The other
four matching coefficients can be arbitrary. A rational tangle
means a simultaneous boundary image of a crossingless matching,
with boundary points fixed when comparing tangles.

**Theorem (paper proof).** The following are equivalent.

1. For every rational three-string tangle \(T\), if \(a(T)=0\)
   then the top face has a cap disk. Equivalently, the image of
   its fundamental group in the exterior has free rank two.
2. The generic projective bracket distinguishes rational
   three-string tangles.
3. At any one fixed \(n=4\) or \(n\ge8\), Jones detects the
   unknot among cyclic closures of \(n\) copies of rational
   three-string tangles.

The disk in (1) is disjoint from the strings and has boundary
surrounding two ends in the top face. It always implies \(a=0\),
since one can arrange a cap by a braid on the top triple.
Neither connectedness nor any condition on the **closure** of
the input in (1) is required. Failure of any assertion produces
nontrivial Jones-one knots for **every** \(n>1\), including two.
The assertions themselves are unresolved here.
They are also equivalent to detection for
[one full twist on a three-bridge sphere of the unknot](jones-triple-twist.md#one-twist-on-an-unknot-bridge-sphere).

For general three-string tangles with \(a=0\), the
[braid completion algorithm](jones-zero-through-closures.md)
finds every three-braid closure giving Jones one. A solution
with nonzero two-dimensional determinant would disprove detection.

## An injective cut prevents a twist from fixing a tangle

Here is a general observation. Take a rational \(w\)-string
tangle, \(w\ge2\), with \(w\) ends on each face. Suppose both
punctured faces inject on fundamental groups into its exterior.
Then **no nonzero power of the full twist on one face preserves
the tangle**.

Base at the circle separating the two faces. The punctured
sphere group is the amalgam
\[
             \Gamma=U*_{\langle p\rangle}V\longrightarrow F_w
\]
of the two face groups over the separating circle, with the
map induced by inclusion into the tangle exterior. The map is
surjective, since the boundary meridians generate for the
elementary matching and we can transport by a homeomorphism.
Its kernel is nontrivial, for instance a small loop enclosing
a boundary bridge. The face injections imply that a nontrivial
kernel element has a cyclically reduced conjugate of alternating
length at least two. Write it as
\(u_1v_1\cdots u_kv_k\), with no syllable in the edge group.
Each syllable image fails to commute with the image of \(p\),
since \(p\) is primitive in each face group (a product of a
free basis or its inverse), and each face injects.

The \(d\)-th full twist conjugates \(U\) by \(p^d\), up to
choice of sign, fixing \(V\). If it preserved the tangle,
its powers would preserve the kernel of this boundary map.
In particular for all multiples \(D\) of \(d\) we would have
\[
       \prod_{\nu=1}^k p^D u_\nu p^{-D}v_\nu=1
                       \quad\text{in }F_w .
\]
This contradicts [Baumslag's lemma, as stated by Barlev and Gelander, Lemma 3.1](https://arxiv.org/pdf/0904.3771#page=7)
for sufficiently large \(|D|\). This proof uses large powers
only to prove distinctness. A **single twist** works in the
construction.

## The implication from a zero to a knot

Suppose \(a(T)=0\) and there is no disk. Both faces inject by
the [face rank theorem](jones-periodic-face-rank.md). Let
\(F=(\sigma_1\sigma_2)^3\) act on the top three ends.
The twist acts by \(1\) on the straight-through block and
\(q^6\) on the two-dimensional block with crossing phases
removed, by the [full twist formula](jones-powers-blocks.md).
Thus
\[
                        [FT]=q^6[T]
\]
in this convention. But \(FT\ne T\) by the preceding observation.
This disproves (2). In particular there are infinitely many
distinct rational tangles with the same projective bracket,
given by all powers of \(F\) applied to \(T\).

More explicitly let \(T=g m_{12}\), where \(m_{12}\) is
\((12)(36)(45)\). The tangle \(g^{-1}Fg\,m_{12}\) differs from
\(m_{12}\) and has its bracket up to a unit. The
[single-closure argument](jones-periodic-face-rank.md#a-single-closure-for-the-projective-bracket)
shows that its own cyclic closures give the stated counterexamples.
It also proves that (3) implies (2) for *any* fixed \(n>1\).

Finally (1) implies (3). For the indicated periods the
[three-intersection theorem](jones-periodic-three.md) forces
\(a(T)=0\) whenever the lift is a Jones-one knot. A cap disk
then gives triviality by the face rank theorem. This establishes
all the equivalences.

## Three distinguished ends among any number of strings

Take \(m\ge3\) and a disk containing just three of the \(2m\)
points. Put them first in a matching diagram by a boundary
homeomorphism. Call the three-end part of the bracket the list
of coefficients of all matchings in which **none** of those
three ends are paired with one another. Equivalently project
away the span of diagrams with a cap in the triple. The vanishing
condition is independent of the chosen coordinates since braids
on the two faces preserve that span.

**Theorem (paper proof).** For fixed \(m\), projective bracket
injectivity on rational \(m\)-string tangles is equivalent to
the following local rule on such tangles.

> If the three-end part vanishes, there is a disk in the ball
> disjoint from the strings whose boundary in the distinguished
> face surrounds two of the three points.

The reverse of the local rule always holds. An actual disk
isolates a trivial arc, so a braid on the triple makes it a
standard cap. Algebraically, vanishing means precisely that
the full twist on the triple acts on the bracket by \(q^6\).
On each capped matching this follows by sliding a cap, or
by viewing that triple as a state with one free end. On the
quotient by the cap span each generator acts as the identity,
since \(E_1,E_2\) land in the cap span.

For the first implication, suppose there is no disk. By the
Loop Theorem the triple subgroup \(U\) injects and has rank
three. Let \(B\) be the **image** of the complementary face
in the exterior \(F_m\). It has rank at least \(m-1\) since
at most one string has both ends in the triple. The separating
circle \(p\) has primitive abelianization in the exterior,
since at least one string has a single end in the triple.
It thus generates its own centralizer there, by the cyclic
centralizer property of a free group (act on the translation
axis in its Cayley tree).

Now \(U*_{\langle p\rangle}B\) surjects onto \(F_m\). As
\(p\) is part of a basis of \(U\), the source is free of
rank \(2+\operatorname{rank}B\ge m+1\). Hence a nontrivial
kernel element exists. The same alternating word argument
applies. Indeed the twist acts on this new amalgam too, and
if it extended it would preserve the kernel by taking images
of boundary words. Each syllable outside \(\langle p\rangle\)
has noncommuting image with \(p\). This proves the twist
changes the tangle, giving a projective collision whenever
the three-end part vanishes.

Conversely suppose two distinct rational tangles agree
projectively. As in the
[finite closure proof](jones-rational-tangle-detection.md#the-closures)
make one the adjacent matching \(M\), so the second \(T\)
has the same underlying pairing. Some standard pair loop of
\(M\) has nontrivial image \(uv\) in the exterior of \(T\).
By the [deletion lemma](jones-rational-tangle-detection.md#selecting-a-face-by-free-rank)
these two meridians together with at least one first end from
another pair freely generate rank three. Take the face to be
a neighborhood of their three paths, filling the empty sector
at the standard pair. Its group injects in the exterior of
\(T\), so there is no disk. Yet the three-end part vanishes
because \(M\) has a cap there. This proves the converse.

In fact one can just try the first ends of **two** different
other pairs. The four images with \(u,v\) have rank at least
three in total by abelianization. If the first triple generates
rank two, a basis for its image and the remaining generator
are therefore free. Since \(u,v\) are independent in that
subgroup, adjoining the remaining generator to them gives the
required free triple.

## Testing one six-end tangle

The [script](../scripts/jones-periodic-three.py) accepts any of
the five initial matchings. These commands illustrate a split
case, a nonzero coefficient, and the convention checks.

~~~sh
python3 -S scripts/jones-periodic-three.py --face --start 12 4 3 4
python3 -S scripts/jones-periodic-three.py --face --start through
python3 -S scripts/jones-periodic-three.py --self-test
~~~

If the coefficient vanishes, the test computes the face rank.
In rank three it constructs the conjugated full twist above,
checks its matching vector and both face ranks independently
and returns the closure word. The examples exercise the two
ordinary outcomes. They do not give a counterexample.

For general width use the [rational tangle script](../scripts/jones-rational-kernel.py)
with the adjacent matching and the same option. For instance

~~~sh
python3 -S scripts/jones-rational-kernel.py --strings 4 --face 2 4 3
~~~

It checks the three-end part and computes the subgroup rank
when that part vanishes. In rank three it applies one full twist,
undoes the preparation and passes the result to the
[explicit closure construction](jones-rational-kernel.md#executing-the-construction).
