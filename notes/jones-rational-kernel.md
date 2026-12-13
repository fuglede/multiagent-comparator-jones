# One Jones block suffices to produce a periodic counterexample

Use the [generic diagram blocks](jones-powers-blocks.md) on \(N\)
braid strands over \(\mathbb Q(q)\), where \(q=A^{-2}\).
Choose just the block
\[
           J_N=M_{\lfloor(N-1)/2\rfloor}.
\]
It has **one free end for odd \(N\)** and **two for even \(N\)**.
For example \(J_4\) is reduced Burau, and \(J_5,J_6\) have sizes
five and nine respectively.

**Theorem (paper proof).** Suppose \(N\ge4\) and a noncentral
braid acts by a scalar on \(J_N\). Then at every prescribed
period \(n>1\) one can construct a nontrivial knot with Jones
polynomial one, of absolute linking number one with its rotation
axis. The number of intersections with a radial cut is the
smallest odd integer at least \(m=\lfloor N/2\rfloor+1\).

Consequently unknot detection would imply projective faithfulness
modulo the center for **each** \(J_N\). The representation of
the full twist is scalar and of infinite order in the normalization
here, so it would also imply linear faithfulness in that normalization.

Compare [Ito's kernel theorem](https://arxiv.org/abs/1402.2028)
for a braid representation giving a knot invariant. The ordinary
Jones trace uses several blocks. Here the hypothesis is on just
one block and the construction passes through *rational tangles*.
The conclusion concerns Jones, without any HOMFLY assertion.
This argument gives neither a noncentral kernel element nor a
proof of faithfulness.

## Passing to odd width

For \(N=2r\) take the full twist \(f\) on the first \(N-1\)
strands, and conjugate it by the \(N\) powers \(0,\ldots,N-1\)
of the rotation braid. Given noncentral \(h\) in the hypothesis,
at least one such conjugate \(g\) has \([h,g]\ne1\).

Here are details. Cap the disk boundary to an extra puncture,
so \(B_N/Z(B_N)\) acts on the punctured sphere fixing that point
([Farb–Margalit, Chapter 9](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf#page=270)).
The curves of these twists are the boundaries of neighborhoods
of a star joining that puncture to each of the \(N\) others.
To see this put the \(N\) points on a circle in order, use
successive sides for the generators, and put the capped point
at infinity. The product of successive generators rotates the
polygon up to choice of direction. The curve around the first
\(N-1\) points can be drawn as the boundary of the complementary
disk of the outward ray from the last point to infinity.
An element commuting with all the twists must preserve each
curve, by [uniqueness of the twisting curve](https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf#page=88).
It thus preserves each spoke, since an arc joining the two
points in a two-puncture disk is unique up to isotopy. The
spokes can be fixed simultaneously by removing bigons, then
the complementary disk gives the identity by the Alexander trick.
This contradicts noncentrality.

In \(B_{N+1}\) the commutator remains nontrivial by forgetting
the new stationary strand. It is noncentral by exponent sum zero.
The restriction of \(J_{N+1}\) to \(B_N\) splits generically as
\[
                      M_r\oplus M_{r-1}.
\]
States with last end free form the first summand. In the quotient
delete the last point and open its pair to obtain the two free
ends. Joining those two ends by an operator lands back in the
first summand, giving the quotient action. The splitting follows
from the [generic matrix algebra decomposition](jones-powers-blocks.md#generic-blocks-and-full-twist).
On \(M_r\) the twist \(f\) acts by a scalar, since deleting the
last point identifies the first \(N-1\) strand action with
\(J_{N-1}\). Thus \(g\) acts there by a scalar too. On
\(M_{r-1}\) the element \(h\) acts by a scalar by hypothesis.
Hence the commutator acts trivially on \(J_{N+1}\), proving
the reduction.

## A moved two-point disk

Now the width is \(2m-1\). Complete the unique free end to a
pair with the last point on a \(2m\)-punctured sphere. This
identifies \(J_{2m-1}\) with the full matching space on the
sphere as a module for the first \(2m-1\) strands. The last
point represents the capped disk boundary. In particular a
scalar braid \(h\) preserves the projective bracket of **every**
rational \(m\)-string tangle.

Some consecutive two-point disk among the first \(2m-1\)
points has its boundary moved by \(h^{-1}\). Otherwise \(h\)
commutes on the sphere with each adjacent half twist. Lifting
back, each commutator is central and has exponent zero, so
is trivial, contrary to noncentrality. Rotate all the points
to make that pair \(1,2\), conjugating \(h\) accordingly. Write
\(\alpha\) for the standard loop around the pair and
\(\beta=h^{-1}\alpha\) in the new coordinates. We will build
a rational tangle \(P\) such that \(\alpha\) bounds a disk
disjoint from \(P\) but \(\beta\) is nontrivial in its exterior.
Then \(P\) and \(hP\) are different relative to the boundary.

First kill \(\alpha\) in the fundamental group of the punctured
sphere. The result is a free product of the groups of the two
sides with the cutting circle collapsed, since it is obtained
by filling that circle with a disk. The class of \(\beta\)
remains nontrivial there. Indeed, in minimal position, if
\(\beta\) crosses \(\alpha\), each successive arc cuts the
points on its side into two nonempty parts by absence of
bigons. After collapse the arc gives a nontrivial element of
that side's group, already by homology. These elements alternate
in the free product. If \(\beta\) is disjoint, it is essential
on its filled side unless parallel to \(\alpha\), which was
excluded.

## Separating the word by one twist count

Put \(k=m-1\). Use ordered meridians, with product one.
After killing \(\alpha\) they can be written
\[
       a,\ a^{-1},\ y_1,\ldots,y_k,\ x_k^{-1},\ldots,x_1^{-1},
       \qquad y_1\cdots y_k=p=x_1\cdots x_k.
\]
Thus \(a,p,x_1,\ldots,x_{k-1},y_1,\ldots,y_{k-1}\) are a
free basis. Let \(W\) be the reduced nonempty word of \(\beta\)
in these letters, using any basing path.

Start with the arc at \(12\) and a nested matching linking
the \(y\) points to the corresponding \(x\) points. Apply
\(d\) full twists to the \(k\) consecutive \(y\) points. The
map to the tangle exterior is then
\[
   a\mapsto a,\quad p\mapsto p,\quad
   x_i\mapsto x_i,\quad y_i\mapsto p^{-d}x_i p^d
                   \quad(1\le i<k).
\]
Here \(a,p,x_1,\ldots,x_{k-1}\) freely generate the target.
This follows from the [meridian action](jones-periodic-face-rank.md#computing-the-rank),
since a full twist conjugates a whole consecutive tuple by
its product. Choose the sign accordingly.

For each prefix of \(W\) take its exponent of \(p\), including
zero at the empty prefix. Set
\[
                  d=1+\max\text{ exponent}-\min\text{ exponent}.
\]
Then \(W\) survives. Indeed rewrite as a product of indexed
letters \(z_s=p^szp^{-s}\) followed by a final \(p\)-power,
where \(s\) is the prefix exponent at each non-\(p\) letter.
The indexed letters for \(z\ne p\) freely generate the kernel
of the exponent map, as is also seen by expanding a reduced
indexed word. All used indices are in one interval of length
less than \(d\). The substitution takes \((y_i)_s\) to
\((x_i)_{s-d}\), disjoint in index from every \((x_i)_s\)
already used. Hence no new cancellation occurs. This proves
the required distinction without trying successive fillings.

**Lean scope.** [JonesRationalKernel.lean](../Proofs/JonesRationalKernel.lean)
proves this word separation directly for the equivalence generated
by free cancellations and insertions. In the source label each
\(x_i\) untagged and \(y_i\) tagged with the same index, and
give \(a\) a separate untagged index. The theorem
`Jones.RationalKernel.separates` handles two words in one
exponent interval, by decoding the displaced letters at heights
below its lower end. The theorem `Jones.RationalKernel.survives`
computes the interval and twist count for a single word.
The identifications of the groups, the topology and the Jones
representation argument remain paper proofs.

The two rational tangles have projectively equal bracket. The
[finite closure theorem](jones-rational-tangle-detection.md)
therefore gives the asserted knots. Undoing the preparation
to take \(P\) to the adjacent matching leaves the first pair
in place and nontrivial in the exterior of the changed tangle.

## Executing the construction

[The script](../scripts/jones-rational-kernel.py) takes indices
in execution order. With \(m\) strings the default is width
\(2m-1\), and `--even` takes width \(2m-2\). It accepts a
single word and uses the moved pair and twist count above.
For example,

~~~sh
python3 -S scripts/jones-rational-kernel.py --strings 3 2 2
python3 -S scripts/jones-rational-kernel.py --strings 3 --even 1 1
python3 -S scripts/jones-rational-kernel.py --strings 4 --tangle 4 4
python3 -S scripts/jones-rational-kernel.py --self-test
~~~

It tests the bracket on the distinguished tangle directly.
A different ray disproves the scalar hypothesis, and equal
rays suffice for the construction even without proving scalar
action on the entire space. The examples have different rays.
The `--tangle` option skips the kernel construction, applying
any braid on all \(2m\) ends directly to the adjacent matching.
In that mode it rotates pairs to put a nontrivial standard pair
loop first, or concludes the tangle is unchanged by the
[disjoint disk argument](jones-rational-tangle-detection.md#selecting-a-face-by-free-rank).

For completeness here is how the script makes the cut explicit.
Start from the adjacent matching on \(2w\) points, applying
the calculated tangle word on the first \(2m\) points and
leaving the extra pair alone if \(m\) is even. For each
\(j=2,\ldots,m\) put aside the first pair and the pair \(j\).

1. For the other pairs in order, move the second end to the
   right past all later pairs, stopping before second ends
   already moved. Use the crossing \((x,y)\mapsto(y,y^{-1}xy)\).
2. Slide pair \(j\) right across each remaining first end after
   it by the same rule, making it the first pair below the cut.

The ordered top meridians are exactly the retained tuple of
the deletion lemma, plus the extra generator when needed.
On the unchanged matching the first moves pass across whole
pairs with product one, hence leave the moving meridian
unchanged. The slides conjugate the two meridians of pair
\(j\) together. The final meridians thus cancel on the top
and bottom caps and on the nested pairs joining the rows.
The corresponding disjoint bridge loops are trivial in the
exterior, so this is the required crossingless diagram by the
same disk argument. The extra pair, when present, stays a
separate free factor before shuffling. In the proof about a
bottom disk intersect the resulting factor with the original
\(F_m\). This is a free factor whose abelianization misses
coordinate \(j\) and contains all the other original basis
directions, so has rank \(m-1\) as required.

Both ranks are checked by folding. A successful closure word
is read on the adjacent matching on \(2w\) points numbered
clockwise from the top left. Repeat the resulting rectangle
vertically and close cyclically. The self-test checks the
matching changes, the full twist action, central examples and
both face ranks on a few explicit inputs.
The matching space and expanded free words can be large.
