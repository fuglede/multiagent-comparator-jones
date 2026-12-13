# A normal form for the full knot question using Fox colorings

Use \(2m=2g+2\) points around a sphere, \(m\ge2\). Put the two
elementary matchings
\[
 M=(12)(34)\cdots(2m-1,2m),\qquad
 S=(23)(45)\cdots(2m-2,2m-1)(2m,1)
\]
in opposite balls. Their union is the unknot. For a braid \(h\)
on the first \(2m-1\) ends put \(K(h)=S\cup hM\). Let \(BI_{2m-1}\)
be the kernel of Burau at \(-1\), also called the braid Torelli
group.

**Normal form (paper proof).** Among knots with at most \(m\)
bridges, the knots of determinant one are exactly the \(K(h)\)
with \(h\in BI_{2m-1}\). The number of bridges need not be
increased to make the correction. In particular every Jones-one
knot admits such a description. No isotopy recognition or
enumeration is required to produce the representative from a
bridge diagram.

By [Brendle–Margalit–Putman, Theorem C and the paragraph following it](https://arxiv.org/pdf/1211.4018#page=3)
one can therefore use **only squares of full twists on three
or five points**, their inverses and their conjugates. For
three bridges the five-point twists are central and can be
dropped. The result is a reduction of the ordinary knot problem,
including knots with no rotational symmetry.

There is also a version for the [rational tangle question](jones-rational-tangle-detection.md).
After bringing one rational tangle to \(M\), any second rational
tangle of the same projective bracket is \(hM\) for some
\(h\in BI_{2m-1}\), **without needing to change the second
tangle relative to the boundary**.

## Coordinates and the determinant test

A bridge presentation gives two rational tangles. Send the
first to \(S\) by a common boundary map. The second is the
image of \(M\) by a boundary map that can be chosen to fix
the last point. Indeed the stabilizer of the elementary system
can permute pairs and exchange ends within them. Maps fixing
the last point come from braids on the other points by capping
the disk boundary.

When the closure is a knot we can take this braid pure. First
permute and orient the pairs of \(S\) other than \((2m,1)\)
to make the second pairing \(M\). Starting at 1, follow the
second system to the first of these pairs, then cross that
pair and continue. Order and orient the pairs as visited,
ending at \(2m\). These moves on \(S\) extend across its ball.
The remaining permutation on the input side preserves \(M\)
and fixes the last point, so can be canceled by moves of the
other ball. In the tangle assertion the pairing is already \(M\)
by [specializing the bracket at one](jones-rational-tangle-detection.md#the-closures)
and only the input correction is needed.

For Fox colors modulo constants set the last coordinate to zero.
Use the lattice
\[
 V=\{x\in\mathbb Z^{2g+1}:
                  x_1-x_2+x_3-\cdots+x_{2g+1}=0\}.
\]
It has basis \(f_i=e_i+e_{i+1}\) for \(1\le i\le2g\).
The positive generator changes \((a,b)\) to \((b,2b-a)\),
the transvection along \(f_i\) for the symplectic form
\(\omega(f_i,x)=x_{i+1}-x_i\). This is the Fox convention for
Burau at \(-1\). Choosing all inverse generators instead gives
the conjugate action by alternating signs on the \(f_i\).
The constant vector splits off integrally in the unreduced
action since its alternating sum is one.

Write \(v_i=f_{2i-1}, w_i=f_{2i}\), \(1\le i\le g\). The
color spaces of \(M,S\) are the complementary Lagrangians
\(L=\langle v_i\rangle,\ R=\langle w_i\rangle\). In this order
the forms and braid action are
\[
 \Omega=\begin{pmatrix}0&J\\-J^t&0\end{pmatrix},\qquad
 J_{ij}=[i=j]-[i=j+1],\qquad
 H=\begin{pmatrix}A&B\\C&D\end{pmatrix}.
\]
The action of a pure braid is identity modulo two by the
color rule. A nonconstant coloring modulo a prime exists
exactly when \(A\) is singular over that field. In fact the
input on \(M\) is a vector in \(L\) and its image must lie
in \(R\). All intermediate colors are determined by the braid.
Thus determinant one forces \(A\) unimodular, and conversely.
Here one can use the [Fox coloring criterion](https://link.springer.com/article/10.1007/s10623-025-01615-x).
More directly the presentation of the coloring module with
one color set to zero reduces by integral elimination to the
square matrix \(A\), giving determinant \(|\det A|\). For the
Jones-one direction see also the repository's
[Lean-verified Fox obstruction](temperley-lieb-zero-trace.md#landed-statements-lean-verified).

## Moves of the two elementary systems

The following operations will be used with the moving ends
numbered in their cyclic order. Rigidly interchanging adjacent
pairs is realized by four crossings. It preserves the elementary
system and exchanges the colors on those two pairs when each
pair is monochromatic. All corrections below can be chosen pure.

**Symmetric shears.** For any symmetric even-entry matrices
\(P,Q\) one has the respective \(M\)- and \(S\)-preserving moves
\[
 U(P)=\begin{pmatrix}I&PJ\\0&I\end{pmatrix},\qquad
 V(Q)=\begin{pmatrix}I&0\\-QJ^t&I\end{pmatrix}.
\]
For \(M\), twist around one or two entire pairs among the
first \(g\), using pair interchanges to make them consecutive.
The twist about complete pairs preserves the matching, since
its boundary bounds a disk in the ball disjoint from the arcs.
On an even-length consecutive list of colors a full twist
adds twice the sum of the even entries minus twice the sum
of the odd entries to every color on the list. This follows
by cycling the first letter to the end via successive crossings.
In particular its action is \(U(2zz^t)\) with \(z=e_i\) or
\(e_i+e_j\) in the \(v\) coordinates. Conjugation by pair
interchanges acts on these directions by permutations. Such
matrices span the even symmetric matrices over the integers.
For \(S\) use the shifted consecutive pairs \(w_i\).

**Changes of basis.** The subgroup preserving \(M\) also
realizes on \(L\) every \(E\in GL_g(\mathbb Z)\) congruent to
identity modulo two. Twist on one entire pair and the first
point of the next. It preserves the matching since a separating
disk meets just the strand going out of the triple, so the
twist is absorbed by rotating one side about this strand.
On the three colors the rule is
\[
                         (a,a,b)\longmapsto(2b-a,2b-a,b).
\]
Move the chosen pair to the last movable position and use the
first end of the anchor pair \((2g+1,2g+2)\) to take \(b=0\).
Thus we have single sign changes, and by composing with them
all changes \(a_i\mapsto a_i+2a_j\) for \(i\ne j\).

For completeness these generators suffice by column reduction.
In the first row the pivot is odd and all other entries are
even. Between the pivot and a nonzero other entry subtract an
even multiple of the smaller absolute entry from the larger
to get absolute remainder at most the smaller. Opposite parities
make the decrease strict, and the odd pivot cannot become zero.
Reduce until only the pivot remains, necessarily \(\pm1\).
Correct its sign and continue in the lower right submatrix.
Entries of a new pivot row in earlier columns are even, so can
be cleared with the new pivot column without changing preceding
rows. This reaches the identity.

## Correcting a knot

First multiply \(H\) on the left by \(V(Q)\) with
\[
                             Q=C A^{-1} J^{-t}.
\]
This is even integral by purity and unimodularity, and symmetric
by \(A^tJC=C^tJ^t A\). This move preserves the closure and
clears \(C\). On the right apply an \(M\)-preserving pure
change of basis giving \(A^{-1}\) on \(L\). The resulting
matrix has \(A=I,\ C=0\). Symplecticity gives \(D=I\) and the
new \(B\) satisfies \(BJ^{-1}\) symmetric. It is still even.
Right multiplication by \(U(-BJ^{-1})\) now gives identity
on \(V\). This proves the claimed normal form. Conversely
identity on \(V\) forces the permutation trivial (reduce
modulo two and use the supports of the \(f_i\)), so the closure
is a knot and the same determinant test applies.

## Correcting a rational tangle without changing it

Suppose \(T=hM\) with \([T]\doteq[M]\) and take \(h\) pure.
In fact \(C=0\) already. Otherwise for some odd prime the image
of \(L\) contains \((x,y)\) with \(y\ne0\) over that field.
There is an even integral symmetric \(P\) such that \(PJy=x\)
over the field. Indeed \(Jy\ne0\) and symmetric matrices can
send a prescribed nonzero vector anywhere, by prescribing a
row and column at a nonzero coordinate. Even representatives
exist since the prime is odd.

Glue \(T\) to \(U(P)S\). There is a nonconstant coloring, since
\((x,y)\) belongs to both color spaces. But replacing \(T\)
by \(M\) gives the unknot, by moving \(U(P)^{-1}\) across
the gluing onto \(M\). The pairing makes both closures knots
and bracket equality up to a unit gives Jones one. This
contradicts the Fox obstruction. Thus \(C=0\), and \(A\) is
unimodular by symplecticity. Only the two input-side moves
are needed, proving the tangle assertion.

## The Jones equation on this normal form

Write a braid in the kernel as a product of conjugates of
\(F_s^{2k}\) with \(s=3,5\), where \(F_s\) is the positive
full twist on the first \(s\) points. Fix alternating orientation
signs around the endpoints for the original unknot \(S\cup M\).
For factor \(j\) let \(d_j\) be the sum of those signs on
the selected ends, after the preparatory braid. Each factor is
pure, so use the same original signs for each factor. Let
\(P_{j,r}\) be the projection to the block with \(r\) through
strands at this cut, transported back by the preparatory braid.
Set \(P_{j,5}=0\) when only three points are selected. Define
\[
  L_j=I+(t^{-6k_j}-1)P_{j,3}+(t^{-16k_j}-1)P_{j,5},
        \qquad e_j=\tfrac32 k_j(d_j^2-1),\qquad t=A^{-4}.
\]
Write \(\ell\) for the bracket of gluing to \(S\) with one
circle worth one, so \(\ell(M)=1\). Then
\[
                 V_K(t)=t^{\sum e_j}\ell(L_b\cdots L_1 M).         \tag{1}
\]
Indeed the crossing phases and writhe correction for the factor
are \(A^{2ks(s-1)}\) and \(A^{-6k(d^2-s)}\), respectively.
Each selected pair contributes \(4k\) times the product of its
two signs to the writhe. The preparatory braid and its inverse
cancel in both counts. In the \(r\)-block the
[full twist scalar](jones-powers-blocks.md#generic-blocks-and-full-twist)
for the remaining matrix is
\(q^{k(s(s+2)-r(r+2))}\) for \(q=A^{-2}\). Extract the scalar
at \(r=1\) to obtain the stated formula. The two exponents
6 and 16 are independent of the total bridge number.

All the projections are regular at \(t=-1\), in the local
coordinate \(q=i\). Indeed the state Gram determinants in
increasing number of pairs at loop value zero are
\[
                     (1,-1)\quad\text{and}\quad(1,1,-2)
\]
for three and five ends. For one pair the Gram matrix is path
adjacency. For two pairs on five points it is adjacency of a
single edge disjoint from a triangle, by matching the free end
to the opposite free end with no loops. Hence the block
decomposition by triangular elimination remains invertible
there. As \(d_j\) is odd, \(e_j\) is a multiple of 12.
Every normalized factor is identity there. In particular with
\(\partial=t\,d/dt\) the first necessary equation for Jones
one at this end is additive in the factors,
\[
           0=\sum_j\big(e_j-6k_j\ell(P_{j,3}M)
                           -16k_j\ell(P_{j,5}M)\big)\big|_{t=-1}.
\]
The full question is whether (1) can equal one for a nontrivial
closure. For **projective equality of tangles** instead, the
[one-sign theorem](jones-positive-boundary-twists.md) applies
to a product of triple factors of the same sign at three bridges.
For a single triple factor in the knot question see the
[coherent exclusion and mixed reduction](jones-triple-twist.md).

## Constructive checks

The [normalizer](../scripts/jones-torelli.py) takes an ordinary
braid or the above bridge word, in execution order. It returns
a word on \(2m-1\) strands to apply to \(M\) and close against
\(S\). It computes the representative in \(BI_{2m-1}\), without
factoring that representative in the generators of Theorem C.
The output can be longer than the input since integral shear
entries and even column operations are expanded in full.

~~~sh
python3 -S scripts/jones-torelli.py --braid 3 1 2 1 2 1 2 1 2 1 2
python3 -S scripts/jones-torelli.py --bridges 3 1 2 1 2 1 2 1 2 1 2 1 2
python3 -S scripts/jones-torelli.py --self-test
~~~

For an ordinary \(m\)-braid, start with the nested \(m\)-string
matching, braid the first \(m\) points, then close against the
same nested matching. The script takes the nested matching to
adjacent pairs by sliding each innermost cap to the left by
two-crossing moves. It uses the inverse preparation for the
input and the slides on just the inner \(m-1\) pairs to make
the closing matching \(S\). This leaves the final point fixed.

The first example, the \((3,5)\) torus knot, gives a 160-letter
representative with trivial Fox action. Its closed bracket up
to a signed monomial is \(1+q^4-q^{12}\), so it fails Jones
one. The self-test compares brackets before and after the
corrections, checks both shears, the identity Fox matrices,
purity and idempotence of the normalization on fixed examples.
These are computational checks of conventions. The normal
form and the reduction to (1) are paper proofs.
