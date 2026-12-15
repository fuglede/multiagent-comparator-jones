# An integral lift of the binary crossing formula

**Theorem (paper).** The signed Gauss word of any classical knot
diagram gives a symmetric integral matrix of size \(2g\), where
\(g\) is the genus of the Seifert surface of the diagram. In terms
of the signed totals \(m_\lambda\) on distinct nonzero crossing
labels, it is
\[
             M=Q+\sum_\lambda m_\lambda c_\lambda c_\lambda^t,
 \qquad      \det M=(-1)^g V_K(-1).                             \tag{1}
\]
Here \(Q\) and the columns \(c_\lambda\) have entries \(0,\pm1\).
They simultaneously lift the alternating form \(\Omega\) and the
binary labels in the [full Jones formula](jones-seifert-flow.md).
The same lift works throughout the family obtained by adding
antiparallel full twists at the original crossings. Any basis
of labels may be chosen as the coordinate columns.

The point is that the **relative signs** of all the entries can be
read from binary data, including for dependent labels. A
[local bound](#a-test-with-dependent-labels) uses only the
unsigned support and signed totals. For example, on a repeated
braid projection of arbitrary width it gives a lower bound of
\(4^g\) for certain twists of either sign. No knot recognition
or search over parameters enters the argument.
When the totals have a [common divisor](jones-common-divisor.md),
the same tree representation gives vanishing trace tests for
Jones one, including for knots of determinant one.
For [balanced theta blocks](jones-negative-blocks.md#the-determinant-on-the-theta-blocks)
the lift gives a sharp square bound even when the first two
Laurent coefficients agree with those of the unknot.

## Construction from the crossing word

Take the binary interlacement matrix \(A_0\) of the crossings.
Choose a basis \(F\) of its rows and write \(P=(A_0)_{FF}\).
In coordinates with these labels as unit vectors, the binary
columns and the form are
\[
   \ell_e=P^{-1}(A_0)_{F,e},\qquad
   \Omega=P^{-1}+\sum_e\ell_e\ell_e^t .                        \tag{2}
\]
Indeed \(P\) is the nondegenerate pairing on the basis
covectors by [the co-core formula](jones-seifert-flow.md#reading-the-data-directly-from-the-knot).
In the sum use one term per original crossing. Equivalently
weight each distinct column by its signed total modulo two.

Build an auxiliary graph.

* On the basis vertices use adjacency \(\Omega\).
* For each distinct nonzero label outside the basis attach
  one more vertex to exactly the indices in its support.
  There are no edges between new vertices.

This graph is bipartite, and its rectangular adjacency matrix
admits signs making every square minor \(0,\pm1\).
The [checkerboard proof below](#why-a-signing-exists) gives
both facts. In a signed graph of this kind take \(Q\) on the
basis vertices and the vectors of incident signs at the other
vertices for the extra columns. Use coordinate vectors for the
basis itself. This is the lift in (1).

Here is a polynomial procedure for obtaining the signs without
an embedding. Start a spanning forest with positive signs.
For each remaining edge consider the shortest path between its
endpoints using only signed edges. Choose an edge minimizing
this distance and sign it so the product on the resulting cycle
of length \(2j\) is \((-1)^j\). Repeat.

Indeed this cycle has no chord. A signed chord shortens the
chosen path, and an unsigned chord would give a shorter
candidate. The cycle submatrix has just two determinant terms
of magnitude one. They must cancel by the minor bound, and
the two permutations differ by a \(j\)-cycle. This gives
exactly the prescribed product. Starting from an existing
signing one can switch vertex signs to make a given forest
positive, and all later choices are then forced. Switching a
basis vertex acts by simultaneous row and column signs on
\(M\). Switching a new vertex negates one column and leaves
\(M\) unchanged.

## Why a signing exists

Use the connected plane graph on the black regions. Call the
edges selected by the oriented smoothing \(U\), the others
\(W\). Let \(r\) be the number of vertices minus one and
\(a\) the incidence rank of \(U\). Choose a spanning forest
\(F_U\) of \(U\), then complete to a spanning tree using
\(F_W\subseteq W\). Write \(Z=W\setminus F_W\). The number
of oriented state circles is \(r+1+|U|-2a\) by the boundary of
a plane neighborhood, hence \(a+|Z|=2g\).

Normalize a reduced oriented incidence matrix by multiplying
on the left by the inverse of the tree matrix. The result,
with columns ordered \(U,F_W,Z\), is
\[
       B=\begin{pmatrix}A&0&R\\0&I&T\end{pmatrix},
       \qquad A_{F_U}=I .
\]
This is an integral change of basis. Each square minor of the
non-tree columns equals, up to sign, an incidence determinant
after replacing the corresponding tree edges, so is \(0,\pm1\).
Put
\[
 C=\begin{pmatrix}-T^t&I\end{pmatrix},\qquad
 L=\begin{pmatrix}A&0\\0&C\end{pmatrix},\qquad
 Q=\begin{pmatrix}0&R\\R^t&0\end{pmatrix},                      \tag{3}
\]
using \(U,W\) for the columns of \(L\). The coordinate labels
are \(F_U\) and \(Z\).

We verify that the reduction of (3) gives the actual binary
data. For a state switching from the oriented matching exactly
on \(I_0\subseteq U,\ J_0\subseteq W\), the selected black
edges are \(E'=(U\setminus I_0)\cup J_0\). Its boundary count
is \(r+1+|E'|-2\operatorname{rank} B_{E'}\). The exponent
in the state formula is therefore
\[
                 h=|J_0|+a-\operatorname{rank} B_{E'} .         \tag{4}
\]
Work over the binary field. Put
\[
    U_0=\ker A_{U\setminus I_0}^t,\qquad
    W_0=\ker C_{W\setminus J_0}^t .
\]
The map \(C^t\) identifies \(W_0\) with the kernel of the lower
block \([I\ T]\) on columns \(J_0\), extended by zeros. Thus
the lower projection of \(B_{E'}\) has rank
\(|J_0|-\dim W_0\). The top-only image is generated by
\(A_{U\setminus I_0}\) and \(R W_0\). Modulo the former the
latter contributes the rank \(f\) of the pairing \(R\)
between \(U_0,W_0\). Consequently
\[
                h=\dim U_0+\dim W_0-f .
\]
This is exactly dimension minus half the restricted rank for
\(Q\) on the kernel of the omitted columns of \(L\).

To see why equality of all these exponents suffices, \(h>0\)
is equivalent to a nonzero vector supported on the switched
set, both in the actual binary cycle space and in the image
of \(L^t\). Over the binary field a minimal nonempty support
specifies its vector uniquely, and such vectors span by
subtraction. Thus the two spaces coincide in crossing
coordinates. Restricting to any two basis directions by
omitting all other basis labels now reads each entry of the
form as \(2-h\). This proves the claimed identification.

It also proves that **every** basis is available. The \(U\)
columns form a direct summand, on which a basis is a spanning
forest of \(U\). By the kernel description of \(C^t\), a
basis of the \(W\) columns has complement a basis of the
lower projection, exactly a tree completion after contracting
\(U\). Changing the first forest preserves this description
since that projection is the quotient by the span of \(U\).

Finally the rectangular adjacency of the auxiliary graph,
using all nonbasis occurrences temporarily, is the reduction of
\[
                    \begin{pmatrix}
                    A_{U\setminus F_U}&R\\0&-T
                    \end{pmatrix}.
\]
This just negates some rows of the non-tree columns. Zero columns
can be omitted, and parallel binary labels have integral lifts
equal up to sign. Indeed two columns of the same block with the
same support and conflicting relative signs would give a minor
of magnitude two. Repetitions of a coordinate column cause no
problem. Removing the extra copies gives the required graph.

## The signed evaluation

Here are details fixing the sign of (1). Work first with a
separate odd signed twist length \(m_e\) at each crossing.
Let \(S\) be the set omitted from the switched state, so that
the black edges selected are
\[
                     E'=(U\cap S)\cup(W\setminus S).
\]
In the binary formula put \(X=-t=e^z\) and \(D=2-X-X^{-1}\).
Then \(D=-z^2+O(z^4)\). The order of the summand after dividing
by \(D^g\) is
\[
                 |S|+2h-2g=r+|E'|-2\operatorname{rank} B_{E'}.
\]
It is zero precisely for a spanning tree. In that case
\(h=a-|U\cap S|\) and \(|S|\) is even. Each omitted edge
contributes \(1-X^{m_e}=-m_e z+O(z^2)\), so in
\((-1)^g V_K(-1)\) the tree gives
\[
                     (-1)^{a-|U\cap S|}\prod_{e\in S}m_e .      \tag{5}
\]

Write \(D_U,D_W\) for the diagonal length matrices. To recover
this sum take the determinant of
\[
 N=\begin{pmatrix}
        A D_U A^t &0 &[0\ R]\\
        0&0 &[I\ T]\\
        [0\ R]^t &[I\ T]^t &D_W
    \end{pmatrix}.
\]
Eliminating \(D_W\) gives
\(\det D_W\,\det(B\operatorname{diag}(D_U,-D_W^{-1})B^t)\).
By Cauchy–Binet each tree contributes the product in (5) with
sign \((-1)^{r-|U\cap S|}\). Alternatively eliminate the
middle block together with coordinates \(F_W\). The block
eliminated is \(\left(\begin{smallmatrix}0&I\\I&D_{F_W}\end{smallmatrix}\right)\)
of determinant \((-1)^{r-a}\). Its Schur complement is exactly
\(Q+L\operatorname{diag}(m_e)L^t\) by (3). The signs therefore
agree with (5). Grouping columns proves (1).

The diagonal of \(M\) is even. Modulo two it reduces to the
nondegenerate alternating form \(\Omega+\sum_e\ell_e\ell_e^t\).
In particular its determinant is odd.
This construction reduces the [checkerboard twist matrix](jones-crossing-rank.md#a-matrix-from-the-oriented-smoothings)
to \(2g\) coordinates and identifies its dependence on the
binary data.

## A test with dependent labels

Choose any basis with \(m_i\ne0\) on it. Let \(P,N\) be its
positive and negative parts, of sizes \(p,q\). Define \(d_i\)
as the number of same-sign basis neighbors of \(i\) in
\(\Omega\). For each extra label \(\lambda\), let
\[
 O_\lambda=\{i:(c_\lambda)_i\ne0,\ m_i m_\lambda<0\},
 \qquad
 b_i=|m_i|-\sum_{\lambda:\ i\in O_\lambda}
                           |O_\lambda|\,|m_\lambda|.
\]
All these quantities can be read before signing the auxiliary
graph.

**Theorem.** Assume \(g>0\). If \(b_i\ge\max(1,d_i)\) at
every basis index then \(|V_K(-1)|\ge3\). If \(b_i>d_i\)
everywhere, we have
\[
             |V_K(-1)|\ \ge\
              \max\left((p+1)(q+1),\ \prod_i(b_i-d_i)\right).   \tag{6}
\]
In particular the latter bound is at least \(2g+1\).

Write the diagonal blocks of \(M\) in sign order as \(X,-Y\).
Both \(X,Y\) are Gram matrices of integral vectors. To construct
them, each extra label of the same sign as the block adds
\(|m_\lambda|\) copies of the restricted column as Gram rows.
For the opposite sign, let \(u\) be the restricted column with
support \(O_\lambda\). Use
\[
 |O_\lambda|\,\operatorname{diag}(u_i^2)-u u^t
     =\sum_{i<j\ \in O_\lambda}
                 (u_i e_i-u_j e_j)(u_i e_i-u_j e_j)^t .
\]
This realizes the subtraction of \(u u^t\) by using
\(|O_\lambda|\) units of diagonal at each supported index.
Repeat \(|m_\lambda|\) times. There remain \(b_i\) units on
each diagonal. Each same-sign edge of \(Q\) takes one unit
at each endpoint for a row \(e_i\pm e_j\). Finish with
\(b_i-d_i\) coordinate rows.

If these last counts are positive, both Gram factors are
injective modulo two, so the [odd determinant count](jones-independent-squares.md#finding-and-counting-odd-determinants)
gives the first part of (6). In the sum of squares take
only the terms selecting one coordinate row per index.
Each determinant has absolute value one. Their number gives
the other bound.

For the weak inequalities it suffices to show that each
nonempty sign block has real rank strictly greater than
half its size. Indeed determinant one would require equal
sign sizes and the sum of the two ranks at most \(g\) by
[the Gram argument](jones-seifert-squares.md#when-tight-pairs-are-allowed).
That argument through equation (6) there only needs the
integral Gram representations and even diagonal.

Within a sign, each submatrix on a single checkerboard
color is positive definite, since it is the diagonal of
\(b_i\ge1\) plus positive semidefinite corrections. Every
extra column lies on a single color. The cross matrix
between colors in that sign is therefore a submatrix of
\(R\) up to overall sign. If the rank were half the size,
the two colors would be equally numerous and the Schur
complement would vanish. The product of the two principal
determinants would equal the square of a minor of \(R\),
at most one. But each principal determinant exceeds one.
A nonempty positive definite integral Gram matrix with
even diagonal cannot have determinant one. In fact at
determinant one its factor would have a nonzero maximal
minor modulo two, hence at least two by replacing a row
using the vanishing sum of all rows modulo two. This
contradicts Cauchy–Binet and finishes the proof.

## A family of arbitrary width

Take \(w\ge2,\ k\ge3,\ \gcd(w,k)=1\) and the standard closed
braid projection
\[
                    (\sigma_1\cdots\sigma_{w-1})^k .
\]
Replace each site by an antiparallel twist string of odd signed
length, with **arbitrary individual signs**. This keeps the knot
matching, and the surface genus stays \(g=(w-1)(k-1)/2\).
Twists need not preserve braid presentation.

* If the last round has absolute lengths one and the first
  \(k-1\) rounds have absolute lengths at least \(2k-1\),
  Jones one is impossible.
* With \(2k+1\) in place of \(2k-1\), one has
  \(|V_K(-1)|\ge 4^g\).

Indeed the Seifert circles of the starting braid form a
chain with one bundle of \(k\) crossings per generator.
Take the first \(k-1\) labels in each bundle as basis,
since the only relation in each is that all \(k\) sum
to zero. Every basis index therefore pays at most \(k-1\)
in the definition of \(b_i\).

A dual cycle for position \(j<k\) in a bundle uses just
positions \(j,k\) there. The untwisted form \(\Omega\)
vanishes within one bundle, since its untwisted bands and
two disks can be drawn in the plane. Between distinct
bundles the pairing is zero unless they are consecutive
in the chain. For consecutive bundles the two cycles meet
only in arcs on the common disk. The endpoints from the
two bundles alternate in the cyclic list of the \(k\)
rounds. For position \(j\) in the earlier generator and
position \(l\) in the later one, the four chosen ends
alternate exactly when \(j\le l\). This gives at most
\(k-j\) neighbors to the right and \(j\) to the left.
Thus \(d_i\le k\). The claims follow from the weak test
and then (6), since in the second case all \(2g\) residual
counts are at least two.

## Checks

~~~sh
python3 -S scripts/jones-checkerboard-lift.py --self-test
python3 -S scripts/jones-checkerboard-lift.py --gauss 1 2 3 1 2 3
python3 -S scripts/jones-checkerboard-lift.py --lengths=7,7,7,7,7,7,-1,-1,-1 4 1 2 3 1 2 3 1 2 3
~~~

The [implementation](../scripts/jones-checkerboard-lift.py) uses
only the crossing word and signed lengths. For a Gauss word
use consecutive names from one, repeating the writhe sign at
both visits. Supply a classical knot diagram. The program does
not test realizability. The last example gives signed Jones
evaluation \(-33699\) and certified lower bound \(576\) on its
absolute value. The self-test compares to the full binary
state sum on fixed examples, and to independent Temperley–Lieb
contraction on the original braids. The determinant routine
itself does not enumerate states.

[Lean](../Proofs/JonesCheckerboardLift.lean) checks the loop
and tree arithmetic, the entries of the signed difference
sum and the threshold calculation. The construction and the
matrix arguments are on paper.
