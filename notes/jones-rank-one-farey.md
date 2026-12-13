# Braid completions of rank-one tangles and the Farey graph

Use three-string tangles without closed components. Impose three
bracket hypotheses on each layer, all over the generic variable.

1. Its three-through coefficient vanishes.
2. Its two-dimensional block has determinant zero.
3. Its pairing with itself by gluing to the mirror is \(\delta^2\),
   the pairing of a crossingless matching. Here one circle is
   worth one and \(\delta=-q-q^{-1},\ y=-q^2=-t\).

The third condition is automatic for **rational tangles**, by
cancelling the simultaneous boundary homeomorphism against its
reflection. All three are invariant under braids on either face.

**Theorem (paper proof).** Stack any positive number of such
tangles, possibly all different. Insert arbitrary independent
three-braids in the gaps, including the last-to-first gap, and
close. The tuples producing knots with Jones polynomial one
are a Cartesian product of lists, one per gap. Each list has
exactly one of the following forms, where \(Z=(\sigma_1\sigma_2)^3\).

* Empty.
* \(G Z^h\) for one fixed braid \(G\) and every \(h\in\mathbb Z\).
* \(V\sigma_2^i\sigma_1^j U Z^h\) for fixed \(V,U\) and **all**
  \(i,j,h\in\mathbb Z\).

In particular for a **single** such tangle, two solutions distinct
modulo the center already force the whole bracket up to a unit
to be the bracket of a crossingless matching with braids on its
two faces. The coordinate lines and the several isolated solutions
allowed by the [general algorithm](jones-zero-through-closures.md)
cannot occur. This last assertion needs both additional hypotheses.

If the single-braid case occurs in a gap then the two incident
faces have no compression disks. In particular for one layer
with just one projective closing braid, repeating the completed
layer at least eight times gives nontrivial Jones-one knots by
the [stack argument](jones-one-through-stacks.md). For a rational
layer already **every** repetition number greater than one works
by [the face rank test](jones-periodic-face-rank.md). No example
of this case is assumed.

## Factorization into two vectors

Use the matrices of the [two signatures](jones-singular-powers.md#no-unbounded-case-for-rational-tangles).
Put \(\Lambda=\mathbb Z[y^{\pm1}]\), let star invert \(y\)
and transpose matrices, and write
\[
 K=\begin{pmatrix}y-1&1\\-y&y-1\end{pmatrix},\qquad
 L=\begin{pmatrix}y&1\\0&1\end{pmatrix},\qquad
 R=\begin{pmatrix}1&0\\-y&y\end{pmatrix}.
\]
Thus \(K^*=-K/y\), \(H=q^{-1}K\) is the Hermitian gluing
form, and \(L,R\) preserve \(K\). Work up to the common unit
phases as in the completion algorithm.

The two-dimensional block has form
\[
              M=u v^* K,\qquad
       u,v\in\Lambda^2,\qquad u^*Ku=v^*Kv=y-1.                    \tag{1}
\]
Indeed \(M=Y K\) for a matrix \(Y\) over \(\Lambda\). In the
original basis the block is \(X G_0\) where \(X\) is the matrix
of cap coefficients and \(G_0\) has diagonal \(\delta\) and
off-diagonal 1. With \(D=\operatorname{diag}(1,q^{-1})\) and
common parity removed, \(Y=q^{-1}D^{-1}X D\), by \(K=qD^{-1}G_0D\).
The diagonal entries of \(X\) have odd \(q\)-degrees and the
others even by the [degree rule](jones-periodic-three-determinant.md#a-doubled-tangle-and-its-colorings).
Equivalently one may first add an auxiliary braid to make a knot
and undo it after the parity check. Such a braid exists since
the vanishing through coefficient forces the one-through matching
at \(q=1\).

The self-pairing excludes the zero matrix. Factor the rank-one
\(Y=u v^*\) over the Laurent ring by taking the primitive part
of a nonzero column, using unique factorization. The pairing
\(\operatorname{tr}(H^{-1}M^*H M)=\delta^2\) now gives
\[
                  (u^*Ku)(v^*Kv)=(y-1)^2 .
\]
Each factor vanishes at 1 by skew symmetry. Thus each is \(y-1\)
times a unit. The identity \(K^*=-K/y\) makes that unit real
under star, hence a sign. Negative definiteness of \(K(-1)\)
fixes both signs as positive. This proves (1).

In a gap carrying braid matrix \(G\), let \(u\) be the output
vector of the preceding layer and \(v\) the input vector of the
following layer. The closure trace is the product over gaps of
\[
                              v^*K G u.                           \tag{2}
\]
A Jones-one knot requires every factor to be a Laurent unit.
Conversely a unit product gives a knot by specialization at \(t=1\),
since the absolute value there is \(2^{k-1}\) on \(k\) components.
Its normalized Jones polynomial is one by value and derivative at
one. This proves independence even when a choice of braids might
otherwise produce extra components.

One can compute a gap list by using \(u v^*K\) as a single matrix
in the [four-term method](jones-zero-through-closures.md). For
a direct implementation without a geometric tangle realizing that
particular pair, normalize the two lines as in the next section.
In coordinates with \(u(1)=e_1,\ v(1)=e_2\), the candidate braids
are \(R^i L^j Z^h\). Drop the central unit and let
\(b=v^*K R^i L^j u\). At 1, \(b=-1\). Its derivative at 1 is
affine in \(i,j\): the product with the two specialized columns
reads the derivative of the top left entry \(y^j\), and derivatives
on either column or \(K\) use only the first row or first column
of \(R(1)^i L(1)^j\). Thus the only candidate is
\(b=-y^{-b'(1)}\). Multiplying by \((y-1)^2\) and using the
[lattice method](jones-twist-loci.md#solving-the-equation) suffices.
Below we prove that only the three stated outputs are possible.

## The graph of norm vectors

Take as vertices vectors \(u\) of norm \(u^*Ku=y-1\), modulo
Laurent units. Join two if their pairing is a unit. This is
symmetric. Specialization at 1 takes the pairing to an ordinary
signed determinant. It maps to the Farey graph, whose vertices
are primitive integral two-columns modulo sign, with adjacency
given by absolute determinant one.

Here are two lifting facts. Write \(\mathcal U\) for the group of
matrices over \(\Lambda\) preserving \(K\), modulo scalar units.
The specialization homomorphism lands in
\(\mathrm{PSL}_2(\mathbb Z)\), and \(L,R\) give its standard
three-braid section modulo the center. Denote the kernel by
\(\mathcal F\). For context, see [Lee on Salter's question](https://arxiv.org/abs/2405.16607)
for related unitary groups. We use no identification of these groups
with a braid image.

* **Completing one vector.** If \(u=(p,r)^{\mathsf T}\), solve
  for \(v\) using
  \[
               (-r,p)v=d,\qquad u^*Kv=1,\qquad d=y^j.
  \]
  The row determinant is \(-(y-1)\) and at 1 the two rows agree.
  Hence Cramer's rule gives Laurent entries. Taking determinants
  of the resulting Gram matrix gives \(v^*K v=y-1\).
  Thus \(A=(u,v)\) preserves \(K\) and its specialization has
  determinant one. In particular \(u(1)\) is primitive. Changing
  \(j\) by one changes \(v(1)\) by a signed copy of \(u(1)\)
  by the same two equations (the difference of right sides
  in the first equation is \(y^j(y-1)\)). Thus one can prescribe
  any determinant-one completion at 1.
* **Completing an edge.** For adjacent vertices choose their
  phases to make \(u^*Kv=1\). Then \(A=(u,v)\) preserves \(K\)
  by the two norms and the skew relation, and
  \((\det A)^*\det A=1\) gives an inverse over \(\Lambda\).
  This projective matrix is unique since the two allowed
  column phases must agree.

Call the orbit of \(e_1\) by the braid section the standard
vertices. They map bijectively to primitive lines at 1, since
the stabilizer of \(e_1\) there is generated projectively by
\(L(1)\), and \(L\) preserves the line. In particular \(e_2\)
is standard. All Farey edges lift between these standard vertices
by lifting determinant-one bases.

Every vertex is \(A x\) for a **unique** \(A\in\mathcal F\) and
standard vertex \(x\). Existence follows by completing a vector
and dividing the resulting matrix on the right by the braid
section of its specialization. For uniqueness, specialization
fixes \(x\). Conjugating by a braid, it suffices to show that
an element of \(\mathcal F\) preserving \(e_1\) is scalar.
Normalize its first column to \(e_1\). Its determinant must
be \(y^j\), and the second column is uniquely determined by the
two completion equations. Since the specification at 1 is the
identity, the change in \(v(1)\) just computed forces \(j=0\).

Call \(A\) the label of the vertex. Completing an edge and
dividing by the braid section in the same way shows that its two
vertices have equal label. Conversely two vertices with equal
label are adjacent whenever their specializations are. Thus the
graph is a disjoint union of copies of the Farey graph. A braid
\(G\) sends label \(A\) to \(G A G^{-1}\).


## A braid cannot fix a nonidentity label

We prove that for \(A\in\mathcal F\) nonidentity and \(G\) a
nonidentity projective braid, \(G A G^{-1}\ne A\). This part
is why there is at most one projective solution when the labels
are nonstandard.

Suppose otherwise. Choose matrix representatives with \(A(1)=I\).
They commute exactly, since a scalar in their commutation relation
has square one by the determinant and is one at 1. For a matrix
\(B\) preserving \(K\), set
\[
                        h(B)=(\operatorname{tr} B)^2/\det B .
\]
This is a symmetric integral Laurent polynomial, since
\(B^*\) is conjugate to \(B^{-1}\). If constant it lies in
\([0,4]\), by ordinary unitarity in the definite arc about
\(y=-1\). If identically 4 then \(B\) is scalar, by diagonalizing
on that arc. In particular \(h(A)\) is nonconstant since it takes
value 4 at 1.

First suppose \(h(G)\) nonconstant as well. In a common splitting
field at infinity choose a simultaneous eigenbasis. The eigenvalues
are distinct over the function field since neither projective trace
is identically 4. For either matrix the ratio of eigenvalues has
nonzero order at infinity. Indeed the projective trace is that ratio
plus its inverse plus 2, and a symmetric nonconstant Laurent
polynomial has a pole at infinity. The orders are rational, for
example by the quadratic formula. Thus some
\(B=A^m G^k\) with both integers nonzero has eigenvalue ratio
of order zero. Then \(h(B)\) is bounded at infinity, hence constant.
At 1 it equals \(h(G(1)^k)\). The integral trace of \(G(1)\)
has absolute value at least two: otherwise it is \(0\) or
\(\pm1\), giving order two or three projectively, and the same
order for the braid section. That would make \(h(G)\) constant.
For absolute trace greater than two we now have \(h(B)>4\),
impossible. For absolute trace two we have \(h(B)=4\), making
\(B\) scalar. But \(G(1)^k\) is then scalar as well, impossible
for a nonscalar parabolic with \(k\ne0\).

It remains to consider constant \(h(G)\). It is 0 or 1 by the
integer specialization, since 4 would make \(G\) scalar. The
discriminant of \(G\) is
\((h(G)-4)y^d\), where \(d\) is the braid exponent sum.
Thus the eigenlines are quadratic conjugates over \(\mathbb Q(y)\)
and split over \(\mathbb Q(\sqrt{h(G)-4})(y^{1/2})\).
The two eigenvalues of \(A\) in these lines are units in the
Laurent ring in \(y^{1/2}\) over this constant field. Indeed both
they and their inverses are integral over it, and it is integrally
closed. They have the same exponent since conjugation of the
constant square root exchanges the eigenlines and fixes \(y^{1/2}\).
Their ratio is constant, contradicting nonconstant \(h(A)\).
This proves the assertion.

## Consequences for a gap

The label of \(G u\) must equal that of \(v\) in (2). If both
labels are identity, adjacency is exactly the determinant-one
condition on the specialized lines. Send the first line to
\(e_1\) and the second to \(e_2\) by independent braids.
The remaining matrices have upper left entry \(\pm1\) at 1,
giving all \(R^i L^j Z^h\) by the projective braid section.
If only one label is identity there is no solution. If both are
nonidentity, two solutions would differ by a projective braid
centralizing a nonidentity label. The preceding argument excludes
this, proving the list theorem.

For one layer the all-pairs case puts \(u,v\) simultaneously
in the lines of \(e_1,e_2\) by independent face braids. The matrix
\(e_1 e_2^{\mathsf T}K\) is the block of the matching 12 up to
a unit. Since the through coefficient is zero, the block determines
all four other matching coefficients by the invertible generic
gluing matrix. This proves the claimed bracket equality. It does
not prove isotopy to that matching.

Finally any compression of a face of a three-string layer cuts off
one whole string. Bring its two ends to the standard cap by a braid.
In that ball even a knotted arc contributes only a scalar times the
cap, so the corresponding vector line is standard. This contradicts
either incident label in the single-braid case. The claims on
nontriviality follow by absorbing the braid and applying the stated
disk results.

## Exact tests, including a nonstandard component

The [checker](../scripts/jones-rank-one-farey.py) factors the
matrix by a Laurent gcd, verifies both norms, and solves each gap
independently. For example,

~~~sh
python3 -S scripts/jones-rank-one-farey.py '[["12",[2,1,-2]],["21",[4,4,-5]]]'
python3 -S scripts/jones-rank-one-farey.py --self-test
~~~

There really are nonstandard components in this algebraic graph.
For an explicit certificate take the 40 factors in
[Lee's proof of Theorem 1.1](https://arxiv.org/pdf/2405.16607v3#page=32).
In [his Definition 4.8](https://arxiv.org/pdf/2405.16607v3#page=20),
set \(t=-y\) and conjugate by \(\operatorname{diag}(1,-\Phi)\)
with \(\Phi=1-y-y^{-1}\). The factor of parameter \(r\)
becomes
\[
             \begin{pmatrix}-y-r^2&-\Phi r\\r&-y^{-1}-r^2\end{pmatrix}.
\]
Use adjugates for inverses and clear common rational scalars.
The resulting matrix \(Q\) has determinant one and preserves
\(\operatorname{diag}(1,\Phi)\). Set
\[
        E=\begin{pmatrix}1&-1\\0&y-1\end{pmatrix},\qquad A=E Q E^{-1}.
\]
Indeed \(E^*K E=(y-1)\operatorname{diag}(1,\Phi)\).
The script checks by integral arithmetic that \(A\) is Laurent,
preserves \(K\), and has expansion
\[
    A=I+(y-1)^2\begin{pmatrix}120&-60\\900&-120\end{pmatrix}
                                  +O((y-1)^3).
\]
Thus \(A\) is a nonidentity label. Using the first and second
columns as \(u,v\) in (1) gives **only** the identity projective
closing braid, while pairing the first column with a standard
vector gives the empty list. This supplies tests of all three
outcomes together with the matching examples. Realizing this
matrix by a tangle remains a separate problem. See also the
[rank observation for Lee's group](jones-burau-deviating-rank.md).
