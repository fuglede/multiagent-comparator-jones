# Genus bounds on the Jones-one locus of a knot shadow

Start with **any oriented knot diagram** with \(c\) crossings.
At each crossing choose the two adjacent ends carrying opposite
orientations and allow \(k_e\in\mathbb Z\) full twists just on
that pair, retaining the original crossing. Either of the opposite
sides giving the same twist may be used. Choose the twist direction
whose action on the [classical columns](jones-arborescent-curvature.md#bracket-coordinates-at-determinant-one)
adds \(2 k_e\) times the first entry to the second. This is the
same sign convention at all sites, including negative crossings.
In particular the family contains **all crossing changes on the
given shadow**, though most integer tuples give longer diagrams.

Write \(g=(c+1-s)/2\) for the genus of the Seifert surface of
the **diagram**, where \(s\) is the number of oriented state
circles. The following are paper results.

* Every affine lattice of solutions to \(V=1\) has
  **codimension at least \(g\)** in \(\mathbb Z^c\). This
  holds even for the larger condition of determinant one.
  At a base knot of determinant one, a lattice through that
  point has codimension at least \(g+|\sigma|/2\), using
  its ordinary knot signature.
  Consequently there are \(O_D((1+B)^{c-g})\) Jones-one tuples
  in \([-B,B]^c\). The constant can depend on the diagram.
* For **any** disjoint selection of twisting sites, an infinite
  Jones-one line changing the active sites in the same direction
  requires vanishing of the entire corresponding principal block
  of the symmetric matrix below. In particular at the crossings
  of a diagram one must leave at least \(g\) sites fixed on such
  a line. If the directions have both signs, a line moving every
  site needs at least \(g\) sites of **each** sign.
* If \(g>0\), on a line changing all crossings in one direction
  there are at most \(2g\) Jones-one parameters. At a diagram of
  determinant one there is also a choice of \(2g\) sites such
  that changing just those sites, all at nonzero rates of
  **arbitrary signs**, gives the same bound.

These are simultaneous statements, with no restriction on
twist sizes or the nesting of the diagram. They give no bound
on how many distinct diagrams one needs to consider to decide
the general question.

The [equality classification](jones-maximal-dimension.md)
shows that every constant Jones family of dimension \(c-g\)
consists entirely of unknots. It gives the defining equations
from the interlacement matrix.

## A matrix from the oriented smoothings

The [integral lift](jones-checkerboard-lift.md) reduces the
determinant to \(2g\) coordinates and recovers its entries
up to signs of coordinates from the binary crossing data.

Use the black checkerboard graph. Let \(B\) be its reduced
oriented incidence matrix, \(r\) its row count. The diagram
is connected so \(B\) has rank \(r\). Set
\[
  U=\{e:\text{the oriented smoothing joins the black sectors}\},
                     \qquad V=E(G)\setminus U .
\]
Use the submatrices \(B_U,B_V\) and put \(r_U=\operatorname{rank} B_U\).
At \(A=e^{\pi i/4}\), the weight for joining black divided by
the other weight is \(i\epsilon_e\), with \(\epsilon_e=\pm1\).
Write \(D_U,D_V\) for the diagonal sign matrices.

Set \(z_e=2k_e\) and \(Z=\operatorname{diag}(z)\). Up to
a common phase the bracket at this point is
\[
 \det M(z),\qquad
 M(z)=\begin{pmatrix} B_U D_U B_U^t&B_V\\ B_V^t&-D_V\end{pmatrix}
              +W Z W^t,\qquad
          W=\begin{pmatrix}B_U&0\\0&I_V\end{pmatrix}.             \tag{1}
\]
Indeed in local coordinates where the marked twist is on
two opposite orientations the crossing has bracket
\(\alpha I+\beta E\), where \(E\) is the oriented smoothing.
Since the loop value is zero, inserting \(I+i z_e E\)
replaces \(\beta\) by \(\beta+i z_e\alpha\). For \(e\in U\)
this changes the signed edge weight to \(\epsilon_e+z_e\).
For \(e\in V\) there is an outside factor \(1-\epsilon_e z_e\)
and a new weight \(-1/(z_e-\epsilon_e)\). Now use
[the marked determinant argument](jones-marked-determinants.md#proof-by-the-signed-checkerboard-graph).
The outside factors differ from the determinant of the lower
block by a fixed sign only. This proves (1).

At a determinant-one point \(z_0\) put \(M=M(z_0)\) and
\[
                              L=W^t M^{-1}W .
\]
Then \(L\) is integral symmetric and
\[
           \frac{\det M(z_0+2k)}{\det M}
                       =\det(I+2\operatorname{diag}(k)L).         \tag{2}
\]
All diagonal entries of \(L\) are even. In fact the linear
coefficient in each \(z_e\) is the signed bracket after
replacing the crossing by the oriented smoothing, up to a
unit phase. The previous twists at that site can be dropped
on this resolution since \(E^2=0\) at the specialization.
This resolution of a knot has two components, so has even
determinant. One direct parity check is to reduce the bracket
modulo \(1-e^{\pi i/4}\), sending \(A\) to 1 in characteristic
two. Crossing changes then do nothing, and a second circle
gives zero. Thus (2) is 1 modulo four. At determinant one
the signed ratio is **always \(+1\)**.

## Rank and active sets

The column space of \(W\) has dimension \(r_U+|V|\).
Its orthogonal complement consists of \((x,0)\) with
\(B_U^t x=0\). By (1),
\[
                 M(x,0)=(0,B_V^t x)\in\operatorname{im}W .
\]
Hence the restriction of \(M^{-1}\) to \(\operatorname{im}W\)
has radical exactly \(M\ker W^t\) of dimension \(r-r_U\).
It follows that
\[
               \operatorname{rank}L=2r_U+|V|-r=2g.               \tag{3}
\]
Indeed the oriented state circles bound the regular neighborhood
of the spanning subgraph with edges \(U\). That planar surface
has \(r+1-r_U\) components and Euler characteristic \(r+1-|U|\).
Thus \(s=r+1+|U|-2r_U\), proving (3).

More precisely the kernel in edge coordinates is
\[
             \ker B_U\ \oplus\ B_V^t(\ker B_U^t).
\]
It does not depend on the original crossing signs or on the
chosen determinant-one point. If \(S\) is any active set of
crossings, the dimension of its coordinate span modulo this
kernel is
\[
  d(S)=r(S\cap U)+|S\cap V|-r+r(E(G)\setminus(S\cap V)),          \tag{4}
\]
with \(r(A)=\operatorname{rank}B_A\). Indeed the kernel
supported on \(S\cap U\) has dimension
\(|S\cap U|-r(S\cap U)\). For the second summand the required
\(x\)'s annihilate all columns outside \(S\cap V\). Their map
by \(B_V^t\) is injective by full row rank of \(B\). Both
ranks can be computed by counting components.

## Lines, inertia and dimension

Consider an integral direction \(a\) through a determinant-one
point, \(A=\operatorname{diag}(a)\). Along it (2) is a polynomial
of degree at most \(2g\). If it is 1 at more than \(2g\)
parameters it is constant, equivalently \(AL\) is nilpotent.
When \(a\) has just one strict sign on its support \(S\),
we may take it positive. Its active block is similar to
\(\sqrt{A_S}L_{SS}\sqrt{A_S}\), a real symmetric matrix.
Thus constancy is equivalent to \(L_{SS}=0\). This last
argument works for **any marked pairs**, using (2) of
[the matrix note](jones-marked-determinants.md). For general
marks without the oriented choice one can use infinitely
many determinant-one parameters to get constancy even without
the sign argument modulo four.

In the crossing case pass to the quotient by \(\ker L\)
with its nondegenerate symmetric form, of inertia \((p,n)\)
and dimension \(p+n=2g\). Then \(L_{SS}=0\) implies the
images of the active coordinates span a totally isotropic
space. Consequently
\[
                        d(S)\le \min(p,n)\le g .
\]
In particular at least \(\max(p,n)\) sites are inactive. Full
support of one sign is impossible if \(g>0\). Also choose
any \(2g\) coordinate vectors forming a quotient basis.
On that set the principal matrix is nonsingular, so the top
term of (2) along a line supported exactly there is nonzero
for **every** choice of nonzero rates. For this assertion
the starting point is the specified determinant-one diagram.

For the mixed-sign and dimension statements, write
\(L=H^t J H\) for \(J=\operatorname{diag}(I_p,-I_n)\)
and \(H\) of full row rank \(2g\). Constancy of (2) along
the line implies
\[
                \det(J+t H A H^t)=\det J
                             \qquad\text{for all real }t
\]
by interchanging the two rectangular factors in the determinant.
Thus the inertia stays \((p,n)\) on the entire real line.
On a subspace where \(H A H^t\) is positive definite, the
pencil is positive definite for large positive \(t\) and
negative definite for large negative \(t\). Hence its dimension
is at most \(\min(p,n)\). The same holds for a negative
definite subspace. If \(a\) is positive except at \(b\)
coordinates, restrict to vectors orthogonal to the corresponding
\(b\) columns of \(H\). There \(H A H^t\) is positive definite
since \(H^t\) is injective. Therefore
\[
                         2g-b\le\min(p,n).
\]
Reversing signs gives the other bound on a full-support
mixed line.

Now take a rational affine solution space with an integral
point, of codimension \(b\). Choose \(c-b\) free coordinates
for its direction space and prescribe rate 1 at all of them.
Clearing denominators gives an integral line with at most
\(b\) nonpositive coordinates. Thus \(b\ge\max(p,n)\ge g\).
The [finite union of affine lattices](jones-twist-loci.md)
for Jones one gives the claimed counting bound by projecting
each lattice to its free coordinates. We use that structure
theorem **only for Jones one**. The determinant level set
alone need not have this structure.

For a concrete example take a two-strand closed braid of
exponent one with arbitrarily many cancelling pairs displayed.
It is an unknot of diagram genus \(g\) when the word has
\(2g+1\) letters. Thus the rank formula uses the surface of
the chosen diagram even when the knot has genus zero.

## Identifying the signature term

At the original diagram \(z_0=0\) with determinant one,
\[
                     |p-n|=|\sigma(K)|.
\]
To see this the subspace \(M\ker W^t\) is isotropic for
\(M^{-1}\), with orthogonal complement \(\operatorname{im}W\).
Passing to the quotient of that complement by the isotropic
space removes hyperbolic planes and keeps the signature.
Thus \(p-n\) is the signature of \(M^{-1}\), equivalently
that of \(M\). Splitting off the lower block of (1) gives
\[
  p-n=\operatorname{sign}(B\operatorname{diag}(\epsilon) B^t)
                                 -\sum_{e\in V}\epsilon_e .
\]
This is the [Gordon–Litherland signature formula, as in
Feller §2.1](https://arxiv.org/pdf/1508.00418#page=3)
up to a global sign. Use the checkerboard surface of the
**other** color, so the region variables are black. At a
crossing of two downward strands, with the smoothing straight
through, type II occurs when the black sectors are on the
two sides, exactly \(e\in V\). The crossing sign in the
Goeritz form changes under either switching the crossing or
interchanging colors, as does \(\epsilon_e\), so the same
global convention works at all crossings.
This identifies \(\max(p,n)=g+|\sigma(K)|/2\) at the base.
For the bound at a different point one can always use the
computed inertia there directly.

## Small checks

~~~sh
python3 -S scripts/jones-crossing-rank.py --self-test
python3 -S scripts/jones-crossing-rank.py 2 1 -1 1
~~~

The [script](../scripts/jones-crossing-rank.py) computes \(L\)
for a determinant-one closed braid by forming the checkerboard
graph of its annular projection. For speed one may use
\(P=B^t(B\operatorname{diag}(\epsilon)B^t)^{-1}B\). The
block inverse in (1) gives
\[
 L=\operatorname{diag}(I_U,D_V)\ P\ \operatorname{diag}(I_U,D_V)
                         -\operatorname{diag}(0_U,D_V).
\]
The three fixed examples have ranks \(4,6,8\), respectively.
They are two diagrams of the unknot and the torus knot
\(T(3,5)\). The script checks principal minors against actual
oriented smoothings of one, two or three crossings and several
larger sets, in both checkerboard conventions.

For the three-letter example the matrix is
\[
                         \begin{pmatrix}
                            0&1&-1\\1&-2&1\\-1&1&0
                         \end{pmatrix}.
\]
It has rank two. Either outside crossing alone has identically
constant determinant under these twists, but using both with
any nonzero rates gives a nonconstant determinant.
