# A codimension gap for spanning Jones twist families

Take a diagram of positive diagram genus \(g\) with \(c\)
crossings. Use independent antiparallel twist counts at
the crossings. For each distinct nonzero crossing label
\(\lambda_i\) take the sum of the signed lengths on its
sites. A label moves if that sum varies on the family.
Call a family **spanning** if the moving labels span all
\(2g\) binary dimensions. This is the case in which a
Jones-one identity would give a
[counterexample to unknot detection](jones-parallel-circles.md).

**Theorem (paper).** Suppose a fixed Jones polynomial occurs
on a spanning affine family. Then **among the moving
totals alone** there are at least \(g+3\) independent
rational affine equations. In particular, if \(p\) distinct
labels move, the projected dimension is at most \(p-g-3\)
and the dimension in all crossing coordinates is at most
\(c-g-3\).

The [sharp dimension bound](jones-maximal-dimension.md) for
arbitrary families is \(c-g\). The extra gap for spanning
families comes from two arguments. At the fourth root of
unity the [paired terms of a Gauss sum](jones-maximal-parity.md)
give the bound at maximal binary rank. At the determinant
evaluation the [cycle hyperplane test](jones-cycle-hyperplane.md)
handles all smaller ranks. The proof does not assume
that the target polynomial is one. Smaller spanning families
remain a possible route to a counterexample.

There is also a [genus-four corollary](#the-opposite-smoothing)
for diagrams in which the state opposite to the oriented
smoothing has just one circle.

## Directions and sign classes

Use the [maximum dimension proof](jones-maximal-dimension.md)
and its notation for the binary space \(H\), the nondegenerate
alternating form \(J\), the quadratic refinement \(q_m\)
and the coordinate labels. First project onto just the
\(p\) moving totals, and denote the rational direction space
there by \(W\), of codimension \(b\).

Use changes \(2a_i\) in signed totals for a full twist
direction \(a\). As in that proof we can saturate the
direction lattice by Laurent interpolation.

On the moving labels let \(A_{ij}=\lambda_i^t J^{-1}\lambda_j\),
using values zero and one also as rational numbers. The
binary rank is \(2g\) by spanning, and the rows are distinct
and nonzero. The second derivative at one gives \(W^t A W=0\)
over the rationals, even with inactive sites. Equivalently
lift directions to one representative of each moving label
in (2) of the maximum dimension proof. In particular \(b\ge g\).

**No partition into zero sums.** Here \(W\) cannot be defined
by ordinary zero sums on disjoint groups with other sites
free. Indeed, the [ordering argument](jones-maximal-dimension.md#ordering-the-cancellations)
uses only \(W^t A W=0\) and constancy of the determinant
on directions. It still applies to the moving matrix:
a direction supported on a nonsingular principal submatrix
is impossible by the same lifted determinant coefficient.
There must be a group with no outgoing arrow. All its
rows agree on the moving sites, impossible by distinctness
since no group can be a singleton among the moving labels.
There is at least one group since \(b\ge g>0\).

Reduce \(W\cap\mathbb Z^p\) modulo two to \(L\), of
dimension \(p-b\). Write
\[
  D=\left\{J^{-1}\sum_{i=1}^p x_i\lambda_i:x\in L\right\}
             \subseteq H,\qquad k=\dim D .
\]
This is an isotropic space by reducing \(W^t A W=0\)
on integral directions. Thus \(2g-b\le k\le g\).
Let \(h\) count distinct nonzero restrictions \(\lambda_i|_D\).
These span \(D^*\), and the [character argument](jones-maximal-dimension.md#from-signs-to-disjoint-groups)
gives \(k\le h\le b\). In fact \(h<b\), since equality
would give precisely the forbidden zero-sum description
of \(W\). The argument uses (6) and (7) there only in the
moving coordinates and allows any fixed inactive totals.

The [nonvanishing argument for the cycle space](jones-cycle-directions.md#application-to-jones-families)
gives the strict inequality \(2g-b<k\), using the reliability
identity at the determinant evaluation. Indeed if \(k=2g-b\)
then the directions in \(L\) include every binary dependence
among the moving labels. Their coordinates on the complement
of any label basis are then independent. This contradicts
the required vanishing of the reliability expression.
Putting the bounds together gives
\[
                        2g-b<k\le h<b,\qquad k\le g .
\]
Thus \(b\ge g+1\). First we give a shorter argument for
\(b\ge g+2\), using a product when \(k=h=g\). Then we
combine the two extensions to prove the stated bound.

## A product on each coset at the fourth root

Suppose \(b=g+1\), so \(D=D^\perp\) for \(J\)
and \(h=k=g\).

Write \(\phi_1,\ldots,\phi_g\) for the distinct nonzero
restrictions, which form a basis, and \(C_j\) for the
labels with restriction \(\phi_j\). Write \(C_0\) for
those restricting to zero. For an integer vector \(z\)
on the labels use \([z]\) for its restriction as a linear
functional to \(W\cap\mathbb Z^p\). Define the exponent
\[
               w(v)=[(\lambda_i(v))_{i=1}^p],
\]
where the bits are lifted to the integers. With monomials
\(Y^w\) in a basis of the direction lattice, (5) of the
maximum dimension proof gives
\[
             \sum_{v\in H}(-1)^{q_m(v)}Y^{w(v)}
                           =2^g V_m(\mathrm i)=\pm 2^g .       \tag{1}
\]
Indeed insert one formal variable per direction in the
crossing state formula, at one representative per label.
Interpolation gives constancy in all these variables.
Each moving coordinate read as one at \(v\) contributes its
variable exactly once in the binary sum at \(D_{\rm loop}=2\).
Use the base lengths on all labels in \(q_m\), including
the ones that stay fixed.

If \(w(v)=w(v')\), reduction modulo two of the equality
on every integral direction shows that \(v+v'\) is orthogonal
to \(D\). Thus equal exponents occur **only inside a
single coset of \(D\)**. In particular at most \(2^g\)
vectors can contribute to the constant term. Equality
of its absolute value with \(2^g\) in (1) forces
\[
                   w(d)=0,\qquad q_m(d)=0\qquad (d\in D).
\]
Here the sign at zero is positive. Taking \(d\) dual
to \(\phi_j\) gives the ordinary zero sum on \(C_j\)
for every direction. Each \(C_j\) has at least two labels.
Moreover **no nonempty proper subset of any \(C_j\) has
zero sum on all directions**. Otherwise split that group
into two, giving \(g+1=b\) disjoint zero sums defining
\(W\), which was excluded above.

Choose vectors \(u_i\in H\) with \(J(u_i,d)=\phi_i(d)\)
for \(d\in D\). These give a complementary space to \(D\).
For \(T\subseteq\{1,\ldots,g\}\) put \(u_T=\sum_{i\in T}u_i\).
Write \(r_j(T)\) for the restriction to the direction
lattice of the indicator of
\(\{\lambda\in C_j:\lambda(u_T)=1\}\), also for \(j=0\).
The contribution of \(u_T+D\) to (1) is
\[
 (-1)^{q_m(u_T)}Y^{r_0(T)}
       \prod_{j=1}^g\left(Y^{r_j(T)}
                  +(-1)^{[j\in T]}Y^{-r_j(T)}\right).          \tag{2}
\]
Indeed adding \(d\) flips all bits within each group
where \(\phi_j(d)=1\), negating the restricted exponent
by the group zero sum. These choices are independent and
the sign change is \((-1)^{J(u_T,d)}\).

Each nonempty \(T\) gives zero in (2), since different
cosets cannot cancel. Over the Laurent domain this means
some \(j\in T\) has \(r_j(T)=0\). By the proper-subset
condition, the labels in \(C_j\) must then agree on \(u_T\).

Draw an arrow \(j\to i\) if the labels in \(C_j\) do
not all agree on \(u_i\), allowing loops. Each vertex
has an outgoing arrow, since its labels agree on \(D\)
but are distinct. Take the vertices \(T\) of a shortest
directed cycle. For each of its vertices the only outgoing
arrow within \(T\) is the cycle arrow, since any other
would shorten the cycle. This includes cycles of length
one and two. Thus at each \(j\in T\) the labels of
\(C_j\) disagree on \(u_T\), a contradiction. This proves
\(b\ge g+2\).

## The third equation beyond the genus bound

The [cycle hyperplane theorem](jones-cycle-hyperplane.md)
strengthens \(2g-b<k\) to \(2g+2\le b+k\). Indeed the
cycle space has dimension \(p-2g\) and its intersection
with \(L\) has dimension \(p-b-k\). Missing at most one
dimension would give nonzero reliability.

If \(k<g\), this already gives \(b\ge g+3\). If \(k=g\),
the [paired character argument](jones-maximal-parity.md)
gives \(b\ge h+3\ge g+3\) even if the characters have
dependencies. This proves the theorem. The bound in all
crossing coordinates follows since the kernel of projection
onto the moving totals has dimension \(c-p\).

## The opposite smoothing

For any integer direction \(a\) preserving the Jones polynomial,
the determinant lift gives a separate check on the full
interlacement matrix \(A_0\) on the \(c\) crossings.
With \(M\) the [integral determinant lift](jones-checkerboard-lift.md)
and \(C\) its site columns, we have
\[
        \det(I+z\, C^t M^{-1} C\operatorname{diag}(a))=1
\]
as a polynomial by evaluating at every \(z=2s\). The
denominators are odd, so \(A_0\operatorname{diag}(a)\)
is nilpotent modulo two. In particular if all rates are
odd, \(I+A_0\) must be invertible. This is equivalent to
nonsingularity of \(\Omega=J+\sum\lambda_i\lambda_i^t\),
counting all occurrences, by interchanging the factors
in the determinant. This gives one opposite smoothing
circle by the [boundary formula](jones-seifert-flow.md#the-space-and-the-two-forms).

It suffices that the saturated directions on all distinct
nonzero labels, with zeros on the fixed labels, include the
vector of label multiplicities modulo two. Lift a direction
with these parities to one odd rate per occurrence. Put one
on all but the last site of each label and assign the remainder
to that site. Give every zero label rate one. Constancy survives
this lift because the polynomial depends only on the totals
for nonzero labels.

For **any diagram with one opposite circle**, the
[tree description](jones-common-divisor.md#the-tree-and-its-paths)
splits the labels into two complementary spaces of rank
\(g\) each. Spanning is independent on the two parts, so
the [reliability sum](jones-reliability.md#the-graph-of-active-labels)
for a spanning direction factors. One part must have zero
reliability, impossible for rank at most four by
[nonvanishing through rank four](jones-reliability.md#nonvanishing-through-rank-four).
This excludes every spanning constant line through genus
four in that setting.

## Checks and scope

The [checker](../scripts/jones-near-dimension.py) computes
binary nilpotence by repeated squaring and the number of
opposite circles by \(1+\operatorname{nullity}(I+A_0)\).
This is the nullity formula above by the isomorphism of
kernels of \(I+UV\) and \(I+VU\) under multiplication by
\(V\) and \(U\). To find direct factors of the label
configuration, compute a basis of the dependency space by
binary elimination. Join indices occurring together in a
basis word. Every dependency then splits into dependencies
on the resulting blocks, so their spans form a direct sum.
Spanning is tested separately in each block. Hence reliability
is the product of the block expressions, even if they share
parameters.

The script proves nonvanishing for any block of rank at
most four or cycle rank at most two. The latter is
[series-parallel](jones-reliability.md#series-and-parallel-operations).
Indeed repeatedly remove leaves, suppress degree-two vertices
and merge parallel edges. None of these increases cycle rank.
A remaining simple connected graph of minimum degree three
would have at least four vertices and cycle rank at least
\(3v/2-v+1\ge3\). Both rank and cycle rank are nonincreasing
under restriction, so the two tests on all labels suffice
to exclude every spanning family if each block passes one.

With a proposed list of integer directions, the checker
projects to the totals and computes \(k,h\). It performs
rational elimination with odd denominators, dividing a
residual row by powers of two before taking an odd pivot.
Clearing the remaining odd denominators gives integral
vectors with independent reductions modulo two. Their
number is the rational rank, so they span the required
saturated reduction. In this case recompute the blocks on
the moving labels and saturate the projection to each block
separately. For local directions \(L'\) and cycle space \(C'\)
the number of missing cycle dimensions is
\(\dim(C'+L')-\dim L'\). The [cycle hyperplane test](jones-cycle-hyperplane.md)
applies when this is at most one. A product of nonzero
Laurent polynomials is nonzero. A test failure on one block
leaves this product argument inconclusive.

~~~sh
python3 -S scripts/jones-near-dimension.py --self-test
python3 -S scripts/jones-near-dimension.py --directions '[[2,2,0,0]]' 3 1 2 -1 2
python3 -S scripts/jones-near-dimension.py 3 1 2 1 2 1 2 1 2 1 2 1 2 1 2
~~~

The last diagram has one opposite circle but the original
matrix is not nilpotent. Tests compare the circle count
with \(\Omega\), include directions whose reduction before
saturation loses rank, and check small variations against
Jones polynomials. Two copies of a subdivided \(K_4\) share
parameters in the last graph test. They miss four cycle
dimensions together but just one on each projection.

[Lean](../Proofs/JonesNearDimension.lean) checks the dimension
arithmetic and equality in the constant term estimate. It
also verifies the expansion and zero-factor test for (2)
after integer evaluation. Equivalently for that test one
can specialize the variables to powers of two with generic
integer exponents separating the finitely many distinct
monomials and clear denominators in each factor.
The coset and cycle arguments, rank computations and
applications to knots are paper proofs.
