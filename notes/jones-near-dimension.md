# Spanning families one dimension below the Jones bound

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
on a spanning affine family of dimension at least \(c-g-1\).
Then all the following hold.

1. The dimension is exactly \(c-g-1\), and **every distinct
   nonzero label moves**.
2. On the \(n\) distinct nonzero label totals the projected
   dimension is \(n-g-1\). Take the saturated lattice of
   integral full twist directions in this projection and
   reduce it modulo two to obtain \(L\). The binary sums
   \(\sum_i x_i\lambda_i\) for \(x\in L\) span **exactly
   \(g-1\) dimensions**. In particular every binary dependence
   among the labels occurs as the odd entries of a direction.
3. The full interlacement matrix on the \(c\) crossings
   is **nilpotent over the binary field**. The state opposite
   to the oriented smoothing has just one circle.
4. **\(g\ge5\)**. In the two parts given by the checkerboard
   tree at least one must fail the all-terminal reliability
   test, even though each has rank just \(g\).

Thus spanning families require codimension at least \(g+2\)
if the full interlacement matrix is not nilpotent modulo two
or the genus is at most four. The proof does not assume
that the target polynomial is one. It leaves open smaller
families and the case in which the moving labels do not span.

## Directions and sign classes

Use the [maximum dimension proof](jones-maximal-dimension.md)
and its notation for the binary space \(H\), the nondegenerate
alternating form \(J\), the quadratic refinement \(q_m\)
and the coordinate labels. First project onto just the
\(p\) moving totals, and denote the rational direction space
there by \(W\), of codimension \(b\le g+1\).
Indeed projection discards at most \(c-p\) dimensions.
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

It follows that \(b=g+1\). The dimension before projection
is at most \(c-n+(p-b)\), since the inactive totals are
fixed as well. This forces \(p=n\) and proves assertion 1
and the dimension in assertion 2. There remain two
possibilities for \(k\), namely \(g\) and \(g-1\).

## A product on each coset at the fourth root

Suppose \(k=g\). Then \(D=D^\perp\) for \(J\), and \(h=g\).
Write \(\phi_1,\ldots,\phi_g\) for the distinct nonzero
restrictions, which form a basis, and \(C_j\) for the
labels with restriction \(\phi_j\). Write \(C_0\) for
those restricting to zero. For an integer vector \(z\)
on the labels use \([z]\) for its restriction as a linear
functional to \(W\cap\mathbb Z^n\). Define the exponent
\[
               w(v)=[(\lambda_i(v))_{i=1}^n],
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
Each coordinate read as one at \(v\) contributes its
variable exactly once in the binary sum at \(D_{\rm loop}=2\).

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
\(k=g-1\). The kernel of the map \(x\mapsto\sum x_i\lambda_i\)
on \(L\) now has dimension \(n-2g\). This is the entire
space of dependencies, finishing assertion 2.

## A nilpotence condition on the original diagram

The original direction space on the \(c\) sites has
dimension \(c-g-1\) and its projection has dimension
\(n-g-1\). It is therefore the whole inverse image of
\(W\). The vector of the original label multiplicities
modulo two is a dependence, since every binary cycle has
even length. By assertion 2 it lifts to an integral direction
on totals. Distribute each rate over the corresponding
original crossings with **every rate odd**, possible by
parity, and use odd rates on any zero labels as well.

Let \(A_0\) be the interlacement matrix on all \(c\)
crossings. For the [integral determinant lift](jones-checkerboard-lift.md)
\(M\) and site columns \(C\), constancy along this
direction \(a\) implies
\[
        \det(I+z\, C^t M^{-1} C\operatorname{diag}(a))=1
\]
as a polynomial, by evaluating at every \(z=2s\).
The denominators are odd, so reducing the polynomial
modulo two gives \(\det(I+z A_0)=1\). Thus \(A_0\)
is nilpotent. In particular \(I+A_0\) is invertible.
Equivalently \(\Omega=J+\sum\lambda_i\lambda_i^t\) is
nonsingular, counting all occurrences now, by interchanging
the factors in the determinant. This gives one opposite
smoothing circle by the [boundary formula](jones-seifert-flow.md#the-space-and-the-two-forms).

Finally take a direction moving every label, avoiding
finitely many proper hyperplanes. By the
[reliability theorem](jones-reliability.md#the-graph-of-active-labels)
its spanning-set sum must vanish. With one opposite circle
the [tree description](jones-common-divisor.md#the-tree-and-its-paths)
splits the labels into two complementary spaces of rank
\(g\) each. Spanning is independent on the two parts, so
the reliability sum factors. One part must have zero
reliability, impossible for rank at most four by
[nonvanishing through rank four](jones-reliability.md#nonvanishing-through-rank-four).
This proves assertion 4. In fact for diagrams with just
one opposite circle the same factorization excludes
**any** spanning constant line through genus four, using
the two restricted parts of the moving set.

## Checks and scope

The [checker](../scripts/jones-near-dimension.py) computes
binary nilpotence by repeated squaring and the number of
opposite circles by \(1+\operatorname{nullity}(I+A_0)\).
This is the nullity formula above by the isomorphism of
kernels of \(I+UV\) and \(I+VU\) under multiplication by
\(V\) and \(U\). To find direct factors of the label
configuration, take basis coordinates and join indices
occurring together in the support of a label. The resulting
coordinate blocks are independent. If each has size at
most four, every spanning subset splits into spanning
factors of rank at most four, so the script excludes
spanning families in every dimension.

With a proposed list of integer directions, the checker
projects to the totals and computes \(k,h\). It performs
rational elimination with odd denominators, dividing a
residual row by powers of two before taking an odd pivot.
Clearing the remaining odd denominators gives integral
vectors with independent reductions modulo two. Their
number is the rational rank, so they span the required
saturated reduction. The test only reports nonconstancy
when a necessary condition fails. In particular it uses
only the block size part of the reliability argument.
The full [braid obstruction](jones-reliability.md) already
excludes all spanning families on usual braid projections.

~~~sh
python3 -S scripts/jones-near-dimension.py --self-test
python3 -S scripts/jones-near-dimension.py --directions '[[2,2,0,0]]' 3 1 2 -1 2
python3 -S scripts/jones-near-dimension.py 3 1 2 1 2 1 2 1 2 1 2 1 2 1 2
~~~

The last diagram has one opposite circle but the original
matrix is not nilpotent. Tests compare the circle count
with \(\Omega\), include directions whose reduction before
saturation loses rank, and check small variations against
Jones polynomials.

[Lean](../Proofs/JonesNearDimension.lean) checks the dimension
arithmetic and equality in the constant term estimate. It
also verifies the expansion and zero-factor test for (2)
after integer evaluation. Equivalently for that test one
can specialize the variables to powers of two with generic
integer exponents separating the finitely many distinct
monomials and clear denominators in each factor.
The coset and cycle arguments, rank computations and
applications to knots are paper proofs.
