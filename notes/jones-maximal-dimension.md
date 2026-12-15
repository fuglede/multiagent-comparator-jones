# Classification at the dimension bound for Jones twist families

Let \(D_0\) be **any oriented knot diagram** of \(c\) crossings
and diagram genus \(g\). Allow an independent antiparallel full
twist parameter at every crossing. Use signed lengths
\(m_i=\epsilon_i+2k_i\), where \(\epsilon_i\) is the original
writhe sign, so every vector of odd integers is allowed.
Write \(A\) for the zero-diagonal matrix with \(A_{ij}=1\)
if the two visits to \(i\) alternate with the two visits to
\(j\), and zero otherwise. Use **all** crossings, even those
with identical or zero rows.

An affine family means the odd integer points in a rational
affine subspace containing such a point. Its dimension is
the dimension of that subspace. The statements apply also
to identities on a full-rank sublattice of the family by
Laurent interpolation.

**Theorem (paper).** If the Jones polynomial is constant
on an affine family, its dimension is at most \(c-g\).
Equality is possible only for the polynomial one, and
**every knot in every equality family is the unknot**.
Here is the complete list of equality families, given
directly by \(A\).

1. Choose a nonzero row and take the entire set \(C\)
   of indices with that row. Delete the rows and columns
   in \(C\), requiring the binary rank to drop by two.
2. Repeat until the matrix is zero. Keep only complete
   sequences, which have exactly \(g\) steps.
3. For each of the \(g\) sets impose the equation
   \[
                         \sum_{i\in C}m_i=0.                    \tag{1}
   \]
   Leave all remaining sites free.

Each complete sequence gives a nonempty family. Different
orders may give the same equations. This is a characterization
by existence of a sequence, with no greedy choice assumption.
The unknot proof uses only cancellation of crossings with
equal rows and removal of isolated crossings.

This classifies the sharp case of the
[genus bound](jones-crossing-rank.md) by three evaluations of
the Jones polynomial. The second derivative at \(1\) places
the **actual lengths** in the direction space at equality.
The evaluation at \(\mathrm i\) forces the disjoint groups
of (1). The determinant at \(-1\) orders those groups for
geometric cancellation.

For families moving a spanning set of labels, the
[codimension gap](jones-near-dimension.md) lowers the bound
to \(c-g-3\) in positive genus. There are at least \(g+3\)
independent rational equations among the moving totals alone.

### Consequences

* A constant family containing a nontrivial knot has
  codimension at least \(g+1\), even for a nontrivial knot
  with Jones polynomial one. A family through any point
  with no zero signed total on a nonzero row has the same
  bound for \(g>0\).
* Work instead with the \(n\) distinct nonzero row totals
  in their prescribed parity classes. The bound is \(n-g\),
  with the same classification, since the total map has
  kernel of dimension \(c-n\) and a whole original row
  class stays together until deleted.
* For a fixed diagram, the number of tuples \(|k_i|\le B\)
  with the same prescribed Jones polynomial and a nontrivial
  knot is \(O_{D_0,V}((1+B)^{c-g-1})\) when \(g>0\).
  Indeed [Laurent interpolation](jones-twist-loci.md#solving-the-equation)
  gives a finite union of affine families for any target.
  The equality families contribute none, and projection
  onto independent coordinates bounds the rest.

For sharpness take \(g\) copies of the three-strand closure
of \(\sigma_1\sigma_2\sigma_1^{-1}\sigma_2\) in connected sum.
Each interlacement block is a four-cycle. Delete either pair
of opposite vertices in each block. This gives dimension
\(3g\) on \(4g\) sites. In contrast, the three-crossing
two-strand trefoil projection gives a triangle. It has no
permitted deletion, even though changing a crossing can give
the unknot.

## The quadratic coefficient at one

Let \(H,\lambda_i,J,\Omega\) be the space of binary cycles,
its crossing coordinates, intersection form and modified
form from the [Seifert formula](jones-seifert-flow.md#the-space-and-the-two-forms).
Thus \(J\) is nondegenerate alternating in dimension \(2g\),
\(\Omega=J+\sum_i\lambda_i\lambda_i^t\) and
\[
             A_{ij}=\lambda_i^t J^{-1}\lambda_j
                         \quad\text{over }\mathbb F_2 .
\]
In particular \(\operatorname{rank}_2 A=2g\).
In the Jones expression use \(X=-t\), \(D=2-X-X^{-1}\)
and crossing variables \(x_i=X^{m_i}\).

There is a constant \(b\) depending only on the projection
such that for **all** odd lengths
\[
     [z^2] V_m(e^z)= b-\tfrac34\sum_{i<j} A_{ij}m_i m_j.         \tag{2}
\]
To see this first hold \(D=4\). Replacing it by
\(4+z^2+O(z^4)\) alters the coefficient only by a constant
since \(x_i(0)=-1\) at every site. At \(D=4\) the formula is
\[
  4^{-g}\sum_{v,w\in H}(-1)^{J(v,w)}
        \exp\left(z\sum_i m_i b_i(v,w)\right),\qquad
  b_i(v,w)=\lambda_i(v)\lor\lambda_i(w) .
\]
Indeed on the kernel of any omitted coordinates the sum
of \((-1)^{\Omega(v,w)}\) gives the needed power of four
by character orthogonality. Collecting all states forces
inclusion just where \(b_i=1\). Their signs change
\(\Omega\) to \(J\), using \(x\lor y=x+y+xy\) modulo two
and \(\sum_i\lambda_i=0\).

With this signed measure the mean of \(b_i\) is zero.
In fact the total mass on both vectors in a subspace \(K\)
is \(2^{\dim K+\dim\operatorname{rad}(J|_K)-2g}\).
For the kernel of one coordinate this is one, including
the case of a zero coordinate. For the common kernel of
two coordinates it is one if the coordinates pair to zero
and \(1/4\) if they pair to one, by taking the orthogonal
complement. Thus the mean of \(b_i b_j\) is
\(-3 A_{ij}/4\), proving (2).

Write the affine space as \(m+W\), with direction \(W\)
over \(\mathbb Q\). Polynomial constancy on its odd integer
points forces constancy of (2) on the rational space.
Consequently
\[
           W^t A W=0,\qquad m^t A W=0                            \tag{3}
\]
over \(\mathbb Q\), by restriction to lines and polarization.
If \(d=\dim W\) and \(r=\operatorname{rank}_{\mathbb Q}A\), then
\[
           d-c+r\le\dim AW\le c-d,\qquad r\ge2g .
\]
This gives \(d\le c-g\). At equality \(r=2g\),
\(AW=W^\perp\) for the ordinary coordinate pairing, and
\[
                                m\in W.                         \tag{4}
\]
Thus offsets other than zero cannot occur in signed lengths.
We assume equality for the rest of the necessity proof.

## A sign for a single twist at the fourth root

The following calculation works on every classical diagram.
At \(t=\mathrm i\), \(D=2\). The [checkerboard decomposition](jones-checkerboard-lift.md#why-a-signing-exists)
splits \(H=H_1\oplus H_2\) so each coordinate \(\lambda_i\)
uses only one summand and
\(\Omega\) has off-diagonal blocks \(R,R^t\) and diagonal
blocks zero. The rectangular matrix \(R\) need not have
full rank. Write \(q_0(v)=v_1^t Rv_2\).

Every common kernel of omitted coordinates splits as
\(K_1\oplus K_2\). Summing \((-1)^{q_0}\) on this kernel
gives \(2^{\dim K_1+\dim K_2-\operatorname{rank}(R|_{K_1,K_2})}\),
precisely its required state weight. As above, summing over
the states now gives
\[
       2^g V_m(\mathrm i)=\sum_{v\in H}(-1)^{q_m(v)},\qquad
       q_m(v)=q_0(v)+\tfrac12\sum_i m_i\lambda_i(v)\pmod2.       \tag{5}
\]
Use the integer lifts zero and one in the last sum. That
sum is even by the even length of every binary cycle.
The polar form of \(q_m\) is \(J\). Indeed the polar form
of the half-sum is \(\sum_i\lambda_i\lambda_i^t\) by the
integer formula for binary addition. Squaring the Gauss sum
and grouping pairs by their difference gives \(2^{2g}\)
by nondegeneracy. In particular \(V_m(\mathrm i)=\pm1\).

Write \(e_i\) for the coordinate vectors in the length space.
Changing \(m\) by \(2e_i\) adds the linear functional
\(\lambda_i\) to \(q_m\). Translating by \(J^{-1}\lambda_i\)
in (5) gives the sign
\[
  s_i(m)=\frac{V_{m+2e_i}(\mathrm i)}{V_m(\mathrm i)}
         =(-1)^{q_m(J^{-1}\lambda_i)},\qquad
  s_i(m+2x)=s_i(m)(-1)^{(Ax)_i} .                               \tag{6}
\]
The last formula holds for all integer \(x\).

For every integer direction \(a\in W\), insert formal
variables \(x_i=X^{m_i}y^{a_i}\) in the Seifert expression.
The result must be independent of \(y\). It is Laurent in
\(y\) over the rational function field in \(X\) and constant
at every \(y=X^{2k}\) for integral \(k\). Differentiating
at \(y=1\) and specializing to \(t=\mathrm i\) gives
\[
                    \sum_i a_i(1-s_i(m))=0 .                   \tag{7}
\]
Indeed each crossing variable occurs at most linearly, and
the single twist multiplies it by \(-1\), so half the
difference between the old and new values is the part
using that variable. This argument also proves the initial
assertion about finite-index sublattices by interpolation
in each lattice direction.

## From signs to disjoint groups

Let \(L\) be the reduction modulo two of \(W\cap\mathbb Z^c\).
Then \(\dim L=c-g\), since the integer lattice is saturated.
For example a basis extends to an integer basis of the ambient
lattice by Smith form. Define
\[
              \phi_i:L\to\mathbb F_2,\qquad \phi_i(x)=(Ax)_i .
\]
The span of the \(\phi_i\)'s has dimension at least \(g\)
since \(\dim\ker_{\mathbb F_2} A=c-2g\).

Apply (7) at the translated lengths \(m+2x\), using all
residues \(x\in L\). Equation (6) gives
\[
       \sum_i a_i=\sum_i s_i(m)a_i(-1)^{\phi_i(x)}
                                    \qquad(x\in L).              \tag{8}
\]
For each distinct nonzero \(\phi\), character orthogonality
gives
\[
              \sum_{i:\phi_i=\phi}s_i(m)a_i=0
                                      \qquad(a\in W).
\]
These are independent rational equations since their
supports are disjoint. There can therefore be at most \(g\)
distinct nonzero \(\phi\)'s, and by the span bound there
are exactly \(g\). The equations already define \(W\).
Taking a vector in \(W\) supported on two sites of one
group and using the constant term of (8) shows their
signs \(s_i(m)\) agree. Explicitly one may take
\(a_i=s_i(m),\,a_j=-s_j(m)\), forcing \(a_i+a_j=0\).
Hence \(W\) is defined by the ordinary zero sums (1)
on the \(g\) disjoint groups. Sites with \(\phi_i=0\)
form a free set \(F\). By (4) the lengths satisfy those
same zero sums. In particular every group has even size.

## Ordering the cancellations

A direction supported exactly on \(S\) with \(A_{SS}\)
nonsingular modulo two is impossible. Here is the
[determinant argument](jones-checkerboard-lift.md) in the
generality needed for an arbitrary target. The integral
lift \(M\) at the base point reduces to \(J\) modulo two,
so has odd determinant. With \(C\) the matrix of lifted
columns indexed by \(S\), twisting changes it to
\(M+2k C\operatorname{diag}(a_i) C^t\). In the ratio
of determinants the coefficient of \(k^{|S|}\) is
\[
             2^{|S|}\left(\prod_{i\in S}a_i\right)
                                \det(C^t M^{-1} C) .
\]
The last matrix reduces modulo two to \(A_{SS}\) since
the denominators are odd. This would give a nonconstant
determinant for \(S\ne\varnothing\).

We now use (3) over the rationals.

* The free set is independent since the \(e_i\) there
  belong to \(W\). Each group is independent by testing
  \(e_i-e_j\) with \(i,j\) in that group against itself.
* From any free site the adjacencies to a group are
  constant by testing \(e_i-e_j\) against the free direction.
* In the rectangle between two groups every alternating
  two-by-two sum is zero by pairing differences. Consequently
  the rows are all identical or the columns are all identical.
  Indeed two distinct rows differ by a nonzero constant,
  so one is all ones, the other all zeros and every row is
  constant.

Draw an arrow from group \(C\) to group \(C'\) when two
members of \(C\) differ on \(C'\). The difference then
holds across the whole of \(C'\), and the reverse arrow
is impossible. Suppose there is a directed cycle and
choose a shortest one. There is no arrow between
nonconsecutive groups of the cycle since either direction
would shorten it.

Choose two sites \(p_j,q_j\) from each cycle group \(j\)
distinguished by the next group. Over the binary field,
in the principal matrix on these \(2k\) sites take the
basis of \(k\) differences \(e_{p_j}+e_{q_j}\) followed by
the \(k\) representatives \(e_{p_j}\). The matrix becomes
\[
                           \begin{pmatrix}0&P\\P^t&*\end{pmatrix},
\]
with \(P\) the cyclic permutation matrix. Indeed a difference
pairs only with the next representative and is constant
on the selected pair of that group. Thus this principal
matrix is nonsingular. But the sum of the **integer**
differences \(e_{p_j}-e_{q_j}\) is a direction supported
exactly on those sites, contradicting the determinant test.

There is therefore a group with no outgoing arrow.
Its sites have identical rows. Delete the group and iterate
on the remaining groups in the same manner.
Each deletion drops the binary rank by at most two,
since a class of equal rows can be reduced to just one
representative without changing rank. The final matrix is
zero on the free set. Since the initial rank is \(2g\)
and there are \(g\) deletions, each drop is exactly two.
In particular at the time of each deletion the common row
is nonzero and the **whole** class is removed. Keeping
even one other site with that same row would preserve rank.
This proves necessity.

## Realization and knot type

Conversely, take a complete deletion sequence. Each class
has even size. Indeed the original rows sum to zero over
the binary field by the even-cycle relation, and this
property persists on deleting an even class of identical
rows. If the class chosen next had odd size, its common
row would be the sum of the remaining rows. Their span
would still be the entire row space, which is impossible
for a rank drop. To see the last step, write a symmetric
matrix as the matrix of a bilinear form on the coordinate
space modulo its radical. Spanning rows mean that the
corresponding coordinate images still span this quotient,
so restriction to them preserves rank.

Thus (1) can be met by odd integers, and its disjoint
supports give dimension \(c-g\). On replacing a crossing
by the specified odd twist string, the two passages
through the string read its crossings in opposite orders.
Its members do not interlace each other and have identical
rows on the other strings. This preserves all row equalities
on the sites still present. At each step (1) therefore gives
equally many crossings of each sign on one row.
Apply [geometric erasure](jones-seifert-flow.md#simplifying-the-actual-knot)
in opposite pairs, erasing isolated crossings individually
if needed. Each move deletes those names from the word
and preserves the knot. The free sites are now all isolated
and can be erased. This gives an unknot for every point,
completing the proof.

## Checking a prescribed family

The [checker](../scripts/jones-maximal-dimension.py) can check
a deletion order, list the possible next steps for a prefix,
or decide whether the polynomial varies on a given affine
family of dimension **at least** \(c-g\). It does not enumerate
candidate families. For this last test take the rational span
\(W\) of the proposed twist directions. If constancy is possible
the images of \(e_i\) in the quotient by \(W\) are the same
nonzero vector within each group, independent across groups
and zero on the free sites. Conversely, if there are exactly
\(g\) distinct nonzero images in quotient dimension \(g\),
they form a basis, so grouping the equal images recovers the
zero-sum equations on directions.

Check the equations at the base lengths and then try deleting
the prescribed groups. **For a fixed partition**, any group
currently eligible can be taken first. If a valid order exists,
move that group to the front. Other required row equalities
survive restriction, and the final remaining graph is unchanged.
The total rank drop again forces every step to drop rank by two
and delete a full class. Hence a failure with this partition
proves nonconstancy. With no partition prescribed, a prefix
without a completion need not rule out other first choices.

~~~sh
python3 -S scripts/jones-maximal-dimension.py --self-test
python3 -S scripts/jones-maximal-dimension.py --order 2,1 5 1 2 1 -3 -2 4 -3 4
python3 -S scripts/jones-maximal-dimension.py --directions '[[2,0,-2,1],[1,1,-1,0],[0,0,0,3]]' 3 1 2 -1 2
~~~

Sites are numbered from one. The five-strand example has
\(c=8,\ g=2\). The two equations are
\(m_2+m_5=m_1+m_3+m_4+m_7=0\). The second group becomes a
single row class after the first deletion. Sites 6 and 8
are free. The tests compare the quadratic coefficient and
sign changes to Jones evaluations on small diagrams, check
the family with these two equations, and distinguish shifts
and extra directions that break constancy.

[Lean](../Proofs/JonesMaximalDimension.lean) proves linear
independence of the characters used in (8) by successive
translations. It also checks the dimension arithmetic,
rectangle condition and equality of all rank drops.
The state evaluations, group classification and geometric
argument are paper proofs.
