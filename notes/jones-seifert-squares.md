# Sharp determinant bounds for symmetrized Seifert matrices

The [sum of squares argument](jones-independent-squares.md)
also applies to Seifert matrices without any hypothesis on
crossing labels. The following bounds use **only interactions
within each sign**. Entries between signs are unrestricted.

Let \(S\) be a Seifert matrix for a connected genus \(g>0\)
Seifert surface of a knot \(K\). Put \(M=S+S^t\) and assume
all its diagonal entries are nonzero. Assume that for each
index \(i\) we have
\[
 |M_{ii}|\ \ge\!
 \sum_{\substack{j\ne i\\M_{ii}M_{jj}>0}} |M_{ij}| .           \tag{1}
\]
Join indices of the same sign when \(M_{ij}\ne0\).
A component is tight if equality holds at each of its
vertices. This condition and the bounds refer to the displayed
basis. The surface need not minimize genus.

**Theorem (paper).** If there is no tight component of size
two, then
\[
 \boxed{
 |V_K(-1)|\ge
 \begin{cases}
  3 & g=1,\\
  9 & g=6,\\
  2g-1 & \text{otherwise}.
 \end{cases}}                                                 \tag{2}
\]
Every bound is sharp. The component hypothesis holds, for
example, when the off-diagonal entries within each sign belong
to \(\{0,\pm1\}\). If there are no tight components at all,
the bound improves to \((p+1)(q+1)\), where \(p,q\) count the
positive and negative diagonal entries.

Even if some tight pairs occur, **determinant one requires
every component to be a tight pair**. We give an exact
criterion for determinant one in that case below. These are
obstructions to Jones one. A matrix with determinant of
absolute value one does not decide the Jones question.

## Counting by component

The [Seifert matrix formula](https://knotinfo.org/descriptions/determinant.html)
and the [Jones evaluation in Eisermann, Remark 5.2](https://arxiv.org/pdf/0802.2287#page=16)
give \(D=|V_K(-1)|=|\det M|\). This is odd, since \(M\)
reduces modulo two to the intersection form \(S-S^t\).
The diagonal entries are even.

Order by signs, giving
\[
       M=\begin{pmatrix}X&H\\H^t&-Y\end{pmatrix},\qquad
       X=A^t A,\qquad Y=B^t B .
\]
For \(X\) take \(|X_{ij}|\) copies of the row
\(e_i+\operatorname{sign}(X_{ij}) e_j\) for each nonzero
entry above the diagonal. Complete the diagonal with copies
of \(e_i\) using (1). These are the rows of \(A\). Do the
same for \(Y\) to obtain \(B\). Modulo two the kernel of
either factor consists of vectors constant on its tight
components and zero elsewhere.

Let \(s\) be the number of tight components in total and
\(n=2g=p+q\). By [the determinant expansion and minimum
size argument](jones-independent-squares.md#finding-and-counting-odd-determinants)
there are sets of rows \(I,J\) of \(A,B\), respectively,
with \(|I|=p-k,\ |J|=q-k,\ k\le s\), such that
\[
           \det\begin{pmatrix}H&A_I^t\\-B_J&0\end{pmatrix}
                      \quad\text{is odd}.                     \tag{3}
\]
Indeed \(D\) is the sum of squares of all these determinants
over \(0\le k\le\min(p,q)\) and the corresponding row sets.
The expansion and bound on the smallest \(k\) use only the
Gram factorizations and oddness. No bipartiteness or minor
bound is needed.

For each component \(C\), let \(m_C\) be its size and \(r_C\)
the number of selected rows supported on it. Put \(v=\sum r_C\).
The selected rows are independent modulo two in each factor,
giving
\[
 \begin{split}
   &v=n-2k,\qquad 0\le r_C\le m_C,\qquad
      \sum_C(m_C-r_C)=2k,\\
   &r_C\le m_C-1\quad\text{on tight components}.
 \end{split}                                                   \tag{4}
\]
Moreover
\[
                            D\ge\prod_C(r_C+1).                 \tag{5}
\]
In each component the sum of **all** its rows vanishes
modulo two by evenness of the diagonal. Starting from an
odd determinant, each selected row can therefore be replaced
by some unselected row of that component while keeping the
determinant odd. The \(r_C\) replacements give distinct
sets, in addition to the original. Iterate over components,
branching from every odd choice obtained so far. Distinct
choices cannot merge because later replacements use disjoint
row sets. This proves (5). For \(s=0\) one has \(k=0\) and
the two sides alone give \((p+1)(q+1)\).

## The bound and the exceptional genus

With no tight pairs each tight component has size at least
three, since a singleton has nonzero diagonal. Hence
\(3k\le3s\le n\), so \(k\le v\). The number \(v\) is
positive and even. Write \(c\) for the number of components
with \(r_C>0\).

* If \(c\ge3\), group the positive counts into three nonempty
  sets. Combining two counts \(a,b\) into \(a+b\) decreases
  the product in (5). With three positive counts summing
  to \(v\) the minimum is \(4(v-1)\), attained at \(1,1,v-2\).
  Indeed moving a unit from a smaller count above one to
  a larger count decreases the product. Now \(v\ge4\), so
  \(4(v-1)\ge3v\ge n\).
* If \(c=2\), (5) gives \(D\ge2v\). In (4) each tight
  component costs at least one omitted dimension and each
  tight component with no selection costs at least three.
  Thus \(2k\ge s+2(s-2)\). Since \(k\le s\), this gives
  \(k\le4\). For \(k\le2\) one has \(v\ge2k-2\) by \(v\ge2\).
  For \(k=3\) the same follows since \(v\ge k\) is even.
  For \(k=4\) either \(v\ge6=2k-2\), or \(v=4\). Thus
  \(2v\ge n-2\) except when \(n=12,\ v=4\), where \(2v=8\).
  Oddness gives \(D\ge n-1\) or \(D\ge9\), respectively.
* If \(c=1\), the same count gives \(k\le2\). If \(k=2\),
  then \(s=2\) and the sign with no selection has size two.
  Both tight components lie on the other side. Only two
  dimensions are omitted there, so each loses exactly one.
  Both must have positive selections, a contradiction.
  Thus \(k\le1\) and (5) gives \(D\ge v+1\ge n-1\).

When \(g=1\) we have \(s=0\), hence \(D\ge(p+1)(q+1)\ge3\).
This proves (2).

## Equality examples

The ordinary path of length one with diagonal two gives
determinant three in genus one. For \(g\ge2\), put \(q=2g-1\)
and use \(X=(2),\ Y\) the Laplacian of a \(q\)-cycle, and
\(H=e_1^t\). The determinant has absolute value \(q\).
Expanding at the first row and column leaves a principal
cofactor of \(Y\), the tridiagonal matrix of size \(q-1\)
with diagonal two and adjacent entries \(-1\).

For genus six take \(X=Y=\operatorname{diag}(L,L)\) with
\(L\) the Laplacian of a triangle and
\[
 H=\begin{pmatrix}
 2&-1&0&0&0&0\\
 -1&0&0&1&0&0\\
 0&0&0&-1&0&0\\
 0&1&-1&0&0&0\\
 0&0&0&0&0&0\\
 0&0&0&0&0&0
 \end{pmatrix}.
\]
The two coordinates at the end of each sign have no external
couplings. Eliminating their tridiagonal block gives a
determinant factor of absolute value three on each side.
The entry remaining from each such triangle is zero by the
zero row sums of \(L\). On each first triangle use the basis
\(e_1,e_2+e_3,e_2\). Each remaining single vertex couples
only to the last of these basis vectors on the opposite side,
with entry one. Expand along the corresponding rows and
columns. The last four-dimensional matrix has blocks
\[
 X'=Y'=\begin{pmatrix}2&-2\\-2&2\end{pmatrix},\qquad
 H'=\begin{pmatrix}2&-1\\-1&0\end{pmatrix}.
\]
Its determinant is one by direct expansion, giving \(D=9\).

Each displayed matrix has even diagonal and odd determinant.
It is realized on a Seifert surface of the stated genus.
Indeed its binary reduction is nondegenerate alternating.
Choose a symplectic basis over the binary field and lift its
change of basis to an integral unimodular one by lifting
swaps and elementary additions. In the new coordinates
\(M'\) agrees modulo two with the standard integral alternating
matrix \(J\). Then \(S'=(M'+J)/2\) is integral and
\(S'-(S')^t=J\). Apply [Seifert matrix realization,
Lickorish Exercise 6.7](https://timgbates.github.io/document/Knotconcordancenotes.pdf#page=2)
and return to the original basis.

## When tight pairs are allowed

Suppose \(D=1\). There is exactly one nonzero determinant
in the sum of squares, equal to \(\pm1\). By (5) there are
no selected rows, so \(p=q=g\), and \(H\) is unimodular.
The terms with one row from each side then force
\[
                               B H^{-1} A^t=0 .                 \tag{6}
\]
This follows by taking the Schur complement of \(H\) in
(3). Conversely if \(p=q,\ |\det H|=1\) and (6) holds,
then every term with selected rows vanishes, proving \(D=1\).

Over the reals (6) forces the two row ranks to sum to at
most \(g\). On each connected component the kernel of the
factor has dimension at most one since each edge row
determines one coordinate from the other. It vanishes on
any component with a spare coordinate row. Consequently
a component of size \(m\) contributes rank at least \(m/2\),
with equality only on a tight pair. The total size is \(2g\),
so every component is such a pair.

This last possibility is real. Take \(H=I_2\) and let \(A\)
consist of two copies of \((1,1)\) and \(B\) of two copies
of \((1,-1)\). Equation (6) holds and the realization argument
applies. Thus some restriction on pairs is necessary.

## Verification

[Lean](../Proofs/JonesSeifertSquares.lean) checks the product
inequalities, the deduction of the three bounds from the
component counts, and the two final four-dimensional determinants.
The determinant expansion, component count itself and knot
realization are paper arguments.
