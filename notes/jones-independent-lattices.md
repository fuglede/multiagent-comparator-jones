# Even unimodular lattices from the two sign classes

Use a positive-genus diagram with independent nonzero binary
labels and nonzero signed totals, as in the
[two-tree formula](jones-independent-signs.md#two-trees-and-a-signed-matrix).
The graph on these labels is the **inverse** interlacement
matrix on representatives, in two colors. In the signed
integral matrix of [the determinant test](jones-independent-signs.md#the-determinant-test-at-any-genus)
order the positive labels before the negative ones, giving
\[
  M=\begin{pmatrix}X&H\\ H^t&-Y\end{pmatrix},
  \qquad \det M=(-1)^g V_K(-1).
\]
The two diagonal blocks up to sign have even positive
diagonal entries \(2|n_i|\). Their off-diagonal entries are
signed incidences from exchanges between two spanning trees.
Put \(p=|P|,\ q=|N|,\ r=\operatorname{rank}_{\mathbb Q} H\),
so \(p+q=2g\).

**Theorem (paper).** Suppose both \(X\) and \(Y\) are
positive semidefinite. If \(V_K=1\) then
\[
        r\ge1,\qquad p\equiv q\equiv r\pmod8,\qquad
                              g\ge r+8 .                        \tag{1}
\]
In particular these sign blocks exclude Jones one through
genus eight. At genus nine they would require a split
\(9+9\) with \(r=1\). This result allows singular blocks
of arbitrary corank and does not require the two induced
graphs to be forests. The separate [genus-five proof](jones-independent-signs.md)
also handles indefinite blocks through genus five.

For instance the semidefinite hypothesis holds whenever
every label \(i\) has at most \(2|n_i|\) neighbors of
the same sign. This follows by adding the nonnegative
two-variable forms \((x_i\pm x_j)^2\) for the signed
edges and using the remaining nonnegative diagonal.

## A rank constraint and two lattices

Write \(a=\dim\ker X,\ b=\dim\ker Y\). With a variable
\(s\) on the off-diagonal blocks put
\[
  (-1)^q\det\begin{pmatrix}X&sH\\sH^t&-Y\end{pmatrix}
                           =\sum_k T_k s^{2k}.
\]
As in the [singular block argument](jones-independent-signs.md#definite-and-singular-blocks),
the coefficients are nonnegative integers. In orthogonal
eigenbases they are sums over \(k\)-row minors of \(H\),
squared and multiplied by the unselected eigenvalues of
\(X,Y\). Nonsingularity implies that the \(a\) rows indexed
by zero eigenvalues of \(X\) are independent, and likewise
the \(b\) columns for \(Y\). Otherwise a nonzero kernel
vector of one diagonal block is killed by the coupling to
the other side, contradicting nonsingularity of \(M\).

There is an invertible \(r\)-row minor containing all those
rows and columns. Extend them separately to row and column
bases. Their intersection is invertible by a rank
factorization of \(H\). There is also such a minor of size
at most \(a+b\). Choose \(a\) columns witnessing independence
of the specified rows, add the specified \(b\) columns, and
extend the \(a\) rows to a row basis on this set of columns
of the invertible minor. In both cases the corresponding
coefficient is positive. Since the coefficients sum to one
we conclude
\[
                     T_r=1,\qquad r\le a+b.                     \tag{2}
\]
Also \(r\ne0\) by the coefficient of \(u\) in the independent
label lift at \(x=1\), exactly as in the determinant test.

The integral kernels \(U=\ker H^t\) and \(W=\ker H\) are
primitive sublattices. Choose integral bases extending their
bases to unimodular changes of coordinates on the two sides,
for example by Smith form. In these coordinates the coupling
vanishes except for a nonsingular \(r\)-by-\(r\) block \(H_0\).
The leading determinant term is
\[
           1=T_r=(\det H_0)^2\det(X|_U)\det(Y|_W).              \tag{3}
\]
Indeed a term using \(2r\) factors of \(s\) must use all
rows and columns of this block and its transpose, leaving
the restrictions shown. These restrictions are positive
definite since kernel vectors of a semidefinite block cannot
also be killed by the coupling. Both are even integral
unimodular forms by (3), with the empty determinant taken
to be one.

For completeness, the rank \(m\) of any such form \(L\)
is divisible by eight. It is even by reduction modulo two,
which gives a nondegenerate alternating form. In the upper
half-plane put
\[
              f(z)=\sum_{x\in\mathbb Z^m} e^{\pi i z x^t Lx}.
\]
Evenness gives \(f(z+1)=f(z)\). Gaussian Poisson summation
gives \(f(-1/z)=(z/i)^{m/2}f(z)\), since \(\det L=1\) and
the dual form \(L^{-1}\) is integrally equivalent to \(L\)
via the change of basis \(L^{-1}\). Apply \(z\mapsto-1/(z+1)\)
three times starting at \(i\). The three numerators \(z+1\)
in the multiplier, evaluated successively, have product
\(-1\), and the transformation returns to \(i\). Hence
\(f(i)=(-i)^{m/2}f(i)\). Positivity at \(i\) gives the
claim. Applying this to (3) proves the congruences in (1).

## How large can a kernel be?

For either block let \(m\) be its size, \(s,t\) its two
color counts and \(j\) its nullity. Write it in color order
as
\[
                \begin{pmatrix}2D_1&R'\\(R')^t&2D_2\end{pmatrix}
\]
with \(D_i\) diagonal of positive integers and \(R'\) a
submatrix of the two-tree matrix up to sign. By scaling
the diagonal, \(D_1^{-1/2} R' D_2^{-1/2}\) has singular
value two with multiplicity \(j\). This follows by solving
the kernel equations after the scaling.

The sum of squares of all its \(j\)-row minors is at least
\(4^j\), by the singular value decomposition and
Cauchy–Binet. Each minor is at most one in absolute value
by the two-tree property and \(D_i\ge I\). Thus
\[
 4^j\le\binom{s}{j}\binom{t}{j}
    \le \binom{\lfloor m/2\rfloor}{j}\binom{\lceil m/2\rceil}{j},
              \qquad 64^j\le 5^m .                            \tag{4}
\]
The central bound follows by balancing the color counts,
using \(\binom{s+1}{j}/\binom{s}{j}=(s+1)/(s+1-j)\).
For the last inequality use \(4^j\binom{s}{j}\le5^s\)
and similarly on the other color.

We will need two refinements to the counts of minors.

* For \(m=7,\ j=2\) only the split \(3,4\) could reach
  sixteen. For each pair of rows in a \(3\)-by-\(4\)
  matrix, at most five column pairs give nonzero minors.
  Indeed there are only three nonzero binary column types,
  and any nonzero minor must be odd. Thus there are at most
  fifteen nonzero minors and \(j=2\) is impossible.
* In a \(5\)-by-\(8\) submatrix there are fewer than
  \(256\) nonzero minors of size four. Fix the four rows.
  Contract the edges of the first spanning tree outside
  those four, leaving five vertices. The allowable column
  sets are exactly spanning trees on them among the eight
  edges from the second tree. The Laplacian has trace at
  most sixteen after dropping loops. By the matrix-tree
  theorem and arithmetic-geometric mean the tree count
  is at most \(4^4/5\), hence at most \(51\). With five
  choices of rows this gives at most \(255\) minors.
  The same applies to the transposed shape. Indeed the
  dual plane graph has complementary trees with the
  transposed exchange incidence, since a tree exchange is
  valid precisely when its complementary exchange is valid
  in the dual. Binary support suffices to count these minors.

## Excluding small excess over the coupling rank

Both \(p-r,q-r\) are nonnegative multiples of eight.
They cannot both be zero, since (2) and (4) give
\[
                    64^r\le64^{a+b}\le 5^{p+q},
\]
and \(64>5^2\). If their sum is eight, assume after
exchange that \(q=r,\ p=r+8\). The same inequality gives
\(r\le13\), since \(64^{14}>5^{36}\). Also \(r\ge4\)
by the [one-sign restriction](jones-independent-signs.md#three-and-four-labels-of-one-sign-in-any-genus).

Here are the upper bounds just from the two central
binomials in (4), with the correction at size seven.
They follow by testing \(0\le j\le\lfloor m/2\rfloor\).

| \(r\) | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| \(b\) at size \(r\) | 1 | 1 | 1 | 1 | 2 | 2 | 3 | 3 | 3 | 4 |
| \(a\) at size \(r+8\) | 3 | 4 | 4 | 5 | 5 | 5 | 6 | 6 | 6 | 7 |

From six on, \(a+b<r\), contradicting (2).
For \(r=4\), the four labels must form a three-leaf
star and give a positive definite block, so \(b=0\).

For \(r=5\) we must have \(b=1,\ a=4\). Here \(g=9\).
On five labels the right side of the
[Laurent comparison](jones-independent-signs.md#the-end-of-the-laurent-polynomial)
still has positive order since \(2\cdot5>9\). The first
coefficient test therefore excludes cycles by the
[five-vertex argument](jones-independent-signs.md#remaining-graphs-through-genus-five).
Among the remaining forests only the four-leaf star can be
singular. Its color sizes are \(1,4\), leaving \(8,5\)
in the other sign since each color occurs nine times.
But the second refinement above prohibits \(a=4\).
This exhausts the possibilities. Hence
\((p-r)+(q-r)\ge16\), proving (1).

The argument leaves indefinite blocks and, at higher genus,
the semidefinite cases meeting the rank and lattice tests.
No assumption of constancy along a twist line is used.

[Lean](../Proofs/JonesIndependentLabels.lean) checks the finite
binomial table with the stated exclusion at seven, the
numerical cutoffs and the final implication for the genus.
The determinant, lattice and spanning tree arguments are
on paper.
