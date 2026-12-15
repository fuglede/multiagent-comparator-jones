# Determinant one and an arbitrarily long initial Jones gap

**Theorem.** For every even \(L\ge2\) there is a knot
\(K_L\) with a diagram of Seifert genus **fourteen** such that
\[
 \boxed{\quad V_{K_L}(-1)=1,\qquad
           V_{K_L}(t)=1-t^{3L-4}+O(t^{3L-3}),\qquad
           V_{K_L}''(1)=-192 .\quad}                            \tag{1}
\]
In particular these are infinitely many distinct nontrivial
knots. There are no negative exponents, and the highest term
is \(t^{14L+16}\). We prove (1) on paper for \(L\ge6\).
An exact calculation with a single coefficient table also
gives (1) at \(L=2,4\) and the highest term for all \(L\).
Testing the determinant
and any prescribed finite initial segment of the Jones polynomial
can miss a nontrivial knot even at bounded canonical genus.

The example explains the four-block restriction in the
[theta determinant theorem](jones-negative-blocks.md#the-determinant-on-the-theta-blocks).
One circle with four trivalent blocks suffices to reduce the
determinant all the way to one. The long gap comes from
linear dependence among the columns of a binary matrix after
deleting certain rows. We give that cancellation test for
general balanced theta blocks as well.

## Construction

Use fourteen theta blocks numbered \(0,\ldots,13\). Each has
three paths \(N,P,L\) of signed lengths \(-2,2,L\), respectively.
The letter \(L\) at a circle denotes the incident site of the
variable path, even when \(L=2\). Make four arms with the following block orders,
from the center out.
\[
    (0,1,2,3,4),\qquad (5,6,7,8,9),\qquad (10,11),\qquad(12,13).
\]
At the central Seifert circle use cyclic order
\[
    P_0,\ L_5,\ N_0,\ N_5,\ N_{10},\ L_0,\
    P_{10},\ N_{12},\ L_{10},\ P_{12},\ P_5,\ L_{12}.             \tag{2}
\]
Consecutive blocks \(i,j\) of an arm share a circle with order
\[
                       P_i,\ L_j,\ N_i,\ N_j,\ L_i,\ P_j .
\]
Reverse this order on the arm starting at zero. At each free
end take the order opposite to that at the start of its block.
All other circles have degree two.

For a realization, put arms \(0,12\) on one side of the
central circle and arms \(5,10\) on the other. On each side
the two triples in (2) do not interleave, so one can join
each to its own next circle with three disjoint strips.
Continue with nested circles as in the
[chain construction](jones-negative-blocks.md#equality-in-every-positive-even-genus).
Both ends of every theta block have reverse cyclic orders.
This is the condition for the three paths of even length,
with degree-two circles along the strips and orientations
giving coherently parallel arcs at each crossing. The signs
are assigned by the overpasses. The diagram has \(14(L+4)\)
crossings.

## The two binary matrices

In block \(i\) use the cycles \(x_i=N_i+P_i,\ y_i=N_i+L_i\).
The coordinates read by the three path labels are \(x_i+y_i\),
\(x_i\), \(y_i\), respectively, here using the same letters
for coefficients of a vector in this basis. Since all lengths
are even, the two forms \(\Omega,J\) are equal. Their matrix is
\[
                      \begin{pmatrix}0&B\\B^t&Y\end{pmatrix}.   \tag{3}
\]
In \(B\) put arrows in **both** directions along each arm
and between 0 and 5. Add just the three single arrows
\[
                         5\to12,\quad 12\to10,\quad10\to0 .
\]
The row is the source. For \(Y\) use the symmetric adjacency
of all the two-way pairs and also of \(12,10\) and \(10,0\).
These entries follow by alternating ends in the displayed
cyclic orders. Within one block the untwisted form vanishes.

The only directed cycles of \(B\) are the two-way pairs and
\(0\to5\to12\to10\to0\). The two-way edges form three paths
on \(10,2,2\) vertices. They give a unique perfect matching.
After using the four-cycle the remaining paths have \(4,4,1,1\)
vertices, so cannot be perfectly matched. Thus \(B\) is
invertible modulo two by its determinant expansion. The
Seifert surface is connected of first Betti number 28 and
has one boundary component by (3). This proves knothood
and the claimed diagram genus.

## Determinant one

Scale all lengths by a positive odd integer \(z\). The same
calculation gives a knot with the same two binary matrices.
Apply the [integral lift](jones-checkerboard-lift.md), using
the \(P,L\) labels as coordinate columns. By the
[theta block reduction](jones-negative-blocks.md#the-determinant-on-the-theta-blocks)
the signed value at \(-1\) is the square of a determinant
\(p(z)\) of size fourteen. This reduction uses only cancellation
of the two opposite signed lengths and orthogonality of the
\(x_i\), both valid also at the tie \(L=2\).
Its diagonal can be made \(2z\)
by row signs and its off-diagonal entries lift \(B\).

We check the signs of its cycles. Denote the signed lift
of the form by \(Q\), and the product of the two signs on
the \(N_i\) column by \(s_i\). Then the normalized entry on
an arrow \(i\to j\) is \(-s_i Q_{x_i y_j}\).
Whenever \(Y_{ij}=1\), this equals \(-Q_{y_i y_j}\)
by the four-cycle through the \(N_i\) column in the
[signing graph](jones-checkerboard-lift.md#construction-from-the-crossing-word).
Thus every two-way product is positive. For the arrow
\(5\to12\) use the four-cycle on \(x_5,y_0,y_{10},y_{12}\).
It gives
\[
        Q_{x_5 y_{12}}=Q_{x_5 y_0}Q_{y_0 y_{10}}Q_{y_{10} y_{12}} .
\]
Consequently the four directed entries on the long cycle
also have product one.

Put \(D_0=1,\ D_1=2z,\ D_j=2zD_{j-1}-D_{j-2}\).
Splitting the determinant by whether it uses the four-cycle
gives
\[
          p(z)=D_{10}D_2^2-D_4^2D_1^2=-1+64z^2+O(z^4).         \tag{4}
\]
At \(z=1\) we have \(D_j=j+1\), giving
\(11\cdot3^2-5^2\cdot2^2=-1\). Thus \(V_{K_L}(-1)=1\).

## The coefficient at the other evaluation

Let \(n_i\) denote the half-length of each signed label, with
\(i\) now ranging over the 42 labels. Let \(T\) be the sum of
\(n_i n_j\) over unordered interlacing pairs on representatives.
The [common-divisor lift](jones-common-divisor.md#the-traces-and-the-one-sign-theorem)
shows that the scaled evaluation at \(-1\) starts, as a
polynomial in \(z\), with \(1-4Tz^2\). Indeed each pair
of selected labels contributes exactly when it interlaces,
and every larger nonsingular selection has size at least four.
Comparison with \(p(z)^2\) for infinitely many positive odd
\(z\) gives \(T=32\).

Put \(t=e^h\) in the [tree rank formula](jones-common-divisor.md#the-tree-and-its-paths).
Subtract the expansion with all rank factors set to one,
whose value is one. At second order only omitted interlacing
pairs contribute. Each has rank factor \(1/4\) at \(h=0\)
and the two omitted weights give \(4n_i n_j h^2+O(h^3)\).
Thus \(V_{K_L}(e^h)=1-3Th^2+O(h^3)\), proving the derivative
in (1). Both the determinant and derivative calculations allow
the long lengths to vary independently through positive even
integers.

## Cancellation in the long variables

This step works for any collection of \(g\) theta blocks of
signed lengths \(-b_i,b_i,L_i\) with the shortest cycles
\(x_i=N_i+P_i\) pairwise orthogonal for \(\Omega\). Use (3) for
\(\Omega\), with no invertibility assumption. Keep \(X=-t\),
\(D=(1+t)^2/t\). Give the long labels independent weights
\(w_i\), retaining \(X^{-b_i}\) and \(X^{b_i}\) for the other
two. Write the [binary state formula](jones-seifert-flow.md#the-formula)
as
\[
                    \sum_{S\subseteq[g]} K_S(t)\prod_{i\in S}w_i
\]
after dividing by \(D^g\). Here \([g]\) denotes the set of
block indices. Putting \(w_i=0\) forces \(y_i=0\). The two
remaining labels then read the same coordinate, so combine
to weight \(X^{-b_i}X^{b_i}=1\). With all \(w_i=0\) the
remaining space is the span of the \(x_i\), isotropic of
dimension \(g\). Thus **\(K_\varnothing=1\)**.

**Column test.** If the binary matrix \(B_{\bar S,S}\)
has a column outside the span of its other columns, then
\(K_S=0\). When (3) is nonsingular we also have, for any \(S\),
\[
                 \operatorname{ord}_0 K_S\ge-\sum_{i\in S} b_i. \tag{5}
\]

For the first assertion set the weights outside \(S\) to zero.
Every remaining state space contains all \(x_j\) with \(j\notin S\).
For a column \(i\) as in the test there is a combination of
these \(x_j\)'s pairing to one with \(y_i\) and to zero with
all other available directions. When the long label \(i\)
is omitted, this vector is in the radical. Restoring that
label either leaves the space unchanged or adds one direction
pairing to one with this radical vector. In the latter case
dimension increases by one and rank by two. Thus the power
of \(D\) is unchanged, so the two weights sum to one and
the coefficient involving \(w_i\) vanishes.

For (5), \(h(U)=\dim U-\operatorname{rank}(\Omega|_U)/2\)
is monotone under enlarging a space \(U\), hence at most
\(g\) when the full form is nonsingular. Thus the power
\(D^{h(U)-g}\) has nonnegative order and only the \(N\)
weights in \(S\) can contribute negative powers, giving (5).

## The unique triple

Return to (2). The matrix \(B\) is bipartite, with the
two colors of the blocks given by alternating along each
arm, and blocks \(0,12\) on one color, \(5,10\) on the other.

A singleton fails to contribute by the column test, since
\(B\) is invertible with zero diagonal. A pair on the same
color still has independent columns on the outside rows.
For opposite colors the restricted columns have disjoint
supports, so both must vanish to survive. This would require
both full columns supported just on each other's rows. There
is no such pair.

A triple of one color is likewise excluded. In a mixed
triple \(\{i,j,k\}\), let \(i\) be alone on its color.
Column \(i\) must vanish on the outside rows. The other
two must agree there since neither may be independent of
the other. Their full sum must be \(e_i\) by invertibility
and the colors. Thus \(B^{-1}e_i\) has weight two and its
support must contain that of \(Be_i\). For reproducibility,
the column weights of the inverse, in order from zero, are
\[
                3,2,4,1,5,4,2,5,1,6,1,2,1,5.
\]
These follow by binary elimination on the displayed graph.
The only candidates are
\[
\begin{array}{c|c|c}
 i & \operatorname{supp}B^{-1}e_i & \operatorname{supp}Be_i\\ \hline
 1 & 2,4 & 0,2\\
 6 & 7,9 & 5,7\\
 11&10,13& 10
\end{array}
\]
so the only possible triple is \(S=\{11,10,13\}\).

Compute \(K_S\) using \(i=11,\ j=10,\ k=13\). The most
negative weight in each of these three blocks selects \(N\)
but omits \(P\), of weight \(X^{-2}-1\). For a subset
\(J\subseteq S\) of included long labels, the available
space is the outside \(x\)'s together with the \(y\)'s
in \(J\). The cross pairing on the latter has zero column
at \(i\) and identical nonzero columns at \(j,k\).
After pairing off the cross rank, only the restriction
of \(Y\) to its column kernel remains. Indeed a basis
for the image directions pairs perfectly with the same
number of outside directions, and the kernel directions
can be made orthogonal to these pairs by adding outside
vectors without changing their mutual pairings.
The possible kernel generators are \(y_i\) when \(i\in J\)
and \(y_j+y_k\) when \(j,k\in J\). Their mutual pairing
is one by (3). Therefore \(h\) is \(g-3\) plus one if
**either or both** generators occur, and \(g-3\) otherwise.

Taking the coefficient of all three long variables means
summing over \(J\) with signs \((-1)^{3-|J|}\). The result
from these short-label choices is
\[
                   (X^{-2}-1)^3 D^{-3}(1-D)
                          =-t^{-4}+O(t^{-3}).                   \tag{6}
\]
Changing the short-label choices in \(r>0\) blocks raises
the weight order by at least \(2r\). For each \(J\) the
new space is contained in the old one enlarged by at most
\(r\) of the \(x\)'s. This raises \(h\) by at most \(r\).
Thus the leading coefficient in (6) survives.

Finally \(w_i=X^L=t^L\). By (5) every set of size at least
four has order at least \(4(L-2)>3L-4\) for \(L\ge6\).
This proves (1) for those lengths.

## Complete coefficient table

Set all long weights equal to a single variable \(w\).
The [table](jones-theta-gap-coefficients.txt) gives the
entire polynomial in the form
\[
          V_{K_L}(t)=\sum_{s=0}^{14} t^{sL} K_s(t),
          \qquad K_s=\sum_{|S|=s} K_S.
\]
Each line gives \(s\), the lowest exponent in \(K_s\), then
the coefficients in increasing order with no gaps. Missing
lines represent zero polynomials.

Here is how to recover all rows from one calculation. In
\(D^{14}\sum_s w^s K_s(t)\), every coefficient of \(w^s\)
has exponents between \(-42\) and \(42\). Indeed the
fourteen pairs of short weights contribute exponents between
\(-28\) and \(28\), and \(0\le h(U)\le14\) by (3). Thus
the substitution \(w=t^{88}\) separates the rows into disjoint
intervals centered at \(88s\). The binary data do not change
with even \(L\). In the word for \(L=4\), giving one crossing
on each variable path signed length 85 and the other three
length one realizes this substitution.

Compute the numerator by [removing leaf blocks](jones-block-contraction.md),
leaving four blocks and 625 table combinations. Split the
numerator into the intervals above. After shifting each
interval back, division by \(D^{14}\) is exact in every row,
as checked by Laurent polynomial division. This recovers the
table without an assumption about divisibility or interpolation
of the normalized expression.

We have \(K_0=1,\ K_1=K_2=0\). The lowest term of \(K_3\)
is \(-t^{-4}\), and the highest of \(K_{14}\) is \(t^{16}\).
The other nonzero rows satisfy the respective strict bounds
\[
 \begin{aligned}
 2s+\min\deg K_s &>2 &&(s>3),\\
 2s+\max\deg K_s &<44 &&(s<14).
 \end{aligned}
\]
These compare the terms at \(L=2\). Increasing \(L\)
only widens both margins since the slopes are \(s\).
This proves the two endpoint assertions for every positive
even \(L\).

## Verification

The [checker](../scripts/jones-theta-gap.py) constructs
oriented Gauss words, recovers (3) from interlacement, checks
the determinant and trace, and verifies the column test and
(6) directly. Only three of the fourteen blocks need a
state expansion for this check. The same script regenerates
the full table, checks the row bounds and compares with full
calculations from the original words at \(L=2,4,6,8\).

~~~sh
python3 -S scripts/jones-theta-gap.py --self-test
python3 -S scripts/jones-theta-gap.py --certificate
python3 -S scripts/jones-theta-gap.py --gauss 6
~~~

[Lean](../Proofs/JonesThetaGap.lean) checks the determinant
recurrence values, the alternating sum for the triple, the
separation of the intervals and the order inequalities. The
diagram, the form calculation and the general column test
are paper arguments. The coefficient table is checked in Python.
