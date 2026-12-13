# The Jones polynomial as a sum over binary subspaces

Use the [Seifert graph data](jones-seifert-flow.md) of any
oriented knot diagram, with arbitrary antiparallel full twists.
Write \(H=\mathbb F_2^{2g}\), \(g\) the diagram genus,
\(\Omega\) the alternating form (1) there, and \(m_\lambda\)
the **total signed writhe** at the crossings of label
\(\lambda\in H^*\smallsetminus\{0\}\). Extend by zero on
unused labels. Set \(X=-t,\ D=2-X-X^{-1}\).

**Theorem (paper).** For \(W\le H\), write \(d=\dim W\),
\(2r=\operatorname{rank}(\Omega|_W)\), and let
\[
  M(W)=\sum_{\lambda|_W\ne0}m_\lambda,\qquad
  A_{d,r}(D)=(-1)^r 2^{r^2}
       \prod_{j=0}^{r-1}(D-4^j)
       \prod_{j=2r}^{d-1}(D-2^j).
\]
Then the full ordinary Jones polynomial satisfies
\[
 \boxed{\qquad D^g V(t)=\sum_{W\le H} A_{d,r}(D) X^{M(W)}.\qquad} \tag{1}
\]
In genus two the sum has just \(1+15+35+15+1=67\)
terms before collecting, irrespective of how many crossings
the diagram has. In high genus the edge version is usually
smaller. The point of (1) is the explicit coefficients and
their uniform signs.

One can use only the \(2^{2g}-1\) nonzero cycle weights
\(p(v)=\sum_{\lambda(v)=1}m_\lambda\). These are even by
bipartiteness, and
\[
              2^{d-1} M(W)=\sum_{0\ne v\in W}p(v)
                     \qquad(d>0),
\]
since every nonzero restricted functional is 1 on half of \(W\).
This also shows that the weights determine all the signed
totals, by binary Fourier inversion.

## Counting spanning tuples

We first show for **every** binary alternating space \(U\) that
\[
    D^{\dim U-\operatorname{rank}(\Omega|_U)/2}
         =\sum_{W\le U} A_{d(W),r(W)}(D).                       \tag{2}
\]
Define the summands recursively by subtracting all proper
subspaces. To evaluate them take \(D=4^k\) for any
nonnegative integer \(k\). Then the left side equals
\[
    \sum_{v_1,w_1,\ldots,v_k,w_k\in U}
                        (-1)^{\sum_i \Omega(v_i,w_i)} .
\]
Indeed, for each pair the sum over \(w_i\) gives \(|U|\)
if \(v_i\) lies in the radical and zero otherwise. Grouping by
the span of the tuple shows that the recursively defined
summand for \(W\) counts just the tuples spanning \(W\), with
their signs. This interpretation includes the empty tuple.

First let \(W\) be symplectic of dimension \(2r\). For any
subspace \(Z\), its radical is contained in the orthogonal
complement in \(W\). Thus
\(\dim Z-\operatorname{rank}(\Omega|_Z)/2\le r\), giving
degree at most \(r\) for the summand. It vanishes at
\(4^0,\ldots,4^{r-1}\), since too few vectors cannot span.

At \(D=0\) the recursively defined summand on any \(d\)-space
equals \((-1)^d2^{\binom d2}\). In fact each nonzero space
has zero left side at \(D=0\), and these numbers sum to zero
over its subspaces. To see the latter, write \(N(n,j)\)
for the number of \(j\)-spaces in dimension \(n\). Splitting
by containment in a fixed hyperplane gives
\[
 N(n,j)=N(n-1,j)+2^{n-j}N(n-1,j-1).
\]
For a space outside, fix its intersection of dimension \(j-1\)
and choose one vector outside modulo that intersection.
It follows by induction that
\(\sum_j N(n,j)2^{\binom j2}z^j=\prod_{i=0}^{n-1}(1+2^iz)\).
Set \(z=-1\). This proves the claimed constant term. At
\(d=2r\) it fixes the scalar multiplying the \(r\) linear
factors to be \((-1)^r2^{r^2}\), including \(r=0\).

For general \(W\), project a spanning tuple to the symplectic
quotient by its radical. Fix a spanning tuple downstairs.
In matrix coordinates its \(2r\) rows of length \(2k\) are
independent. Complete by \(d-2r\) more rows, each outside
the preceding span. There are exactly
\(\prod_{j=2r}^{d-1}(4^k-2^j)\) choices if \(k\ge r\), with
a zero factor if \(2k<d\). All lifts have the same sign.
This proves the product formula for infinitely many \(D\),
hence identically. It completes (2).

Now insert (2) for the space of cycles supported on the
included labels in the Seifert state sum. A fixed subspace
occurs if and only if all labels nonzero on it are included.
Each other label contributes \(X^{m_\lambda}+(1-X^{m_\lambda})=1\).
This proves (1).

## A positive equality

Put \(Y=X+X^{-1}\). For each nonzero subspace the summand
coefficient is divisible by \(D-1\), and
\[
      A_{d,r}/(D-1)=(-1)^{d-1} B_{d,r}(X).
\]
Here \(B_{d,r}\) is obtained from the product by removing
the one factor \(D-1\), replacing each remaining \(D-a\)
by \(Y+a-2\), and taking scalar \(2^{r^2}\).
There were \(d-r\) factors originally, proving the sign.
All remaining \(a\)'s are at least two. Consequently
\(B_{d,r}\) has **nonnegative Laurent coefficients**, radius
\(d-r-1\) and extreme coefficients \(2^{r^2}\). Radius zero
means one constant coefficient. This also displays a divisibility
filtration. Modulo \(2^b\) one only needs \(r^2<b\).

For the target write \(Q_g=(D^g-1)/(D-1)=Q_g^+-Q_g^-\)
by separating its positive and negative coefficients in \(X\).
Now \(V=1\) is equivalent to the following equality of positive
sums, with multiplicities:
\[
 Q_g^-+\sum_{d\ {\rm odd}} X^{M(W)} B_{d,r}(X)
      = Q_g^++\sum_{d>0\ {\rm even}} X^{M(W)} B_{d,r}(X).        \tag{3}
\]
Both sides have the same mass at \(X=1\) by (2) at \(D=0\).
For \(g=2\), \(Q_2^+=3,\ Q_2^-=Y\). Here is the full table
needed up to that genus.

| \(d\) | \(r=0\) | \(r=1\) | \(r=2\) |
| --- | --- | --- | --- |
| 1 | \(1\) | | |
| 2 | \(Y\) | \(2\) | |
| 3 | \(Y(Y+2)\) | \(2(Y+2)\) | |
| 4 | \(Y(Y+2)(Y+6)\) | \(2(Y+2)(Y+6)\) | \(16(Y+2)\) |

In particular if one of the two largest exponents on the two
sides of (3) strictly exceeds the other, or if they agree
but the leading multiplicities differ, detection follows.
The same applies at the bottom. For the subspace terms the
two numbers to optimize are \(M(W)\pm(d-r-1)\).

## Consequences for twists

Fix the shadow. Allow the \(n\) distinct nonzero labels to
vary independently in their prescribed parity classes. This
is realizable by choosing one site of each label at which
to take all its additional full twists. For \(g>0\) one has
\(2g\le n\le6g-3\).

**An isolated solution bound.** Every Jones-one point with
\[
             \max_\lambda |m_\lambda| >
                         (4g-2)n^{n/2}                           \tag{4}
\]
lies on an infinite integral affine line of Jones-one points
in these \(n\) coordinates. Thus the bound concerns genuine
changes in the signed totals, even if a diagram has many
identical crossing labels. The line can be chosen in the
original crossing coordinates through the original point.

In fact match monomials with multiplicity across (3) at the
point in question. Each match gives a linear equation
\[
    M(W)-M(Z)=b,\qquad |b|\le4g-2,
\]
taking a target term to have subspace zero. Each row has
entries \(0,\pm1\), and every point of the prescribed parities
solving these equations still gives Jones one. If the rows
have rank \(n\), select \(n\) independent ones and apply
Cramer's rule. The denominator has modulus at least one.
Hadamard's inequality on columns after replacement gives
\((4g-2)(\sqrt n)^n\) for the numerator. Otherwise take a
nonzero integer null vector and double it to preserve the
parities. The row argument also bounds the direction entries
by \(2k^{k/2}\) for row rank \(k>0\), by solving for \(k\)
pivot coordinates and clearing a single determinant. For
\(k=0\) use twice any coordinate vector.

**An even multiplicity condition.** Write a Jones-one family
as \(m_\lambda=m^0_\lambda+2 a_\lambda\cdot u\) for all
\(u\in\mathbb Z^b\). The vectors
\[
          \sum_{\lambda(v)=1}a_\lambda,\qquad v\in H             \tag{5}
\]
must occur with **even multiplicities**, including the zero
vector (with \(v=0\) counted). For example every such family
has at least one nonzero binary cycle on which the signed
total is fixed.

To prove this collect terms with the same vector of slopes
in (1) minus \(D^g\). Each coefficient is zero as a Laurent
polynomial in \(X\). Indeed specialize the parameters to a
large multiple of a single integer vector separating the
finitely many slopes, so distinct groups cannot overlap.
Set \(X=1\) in each coefficient, and reduce modulo two.
The target vanishes for \(g>0\), and the constant term
calculation in (2) kills exactly the dimensions \(d\ge2\).
A binary line has a unique nonzero vector. The surviving
zero subspace supplies the term \(v=0\), proving (5).

The argument also yields a test at a single point for which
the integers split as \(m_\lambda=m^0_\lambda+2N a_\lambda\)
with integral scalar \(a_\lambda\). If
\[
                  2|N|>\sum_\lambda |m^0_\lambda|+4g-2,
\]
the slope groups in (3) are already disjoint, since the
ranges of \(M^0\) have width at most the sum of absolute
values. Thus the whole line is Jones one if this point is,
and (5) applies. In particular with remainders only \(0,\pm1\)
this test is independent of the original crossing count.

**Persistence of nontriviality.** If the original knot
anywhere on one of these families is nontrivial, the family
contains a full sublattice translate consisting entirely of
nontrivial knots. Indeed its group has a nonabelian finite
quotient, as recalled by [Lackenby, p. 38](https://people.maths.ox.ac.uk/lackenby/algorithmic-3-manifold-theory-21012020.pdf#page=38).
Drill out the selected crossing circles and pull the quotient
back to the common exterior. The meridians of the drilled
circles map to one. Changing the twists by multiples of the
group order changes each killing slope by a multiple of that
order times the corresponding disk longitude. The same map
therefore descends, still surjectively, to every such filled
knot group. This argument uses a family realized at fixed sites
through the original knot, so it needs no assumption that
the totals determine the knot type.

Consequently any counterexample outside (4) persists along
a line even after any finite list of exceptional parameters
is excluded. For a line moving a spanning set of labels the
[crossing circle argument](jones-parallel-circles.md) now
forces nontriviality at all but finitely many parameters.
In general the tests do **not** preclude a family all of
whose knots are unknots. Nor does an infinite list of parameters
mean infinitely many distinct knot types.

## Checks

~~~sh
python3 -S scripts/jones-subspace.py --self-test
python3 -S scripts/jones-subspace.py 3 1 1 1 -2 1 -2
~~~

The [script](../scripts/jones-subspace.py) generates subspaces
by hyperplane intersection. It checks (2) on forms including
all three ranks in dimension four and compares (1) to the
Seifert state sum and direct crossing evaluation on fixed
braids. It makes no search over twists.
