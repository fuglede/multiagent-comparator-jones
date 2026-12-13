# Normalization for powers at arbitrary braid width

Here are the trace calculations used by the
[large power theorem](jones-large-twisted-powers.md).
They are paper arguments using ordinary Temperley–Lieb diagrams.
We include details because the full-twist exponent and the two
signs in the normalized trace determine the conclusion.

Take \(q=A^{-2},\ t=q^2,\ d=-q-q^{-1}\), with \(A\) the bracket
variable. Divide the positive bracket generator by \(A\) and
the negative one by \(A^{-1}\). The resulting operators are
\(I+qE_i,I+q^{-1}E_i\), with \(E_i^2=dE_i\).
Put \([a]=q^{a-1}+q^{a-3}+\cdots+q^{1-a}\).

For \(0\le j\le\lfloor N/2\rfloor\) let \(M_j\) be the action
on states of \(N\) points with \(j\) noncrossing pairs and
\(N-2j\) free ends going straight to the other boundary.
No free end lies under an arc. Stack diagrams, count closed
loops by \(d\), and set any action decreasing the number of free
ends to zero. Write
\[
 b_{N,j}=\binom Nj-\binom N{j-1},\qquad h_j=2j(N-j+1),
\]
using zero binomial coefficients outside the row.
The following facts hold.

1. The matrices have size \(b_{N,j}\), are invertible Laurent
   matrices for braids, and \(M_0=1\). On a full twist
   \(F=(\sigma_1\cdots\sigma_{N-1})^N\) the matrix is \(q^{h_j}I\).
2. For a braid \(\beta\) with knot closure and writhe \(W\),
   Jones one is equivalent to
   \[
        \sum_j[N+1-2j]\operatorname{tr} M_j(\beta)=[2]q^{-W}.        \tag{1}
   \]
3. At \(q=1\) on an \(N\)-cycle, the spectra consist of \(N\)-th
   roots of unity and the traces in order \(j=0,1,\ldots\) are
   \(1,-1,0,\ldots\). The first nontrivial block \(M_1\) has all
   the nontrivial \(N\)-th roots exactly once. It has a form over
   \(\mathbb Z[t,t^{-1}]\).

## Generic blocks and full twist

The dimension counts nonnegative up/down paths of length \(N\)
ending at \(N-2j\). Read the left endpoint of each pair or a
free end as up and the right endpoint as down. Match each down
step to the last unmatched up step. Reflecting the initial path
up to its first negative value counts bad paths by
\(\binom N{j-1}\), proving the claim.

The diagram algebra over \(\mathbb Q(q)\) maps isomorphically to
the direct sum of these matrix algebras. Indeed its basis diagrams
with \(N-2j\) through strands are pairs of states of that size,
by cutting through the propagating strands. The action is zero
on states with more free ends, and on states of the same size
it is a matrix unit times the gluing Gram matrix. This last matrix
has diagonal \(d^j\) and off-diagonal entries zero or of smaller
degree in \(d\). Thus the action is an invertible block triangular
linear map. In particular any trace functional is a combination
of the listed matrix traces.

The full twist commutes with the generators, hence with the
diagram algebra since the \(E_i\) generate it. For the latter
fact start with the diagram with \(j\) adjacent pairs pushed to
the left on both sides, a product of disjoint generators. One
can reach any prescribed pair of states by using caps on each
side in turn. Indeed every state has some adjacent pair if
\(j>0\). Delete a chosen adjacent pair, build the smaller state
on the remaining consecutive points to the right of the first
pair by induction, then slide that first pair to its desired
position. Applying the cap on the right point of the pair and
the following point slides the pair one place and moves that
following endpoint to its left, preserving all other connections.
Thus no free ends are lost.

The full twist acts by a scalar in each block. The image of \(E_i\)
has basis the states with the specified pair, since it scales those
states by \(d\) and all outputs have that pair. The determinant
of a positive crossing is therefore \((-q^2)^{b_{N-2,j-1}}\)
for \(j\ge1\). There are \(N(N-1)\) crossings and
\[
 N(N-1)b_{N-2,j-1}=j(N-j+1)b_{N,j}.
\]
Taking determinants shows the scalar is \(q^{h_j}\) times a
constant root of unity. At 1 every crossing squares to the identity
so the representation factors through the permutation and a pure
braid acts trivially. This fixes the constant to 1.

## The closure trace

Give each circle in the closure weight \(d\), including the first.
The resulting trace is
\[
                (-1)^N\sum_j[N+1-2j]\operatorname{tr} M_j .
\]
It suffices to check this on \(R_k=E_1E_3\cdots E_{2k-1}\) for
\(0\le k\le\lfloor N/2\rfloor\), including \(R_0=I\).
The matrix traces on \(R_k\) are \(d^k b_{N-2k,j-k}\) for
\(j\ge k\) and zero otherwise by counting states with those
specified pairs. These tests are triangular with nonzero diagonal.
The proposed combination gives \(d^{N-k}\) as required, using
\[
      \sum_{j=0}^{\lfloor s/2\rfloor} b_{s,j}[s+1-2j]=(q+q^{-1})^s
\]
by telescoping at every exponent. The bracket divides this trace
by \(d\) and restores \(A^W\). The normalization multiplies by
\((-A^3)^{-W}\). Since \(W\equiv N-1\bmod2\), this gives (1).

## The cycle traces at 1

At \(q=1\) compare the sum of characters of \(M_0,\ldots,M_j\)
with the permutation character on \(j\)-subsets of \(N\) letters,
for \(j\le N/2\). We verify their equality directly.

Both characters kill the alternating sum on three letters times
any permutation. In the state model substitute \(\sigma_i=I+E_i\)
in the three-letter antisymmetrizer and use \(E_i^2=-2E_i\),
\(E_iE_{i+1}E_i=E_i\), then conjugate for arbitrary triples.
On subsets at least two of three positions have the same membership.

A class function with this vanishing property is determined by its
values on products of disjoint transpositions. For a cycle with
three consecutive entries \(a,b,c\), multiply the permutation on
the right by the alternating sum on this triple. The identity
summand and \((abc)\) have the original cycle type. Each
transposition splits a cycle, and \((acb)\) splits off two fixed
points. Induct on the number of letters minus the number of cycles.
Thus it is enough to compare the values on the products \(R_k\)
above, now with \(E_i=\sigma_i-I\), by expansion.

On \(j\)-subsets the trace of \(R_k\) is
\((-2)^k\binom{N-2k}{j-k}\). In fact to contribute to the
diagonal, a subset must split every pair, in either of two ways,
then only the identity term contributes. The trace on the proposed
sum of state spaces is the same by telescoping the dimensions.
This proves the character comparison. An \(N\)-cycle fixes no
proper nonempty subsets, proving the traces by subtraction.
For \(M_1\) apply the comparison also to each power of the cycle.
Its spectrum is that on the \(N\) points with a single trivial
eigenvalue removed, since the traces of all powers determine the
multiplicities.

Finally, in \(M_1\) the arc must join consecutive points. A positive
generator in the column convention changes just its own row,
giving diagonal \(-q^2\) and neighboring entries \(q\). Conjugating
by the diagonal with entries \(q^{-i}\) (new matrix \(D^{-1}MD\))
gives left neighbor \(t\), right neighbor 1. This is the reduced
Burau block, including its Laurent inverse.
