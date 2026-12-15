# An extra equation at maximal binary rank

Consider a [spanning affine family](jones-near-dimension.md) with
fixed Jones polynomial. Continue to write \(p\) for the number
of moving totals and \(b\) for their codimension, \(L\) for the
binary reduction of the saturated directions, and
\[
 D=\{J^{-1}\textstyle\sum_i x_i\lambda_i:x\in L\}.
\]
Put \(k=\dim D\). Let \(h\) count distinct nonzero restrictions
\(\phi=\lambda_i|_D\) among moving labels. The previous bounds are
\[
                  2g-b<k\le h<b,\qquad k\le g,\qquad b\ge g+2.
\]

**Theorem (paper).** If \(k=g>0\), then **\(b\ge h+3\)**.
In particular at \(b=g+2\) the only remaining possibility
is \(k=g-1\). In this last case \(L\) meets the cycle space
of the moving graph in a hyperplane, since its intersection
has dimension \(p-b-k=p-2g-1\).
The [cycle hyperplane theorem](jones-cycle-hyperplane.md)
excludes that possibility, so \(b\ge g+3\) in all cases.

The proof uses the mean squared distance between paired sign
vectors. This handles linear dependencies among the \(\phi\)'s,
where the earlier product of binomials need no longer exist.

## A graph test for disjoint blocks

Use the [reliability expression](jones-cycle-directions.md)
of a simple graph \(P\) with nonzero edge rate forms on a
rational parameter space \(W\). Suppose the edges are partitioned
into blocks such that

1. \(W\) contains all variations with sum zero on each block,
   independently across blocks.
2. Some integral vector in \(W\) has **odd** total on every
   singleton block.

Then reliability is nonzero. We identify \(W\) with its image
on the edges. Integral points can be used after saturation.

To see this, fix the vector in the second condition. For each
block whose size has different parity from its total, delete
one edge that is not a bridge of the current graph. This is
possible unless all edges of the block are bridges. In that case
factor off the whole block and remove it. Each bridge contributes
a nonzero factor \(1-Y^{\ell_e}\) in the original Laurent ring.
A block requiring action has at least two edges. Continue in
any order. Deleting a nonbridge preserves the required connectivity
within each component. Removing bridges after factoring uses the
spanning condition separately on the resulting components.

More explicitly, keep the full variables until the end. At
a deletion step prescribe rate zero on that edge. The remaining
edges of its block are still available to realize the original
total, and all later blocks retain their internal variations.
Thus every bridge factored off has nonzero rate form on the
current parameter space. Vanishing of the initial expression
would imply vanishing on the remaining graph at each step.

Finally give every surviving edge odd rate with the prescribed
block totals, possible by parity and the first condition.
At the sign character the remaining expression is nonzero by
[binary positivity](jones-odd-rates.md#a-positive-integer-for-a-binary-configuration)
on each component. This proves the test. In particular it
works when there are no singleton blocks.

## Separating two labels in each group

Assume \(k=g\) and \(b\le h+2\). The equality argument at the
[fourth root](jones-near-dimension.md#a-product-on-each-coset-at-the-fourth-root)
uses \(D=D^\perp\). It forces \(q_m(d)=w(d)=0\) on \(D\),
where \(w\) is the restricted exponent. For every nonzero
restriction \(\phi\), let \(C_\phi\) be its group of labels.
Then
\[
                       \sum_{i\in C_\phi} a_i=0
                                      \qquad (a\in W).              \tag{1}
\]
Indeed \(w(d)=0\) gives the sum of these expressions over
\(\phi(d)=1\) for each \(d\). Character orthogonality isolates
each one separately. Each group has at least two labels. Write
\(C_0\) for the remaining labels.

We claim that in **each** nonzero group there is a pair of
distinct labels which no subset of that group with identically
zero rate sum separates. Otherwise take all the subset indicators
giving such sums in one group. Modulo its all-ones vector they
span a space of dimension at most \(b-h\le2\). Choose a basis
from the indicators. The pair of membership bits in those basis
sets (or fewer if the dimension is smaller) must distinguish
all members of the group.

With no extra indicator the group would have size one. One
extra indicator gives two singleton parts of sum zero.
With two extra indicators denote the four possible cell
totals in the order \(00,01,10,11\) by \(t,-t,-t,t\).
This follows from (1) and the two subset sums. An empty cell
would make all totals zero and each occupied singleton fixed.
Thus all four cells are singletons. The \(h+2\) independent
equations already define \(W\). Use these four singleton blocks,
the other nonzero groups as blocks, and singletons for \(C_0\).
The graph test applies with \(t=1\) and rate one on \(C_0\).
This contradicts the required vanishing of reliability and
proves the claim.

## A coset with enough active characters

For each \(\phi\) choose a pair given by the claim. Their
label difference is \(J(d_\phi,-)\) for some nonzero
\(d_\phi\in D\), since it vanishes on \(D\). Draw an arrow
\(\phi\to\psi\) when \(\psi(d_\phi)=1\), including loops.
The restrictions span \(D^*\), so each vertex has an outgoing
arrow. Take the vertices \(B\) of a shortest directed cycle
and set \(T=\sum_{\phi\in B}\phi\). Then \(T(d_\phi)=1\)
for each \(\phi\in B\) because only the cycle arrow stays
inside \(B\). In particular \(T\ne0\).

Choose \(u\) with \(J(u,-)|_D=T\). For \(\phi\ne0\) let
\(r_\phi\) be the rate sum on the subset of \(C_\phi\) with
\(\lambda_i(u)=1\), as a functional on \(W\). Define
\(S=\{\phi:r_\phi\ne0\}\). For every \(\phi\in B\) this
subset separates the chosen pair, hence \(B\subseteq S\).
In particular \(T\) is in the span of \(S\).

On \(u+D\) the Gauss sum must vanish. Factor out its
common sign and the monomial from \(C_0\). Using (1)
to negate the exponent on each flipped group leaves
\[
       \sum_{d\in D}(-1)^{T(d)}
          Y^{\sum_{\phi\in S}\chi_\phi(d) r_\phi}=0,\qquad
                    \chi_\phi(d)=(-1)^{\phi(d)}.                 \tag{2}
\]
The space \(U\) of real relations on the \(r_\phi\) has
dimension at most two. Indeed their subset indicators are
independent modulo the \(h\) group indicators, by disjoint
supports and by each subset being nonempty and proper.
Relations thus cost independent equations beyond (1).

## A distance bound for sign cancellations

Pair the positive terms of (2) with negative terms of the
same exponent. For a uniform random \(d\) let \(x\) be the
vector \((\chi_\phi(d))_{\phi\in S}\) and \(x'\) the vector
of its partner. They have the same distribution. Let \(P\)
be orthogonal projection onto the span of **actual paired
differences**, a subspace of \(U\). Write \(m\) for the number
of coordinates where the pair differs. We have
\[
  2\ \le\ \mathbb E m
       =\tfrac14\mathbb E\|P x-P x'\|^2
       \le \mathbb E\|P x\|^2
       = \operatorname{rank} P\ \le\ 2 .                        \tag{3}
\]

* Equal sign vectors have equal \(T\)-sign since \(T\) is
  in the span of \(S\). A single changed entry cannot give
  equal exponents since its \(r_\phi\ne0\). Thus every pair
  differs in at least two coordinates.
* Projection preserves each paired difference. The upper
  bound follows by adding \(\|P x+P x'\|^2\) inside the
  expectation and applying the parallelogram identity.
* Distinct binary characters are orthogonal, so
  \(\mathbb E(xx^t)=I\). Taking the trace gives the rank.

Equality forces every pair to differ in exactly two positions,
and paired differences span a plane. Take two independent
ones. Dividing by two gives two relations
\(r_i=\pm r_j\) on distinct pairs of groups. They give the
two remaining equations defining \(W\) beyond (1).

Split each involved group into its indicated subset and
complement. The two relations use two different edges on
the group indices and hence form a forest. Assign \(1\) or
\(-1\) to each involved subset total along this forest to
obey both relations, and the negative total to its complement.
Use zero totals on the other nonzero groups and one on each
singleton of \(C_0\). These blocks have independent internal
variations and all singleton totals are odd. The graph test
again contradicts vanishing of reliability. This proves the
theorem.

## Verification

[Lean](../Proofs/JonesNearDimension.lean) checks the finite
sum estimate and equality case in (3) after clearing
denominators. The projection is rational since the differences
are integral. The projection and trace argument, graph test
and application to Jones polynomials are paper proofs.
The [checker](../scripts/jones-near-dimension.py) includes the
resulting bound on \(h\) when \(k=g\). Its self-test also
checks that the distance bound can attain equality in (2)
alone. Take the four characters given by the three basis
vectors and their sum, with frequencies \(u,u,v,-v\) and
\(T\) the sum of the first and third basis vectors. This
illustrates why the last graph test is needed.
