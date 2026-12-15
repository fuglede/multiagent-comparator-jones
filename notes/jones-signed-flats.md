# Two Laurent coefficients for diagrams with dependent crossing labels

Use the [binary formula](jones-seifert-flow.md) for a knot
diagram, after erasing isolated crossings and opposite pairs
of equal interlacement rows. Suppose the remaining diagram has
Seifert genus \(g>0\). Denote its distinct nonzero crossing
labels by \(\lambda_i\) and their nonzero signed totals by
\(m_i\). All statements below are paper results.

**Theorem 1.** Suppose the smoothing opposite to the oriented
smoothing at every crossing has a single circle. Form the
[checkerboard tree graph](jones-common-divisor.md#the-tree-and-its-paths),
which is bipartite on the labels. If all totals are even, both
the one-circle hypothesis and the construction simplify. The
hypothesis is automatic and the graph is just interlacement
on one representative per label.

Suppose on one side \(L\) all totals have the same sign,
say positive after mirroring. On the other side \(R\) take
arbitrary negative totals and positive totals at least two.
Then \(V_K\ne1\) if **either** condition holds.

* No negative column of \(R\) is in the binary span of the
  positive columns of \(R\).
* The minimal linear dependences of the columns of \(R\) are
  **pairwise disjoint**.

Columns are those of the rectangular adjacency matrix with
rows \(L\). Equivalently they are the binary crossing labels
in \(R\). In the second case the associated simple graphic
matroid is a direct sum of single edges and circuits of
arbitrary lengths. There is no restriction on the dependencies
or magnitudes on \(L\), the degrees or the genus. It suffices
that the test works on **one connected component**.

The [common-divisor theorem](jones-common-divisor.md) needs
neither condition when the totals have a common divisor at
least three. Here the gcd can be **one or two**. In particular
the second condition allows arbitrary sign patterns on \(R\)
when all totals are even. Theorem 2 below is a separate test
that does not require the negative labels to be on one side.
For even totals and overlapping circuits,
[four Jones moments](jones-four-moments.md) give another test
using weighted path lengths.
When the negative crossings constitute
[a single label](jones-one-negative-class.md), a shortest
path argument works even if the positive columns span that
label and their circuits overlap.

## Coefficients in label variables

Write \(H\) for the binary space of dimension \(2g\). Use
\(X=-t,\ D=2-X-X^{-1}=(1+t)^2/t\). For a label set \(T\)
put
\[
  W_T=\bigcap_{i\notin T}\ker\lambda_i,\qquad
  h(T)=\dim W_T-\tfrac12\operatorname{rank}(\Omega|_{W_T}).
\]
In the binary formula collect coefficients before substituting
the powers of \(X\). This gives
\[
 D^g V(t)=\sum_T X^{m(T)} P_T(D),\qquad
 P_T(D)=\sum_{B\subseteq T}(-1)^{|B|}D^{h(T\setminus B)},
 \qquad m(T)=\sum_{i\in T}m_i .                                \tag{1}
\]
Adding a label raises \(h\) by zero or one, by restriction
to a subspace of codimension at most one. Thus \(\deg P_T\le h(T)\).
If some label of \(T\) vanishes on \(W_T\), then \(P_T=0\)
by toggling that label in \(B\). Call \(T\) supported when
none vanish. Equivalently its complement is a **flat**, a set
containing every label in its span.

Suppose \(T\) is supported and \(W_T\) is isotropic for
\(\Omega\), meaning the form vanishes on pairs from \(W_T\).
Write \(h=\dim W_T\) and \(s\) for the number of distinct
restrictions to \(W_T\) of labels in \(T\). Then
\[
                P_T(D)=D^h-sD^{h-1}+O(D^{h-2}).                \tag{2}
\]
Indeed the degree drop for \(B\) is the rank of its
restrictions. Rank one means choosing a nonempty subset of
a single restriction class, contributing \(-1\) for each
class. The formula includes \(T=\varnothing\), with \(h=s=0\).
The corresponding contribution to \(V\) starts with
\[
    (-1)^{m(T)}t^{m(T)+g-h}
       \big(1-(2(g-h)+s)t+O(t^2)\big).                         \tag{3}
\]

## A test on the negative cycles

**Theorem 2.** Let \(N,P\) be the negative and positive labels.
Suppose
\[
  m_i\ge2\quad(i\in P),\qquad
  N\text{ is supported},\qquad \Omega|_{W_N}=0 .
\]
Then **\(V\ne1\) if \(\Omega\) is nonsingular**. Negative
totals can have magnitude one. In general, if \(V=1\), all
of the following are necessary.

* \(W_N\subseteq\operatorname{rad}\Omega\) has dimension
  \(h>0\), and the distinct restrictions of the negative
  labels form a basis of \(W_N^*\).
* The positive labels are independent and every one has
  total **two**.
* The sum of the negative magnitudes is \(g-h\). Each
  restriction class has at least two odd totals. Thus
  \(g\ge3h\), or \(g\ge7h\) if all magnitudes are at least two.

To prove this, use \(h,s\) from (2) for \(T=N\). Only (3)
for \(N\) can contribute at its first order. Deleting any
negative label loses at least one degree in \(D\) since
it is nonzero on \(W_N\) and the form there is zero.
It also costs at least one power of \(t\). Each positive
addition costs at least two powers while gaining at most
one degree. Consequently only single positive additions
can affect the next order.

Write \(c\) for the number of positive labels \(i\) of
total two for which \(W_{N\cup\{i\}}\) has dimension \(h+1\)
and is isotropic. Exactly these additions attain degree
\(h+1\), with leading coefficient one by (2). The old
restrictions remain nonzero and the new one is nonzero
by the dimension increase. Hence
\[
 V(t)=(-1)^{m(N)}t^{m(N)+g-h}
       \big(1-(2(g-h)+s-c)t+O(t^2)\big).                       \tag{4}
\]
For each counted \(i\) choose a vector in its enlarged
space reading one at \(i\). It reads zero at every other
positive label, so these vectors are independent modulo
\(W_N\). They belong to \(W_N^\perp\). Writing
\(b=\dim(W_N\cap\operatorname{rad}\Omega)\) gives
\[
                    c\le 2g-2h+b,\qquad s\ge h .
\]
Thus vanishing of the second coefficient requires \(s=h=b\)
and \(c=2g-h\). The first order requires \(-m(N)=g-h\).
If \(h=0\), support forces \(N\) empty, contradicting
\(g>0\). All counted positives are independent and already
span the annihilator of \(W_N\). No other positive label
can exist since it would vanish on the chosen vectors
and on \(W_N\), which together span \(H\).

For each restriction class choose the dual basis vector
\(v\in W_N\). Only the labels of its class read one on
\(v\). The [intersection form](jones-seifert-flow.md#the-space-and-the-two-forms)
is \(J=\Omega+\sum_i (m_i\bmod 2)\lambda_i\lambda_i^t\).
Since \(J\) is nonsingular and \(v\) is in the radical of
\(\Omega\), at least one label of the class has odd total.
Since \(J\) is alternating, there are evenly many. This
proves all the necessary conditions.

## Splitting the colors

From here on \(\Omega\) is nonsingular, equivalently the
opposite smoothing has one circle. The [tree description](jones-common-divisor.md#the-tree-and-its-paths)
identifies its inverse pairing on labels with a bipartite
graph. When all totals are even we have \(\Omega=J\).
The two sides span complementary \(g\)-spaces in the dual,
each isotropic for \(\Omega^{-1}\). Indeed each is isotropic,
and together they span the full \(2g\)-space. Pairing with
\(L\) therefore represents the labels of \(R\) faithfully by
the columns in Theorem 1.

Dually write \(H=H_L\oplus H_R\), where \(H_R\) is the
common kernel of \(L\), and conversely. These two isotropic
spaces pair perfectly. Support of \(T\) can be tested
separately on \(T\cap L\) and \(T\cap R\), by the direct
sum on labels. Also \(\sum_{m_i\ {\rm odd}}\lambda_i=0\)
since \(J\) and \(\Omega\) are alternating. This relation
holds separately on both sides.

Here is why one component suffices even for odd totals.
The component spans are mutually orthogonal and span the
dual. Hence they form a direct sum of nondegenerate spaces.
Both \(\Omega\) and \(J\) split accordingly, and the state
sum factors into Laurent polynomials by the
[tree rank formula](jones-common-divisor.md#a-polynomial-with-many-prescribed-roots).
If the product is one, each is a signed monomial. In fact
each factor has value one and derivative zero at \(X=-1\).

To see this last assertion use the notation \(H,g\) locally
for one component. At \(X=-1\), \(D=4,\ D'=0\). For any
subspace \(W\) in the binary formula we have
\[
  4^{\dim W-\operatorname{rank}(\Omega|_W)/2}
         =\sum_{v,w\in W}(-1)^{\Omega(v,w)}
\]
by summing over \(w\) first. Insert this in the state formula
and sum over states for each pair. A label reading nonzero on
at least one of the vectors forces the included weight, all
others sum to one. Thus through first order the factor times
\(4^g\) is
\[
    \sum_{v,w\in H}(-1)^{\Omega(v,w)} X^{\sum_{i\in I(v,w)}m_i},
 \quad I(v,w)=\{i:(\lambda_i(v),\lambda_i(w))\ne(0,0)\}.
\]
At \(-1\) the signs become \((-1)^{J(v,w)}\) since binary
OR is the sum of the bits and their product, and the linear
terms cancel. The sum is \(4^g\) by nondegeneracy. For each
label, the sum restricted to \(v,w\in\ker\lambda_i\) is also
\(4^g\), since that hyperplane has dimension \(2g-1\) and a
one-dimensional radical for \(J\). Its complement therefore
contributes zero to the derivative for that label. This
proves the assertion, so each monomial must be one.

## The two lowest orders as a problem on flats

For a flat \(F\) of the columns of \(R\), write \(r(F)\)
for its rank and \(s(F)\) for the number of distinct images
of the columns outside \(F\) modulo its span. Put
\[
   e(F)=r(F)+m(R\setminus F),\qquad
   \epsilon(F)=(-1)^{m(R\setminus F)} .                          \tag{5}
\]
Let \(e_0\) be the minimum. The order of \(V\) at zero is at
least \(e_0\), with coefficient the sum of the signs of the
minimizers. If \(F\) is the unique minimizer, let \(a\) count
the flats of cost \(e_0+1\). Then
\[
   [t^{e_0+1}] V =
       \sum_{e(G)=e_0+1}\epsilon(G)
       +\epsilon(F)\big(c-2r(F)-s(F)\big),\quad 0\le c\le r(F). \tag{6}
\]

In fact among the terms in (1) with no labels of \(L\), take
\(T=R\setminus F\). Then \(\dim W_T=g-r(F)\) and the number
of distinct restrictions is \(s(F)\). Apply (3).
Every supported set with some labels of \(L\) is obtained
from one such \(T\) by adding a nonempty \(S\subseteq L\).
The degree gain is at most \(\dim W_S\le |S|\). Thus the
cost increase is at least \(m(S)-\dim W_S\).

If some label of \(S\) has odd total, its coordinate occurs
in the parity relation on \(L\), so \(\dim W_S\le |S|-1\).
Otherwise every total in \(S\) is at least two. Consequently
all additions cost at least one order. Equality requires the
full degree gain \(\dim W_S\), equivalently \(W_S\) orthogonal
to \(W_T\). There are two possibilities.

1. A single label of total two supplies a coordinate vector
   in \(H_L\) orthogonal to \(W_T\). Its contribution relative
   to \(\epsilon(F)\) is one.
2. All labels in \(S\) have total one, and \(W_S\) maps
   onto the full space of even subsets of \(S\). Necessarily
   \(|S|\ge2\) by support. The relative contribution is
   \((-1)^{|S|}\) by (2).

To count the second type, embed \(H_L\) in the coordinate
space on \(L\) by reading its labels. Set \(E=H_L\cap W_T^\perp\),
of dimension \(r(F)\). On the unit labels declare \(i\sim j\)
if \(e_i+e_j\in E\). This is an equivalence relation. The
second type consists of every subset of size at least two
in a single class, since its pairs generate its even subspace,
and the parity relation forbids any larger space on that set.
For a class of size \(l\) the sum of signs is \(l-1\) by
the binomial theorem. It equals the dimension of that even
space. These spaces and the single coordinates of the first
type have disjoint supports inside \(E\). Their dimensions
sum to \(c\le r(F)\), proving (6).

Consequently, when all minimizing signs agree, Jones one
requires a unique minimizer of cost zero and
\[
                            a\ge r(F)+s(F).                      \tag{7}
\]

For the first case of Theorem 1 the positive labels in \(R\)
form a flat \(F\). Removing any of them costs at least two
per label and saves at most one rank per label. Adding any
negative costs at least one, plus a rank increase if none
of the positives are removed. Thus \(F\) uniquely minimizes,
and competitors one above it can only remove one positive of
total two whose removal lowers rank. Such columns are
independent, so \(a\le r(F)\). Since the full flat costs
\(g>0\), a zero minimum forces \(s(F)>0\), contradicting (7).

## Disjoint circuits

Suppose the minimal dependencies on \(R\) are pairwise
disjoint. The matroid splits into single independent elements
and circuits. Indeed removing one column from each circuit
gives a basis, with each removed column in the span of its
own block. Flats and costs in (5) then split independently.
Also each circuit has either all totals even or all odd, since
the sum of the odd labels is zero and the only nonempty
dependence in the block uses the whole circuit. Each independent
singleton has even total.
If the minimizing flat is unique, so is each block minimizer,
and \(a\) is the sum of the numbers of flats one above the
block minima. Ranks and the counts \(s\) add too.

In each block we show that all minimizing signs agree and,
for a unique minimum, that the contribution to \(a\) is at
most the contribution to \(r(F)+s(F)\), **strictly less
if the minimizing flat omits anything**.

For a single element the two costs are \(1\) for the full
flat and \(m_i\) for the empty flat. There is a competitor
one above minimum only when \(m_i=2\), with full minimizer.

For a circuit of size \(k\ge3\), the full cost is \(k-1\).
Every proper flat omits a set \(B\) of at least two elements,
and the cost difference from full is
\[
                        1+\sum_{j\in B}(m_j-1).                 \tag{8}
\]

* With all totals positive this difference is at least three.
* With at least two negative totals the unique best \(B\) is
  the negative set. Its difference is at most \(-3\). A cost
  increase of one can only add to \(B\) a positive of total
  two. There are at most \(k-|B|=r(F)\) choices, and \(s(F)>0\).
* With one negative \(-b\), write \(u\) for the least positive
  total. A set omitting only positives costs at least three
  above full. The best sets containing the negative omit
  it and one least positive, with difference \(u-b-1\), odd
  since \(u,b\) have the same parity. All tied best pairs
  have the same omitted weight, so their signs agree.
  If full wins, at most \(k-1\) pairs can be one above it.
  Otherwise uniqueness requires a unique least positive.
  The other pairs with the negative are at least two above
  the minimum. Larger sets containing the negative and this
  least positive cost at least three more, since any other
  positive is at least four. Thus only full can be one
  above minimum. The minimizing rank is \(k-2\ge1\) and
  \(s(F)=1\), giving strict inequality.

The full flat on all of \(R\) costs \(g>0\). A minimizer of
cost zero must omit something, so adding the block bounds
contradicts (7). This proves Theorem 1.

## Why the block estimate needs a hypothesis

Consider a simple plane graph consisting of three paths of
length two between \(v,w\), together with the edge \(vw\).
Give the path edges weight \(2\) and \(vw\) weight \(-4\).
Take the binary incidence columns. The full flat of rank four
is the unique minimizer, yet there are **at least eight** flats
one above it.

Indeed every nonempty proper cut has weight at least two.
A cut separating \(v,w\) has weight exactly \(6-4=2\).
A flat corresponds to a partition into connected parts, keeping
all edges internal to the parts. With \(k>1\) parts, summing
their cut weights shows that the omitted weight is at least
\(k\), whereas the rank loss is only \(k-1\). This proves
uniqueness. Each assignment of the three middle vertices to
the two endpoints gives a different two-part flat of cost
one above full. This example concerns the block estimate
alone. Its positive minimum already rules out a constant
Jones polynomial one in (5).

## Checks

The [checker](../scripts/jones-signed-flats.py) tests the two
hypotheses of Theorem 1 by binary elimination and computes
the obstruction (4) for either sign choice. Its self-test
compares the predicted Laurent coefficients against the
[direct binary state sum](../scripts/jones-seifert-flow.py).
For example, on the repeated three-strand projection
\((\sigma_1\sigma_2)^k\) for \(k=4,5\), give every first
generator length one and the second generators lengths
\(-1,3,\ldots,3\) in order. The two sides are the two
bundles, each a circuit. The full flat of the second bundle
wins. Its \(k-1\) competitors one above it and the
\(k-1\) dimensions of the even subspace of the first bundle
give exact cancellation in (6). Replacing \(-1\) by \(-3\)
instead gives \(k-1\) simultaneous minimizers, and the
polynomial starts with \((k-1)t^{k-2}\).

Run `python3 -S scripts/jones-signed-flats.py --self-test`
to check these examples and the two flat criteria.
[Lean](../Proofs/JonesSignedFlats.lean) checks the dimensional
inequalities and the cost bounds. The characterization of
the contributing sets and the block decomposition are on
paper.
