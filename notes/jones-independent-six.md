# Independent crossing labels through genus six

**Theorem.** Suppose a knot diagram of positive Seifert genus
\(g\) has linearly independent distinct nonzero rows of the binary
interlacement matrix and every such class has nonzero signed
total. If \(V_K=1\), then

* \(g\ge7\), and
* either sign, if represented by just five classes, has sum
  of absolute signed totals **strictly below** \(g\).
  In particular for \(g\le10\) there must be at least six
  classes of each sign.

This is a paper proof with small finite tables. The
[table checker](../scripts/jones-independent-six.py) evaluates
subset polynomials on at most nine vertices. Neither twist lengths
nor whole diagrams are searched. As a consequence, a counterexample
of diagram genus six needs at least **thirteen** distinct nonzero
rows after the [geometric erasures](jones-seifert-flow.md#simplifying-the-actual-knot)
if applied to exhaustion and they leave genus six. Indeed the
rows have rank twelve and the erasures remove classes of signed
total zero.

## Local coefficients

Use the [two trees and Laurent formula](jones-independent-signs.md).
There are \(2g\) classes, the vertices of a bipartite graph with
invertible binary cross matrix \(R\) of size \(g\). This graph
is the **inverse** interlacement matrix on representatives.
Let \(P\) consist of all classes of a chosen sign, \(p=|P|\).
Each vertex has even length \(m_i\ge2\), the absolute value of
its signed total. Call length two short. Write \(m(S)=\sum_{i\in S}m_i\).
For a vertex set \(T\), let
\[
 h(T)=|T|-\operatorname{rank}_{\mathbb F_2} R_T,\qquad
 G_T=\sum_{U\subseteq T}(-1)^{|U|}(2-z-z^{-1})^{h(U)} ,
\]
where \(R_T\) is the rectangular submatrix on the two colors
in \(T\). Jones one requires
\[
       \sum_S(-1)^{|S|}z^{m(S)} G_{P\triangle S}
                    =(-1)^p z^{m(P)}(2-z-z^{-1})^g .           \tag{1}
\]
Mirroring allows either choice of sign.

Put \(d=h(P)\). For a set \(S\) of toggles let \(a_j(S)\)
denote its summand's coefficient at \(z^j\), with its sign.
A toggle deletes an original vertex or adds an outside one.
A deletion cannot raise \(h\) and an addition raises it by at
most one. In particular
\[
  a_j(S)=0\quad\text{if}\quad
  j<m(S)-\min(g,d+|S\setminus P|).
                                                               \tag{2}
\]
We give details for reproducing all small integer tables.
For \(T=P\triangle S\), \(l=m(S)-j\ge0\), use
\[
 a_j(S)=(-1)^{|S|+l}
     \sum_{U\subseteq T}(-1)^{|U|}
              \binom{2h(U)}{h(U)-l}.                           \tag{3}
\]
Take a binomial with negative lower index as zero. This follows
by expanding \(-z^{-1}(1-z)^2\) in (1). For tables involving
short toggles alone set \(m(S)=2|S|\).

For clarity, these are the loops needed for a local table.
Represent the original matrix by its tuple of binary rows, with
the low bit in column zero. For each toggle choose a deletion
index or an addition pattern on all original opposite-color
vertices. Deletion indices must be distinct. Addition patterns
can repeat. For the new rows and new columns take **all** binary
entries between them. Delete the designated original vertices
and apply (3). A sublist of toggles keeps the same entries.
The lists here have length at most three apart from explicitly
fixed vertices. This procedure includes any induced neighborhood,
even if the rest of the graph is unknown.

## The first two degrees

For \(p=5\) suppose \(m(P)\ge g\). For \(p=6\) we use only
\(g=6\), so \(m(P)>g\). In both situations the coefficients at
\(-d,1-d\) must vanish. With \(D=2-z-z^{-1}\), this requires
\[
 [D^d]G_P=0,\qquad
 [D^{d-1}]G_P=\sum_{v\notin P,\ m_v=2}[D^{d+1}]G_{P+v}          \tag{4}
\]
by [the toggle bound](jones-independent-signs.md#the-end-of-the-laurent-polynomial).
Here \(P+v\) denotes adjoining \(v\).

The following are necessary conditions from (4). A single color
is excluded by the first coefficient. For the other color sizes
the first column gives the number of rows and columns up to
exchange.

| Shape | Possibilities after (4) |
| --- | --- |
| \(4\times1\) | \(0111,\ 1111\) |
| \(3\times2\) | \(111,\ 113,\ 123\) |
| \(5\times1,\ 4\times2,\ 3\times3\) | forests only |

Digits list row masks. To verify the table take nondecreasing
tuples of the indicated length with entries below \(2^{\#\text{columns}}\).
For two columns exchange them to make at least as many 1s as 2s.
Compute \(G\) by subset ranks. Discard a nonzero top coefficient.
Whenever the next one is nonzero, every single addition has
coefficient in degree \(d+1\) either zero or of opposite sign.
Thus discard that case too. For six vertices, repeatedly remove
leaves from each remaining graph to check it has no cycle.
The [checker](../scripts/jones-independent-six.py) uses the
earlier [subset ranks](../scripts/jones-independent-signs.py)
for this step.

## Five labels

Orient the colors as in the table below. The fork is the
three-leaf star with one arm extended one edge. The two
disconnected graphs are three-leaf stars with an isolate.
The distinguished center, when present, is row zero.
Put \(q=3-d\). We compare three successive orders
\(q-2,q-1,q\). By (2) only short single toggles can change
the first, and only short singles and pairs can change the
second. At the third one must also allow length-four singles
and triples of short additions.

| Graph | Rows | Width | \(d\) | \(a_{q-1}(\varnothing)\) | \(a_q(\varnothing)\) |
| --- | --- | ---: | ---: | ---: | ---: |
| Path | \(5,6\) | 3 | 3 | 1 | \(-1\) |
| Fork | \(7,4\) | 3 | 3 | 1 | \(-1\) |
| Isolated row | \(7,0\) | 3 | 4 | 1 | \(-2\) |
| Isolated column | \(14\) | 4 | 4 | 1 | \(-2\) |
| Four-leaf star | \(15\) | 4 | 4 | 0 | 1 |

The first coefficient of the empty set at \(q-2\) is zero.
Indeed leaf deletion gives \(G_P=w\) for the trees and \(w^2\)
for the disconnected graphs, where \(w=z^{-1}-1+z\).

**Order \(q-2\).** Nonzero short singleton contributions are
all \(-1\) for the path and all \(+1\) for each other graph.
For instance for the path the new row \(3\) closes a six-cycle.
No such contribution can occur. In checking the next orders
omit these short singleton patterns.

**Order \(q-1\).** Here are the local values from (3).

* Removing the short center contributes \(-1\), since the
  remaining forest has \(d\) components. All other deletions
  contribute zero. The path has no designated center.
* A short addition contributes zero or one. On the four-leaf
  star it contributes one precisely when it is a row meeting
  three leaves.
* A short pair has nonnegative contribution. Only additions
  need checking, by (2).

This eliminates the path, since the total would be positive.
For the fork and the two disconnected graphs the center must
be short. All additions and pairs must give zero at this order.
For the four-leaf star, pairs give zero at this order. Hence
either the center is long and there is no short row meeting
three leaves, or it is short and there is exactly one such row
\(y\). Indeed for two additions to reach degree six here the
rank would have to remain one. No short new row meets all four
leaves, so the resulting star with at most two isolates has
degree at most three.

**Order \(q\).** A singleton of length four now contributes
its short value at \(q-2\), which is nonnegative. For the
short terms use the following small sums. They specify the
pairing needed when individual summands are negative. Write
\(C\) for removing the center, used only if short, and \(Y\)
for adding \(y\) when present. Call all other short toggles
ordinary. They have singleton values zero at the first two
orders.

| Short terms | Value or lower bound at \(q\) |
| --- | ---: |
| \(C\) if used | \(d\) |
| \(Y\) if used | \(-4\) |
| \(C,Y\) together | 0 |
| \(v\), plus the pairs of \(v\) with \(C\) and with \(Y\) when used | \(\ge0\) except as below |
| Pair of ordinary toggles | \(\ge0\) |
| Triple | 0 |

For the fork only, deleting column two, the inner vertex of
the extended arm, can give \(-1\) in the fourth row. For an
example of the pairing, adding a vertex isolated from the
fork gives \(-1\) at order zero. Including center removal as
well gives \(+1\) at that order. To verify the last three rows
by (3), take respectively one ordinary toggle, two ordinary
toggles, and three additions with at most one \(Y\). Omit
pairs already excluded at \(q-1\), also within triples. In
the last row only rank-preserving extensions can contribute
by (2). The procedure is implemented in the checker's
**check_small** function.

The total is at least \(-1+3-1=1\) for the fork,
\(-2+4=2\) with an isolate, and \(1\) for the four-leaf
star since \(C\) and \(Y\) cancel at this order. All violate
(1). Even if \(q=0\) and \(m(P)=g\), the required constant
term is \((-1)^{5+g}=-1\) since \(m(P)\) is even.

Thus a sign class of size five requires \(m(P)<g\).
Since \(m(P)\ge10\), the
[five-label minimum in every genus](jones-independent-signs.md#three-and-four-labels-of-one-sign-in-any-genus)
now gives six or more of each sign through genus ten.

## Six against six

At genus six we have exactly six of each sign and both graphs
are forests by (4). In the
[integral determinant matrix](jones-independent-signs.md#the-determinant-test-at-any-genus)
the two sign blocks, taken up to the overall sign on the
negative block, have diagonals \(m_i\). Changing basis signs
along each tree makes every edge entry \(-1\). If both blocks
are positive semidefinite, the [lattice theorem](jones-independent-lattices.md)
requires \(g\ge9\). Its proof uses only the sign bound for
four or fewer vertices and the genus-five argument.

Consequently at least one tree must be indefinite. For a
forest of size six this leaves just two shapes.

* Paths are positive definite. At a single trivalent vertex
  the arms have lengths \(a,b,c\) summing to at most five.
  Eliminating the arms with diagonal two subtracts
  \(a/(a+1)+b/(b+1)+c/(c+1)\le 2/3+2/3+1/2<2\).
  Two trivalent vertices require the whole tree, with two
  leaves at each. Eliminating the leaves gives the positive
  semidefinite matrix with diagonals one and off-diagonals
  \(-1\). Increasing diagonals preserves semidefiniteness.
* A four-leaf star by itself is semidefinite. Thus the
  indefinite tree is either the **extended star** with four
  neighbors at the center and one more vertex on one arm,
  or the **five-leaf star**. Its center must be short. In
  fact the elimination cost at the center is at most
  \(3/2+2/3\) or \(5/2\), respectively.

Choose that sign as \(P\). The rectangular matrices are
\((15,8)\) of width four and \((31)\) of width five. Write
\(b\) for the width, so \(d=b\). Row zero is the center.
Call the last column \(i\). For the extended star it is
adjacent to the second row, the tip.

### A forced outside row

Both trees have \(G_P=w\). At order \(1-b\) the only
contributions are \(+1\) for each short outside row meeting
every column, so there is none. At order \(2-b\) removing the
center gives \(-1\). The other nonzero singles are \(+1\)
for short new rows meeting \(b-1\) columns. Pairs are
nonnegative, and if nonzero include such a row.
For the five-leaf star, pairs cannot reach degree seven.
For the extended star the only nonzero pairs add row \(7\)
and a column. The column meets the tip and meets exactly one
of the center and row \(7\), giving \(+1\). These entries
follow from (3) on two additions, as checked by **check_first**.

Thus there is exactly **one** short outside row \(y\)
meeting \(b-1\) columns. Its addition cancels the center
deletion at this order. Up to permutation \(y=15\) in the
five-leaf case. In the extended case it is either \(7\),
missing the inner vertex \(i\), or \(11\), missing an
ordinary leaf.

### Pair the two toggles before comparing again

For a set \(S\) of other toggles and \(C,Y\) denoting the
center and \(y\), put
\[
  B_j(S)=a_j(S)+a_j(S\cup\{C\})+a_j(S\cup\{Y\})
                         +a_j(S\cup\{C,Y\}).
\]
This partitions (1) without multiplicity. For the last three
orders \((-2,-1,0)\), (2) permits only \(m(S)\le6\).
The right side is zero at all three, since \(m(P)\ge12\).
The empty set gives
\[
                    (B_{-2},B_{-1},B_0)(\varnothing)=(0,1,-2)
\]
for all three patterns of \(y\). For example for the five-leaf
star the four terms together give
\[
            w-z^2 w^5-z^2(w+w^2-w^5)+z^4w^2 .
\]

Here is the remaining local table. In the second column a
pass to the next order always assumes all terms in the
preceding nonnegative sum were zero.

| Order | Contributions other than the empty set |
| --- | --- |
| \(-2\) | All nonnegative |
| \(-1\) | All nonnegative except deleting \(i\) if short and missed by \(y\), giving \(-1\) |
| \(0\) after the forced deletion | Deleting \(i\) gives \(b+1\). Each isolated short addition gives \(-1\). All others are nonnegative. |

Here isolated means having no neighbor in \(P\cup\{y\}\).
In particular the order \(-1\) test excludes \(y=11\)
for the extended star, and forces \(i\) short in the two
other cases. The order zero entry for \(i\) is the
contribution of the singleton \(\{i\}\) to the grouped sum.
All sets, including those omitting \(i\), are still used.

For reproducibility, the following suffice to check the table
by (3). They are also the loops of **check_group**.

1. Choose one other toggle, with cost \(2,4,6\). A short new
   row meets at most \(b-2\) columns by uniqueness. For a new
   column include both choices of its entry against \(y\).
   For the three cases in order, the only possible negative
   singleton at \(-1\) after zero at \(-2\) is as follows.

   | Original rows | \(y\) | Toggle | Triple of coefficients |
   | --- | ---: | --- | --- |
   | \(15,8\) | 11 | none | |
   | \(15,8\) | 7 | delete column 3 at cost two | \(0,-1,5\) |
   | \(31\) | 15 | delete column 4 at cost two | \(0,-1,6\) |

2. For two short toggles include all mutual entries. The
   coefficient at \(-2\) is nonnegative. When it and both
   singleton coefficients there vanish, the pair coefficient
   at \(-1\) is nonnegative.
3. For the last column of coefficients it suffices to retain
   singleton patterns with \(B_{-2}=0,\ B_{-1}\le0\).
   Check pairs of costs \(2,2\) or \(2,4\) and triples of
   costs \(2,2,2\). Whenever their first two coefficients
   vanish, the last is nonnegative. Throughout one can omit
   configurations with \(h>6\) on the original vertices
   together with \(y\) and all the additions, by monotonicity.

Finally at most **two** isolated additions are available.
In the five-leaf case there is one outside column. At most
one outside row can vanish on the original five columns
because the full rows are independent. In the extended case
the center, tip and \(y=7\) have rank two on the original
four columns. The three remaining rows must supply two more
dimensions there, so at most one is isolated. The three
specified rows must themselves become independent in the
full matrix. Thus at least one of the two outside columns
meets them, leaving at most one isolated column.

The constant term is consequently at least
\[
                    -2+(b+1)-2=b-3>0 .
\]
This contradicts (1) and finishes the proof.

## Verification and scope

~~~sh
python3 -S scripts/jones-independent-six.py
~~~

The verification uses integer subset ranks and binomial
coefficients. The [Lean module](../Proofs/JonesIndependentLabels.lean)
checks selected polynomial identities and bounds used to
combine coefficients. It does not formalize the tables,
the two-tree construction or the topological theorem.
Dependent labels and independent diagrams of larger genus
remain outside this detection theorem.
