# An exact order formula for trees of odd components

Take a connected simple planar graph \(P\) with nonzero
integer edge rates. Let \(T\) have a vertex for each component
of the odd-rate subgraph, including isolated vertices. Join
two components when there is at least one edge between them,
regardless of cancellation in the rates. Assume \(T\) is
a tree. There is **no bound on its size, branching or depth**.

For each edge \(AB\) of \(T\) form the matrix \(M\) of
rates between the vertices of \(A\) and \(B\), with missing
edges zero. Call the vectors of row and column sums its
margins. Assign a cost by the table.

| Cost | Condition |
| ---: | --- |
| 1 | The sum of all entries is nonzero. |
| 2 | The sum is zero but some margin is nonzero. |
| 4 | Both margins vanish. Call this pair balanced. |

**Theorem (paper).** Suppose that for each cost-two edge,
each margin has at most two nonzero entries. Then the order
at \(y=-1\) of the [all-terminal reliability polynomial](jones-reliability.md)
is **the sum of the costs**. Without this support assumption
the sum is still a lower bound. In particular with all pairs
balanced the order is exactly \(4(|T|-1)\), even for arbitrarily
large matrices.

For example, replace each vertex of any tree by one odd edge
of rate one, and each tree edge by a four-cycle of alternating
rates \(2,-2\) joining the two odd edges. The graph is planar
by successive gluings of tetrahedra along edges. All pairs
are balanced. Replacing some of the four-cycles by a single
edge of rate two gives cost one there. Replacing one by two
edges of rates \(2,-2\) with a single common endpoint gives
cost two.

**Jones consequence.** In any diagram of positive genus, a
line of antiparallel full twists moving a spanning set of
distinct binary labels cannot take one Jones polynomial
infinitely often if its graph of moving labels meets these
hypotheses. Divide the rates by their gcd before the test.
Apply the [reliability reduction](jones-reliability.md#the-graph-of-active-labels)
and use injectivity of power substitution. This is separate
from the [three-component result](jones-three-odd-components.md),
which needs neither the tree nor the margin support assumption.
The graph \(P\) in the theorem need not be series-parallel,
and its odd components can be arbitrary.

## Cutting a tree edge

As in the [expansion at the sign character](jones-odd-components.md#the-graph-calculation),
put \(y=-e^{-h}\) and divide by \(y^{\sum a_e}\).
The result \(C_P\) is the connected spanning sum with edge
weights \((-1)^{a_e}e^{h a_e}-1\). Partition each odd
component into parts, each with connected sum \(C_U(h)\).
Contract the parts. On the resulting sets of vertices, one
set per node of \(T\), use **only edges between sets**.
Their rates are block sums of the original matrices and
their weights are \(e^{h m}-1\) for the corresponding sums
\(m\). The connected spanning sum \(K\) of this last graph
contributes
\[
                        K\prod_U C_U(h)                         \tag{1}
\]
to \(C_P\), summed over the partitions. With \(l\) parts
in total and \(n\) original vertices, the internal factors at
zero have sign \((-1)^{n-l}\) if every part is connected
by odd edges. They vanish otherwise.

We work first with a fixed graph of parts. The cost of an
edge always refers to the original matrix even when contraction
kills its margin or its entire matrix. For planarity we keep
an auxiliary connected graph on each node's set, drawn along
with all nonzero rate edges. Its edges are ignored in \(K\).
This is possible for every contributing partition by contracting
the connected parts and retaining edges between parts of the
same odd component. It allows each node to be contracted to
one vertex without involving the other nodes.

Root any subtree at a node \(A\). For a partition \(\lambda\)
of the set at \(A\), let \(K_\lambda\) be the sum of weights
of spanning choices for which every connected component
meets that set and the induced partition there is exactly
\(\lambda\). Thus the one-block
value is \(K\) on the subtree. For a lone node only the
discrete partition has nonzero value, one.

All \(K_\lambda\) have order at least the sum of costs in
the subtree. To prove this, consider first the sum for
partitions refining a given \(\pi\) at the root. For each
child \(B\) take its corresponding \(K_\eta\), multiply by
\[
         \prod_{W\in\eta}\sum_{U\in\pi}
                            (e^{h m(U,W)}-1),                  \tag{2}
\]
and sum over \(\eta\). Multiply these answers over children.
Indeed each connected group below must attach to a nonempty
choice within exactly one block of \(\pi\). For cost one,
(2) costs at least one order. For cost two it costs at least
two, since for one group the linear term is the total, zero.
For cost four each factor costs two since its linear term is
a margin sum. One group gives zero identically by the other
margin. This proves the bound inductively for the refinement
sums and hence for the exact partitions by subtraction.

Write \(F,F_\lambda\) for the coefficients **at the sum of
costs**, allowing zero. On cutting a tree edge into sides
\(L,R\), root each at its exposed endpoint. Combine
\(F_{L,\lambda},F_{R,\eta}\) using the connected sum between
the groups on the two sides. A group on one side and a group
on the other have rate equal to the sum of the corresponding
matrix rectangle. The following are the complete rules.

* At cost one only one group on each side contributes. The
  answer is \(a F_L F_R\), where \(a\) is the total rate.
* At cost two there must be two groups on one side and one
  on the other. The multiplier is \(-x^2\), where \(x\)
  is the total sent by one of the two groups across the edge.
  Indeed the two rates are opposite. For one group on each
  side the connected sum is identically zero.
* At cost four both sides must have two groups, and the
  multiplier is \(-x^4\), where \(x\) is one of the four
  rectangle sums. This is the [two-side calculation](jones-odd-components.md#two-sides-and-the-fourth-powers).
  A side of size one gives zero, the \(2\)-by-\(t\) sum
  costs at least \(2t\), and two sizes at least three cost
  at least five by the tree bound.

These rules follow by choosing the edges on the two sides
before the cut edges. The connecting factor always has order
at least the cost. No higher coefficients of either side
enter. This proves the unconditional lower bound in (1).

## Balanced trees have one sign

Assume for now that all pairs are balanced. For a fixed graph
of parts we prove
\[
                            (-1)^{l-1} F\ \ge 0.                 \tag{3}
\]
The case of a lone node follows from the discrete partition
rule. A zero edge matrix makes the answer zero. Assume there
are no such matrices and at least two nodes. Every node has
at least two parts. By the cost-four rule a leaf with more
than two parts makes \(F=0\). Assume each leaf has two.

**A reduction using two parts.** Suppose a tree edge \(AB\)
has exactly two active rows \(i,j\) at \(A\), and cut it as
above with \(A\) on side \(L\). The two rows are opposite.
Let \(R'\) consist of \(R\) with a two-part leaf attached
at \(B\) carrying just these two rows. Then
\[
                 F=(F_{L/ij}-F_L)\,F_{R'}.                     \tag{4}
\]
In fact the two groups at \(A\) have to separate \(i,j\).
Every such choice gives the same fourth power for a specified
bipartition at \(B\). The sum of the coefficients for these
choices at \(A\) is precisely the difference in (4). Identifying
\(i,j\) makes a spanning choice connected if it was connected
already or had two components separating those vertices.
Parallel edge weights after identification combine by adding
rates. No counted edges internal to \(A\) can become loops.

Both new graphs have the required planar drawings. To identify
\(i,j\) use the path through a common neighbor in \(B\),
discarding the rest of the right side. To draw the two-part
leaf of \(R'\), keep the two active vertices and join them by
an auxiliary path inside \(A\), contracting its interior.
The remaining auxiliary graphs can be kept connected.

Whenever \(L\) contains more than one node, both factors
reduce to smaller trees. The induction signs of \(F_{L/ij}\)
and \(-F_L\) agree, and \(R'\) adds two parts to \(R\).
Their product gives exactly (3). We may also apply (4) if
\(R\) is a lone two-part leaf, since then \(F_{R'}=-x^4\)
is explicit. The case of two nodes already follows from the
cut rule.

**Why there is a reduction or a zero.** For three or more
nodes, take an endpoint \(A\) of the tree left after removing
all leaves, using its only node for a star. It has \(d\ge1\)
leaf neighbors, and at most one other neighbor \(B\).
Suppose each leaf matrix uses at least three rows at \(A\)
since otherwise (4) applies. Put \(p=|A|\) for the number
of parts here. The two columns of leaf \(i\) are
\(x_i,-x_i\), with \(s_i\ge3\) entries in their common
support. Retain only the bipartite graph between \(A\)
and those \(2d\) vertices. The simple planar bipartite
edge bound gives
\[
            2\sum_i s_i\le 2(p+2d)-4,
             \qquad \sum_i (s_i-2)\le p-2.                     \tag{5}
\]

On this star rooted at \(A\), the refinement sum of the
leading coefficients at partition \(\pi\) is, by (2),
\[
             \prod_i Q_\pi(x_i)^2,\qquad
       Q_\pi(x)=\tfrac12\sum_{U\in\pi}\left(\sum_{j\in U}x_j\right)^2 .
\]
Expand this product in indicators that specified pairs
belong to the same block of \(\pi\). Each factor uses at
most two indicators in any monomial since \(Q_\pi\) itself
is linear in these indicators. A factor supported on three
indices uses at most **one**. Indeed for a zero-sum triple
\((a,b,c)\),
\((a^2+b^2+c^2)^2=2(a^4+b^4+c^4)\). Hence its square
\(Q_\pi^2\) is a linear combination of separation indicators,
with coefficient \((a^4+b^4-c^4)/2\) on the first pair and
cyclically. Check the three possible partition types.

A product of \(j\) equality indicators is the refinement
test for the partition generated by the \(j\) pairs, having
at least \(p-j\) blocks. The refinement expansion is unique
by triangularity. Thus by (5) all exact coefficients on this
star vanish for fewer than two blocks. If (5) is strict
they vanish even for two blocks.

For a star the one-block coefficient was wanted, so it
vanishes. Otherwise the cut at \(AB\) needs two blocks.
We are done unless (5) is an equality. In equality, the
bipartite plane graph is connected and every face has
boundary length four. Indeed disconnected pieces could
be joined by another edge after exchanging the sides of
a piece if necessary, and Euler's inequality is sharp
only with four edge occurrences per face. The graph has
cycles since \(s_i\ge3\). The connected auxiliary drawing
of \(B\) lies in a single face of this graph, with at most
two vertices of \(A\) on its boundary. Hence the matrix to
\(B\) has at most two active rows at \(A\), so (4) applies.
This finishes the induction.

## A strict term for every balanced tree

Suppose each set in a fixed graph of parts carries an
auxiliary spanning tree with this property. For every edge
\(ij\) of that auxiliary tree, some neighboring node has
a nonzero matrix supported on exactly rows \(i,j\) at the
given node. Call it a witness. Assume also every edge matrix
is nonzero. We claim (3) is strict.

A lone node must have one part. Every leaf in a larger tree
has two parts, since its one neighbor can witness only one
auxiliary edge. With two nodes the assertion follows at
once. Otherwise choose \(A\) and its leaf neighbors as in
the proof of (5). Some leaf uses two rows at \(A\). If none
did, \(p\ge3\) but the at most one non-leaf neighbor could
not witness \(p-1\) edges.

Use (4) with that leaf on side \(R\). Its fourth power is
nonzero. If deleting the leaf preserves all witnesses in
\(L\) in the sense that every auxiliary edge still has at
least one, use strictness for \(F_L\). Otherwise the only
edge losing its last witness is \(ij\). Contract that edge.
No remaining matrix vanishes, since a matrix killed by this
contraction would itself witness \(ij\). Each other auxiliary
edge retains a witness, including on neighboring nodes since
their witnessing matrices remain nonzero and cannot acquire
new active rows there. Thus \(F_{L/ij}\) is strict in this
case. The two terms in the difference have compatible signs.
This proves the claim.

To produce such a term in (1), fix odd spanning trees inside
the original components. Cut a collection of their edges
so that **every matrix between neighboring nodes remains
nonzero** after contracting the resulting parts. Cutting
all edges works by simplicity of \(P\). Take an inclusion
minimal collection. The cut edges give auxiliary spanning
trees on the parts. Merging the ends of any cut edge must
kill at least one matrix, which witnesses just that edge.
This gives strictness. All parts are connected by odd edges,
so the internal factors at zero are nonzero. The signs in
(1) and (3) give \((-1)^{n-1}\) throughout. This proves
exactness for balanced trees.

## Combining all three costs

Delete cost-one and cost-two edges of \(T\), leaving \(b\)
balanced trees, possibly single nodes. For each cost-two edge
choose a side with nonzero margin. We sum over all such choices.
On the chosen side the two nonzero entries are \(x,-x\), at
vertices \(i,j\). On that side attach a new two-part leaf
with a four-cycle of alternating rates \(2,-2\) at \(i,j\).
Keep the new parts separate in this calculation.

For fixed partitions in (1), the leading coefficient \(F\)
is the sum over choices of
\[
  \left(\prod_{\rm cost\ one} a\right)
  \left(\prod_{\rm cost\ two} x^2/16\right)
  \prod_{\nu=1}^b F_{\nu}^{\rm augmented}.                      \tag{6}
\]
Indeed at cost one the cut rule separates the two sides
with factor \(a\). At cost two the opposite side must be
connected and the chosen side must induce two groups separating
\(i,j\), at weight \(-x^2\). The extra leaf makes exactly
that test with weight \(-16\) by the cost-four rule. If
\(i,j\) already lie in one part, this choice gives zero
on both sides. Applying these cuts successively proves (6).

The augmented trees have planar drawings even **before**
choosing the partitions. Inside each deleted branch, the
two nonzero margin vertices have a path between them with
interior in the opposite odd component. Use one incident
edge from each and an internal path there. Replace this
path in a thin strip by two parallel paths of length two,
joining their middle vertices by an auxiliary edge. For
each retained tree the deleted branches are disjoint off
that tree, since \(T\) is a tree. The strips can therefore
be taken disjoint apart from shared endpoints. Drawings of
different retained trees are needed only separately.

By (3) and (1) every nonzero contribution to (6) after the
internal factors has sign
\[
             (-1)^{n-b}\operatorname{sign}
                               \left(\prod_{\rm cost\ one}a\right).
\]
Each added leaf contributes two parts to the sign count.
For strictness fix one set of choices and apply the minimal
cut argument to each augmented tree. Give each extra leaf
just its auxiliary edge as spanning tree. Its cut is forced
since merging its two vertices kills its matrix. Thus these
cuts give legitimate partitions of the original vertices
with the extra leaf parts separate as required. The resulting
term in (6) is strict. This proves the theorem.

The [cactus formula](jones-odd-cactus.md) allows cycles
meeting at single nodes, with a square of alternating rates
at each interaction along a cycle. The remaining graph
problem includes overlapping cycles and cost-two margins
with larger support. The argument
addresses constant twist lines. It gives no conclusion about
an isolated parameter on such a line.

## Checks

The [independent partition calculation](../scripts/jones-odd-components.py)
checks orders and signs on four trees with up to ten
vertices in \(P\), including the case of equality in (5)
on both sides of an internal edge. It uses all vertex
partitions and integer arithmetic through order twelve.

~~~sh
python3 -S scripts/jones-odd-components.py
~~~

[Lean](../Proofs/JonesOddComponents.lean) checks the
four-cycle and zero-sum triple identities. The tree
induction, planar reductions and strictness proof are
on paper.
