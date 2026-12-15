# Localizing the extra cycle at clique separators

**Theorem (paper).** Suppose every negative crossing of a classical
knot diagram interlaces just two crossings, both positive. Form
the graph \(G\) on their distinct neighborhood pairs as in the
[cycle edge theorem](jones-cycle-edge.md). Split it into connected
components. Within a component, if deleting a clique disconnects
the graph, take the induced graph on each remaining component
together with the clique and continue recursively. The terminal
graphs are called atoms.

The Jones polynomial detects the unknot if **each atom passes at
least one** of the following tests. Different atoms may pass
different tests.

1. All vertex neighborhoods are forests.
2. On the subgraph consisting of the edges in triangles, the
   triangles form a basis of the binary cycle space.
3. The triangles are independent in the binary cycle space,
   every induced square has a hub adjacent to all four vertices,
   and there are no induced pentagons.

The [common level argument](jones-common-levels.md) adds a
fourth test, independent triangles and connected neighborhoods.

All data come from the original diagram. There is no restriction
on the other positive crossings. The splitting is a proof about
the contributions to the first five coefficients. It requires
neither a knot diagram for each atom nor factorization of the
Jones polynomial at the separating clique.

## One atom carries the excess

Each test implies triangle independence. In test 1, any nonempty
vanishing sum of triangles would give a nonempty even subgraph
in the neighborhood of a participating vertex. No graph with
independent triangles contains \(K_4\). Every clique is contained
in one of the children at a split, since distinct components
off the separating clique have no edges between them. Thus the
whole graph is \(K_4\)-free and the separating cliques have at
most three vertices.

Write \(t\) for the triangle count and \(\rho\) for cycle rank.
In a gluing along a clique \(S\) of size at most three,
\[
                     \rho-t=\sum_i(\rho_i-t_i).                 \tag{1}
\]
Indeed both \(\rho\) and \(t\) add with a subtraction for each
repeated copy of \(S\), and \(\rho(S)=t(S)\). This holds also
for disjoint components. Triangle independence passes from the
children to the union. In a vanishing sum, the triangles on any
one side apart from \(S\) itself must give a cycle supported
within \(S\). It is zero or the triangle on \(S\), either of
which forces the sum off \(S\) to be empty by independence there.
The single possible triangle on \(S\) cannot vanish alone.

Work in one connected interlacement summand. We may assume a wheel
occurs by the [forest theorem](jones-forest-neighborhoods.md).
Suppose \(c_2=c_3=0\) in \(V(e^h)=1+\sum_{j\ge2}c_jh^j\).
The [rank bound](jones-pair-twins.md#strategy-and-notation) gives
\(0\le\rho-t\le1\). If the excess is zero the
[chord height theorem](jones-chord-heights.md) applies directly
to the original summand. If it is one, (1) gives **exactly one**
atom \(Q\) with excess one. All other atoms have a triangle basis.

## Where the short cycles contribute

At excess one in the original graph, every support of an outside
positive crossing restricted to a connected component of \(G\)
is a clique. This follows from the absence of a cycle of links,
as in the [cycle edge argument](jones-cycle-edge.md#which-cycles-need-to-be-counted).
Moreover on every atom the representative chords still give a
circle graph, the restricted supports are still cliques, and
the checkerboard parity equation on every retained edge still
holds. Here we retain the original outside crossings when counting
supports. We simply omit the other pair coordinates.

Use \(R_{60}=60s_4+Y\) from the
[five-vertex table](jones-wheel-blocks.md#a-more-general-test-with-counts).
Then
\[
                        R_{60}(G)\le\sum_i R_{60}(Q_i)            \tag{2}
\]
over all atoms. Indeed an induced cycle of length at least four
lies on one side of each split. At most two of its vertices lie
in the separating clique and if there are two they are consecutive.
The remaining vertices form a connected set off the clique.
This accounts for all positive terms in (2). Every five-set lies
in at most one atom, so discarding negative terms that straddle a
split is harmless.

In an atom of excess zero every induced cycle is in the rational
span of its triangle boundaries. Hence the
[old cycle calculation](jones-cycle-edge.md#which-cycles-need-to-be-counted)
excludes pentagons and covers every square by negative five-sets
within that atom. In particular \(R_{60}\le0\) there.

For the exceptional atom \(Q\), with \(t_Q\) triangles and \(q_Q\)
diamonds, we need only
\[
            R_{60}(Q)\le60\quad\text{or}\quad
            R_{60}(Q)<48+6t_Q+30q_Q.                             \tag{3}
\]
Here is the verification for the three tests.

* For forest neighborhoods with \(q_Q>0\), use the graph estimates
  for a [cycle among pieces](jones-forest-neighborhoods.md#a-cycle-among-the-pieces)
  or a [cyclic strip](jones-forest-neighborhoods.md#a-cyclic-strip-of-triangles).
  They give the second inequality by bounding
  \(60s_4+30s_5-96b-18f\), an upper bound on the score, with
  \(b,f\) as in that proof. When \(q_Q=0\), every edge-triangle
  piece is just an edge or a triangle. The incidence graph on
  pieces and vertices has a single cycle. All induced cycles of
  length at least four follow it, using the unique edge between
  the two terminals within each piece. Thus at most one occurs
  and the score is at most 60.
* In test 2, the graph on the edges in triangles has rank \(t_Q\),
  whereas \(Q\) has rank \(t_Q+1\). Some nonbridge of \(Q\) is
  therefore outside the triangles. For \(q_Q=0\) use the preceding
  argument. Otherwise the [path count](jones-cycle-edge.md)
  gives the second inequality. Its graph inputs are triangle
  independence, the ranks, the circle representation and the
  restricted support parity above. The use of a wheel there only
  ensured \(q_Q\ge1\) and \(t_Q\ge2\).
* Test 3 gives \(R_{60}(Q)\le0\) by using one wheel per square.

By (2) and (3), \(R_{60}(G)<48+6t+30q\), since a wheel in \(G\)
ensures \(q\ge1,\ t\ge2\). The
[upper rank estimate](jones-wheel-blocks.md#reduction-and-the-upper-rank)
now gives \(c_5-6c_4<0\) on the original summand. This finishes
detection by the [unit argument](jones-sparse-negative.md#the-remaining-graphs).
In particular with connected interlacement and a wheel the
[37-triangle bound](jones-chord-heights.md#the-coefficient-estimate)
continues to hold, since vanishing through degree five forces
excess zero.

## A necessary interval condition on the exceptional atom

There is a further restriction on any remaining counterexample
with independent triangles. The exceptional atom has every edge
in a triangle, contains a four-spoke wheel and has no clique
separator. Indeed it is connected with a cycle, so even a bridge
would give a cut vertex. The wheel follows from failure of test 1
by the [two endpoint orders](jones-forest-neighborhoods.md).

On the cyclic word of that atom, mark an edge \(ij\) if there is
a consecutive string of two or three distinct letters containing
both \(i,j\) and forming a clique. Then **the unmarked edges must
form a bipartite graph**. To see this, take the chord of an
outside crossing whose support on the atom contains \(i,j\).
Removing the support, the remaining chords are each wholly on
one side of the outside chord. They must all be on the same side,
since the support is a clique and is not a separator. Thus on
the other side the consecutive letters are exactly the support,
each occurring once. This marks \(ij\). Every unmarked edge has
zero support count and hence joins opposite checkerboard bits
by [plane parity](jones-chord-heights.md#plane-parity-on-the-original-diagram).
In particular every triangle has at least one such consecutive
pair or triple covering an edge.

## An example requiring different structural tests

Form the base word by concatenating, for \(i=0,\ldots,4\),
\[
         (5+i)\ (14+i)\ ((i+1)\bmod 5)\ i\ (14+i)\ (5+i).
\]
Replace the first occurrence of 0 by the following string.

~~~text
12 20 10 13 11 19 0 10 19 12 11 13 20
~~~

Use the [pair replacement](jones-sparse-cycles.md#examples-in-every-order-from-four-on)
on 0 through 13 with internal bits zero and negative multiplicities
\[
               (16,6,6,6,6,2,2,2,2,2,3,2,3,2).
\]
The remaining letters are positive. Take checkerboard bit zero
on pairs 0 through 4 and on 10 and 12, bit one on the remaining
pairs, and opposite bits on the negatives and labels they see.

The graph has a triangle on each edge of a pentagon and a wheel
with hub 0. Every edge is in a triangle, yet the triangle count
is nine and the rank is ten. The wheel violates test 1, the rank
violates test 2, and the pentagon violates test 3. Splitting at
the hub and the five rim edges of the pentagon leaves just that
pentagon as the exceptional atom. The 95-crossing diagram gives
\[
                         V(e^h)=1+96h^4+36h^5+O(h^6).
\]

The [diagram command](../scripts/jones-sparse-cycles.py) checks
independence globally. In the case of one extra cycle it can follow
just the unique branch of positive excess at each split.
It retains the original numerical score test as well.
The [checker](../scripts/jones-clique-separators.py) verifies the
example, gluings along cliques of sizes zero through three, and
an atom with a wheel and an edge outside the triangles.

~~~sh
python3 -S scripts/jones-clique-separators.py
~~~
