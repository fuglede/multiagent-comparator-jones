# Shortest paths and a single negative crossing class

**Theorem (paper).** After [Gauss word erasures](jones-seifert-flow.md#simplifying-the-actual-knot)
suppose the diagram is nonempty and the negative crossings
constitute exactly one class of equal interlacement rows. Write
\(b\) for the number of these crossings, \(g\) for the genus
of the diagram's Seifert surface. One can mirror before applying
the test. No bound on \(b\) or \(g\) is assumed.

In the Seifert graph contract all but one of the negative
edges. Call the remaining negative edge \(e=uv\). Delete it and
merge parallel positive edges for the purpose of finding paths.
Let \(k\) be the distance from \(u\) to \(v\), and \(p\) the
number of shortest **vertex** paths. A loop gives \(k=0,p=1\).
Set
\[
                            E=g-1+k-b .
\]
Then the lowest power in the Jones polynomial is
\(\min(g,E)\). Its coefficient is
\[
 \begin{cases}
     1 & g<E,\\
     1+p & g=E,\\
     p & g>E .
 \end{cases}                                                     \tag{1}
\]
In particular Jones one requires **odd \(g\)**,
**\(b=g-1+k\)** and **a unique shortest path**.

There is a second test on this path. If \(g>1\) and \(V_K=1\),
the path must have two consecutive steps, each with at least
two choices of parallel crossings. More precisely, the two
sets of choices must both be split by an additional parallel
bundle at their common Seifert circle. Formula (3) below
counts how often this must happen. It follows that in this
class **every counterexample** needs all of the following.

* At least \(g+1\) crossings of the exceptional sign.
* At least four crossings interlacing each negative crossing,
  by the [two-derivative test](jones-sparse-negative.md).
* At least four distinct labels of the other sign that
  occur just once each.
* A positive graph with the specific interleaving described
  below. In particular distance zero or one suffices for
  detection, as does a simple positive graph.

For \(g=1\) use the [rank-two theorem](jones-seifert-flow.md#an-exact-test-at-rank-two).
That case can include actual unknots. The higher-genus
obstructions here use only two Laurent coefficients. They
allow singular \(\Omega\), overlapping cycles and unit lengths
of either sign. Compare the [flat tests](jones-signed-flats.md)
and the [general sign bound](jones-homfly-lift.md#the-sign-bound).
For [multiple negative classes](jones-negative-blocks.md),
compatibility at the shared Seifert circles gives an extension
and a sharp determinant estimate in the balanced case.

## The path and the circles

Use the original Seifert graph \(G\), with one edge for
each crossing. Write \(G'\) for the graph after contraction,
\(P=G'-e\), and \(P_0\) for its simple graph. Each edge of
\(P_0\) stands for a bundle of \(z\ge1\) positive edges. Put
\(\mu=|E(P_0)|-|V(P_0)|+1\).

By the [co-core pairing](jones-seifert-flow.md#reading-the-data-directly-from-the-knot)
every binary cycle uses all or none of the negative edges.
They lie on a common simple cycle, since their label is
nonzero. Thus the contracted edges form a forest and projection
induces an isomorphism on binary cycle spaces. Indeed the kernel
is zero and contraction of a forest preserves dimension.
A cycle avoiding \(e\) lifts without any negative edge. It
follows that \(P\) has no loops, is bipartite, and its parallel
pairs were already parallel in \(G\). It is connected, since
\(e\) lies on a cycle. Counting dimensions gives
\[
           2g=1+\mu+\sum_{\text{all bundles}}(z-1).             \tag{2}
\]

A simple path in \(P\) from \(u\) to \(v\) together with \(e\)
lifts to a simple cycle in \(G\). A decomposition into two or
more edge-disjoint cycles would project to such a decomposition
of a simple cycle, since the contracted forest contains no cycle.
The same reasoning applies to a loop \(e\). Hence \(b+k\) is
even by bipartiteness of \(G\).

Now suppose the shortest vertex path is unique. Lift it together
with \(e\) as above, keeping all choices of parallel positive
edges. This gives a cycle with \(b\) fixed negative edges and
\(k\) positive steps. Write \(a\) for the number of steps with
at least two choices. Call the remaining bundles of \(P_0\)
outside bundles. Any outside bundle meets the lifted cycle in
at most one vertex. Indeed a chord between two nonconsecutive
vertices of the shortest path would shorten it, and all edges
between consecutive ones belong to the step. Contracting
negative edges cannot hide an extra chord, since \(P\) has
no loops.

For each outside bundle \(B\) meeting the cycle, look at the
corresponding original Seifert circle. The sites of \(B\)
partition it into cyclic gaps. Each of the two incident
edges of the lifted cycle has a set of possible sites, a
singleton for a negative edge. Define \(q_B\) to be the
number of gaps containing **all sites of at least one of
these two sets**. For a bundle disjoint from the cycle put
\(q_B=1\). Single-edge bundles always have \(q_B=1\).

**Second coefficient.** For \(p=1\) we have
\[
 \begin{aligned}
 V_K(t)&=t^g\left(1-(1+\mu)t+O(t^2)\right)
         +t^E\left(1+\beta t+O(t^2)\right),\\
 \beta&=-\mu-a+\sum_{B\ \mathrm{outside}}(1-q_B).                \tag{3}
 \end{aligned}
\]
The two summands separate terms avoiding and using the negative
label in the independent-weight expansion. When \(E=0,\ g>1\)
the coefficient of \(t\) is exactly \(\beta\).

## The first order

Use \(X=-t,\ D=(1+t)^2/t\). In the
[label expansion](jones-signed-flats.md#coefficients-in-label-variables)
group only the negative crossings, so \(e\) has weight \(X^{-b}\)
and every positive edge has weight \(X\). This is legitimate
since all negative edge coordinates coincide. Keep the form
\(\Omega\) from \(G\) on the identified cycle space of \(G'\).

For a set \(T\) of edges of \(G'\) write \(W_T\) for its cycle
space, \(f(T)\) for half the rank of the restricted form, and
\(h(T)=\dim W_T-f(T)\). The coefficient of the weight of \(T\)
in \(D^g V\) is
\[
           P_T(D)=\sum_{S\subseteq T}(-1)^{|T|-|S|}D^{h(S)} .
\]
It vanishes if \(T\) has a bridge, by toggling the bridge,
and has degree at most \(h(T)\). When \(T\) has no bridge
and \(f(T)=0\), its first two coefficients are \(1,-s(T)\)
in degrees \(\dim W_T,\dim W_T-1\), where \(s(T)\) counts the
distinct nonzero edge restrictions on \(W_T\). Indeed deleting
a nonempty subset of one restriction class drops dimension by
one and these are all such deletions.

Write \(r(A)\) for the incidence rank of the positive edges
\(A\) in \(T\), the size of a spanning forest. For \(T=A\)
the order after division by \(D^g\) is at least \(g+r(A)\).
For \(T=A\cup\{e\}\) we can suppose that \(A\) connects
the endpoints of \(e\), since otherwise \(e\) is a bridge.
The order is then at least
\[
             g-b-1+r(A)+f(T)\ \ge\ E .                         \tag{4}
\]
Here \(r(A)\ge k\) because the connecting path alone has
at least \(k\) edges.

At rank \(k\), \(A\) consists of nonempty subsets of the
bundles of a shortest path and no other edges. Indeed a
shortest path has no chord in the simple graph. All the
lifted cycles from these choices lie in one cyclic block
of \(G\), since they share a negative edge. They span \(W_T\):
one path cycle and the differences obtained by changing
one choice generate the whole space. The form \(\Omega\)
vanishes within a cyclic block by the
[planar disk argument](jones-genus-two-blocks.md#the-attachment-and-the-projection).
Thus \(f(T)=0\), and all chosen edges lie on cycles.

Selecting \(l_i\ge1\) edges at step \(i\) gives leading sign
\((-1)^{\sum l_i-b}=\prod_i(-1)^{l_i-1}\).
The alternating sum over the nonempty subsets of each bundle
is one. This proves that each shortest vertex path contributes
one at order \(E\). The empty set contributes one at order
\(g\) on the side avoiding \(e\). This proves (1).

## Computing the next order

For the terms avoiding \(e\), the empty set gives \(-2g\)
at order \(g+1\). The other contributions come from a subset
of at least two parallel positive edges. Their cycles are all
in one block. The alternating sum over the choices from a
bundle of size \(z\) is
\(\sum_{l\ge2}(-1)^l\binom zl=z-1\). Equation (2) gives
the first part of (3).

For the terms containing \(e\), take the unique path. First
stay at rank \(k\). Then
\[
  h=1+\sum_i(l_i-1),\qquad s=1+\sum_{i:\ l_i\ge2}l_i .
\]
Indeed every singleton selection reads the same coordinate
as \(e\). All the edges in the larger selections can be
distinguished by the individual path cycles. Relative to the
leading sign the next coefficient is \(2h-2g-s\).
With the alternating weights above, the sum of \(l_i\) is
one for \(z_i=1\) and zero otherwise by differentiating
the binomial formula. The sum of the indicator of \(l_i=1\)
is \(z_i\). Consequently the rank-\(k\) terms contribute
\[
                   1-2g+\sum_{\text{steps}}(z_i-1)-a .         \tag{5}
\]

At rank \(k+1\), every connecting simple path must still
have length \(k\), by bipartiteness of \(P\). Thus the chosen
edges contain the unique path, with nonempty selections at
its steps. Any other edges must come from **one** outside
bundle. To see this, contract the path. The remaining positive
edges have rank one, so they are parallel after contraction.
A new vertex cannot have neighbors at two different vertices
of the path. Neighbors at distance one are forbidden by
parity, at distance two give another shortest path, and at
larger distance give a shortcut. This proves the assertion.
At least two edges of the outside bundle must be chosen
to avoid a bridge.

Fix the selections on the path. At a shared Seifert circle,
call the sites used by these selections and the fixed negative
edges on the cycle active. A pair of outside edges is
orthogonal to the path space precisely when its two sites
belong to the same gap between active sites. In fact the two
cycles meet only at this disk, and the mod-two intersection
is alternation of their ends. All pairs of active sites with
one from each of the two incident steps occur on path cycles.
They span the even subsets of the active sites, since they
are the edges of a connected complete bipartite graph. Hence
a cut by two outside sites has even intersection with every
path cycle exactly when it puts all active sites on one side.

The outside cycles themselves are isotropic. Therefore to
attain order \(E+1\) in (4), the selected outside sites must
all belong to a single gap between active sites. Each gap
holding \(j>0\) outside sites contributes \(j-1\) after summing
the signs for selections of size at least two. The total is
the number of gaps **between consecutive outside sites**
containing no active site. For a bundle disjoint from the
cycle the corresponding sum is just \(z-1\).

Finally sum over the path selections. For a specified gap
between outside sites, the sum with the gap required empty is
zero if it contains a fixed negative site or all choices of
a positive step. Otherwise it is one, by taking the alternating
sum over the remaining nonempty choices independently. Thus
an outside bundle contributes \(z-q_B\). Add these contributions
to (5) and use (2) to obtain (3).


## Consequences for Jones one

Suppose \(g>1\) and \(V_K=1\). By (1), \(E=0,\ p=1\).
We claim \(\mu+a>0\). Otherwise \(P_0\) is a tree and each
path step is a single edge. If \(k>0\), every such edge reads
the same cycle coordinate as \(e\), contradicting that all
crossings of that label are negative. If \(k=0\), the negative
cycle is fixed. Each \(q_B\ge1\), so (3) would require every
\(q_B=1\). Thus every outside cycle pairs trivially with
the negative cycle. Indeed the only other cycles needed for
a basis are parallel pairs, and the two fixed negative sites
lie in one gap of each attached bundle. The negative cycle
would be in the radical of \(\Omega\), and also of \(J\),
since its support is disjoint from all these pairs and \(b\)
is even. This contradicts nondegeneracy.

Thus
\[
      \#\{B:q_B=0\}=\mu+a+\#\{B:q_B=2\}>0 .                    \tag{6}
\]
A zero requires both incident steps to have several choices.
In particular \(k\ge2,\ a\ge2\) and at least two outside
bundles must have \(q_B=0\). Each edge of a multiple step
occurs on a cycle with any chosen alternative from the next
step, and changing its own choice avoids it. More explicitly,
a path cycle using that edge distinguishes it from all
other edges of its step and all outside edges. To distinguish
it from any other step or negative edge, choose a path cycle
avoiding it and using the other edge. Hence each edge of
each multiple step is the sole crossing of its label.
This proves the stated consequences.

## The second coefficient can cancel

Here is a genus-five example, using crossing names starting
at zero. Take a path of six negative single edges \(0,\ldots,5\).
Connect its endpoints by two positive steps in series, with
two and seven parallel edges respectively. Attach two more
vertices to the middle circle of these steps by pairs of
positive edges. The oriented cyclic orders on the Seifert
circles are
\[
\begin{gathered}
 (0,6,7),\quad (5,8,9,10,11,12,13,14),\quad
 (i,i+1)\quad(0\le i<5),\\
 (6,17,15,7,8,9,16,10,18,11,12,13,14),\quad
 (15,16),\quad (17,18).
\end{gathered}
\]
For a drawing, arrange the eight circles of the long cycle
as disjoint disks in a ring, with alternating orientations.
Use adjacent parallel bands for the two multiple steps.
The two extra circles go inside the middle disk, attached
by the nested pairs of sites shown in its order. Orient
them so adjacent arcs at the bands are coherently parallel.
Reconnecting across the bands gives one component, as can
also be checked by following the cyclic successor at the
other end of each edge.

Here \(g=5,\ b=6,\ k=2,\ \mu=0,\ a=2\). Both outside
bundles have \(q_B=0\). The [checker](../scripts/jones-one-negative-class.py)
includes the Gauss word and gives
\[
                      V(t)=1+3t^3-8t^4+O(t^5)
\]
by the full binary formula. Thus the first two coefficients
alone leave a genuine cancellation case.

## Verification

Run the following checks and a three-strand example.

~~~sh
python3 -S scripts/jones-one-negative-class.py --self-test
python3 -S scripts/jones-one-negative-class.py 3 -1 2 -1 2 2 2 2 2
~~~

The checker uses shortest paths and the cyclic orders read
from the word. Only the small self-tests expand the state sum.
[Lean](../Proofs/JonesOneNegativeClass.lean) checks the order
bounds, leading sign, bundle contributions and the numerical
consequence of (6). The graph and surface arguments are on
paper.
