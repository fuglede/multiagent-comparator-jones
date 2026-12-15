# A degree bound at the positive pairs and the four-clique case

**Theorem (paper).** Suppose every negative crossing of a
classical knot diagram interlaces exactly two crossings, both
positive. As usual take the graph \(G\) on their distinct
neighborhood pairs, with edges for interlacement. If \(G=K_4\),
then \(V\ne1\). This allows arbitrary positive crossings
outside the pairs, including crossings interlacing one another.

Together with the [two-obstruction theorem](jones-triangle-obstructions.md)
this proves Jones detection with **at most four distinct negative
neighborhoods** under the same sign condition. In fact on any
connected interlacement summand containing a four-clique as
its entire graph on pairs the Jones polynomial is nontrivial.

We first give a highest-degree test with **no assumption on the
graph on pairs**. It works for some graphs with arbitrarily many
dependent triangles. For instance, if the outside positives
are mutually noninterlacing, it suffices that each pair have
strictly more negative neighbors than outside neighbors plus
its internal edge bit. In a diagram with vanishing second and
third coefficients this last inequality is automatic for an
octahedron on the pairs with mutually noninterlacing outside
positives. A [sharper span estimate](jones-pair-octahedron.md)
extends the octahedron result to arbitrary outside positives.

## Two bounds for a positive diagram

Take a positive diagram with connected interlacement graph
\(B\) on \(c\ge2\) crossings. Write \(v=v_2(B)\) for its
quadratic Conway coefficient, \(h\) for its diagram genus and
\(r\) for half the binary rank of the alternating form \(\Omega\)
of the [state formula](jones-seifert-flow.md#the-formula).
Let \(D\) denote the highest degree of its Jones polynomial in
\(t\). We will use
\[
 c\le2v+2,\qquad
 0\le\delta(B):=c+h-r-D\le\max(0,2v-3).                         \tag{1}
\]

### The number of crossings

Use induction, with the [positive comparison conventions](jones-positive-comparison.md#plane-words-and-two-counts).
If there are twins, two vertices with the same neighbors apart
from one another, remove the two-crossing twist as in the
[twin argument](jones-positive-comparison.md#removing-two-crossings-at-once).
For degree \(2d\) at either twin the decrease in \(v_2\) is
\(d\). If the remainder has \(k\) isolates and \(l\) components
with edges, \(k+2l\le2d\). Indeed all isolates were common
neighbors, and at least two members of each other component
were common neighbors. A singleton attachment would contradict
even common-neighbor counts between a twin and a neighbor of
the attachment in that component. Thus
\(c\le2+k+2l+2(v-d)\le2v+2\).

Otherwise the minimum degree \(2d\) is at least four, since the
neighbors of a degree-two vertex would be twins. Smooth a
minimum-degree crossing \(w\) as in the
[smoothing argument](jones-positive-comparison.md#smoothing-a-minimum-degree-crossing).
Its \(2d\) neighbors \(K\) are the mutual crossings of the two
curves. On separating the curves the remaining graph \(J'\)
has no isolates. An isolate would see all of \(K\) by minimum
degree and would be a twin of \(w\).

If \(J'\) has \(l\) components, there are at least \(6l\)
edges between \(K\) and \(J'\). Indeed every vertex of \(J'\)
sees evenly many members of \(K\), by the nonedge to \(w\).
In any component at least two vertices must meet \(K\),
by the same singleton argument as above. If just four edges
occur, two vertices each see two members of \(K\). Every other
vertex of that component sees both of these vertices or neither.
To check this, for an unattached vertex adjacent to one, apply
common-neighbor parity with each member of \(K\) meeting that
one. It must see the second vertex and their two sets in \(K\)
must agree. Such an unattached neighbor exists by connectivity
and even degrees in the component. This gives twins, impossible.

Let \(2R\) be the number of edges from \(K\) to \(J'\), and \(M\)
the mixed edges inside \(K\) starting at the overpass of \(w\).
Of the \(d^2\) possible mixed edges there, each absent one
requires an extra incident edge to \(J'\) at each end by
minimum degree. Thus \(R\ge d^2-M\). By the
[mixed-edge count](jones-positive-comparison.md#the-remaining-local-inequality),
\(2v=2v_2(J')+d+M+R\). Since
\(M+R-2l\ge M+R/3\ge d^2/3\ge d-1\), induction gives
\[
 c\le 1+2d+2v_2(J')+2l\le2v+2.
\]

### The loss at the top degree

In the binary state formula with \(X=-t\) and \(q=2-X-X^{-1}\),
the lowest power of \(t\) is \(h\) with coefficient one.
Indeed the empty state gives this term. Any nonempty set of
crossings has a nonzero label, so its switch count exceeds
the dimension of the space supported there. To see the strict
inequality, the supported vectors inject into the coordinates
of those crossings and have even weight. This also works for
a single crossing. At infinity every product of crossing weights
has degree at most \(c\). The dimension minus half the restricted
rank is at most \(2h-r\), by monotonicity on subspaces. This
gives \(D\le c+h-r\). For \(r=0\) the top term is unique since
omitting even one crossing imposes a nonzero equation on the
full space.

The span \(D-h\) is at least four unless \(v=1\). Indeed
\(V(1)=V(\zeta_3)=1\) for a primitive cube root by \(q=1\)
at the latter point and the usual normalization at one.
If the span is at most three, write
\(V=t^h(1+a t+b t^2+e t^3)\). The coefficient sums by exponent
modulo three are \(1,0,0\). Thus the possibilities for
\((a,b,e)\) according as \(h\) is \(0,1,2\) modulo three
are \((0,0,0),(0,1,-1),(1,0,-1)\).
The last is excluded by [reality at \(\mathrm i\)](jones-maximal-dimension.md#a-sign-for-a-single-twist-at-the-fourth-root).
Since \(h>0\), \(V'(1)=0\) leaves only the second with \(h=1\),
giving \(v=1\). In the short-span case \(c\le4\), so for
\(r\ge1\) already \(c-r-(D-h)\le0\). Otherwise use
\(c-r-(D-h)\le2v+2-1-4\) for \(r\ge1\). This proves (1).

## The degree test

Work on a connected interlacement summand containing \(n>0\)
negative neighborhoods. Write \(J\) for the graph on the positive
crossings outside the pairs, and \(B\) for its components with
edges. These are positive knot diagrams by
[smoothing one negative per pair](jones-positive-comparison.md#a-cycle-rank-obstruction).
Use \(h_B,r_B,D_B\) as in (1). At pair \(i\) put

* \(b_i\) for its negative multiplicity and \(\chi_i\) for
  its internal edge bit,
* \(l_i\) for the number of its neighbors in \(J\), counting
  each crossing once, and \(l_i^0\) for the number among them
  isolated in \(J\),
* \(d_i=\deg_G(i)\), \(x_i=(2d_i+l_i+\chi_i-b_i)/2\),
  and \(T_i(B)\) for its neighbor set in \(B\).

A nonempty \(T_i(B)\) has at least two elements, again by
parity at a vertex of \(B\) next to a hypothetical singleton.
Define
\[
 \begin{aligned}
 w_i&= b_i-\chi_i-l_i^0-\sum_{B:T_i(B)\ne\varnothing}\delta(B)\\
    &=2(d_i-x_i)+\sum_{B:T_i(B)\ne\varnothing}
                                 \big(|T_i(B)|-\delta(B)\big).
 \end{aligned}                                                    \tag{2}
\]
Any upper bounds for the losses in (1) can be used in place
of their actual values.

**Degree theorem.** If all \(w_i>0\), then
\[
             \deg_t V=2n+\sum_B D_B                              \tag{3}
\]
and its leading coefficient is the product of those of the \(B\).
In particular \(V\ne1\).

Here is a version allowing ties. Suppose \(w_i\ge0\), and
each vertex with \(w_i=0\) sees only isolates of \(J\) among
its outside neighbors. On these vertices take the induced graph
of \(G\) and also join any two vertices with a common outside
neighbor. Multiply the predicted coefficient in (3) by
\[
             \sum_{S\ \mathrm{independent}}(-1)^{|S|}             \tag{4}
\]
in this graph, including the empty set. This gives the coefficient
at the degree in (3), which is an upper bound whether or not
that coefficient vanishes.

### Proof by summing the pair colors

Take the [binary label basis](jones-checkerboard-lift.md#construction-from-the-crossing-word)
consisting of one member \(\alpha_i\) and one negative \(\beta_i\)
per pair and a basis from each \(B\). Indeed on these crossings
the pairing of labels has matrix
\[
          \begin{pmatrix}G&I&T\\I&0&0\\T^t&0&P\end{pmatrix} ,
\]
where \(P\) is the nonsingular block diagonal pairing on the
chosen bases of the \(B\), and \(T\) records adjacencies to
them. The matrix is nonsingular and the full rank is
\(2n+2\sum h_B\), by eliminating the pair coordinates first.
The other member of each pair has label \(\alpha_i+\chi_i\beta_i\).
Each outside label is its label on its own component plus
some \(\beta_i\)'s, only from incident pairs. An isolate has
just the sum of its neighbors' \(\beta_i\)'s.

Use the [color interpretation](jones-sparse-cycles.md#summing-out-one-coordinate-per-pair)
at \(q=2^k\), on the negative real branch \(X\to-\infty\).
The inverse pairing plus the sum of outer products of labels
gives the character form. Its only entries at \(\alpha_i\)
are \(1+\chi_i\) against \(\beta_i\). On the component coordinates
it restricts to the separate forms \(\Omega_B\), and only
incident pairs can have character couplings to \(B\). All
of these claims follow by inverting the displayed matrix,
whose inverse has the component block \(P^{-1}\) and
the pair-to-component blocks zero and \(TP^{-1}\).

After summing \(\alpha_i\), the two possible weights at
\(\beta_i\) are
\[
      H=X^2+C\quad\text{at zero},\qquad
      C X^{-(b_i-\chi_i)}\quad\text{otherwise},\qquad
      C=(1-X^2)/q .
\]
Fix the set \(S\) of nonzero pair colors. The \(q-1\) choices
at each such site give an absolute bound of order
\(|X|^{2-(b_i-\chi_i)}\), since \(q\) and \(|C|\) grow linearly.
A zero site has order two. An outside isolate contributes at
most one power if it sees \(S\) and none otherwise.

An untouched component \(B\) gives exactly \(V_B(t)\).
For a component meeting \(S\), uniformly in the chosen pair
colors, its conditional sum has growth at most
\[
                           O(|X|^{c_B+h_B-r_B}).
\]
To verify this, expand its \(c_B\) positive weights as
\(X+(1-X){\bf1}_{\text{label zero}}\). The equations on its
own coordinates can now be affine. For each bit they give
either the empty set or a translate of the same linear space
\(U\). The character on it has the original bilinear part
and possibly extra linear terms. Its sum has magnitude at
most \(2^{\dim U-\operatorname{rank}(\Omega_B|_U)/2}\).
Indeed square the absolute value and sum over differences
of the two arguments. Only differences in the radical can
survive by character orthogonality. Raising to the \(k\)-th
power gives at most \(q^{2h_B-r_B}\), and the normalization
divides by \(q^{h_B}\), proving the bound.

Combining, the growth exponent for \(S\) is at most
\(2n+\sum_B D_B-\sum_{i\in S}w_i\). Counting one component
loss several times only weakens the bound. The empty set
contributes \(H^n\prod_B V_B(t)\), with \(H\) monic of degree
two at infinity. Comparing along the infinite sequence of
real evaluations suffices since the answer is Laurent.
This proves (3).

For a tie, no two members of \(S\) can share an outside isolate,
since this would have counted its power twice. The pair character
form on such a set is just the adjacency matrix of \(G[S]\).
Indeed the selected vertices have zero rows in \(T\), and
no outside label uses two of them. A nonzero form loses at
least one power of \(q\) in the character sum over all colors.
Removing the assignments with some zero color also costs at
most \(O(q^{|S|-1})\) in absolute value. Thus only independent
sets in (4) contribute at the top degree. For each of these
the isolate powers are attained exactly and the character is
trivial. The leading sign per active vertex is minus from
\((q-1)C=1-H\). This proves (4).

## How to use the first two derivatives

Continue with a connected summand, and suppose \(v_2=v_3=0\).
Let \(m\) be the number of edges and \(t_3\) the number of
triangles of \(G\). For connected \(G\), write \(s=t_3-m+n\).
The [second coefficient](jones-sparse-negative.md#several-negative-classes)
and [variation identity](jones-pair-twins.md#strategy-and-notation)
give, with \(v=\sum_B v_2(B)\) and \(f(x)=(x-1)(x-2)/2\),
\[
             \sum_i x_i=m-v,\qquad \sum_i f(x_i)\le s.           \tag{5}
\]
These two conclusions hold even for dependent triangles.
In particular \(x_i+v\le t_3+1-f(x_i)\), by
\(x_j\ge1-f(x_j)\) on the other vertices.

Using the losses in (1), we have the convenient estimate
\[
           w_i\ge2(d_i-x_i)-\max(0,2v-5).                       \tag{6}
\]
Indeed each incident component has at least two attachments
and the positive parts of \(2v_2(B)-5\) sum to at most the
stated positive part. For example, on the octahedron \(s=2\)
so all \(x_i\le3\). All degrees are four. This proves detection
on this graph whenever \(v\le3\), or whenever every component
of \(J\) has at most four vertices, since each such component
with edges is a triangle or square of loss zero.

## When the graph on pairs is a four-clique

Now \(n=4,m=6,t_3=4,s=2\). Thus every \(x_i\) is in
\(\{0,1,2,3\}\). For \(v\ge3\), (6) gives
\(w_i\ge11-2(x_i+v)\ge1\). For \(v\le2\) it gives strict
positivity unless \(x_i=3\). So suppose \(x_o=3\). Among
the other three values at most one can be outside \(\{1,2\}\)
by (5). Their sum is \(3-v\), so \(v\le1\).

* For \(v=0\) the outside crossings are all isolated in \(J\).
  The full variation identity has equality
  \(\sum f(x_i)=2\), since there is no nonedge inside a support.
  The values are \(3,2,1,0\).
* For \(v=1\) the values are \(3,1,1,0\), already using the
  full allowance of two. There is one component of \(J\) with
  edges. By (1) it is a triangle or square, and it meets just
  one pair since two would give a further link in the variation
  identity. If it meets \(o\), its zero loss and at least two
  attachments make \(w_o>0\) as required. Otherwise apply the
  [leaf substitution](jones-sparse-triangle.md#a-new-leaf-in-the-binary-calculation).
  The new leaf has \(x=2\) and its parent has \(x=0\) or 1.

### The fourth coefficient in the exceptional cases

Both remaining calculations use a four-clique, with possibly
the one extra leaf. Put \(r_i=x_i-1\), now including any new
vertex. As in the
[centered expansion](jones-many-triangles.md#the-reduced-color-sum),
let \(a_e\) count all outside labels using both ends of \(e\),
and \(k_\Delta\) all labels using the three vertices of a
triangle, **including** any labels on all four. Singleton
labels are absorbed into the signed negative lengths, which
keeps \(x_i\) fixed. Write
\[
 b_\Delta=\sum_{e\subset\Delta}a_e-2k_\Delta,\qquad
 Q_a=\begin{cases}0&a=0,\\ 3(a^2-1)/4&a>0.\end{cases}
\]
By the [auxiliary bipartition](jones-sparse-triangle.md#the-two-ways-to-pay-for-a-triangle),
each nonzero length is odd, and every triangle has either
one or three positive lengths. Hence \(b_\Delta\ge1\), since
each of the three lengths dominates \(k_\Delta\).
We claim
\[
 [h^4]V(e^h)=-12-18+
   \sum_{\Delta}\left(3b_\Delta-9+12\sum_{i\in\Delta}r_i\right)
   +\sum_{ij\in E}\left(Q_{a_{ij}}-12r_i r_j\right).             \tag{7}
\]

Here are details of the extension to the four-clique.
The [vertex and path calculation](jones-triangle-tree.md#rooting-at-the-zero-of-x)
uses \(\sum x_i=m'\) and \(\sum_i\binom{x_i}2=4\), where
\(m'\) includes the leaf edge if present. In the notation there,
the scalar at \(x=0,1\) is one. At \(x=2\) it is \(Z_2/Z^2\),
and at \(x=3\) it is \((Z_2/Z^2)^3(1-12h^4+O(h^5))\)
by substitution. This gives one scalar per triangle and the
first \(-12\) in (7). Through degree four the insertion
and length terms are unchanged, since they use at most one
triangle at a time or a single edge.

A label on four vertices can be treated by first replacing
it by its six divided pair weights as in the
[triple calculation](jones-many-triangles.md#triangles-and-marks).
On at most two nonzero colors the replacement is exact.
On exactly three, its correction is that for the indicated
triple, contributing \(-6\) in degree four per label. For
four nonzero colors only the constant term of the correction
could enter at degree four. It vanishes. At \(q=4,X=-1\)
the function \({\bf1}_{y\ne0}\) modulo two on two bits is
\(y_1+y_2+y_1y_2\). Its value on a sum minus the individual
values is the sum of its pairwise polarizations. This gives
exactly the product of the divided pair weights at this order.
The use of four colors is legitimate by
[regularity of the character sums](jones-sparse-triangle.md#which-terms-survive).
This proves the stated convention on \(k_\Delta\).

Finally the spanning selections of centered edges of minimum
degree two on the four-clique are three squares, six copies
of the graph with one edge missing, and the full clique.
By the [three-color rule](jones-many-triangles.md#other-cycles-and-their-intersections),
a selection with \(j\) edges contributes \((-2)^j/16\) times
its proper three-coloring count. The respective counts are
18, 6 and 0, giving \(3\cdot18-6\cdot12=-18\).
This exhausts the terms of order four and proves (7).

On the four-clique the two lists of \(r_i\)'s give

| Values | \(\sum r_i\) | \(\sum_{ij}r_i r_j\) on the clique | Lower bound in (7) |
|---|---:|---:|---:|
| \(2,1,0,-1\) | 2 | −1 | 30 |
| \(2,0,0,-1\) | 1 | −2 | 6 |

Indeed each vertex occurs in three triangles, all \(Q_a\)
are nonnegative and the possible extra leaf edge contributes
a nonnegative amount since its parent has \(r_i\le0\).
Thus the fourth coefficient is positive in both cases.
This proves the theorem, using [multiplicativity and the unit argument](jones-sparse-negative.md#the-remaining-graphs)
if other interlacement summands are present.

## Complete graphs and checks

The [fifth coefficient theorem](jones-complete-pairs.md) proves
detection for every complete graph on at least three pairs with
mutually noninterlacing outside positives. The examples below
also have a prescribed top term.

For every \(n\ge7\), take a complete graph on \(n\) pairs
with one outside positive crossing seeing every pair.
Begin with the list \(0,1,\ldots,n-1\) for the \(x_i\).
Put \(a=n-7\) and replace \(a+1,a+2,a+6\) by
\(a,a+4,a+5\). Both the sum and the sum of squares are
unchanged. Thus the [two counts](jones-sparse-triangle.md#the-two-ways-to-pay-for-a-triangle)
give \(v_2=v_3=0\), since \(\sum x_i=\binom n2\) and
\(\sum\binom{x_i}2=\binom n3\).
Every \(x_i\le n-2\). Choose \(\chi_i=0\) and
\(b_i=2n-1-2x_i\). All margins are positive, so the top
term is \(t^{2n}\).

To realize the example write the same list of \(n\) letters
and one outside letter twice. Replace the first occurrence of
letter \(i\) by its \(b_i\) negatives in order, the two pair
members, and the same negatives in reverse order. Replace its
second occurrence by the pair in reverse order. The resulting
\((n+1)^2\)-crossing word satisfies the
[plane word test](jones-sparse-negative.md#sharpness-and-verification).
All degrees are even. A nonedge has evenly many common
neighbors. Two members of different pairs have an odd number
of common neighbors, due to the outside letter, and each
other edge has an even number. Give the pair members one
checkerboard bit and all remaining crossings the other.

The [degree checker](../scripts/jones-pair-degree.py) is called
by the [diagram checker](../scripts/jones-sparse-cycles.py) when
the triangle test fails. It reports (2) using upper bounds on
the losses. For (4) it uses an interval recursion on the chord
word when common neighbors add no extra edges. A noncrossing
selection either omits the last chord or splits into selections
inside and to the left of it. The checker skips this optional
test when there are extra edges. A zero factor allows the
degree to fall and gives no conclusion by itself.

For the [two classical examples](../scripts/jones-triangle-obstructions.py),
we get \(c_4=30\) at 26 crossings and top term \(t^{12}\) at
54 crossings. In the first example the actual highest degree
is three, down from eight. The tests compare against full
binary state sums on small diagrams, including a tie with
factor \(-1\), a label on all four pairs, and the extra leaf
with both possible parent values. [Lean](../Proofs/JonesPairDegree.lean)
checks the arithmetic of the induction, loss estimates, tied
cases and moment substitution. The diagram and state arguments
are paper proofs.

~~~sh
python3 -S scripts/jones-pair-degree.py
python3 -S scripts/jones-triangle-obstructions.py
lean Proofs/JonesPairDegree.lean
~~~
