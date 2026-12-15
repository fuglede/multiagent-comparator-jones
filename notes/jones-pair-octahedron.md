# Jones detection for the octahedron on pairs

**Theorem (paper).** Suppose every negative crossing of a
classical knot diagram interlaces just two crossings, both
positive. On the distinct pairs occurring as these neighborhoods,
join two vertices when their members interlace. If this graph
is the octahedron \(K_{2,2,2}\), then \(V\ne1\).

There is no restriction on the positive crossings outside the
pairs. Together with the [four-clique theorem](jones-pair-degree.md)
this settles both [minimal obstructions to triangle independence](jones-triangle-obstructions.md)
when they constitute the entire graph on pairs. Larger graphs
containing them are a separate question.

We will use two ingredients. For positive diagrams with small
second and third invariants, the Jones polynomial modulo a fixed
degree-eight polynomial gives lower bounds on its span. At
equality in the [positive comparison](jones-positive-comparison.md),
an attachment with minimum variation forces a chain of twins
with a large binary rank. Both bounds improve the
[degree test](jones-pair-degree.md#the-degree-test).

## Short positive polynomials

For a positive diagram with connected interlacement graph
\(B\) on \(c\ge2\) crossings, write
\[
 v=v_2(B),\qquad u=(v_3(B)-8v+4)/4,\qquad
 h=\text{diagram genus},\qquad
 r=\tfrac12\operatorname{rank}_{\mathbb F_2}\Omega .
\]
Then \(u\) is a nonnegative integer by the positive comparison.
We have \(1\le h\le v\), since \(2h\) is the binary interlacement
rank, \(c\le2v+2\) by [the crossing estimate](jones-pair-degree.md#the-number-of-crossings),
and the all-ones vector is in the kernel by even degrees.
Write \(\sigma\) for the span. The highest degree is \(h+\sigma\).

**Lemma.** For \(1\le v\le8,\ 0\le u\le2\), we have
\(\sigma\ge8\) except possibly at the entries in the following
table. Each entry is \((h,\beta,\sigma)\), where the two lowest
coefficients of \(V\) starting at degree \(h\) are \(1,-\beta\).
The table gives necessary conditions only.

| \(v\) | \(u=0\) | \(u=1\) | \(u=2\) |
|---:|:---|:---|:---|
| 1 | (1,0,3) | | |
| 2 | (1,1,5) | | |
| 3 | (2,0,5) | (1,1,7) | |
| 4 | | (1,2,7), (2,1,7) | |
| 5 | | (3,0,5) | (1,2,7), (2,1,7) |
| 6 | | | (1,3,7) |
| 7 | | | |
| 8 | | | |

In addition, **if \(\beta=0\) and \(c=4h\), then \(r=h\)**.

### The two low coefficients

Use the [binary formula](jones-seifert-flow.md#the-formula)
on the Seifert graph, with one edge for each positive crossing.
Its cycle rank is \(2h\). Divide out \(t^h\). The empty set
contributes \((1+t)^{c-2h}\). For a nonempty included set
\(T\), its starting order after division is
\[
     |T|-\dim H_T+\tfrac12\operatorname{rank}(\Omega|_{H_T}),
\]
where \(H_T\) is the space of cycles on \(T\). The first two
terms together are the graph rank of \(T\), at least one.
For order one, all edges must be parallel, and then the
form vanishes by the [two-disk argument](jones-genus-two-blocks.md#the-attachment-and-the-projection).
The leading sign is \((-1)^{|T|}\). Thus each parallel class,
including a singleton, contributes \(-1\) at order one after
summing its nonempty subsets.

It follows that \(\beta\) is the cycle rank of the simple
graph left after replacing parallel classes by single edges.
In particular \(\beta\ge0\). When it is zero this graph is
a tree with \(c-2h\) edges. Every class then has size at
least two, since a bridge would give an isolated crossing.
For \(c=4h\) they all have size two. In each class both edges
read the same coordinate on the cycle space, by the cut at
that tree edge. The outer products in the formula for
\(\Omega\) therefore cancel, leaving the nonsingular knot
intersection form. This gives \(r=h\).

### Recovering a short polynomial

By \(V(1)=V(\zeta_3)=1\) and \(V'(1)=0\), write
\[
           V(t)=1+(1-t)(1-t^3)R(t),\qquad R\in\mathbb Z[t].
\]
The two low invariants give
\[
           R(1)=-v,\qquad R'(1)=2v-v_3(B)/2=2(1-v-u)=d .
\]
Indeed \((1-e^z)(1-e^{3z})=3z^2+6z^3+O(z^4)\).
At \(\mathrm i\) the [Gauss sum](jones-maximal-dimension.md#a-sign-for-a-single-twist-at-the-fourth-root)
gives \(V(\mathrm i)=\pm1\), so \(R(\mathrm i)\) is zero
or \(-1\). Reduction modulo \(1-\mathrm i\) gives
\(R(\mathrm i)=-\epsilon\) for \(\epsilon=v\bmod2\).
Consequently the remainder of \(R\) modulo
\((t-1)^2(t^2+1)\) is
\[
      R_0=-v+d(t-1)+(t-1)^2
                  \left(\frac d2+\frac{v+d-\epsilon}{2}t\right).
\]
It has the required value and derivative at one and takes
the required real value at \(\mathrm i\).

Put \(M=(1-t)^4(1+t+t^2)(1+t^2)\), equivalently with
coefficients in increasing order \(1,-3,4,-5,6,-5,4,-3,1\).
Form
\[
       P_0=1+(1-t)(1-t^3)R_0,\qquad
       P_{j+1}=(P_j-P_j(0)M)/t .
\]
Each polynomial has degree at most seven and represents
\(t^{-j}V\) modulo \(M\), since \(M(0)=1\). For span at
most seven the polynomial \(P_h\) must be exactly \(t^{-h}V\).

This gives the table by retaining \(P_h(0)=1\) and
\([t]P_h\le0\) for \(h=1,\ldots,v\). For example at
\(v=5,u=1,h=3\) the calculation gives \(1+t^2-t^5\).
For a check by hand, the successive constant terms for
\(h=1,\ldots,8\) are
\[
 \begin{split}
 &2-v+u,\quad 4-v+u,\quad 7-2v+u+\epsilon,\quad 12-2v+u,\\
 &18-3v+u,\quad 25-3v+u,\quad 34-4v+u+\epsilon,\quad 45-4v+u .
 \end{split}
\]
The linear coefficient is the next constant term minus
three times the current one. The eighth constant is already
greater than one throughout the range. This proves the lemma.

## Minimum variation at equality

Suppose \(B\) is a component with edges of the graph on
outside positives and is incident with pair \(i\). Use
\(T_i(B)\) for its subset seeing the pair and \(L_i(B)\)
for its [variation of directed marks](jones-pair-twins.md#a-sharper-variation-bound).
We claim that
\[
          v\ge7,\quad u=0,\quad L_i(B)=4
          \quad\Longrightarrow\quad
                    r+2v+2-c\ge3.                              \tag{1}
\]

Each member of \(T_i(B)\) has degree two in \(B\) by the
variation lemma. In a component of size greater than four,
degree-two vertices are pairwise nonadjacent. Indeed their
neighbors are twins and have degree at least four, as in
[the degree-two argument](jones-pair-twins.md#classifying-a-remaining-large-component).
Thus \(L_i(B)=2|T_i(B)|\) and the set has two elements.
They are twins, because every unmarked vertex sees both
or neither by directed balance at the mark sets.

Here is the effect of deleting these two twins. More generally
start with any such pair of degree-two twins on more than
four vertices at \(u=0\). They are nonadjacent and have two
common neighbors \(y,z\), themselves twins. Deletion leaves
a connected positive diagram \(B'\). Indeed \(y,z\) have
degree at least four before deletion, so share another
neighbor and remain connected. Every remaining component
must contain one of \(y,z\).

The [twin calculation](jones-positive-comparison.md#removing-two-crossings-at-once)
gives \(v_2(B')=v-1\). The decrease in \(v_3\) is exactly
\(4+2\deg_{B'}(y)\). In detail the four deleted edges contribute
four. At a deleted vertex the two edges point in opposite
directions, and at \(y,z\) the edges to the deleted twins
are opposite too. For a surviving edge at just one of \(y,z\),
exactly one fork with a deleted twin contributes. The possible
edge \(yz\) contributes two triangles, one with each deleted
twin. This counts both surviving degrees.

Since \(v_3(B)=8v-4\), the positive comparison on \(B'\)
forces \(\deg_{B'}(y)=2\) and equality there as well. We can
therefore repeat, until reaching a triangle or square.
Equivalently we have \(v-1\) successive pairs of nonadjacent
twins followed by a triangle or square. At each step the old
pair sees precisely the next pair, with the final neighbors
chosen in the terminal triangle or square.

One member from each of the first six pairs induces a path
on six vertices, whose adjacency is nonsingular over the
binary field by expansion at an end. Hence \(h\ge3\).
A square at the end gives \(c=2v+2\) and equal crossing
labels in pairs throughout, using opposite vertices of
the square. Thus \(r=h\). A triangle gives \(c=2v+1\)
and only its three labels remain in the outer product sum
for \(\Omega\). Their sum is zero because every cycle has
even length and all other labels occur in pairs. Hence the
correction has rank at most two and \(r\ge h-1\).
This proves (1).

## Strict margins on the octahedron

Take the connected interlacement summand containing the pairs.
Suppose \(v_2=v_3=0\) on this summand. In the notation of the
[degree test](jones-pair-degree.md#the-degree-test), the
octahedron has \(n=6,\ m=12,\ t_3=8\) and every \(d_i=4\).
Write \(f(x)=(x-1)(x-2)/2\). The
[variation identity](jones-pair-twins.md#strategy-and-notation)
and the second coefficient give
\[
  \sum_i x_i=12-\sum_B v_B,\qquad
  \sum_i f(x_i)+\sum_B u_B+
       \sum_{i,B}\big(L_i(B)/4-1\big)\le2 .                       \tag{2}
\]
The components \(B\) have edges, and the last sum uses
incidences only. In particular \(0\le x_i\le3\), and
\(\sum_B v_B\le8\) since \(x_j\ge1-f(x_j)\).
For a fixed \(i\) and incident \(B\), applying this same
inequality at the other five vertices gives
\[
        x_i+v_B+f(x_i)+u_B+\big(L_i(B)/4-1\big)\le9 .            \tag{3}
\]

We show that every margin
\[
       w_i=8-2x_i+\sum_{B\text{ incident to }i}
                          (|T_i(B)|-\delta(B))
\]
is strictly positive. Here \(\delta=c-r-\sigma\) vanishes
for \(r=0\), and each attachment has size at least two.

* For \(v\le4\), the loss is at most two. Indeed when \(r\ge1\)
  use \(c\le2v+2\) and the span bounds \(3,5,5,7\) respectively.
  Thus only one component could decrease a margin, since two
  with \(v\ge5\) would violate (2).
* At \(v=5\), if \(u=0\) then \(\sigma\ge8\) and
  \(\delta\le3\). Otherwise \(x_i\le2\) by (3), and
  \(\delta\le5\). The latter bound follows from \(\sigma\ge5\)
  unless \(c=12,\ r=1,\ \sigma=5\). That exception would
  have \(h=3,\ \beta=0\) by the table. Thus \(c=4h\) and
  \(r=h=3\), a contradiction. Both loss bounds leave
  \(8-2x_i+2-\delta\ge1\).
* At \(v=6\) we have \(x_i\le2\). For \(u\le1\) the span
  is at least eight, so \(\delta\le5\). For \(u=2\) it is
  at least seven, so \(\delta\le6\), and \(x_i\le1\).
  The margin is again positive.
* For \(v=7,8\) use \(\sigma\ge8\). If \(x_i+v\le8\),
  then \(\delta\le2v-7\), giving
  \(w_i\ge17-2(x_i+v)\ge1\). Otherwise we have
  \(x_i+v=9\), forcing \(u=0,\ L_i(B)=4\) by (3).
  Now (1) gives \(\delta\le2v-9\), gaining the two
  powers needed for strict positivity.

The [degree theorem](jones-pair-degree.md#the-degree-test)
therefore gives **highest degree \(12+\sum_B\deg V_B\)**
for this summand when its two low invariants vanish.
This proves detection by [multiplicativity](jones-sparse-negative.md#the-remaining-graphs).

## Checks and examples

The [Lean module](../Proofs/JonesPairOctahedron.lean) checks the
table by the remainder recursion, then the numerical bounds in
the last step. The [Python check](../scripts/jones-pair-octahedron.py)
also substitutes each remainder into all eight linear conditions.
The [degree checker](../scripts/jones-pair-degree.py) uses the
actual \(c,h,r\) and an upper bound on \(u\) from the variation
identity, so it needs no recognition algorithm for the chains.

For examples reaching \(x_i+v=9\), start with the
[octahedral word](../scripts/jones-triangle-obstructions.py) on
six pairs and six isolated positives. Add a chain as above
with \(v=7\) or \(8\), ending at a triangle or square.
Use the [doubled path word](jones-positive-comparison.md#equality-examples).
For a triangle, replace the last pair by one crossing and make
the penultimate pair adjacent. Put the first occurrence of
pair zero immediately after the first two letters of the chain
word inserted at that occurrence. This attaches precisely the
two initial twins. Put \(\chi_i=0\),
\(x=(9-v,1,1,1,0,0)\), and \(b_i=10-2x_i+2{\bf1}_{i=0}\).
The checks verify plane realizability, both vanishing invariants
and \(L_0(B)=4\). The diagrams have 85, 86, 89 and 90 crossings.
In all four cases the old bound using span four gives margin
\(-2\). The new bound gives margin two and highest degree
at least 24. Only the small outside components, with at most
ten distinct labels, are expanded in full.

~~~sh
python3 -S scripts/jones-pair-octahedron.py
lean Proofs/JonesPairOctahedron.lean
~~~
