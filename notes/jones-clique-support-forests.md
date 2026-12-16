# Overlapping supports along a forest

**Theorem (paper).** Suppose every negative crossing of a classical
knot diagram interlaces just two crossings, both positive. Take the
distinct pairs that occur as negative neighborhoods. Join pairs
when their members interlace. Suppose this graph is obtained by
starting with a clique on at least three vertices and repeatedly
attaching another such clique at one old vertex.

Require the outside positives (those outside the pairs) to be
mutually noninterlacing. Apart from isolates and singleton supports,
take the following outside positives on each clique.

* One sees the entire clique.
* Draw a forest on its vertices with no isolated vertex.
  On each forest edge, take any positive even number of positives
  seeing just the two pairs at its ends.

Then **the Jones polynomial differs from one**, with no bound on
the negative lengths or sizes of the cliques. Any of the cliques
may instead use one of the families in the
[nested support theorem](jones-nested-cliques.md). Every choice of
attachment vertices is allowed. As throughout these notes, the
assertion is about classical diagrams satisfying the hypotheses.
For instance on a chain of cliques the forests can be paths,
[realized by classical words](#chains-with-two-known-end-terms).

Two different uses of the same coloring model give the proof.
At \(t>1\) a character on the color sum has small expectation
because its sign at a leaf has nonpositive conditional mean.
At \(0<t<1\) we can randomly contract edges. Only components
of odd size contribute to the sum after contraction.

## Arbitrary forests on the real axis

Use \(q=t+2+1/t,\ D=q-1,\ X=-t\), and the
[notation for a tree of cliques](jones-nested-cliques.md#nested-supports-and-two-color-classes).
Write \(B\) for the block, \(p\) for its full multiplicity
(allow any positive odd integer here), \(F\) for the forest,
and \(m_e\ge2\) for its even multiplicities. Allow isolated
vertices in \(F\). A full support puts all vertices in the
same binary class.

Fix a nonempty set \(T\) of active vertices. For
\(q=2^k\) let \(u_i\) be independent uniform nonzero colors
in \(\mathbb F_2^k\) on \(T\). On the induced forest \(F[T]\)
the extra factors are
\[
 t^{-m_e}\begin{cases}
 t^{-m_e}& u_i=u_j,\\
 1       & u_i\ne u_j
 \end{cases}
                  \qquad(e=ij).
\]
Edges with fewer than two active ends have factor one. Let
\(W(T)\) be the expectation of the product of extra factors
and \(P_0\) the probability of zero total color after weighting
by this product and normalizing. We have
\[
 \begin{split}
 W(T)&=\prod_{e\in F[T]} t^{-m_e}
                  \frac{D-1+t^{-m_e}}D,\\
 \gamma_B(T)&=(-t)^{-p|T|} W(T)
                  \big((1+t^p)P_0-t^p\big).                    \tag{1}
 \end{split}
\]
The product formula follows by summing out leaves. Equivalently
sample a uniform nonzero root color in each component and,
given a parent, sample its children independently with weight
\(w=t^{-m_e}\) on the parent color and one on each other
nonzero color. All colors remain marginally uniform.

For \(t>1\) we claim \(P_0\le 2/q<1/2\) **at all real values
of \(q=t+2+1/t\)**. Fix a nontrivial binary character and write
\(\sigma_i\) for its sign on \(u_i\). Then
\[
                 P_0=\frac{1+D\,\mathbb E\prod_{i\in T}\sigma_i}{q}
                                                                    \tag{2}
\]
by character orthogonality and symmetry. The joint law of the
signs is itself a tree calculation. There are \(q/2-1\) positive
and \(q/2\) negative colors. Use these counts divided by \(D\)
for the root. For a child subtract \(1-w\) from the count
of its parent's sign and divide both counts by \(D-1+w\).
They remain valid probabilities at every real \(q\ge4\).
The marginal sign probabilities stay equal to those at a root.
These identities and (2) hold by rationality from arbitrarily
large powers of two.

Choose a leaf \(j\), rooting its tree away from it. Its mean
sign given all other signs is
\[
              \frac{-1-(1-w)\sigma_{\rm parent}}{D-1+w}\le0
\]
or \(-1/D\) if isolated. Consequently
\[
         \left|\mathbb E\prod_{i\in T}\sigma_i\right|
         \le \mathbb E\left|\mathbb E(\sigma_j\mid
                        \text{all other signs})\right|
         =-\mathbb E\sigma_j=1/D .
\]
This proves the claim without interpreting a nonintegral number
of colors as a probability space.

Thus \((-1)^{|T|}\gamma_B(T)<0\) for every nonempty \(T\)
by (1). In particular all coefficients of \(M_i\), the negative
of the partial derivative of the block polynomial in the active
variable at \(i\), are positive. This proves the required local
bound for the [real zero theorem](jones-nested-cliques.md#the-sign-for-arbitrarily-large-blocks).
We may assume its inequalities (2), or the knot already has
a real Jones zero above one.

## Contraction at the other end

Write \(o(T)\) for the number of odd components in \(F[T]\),
including its isolates. We take \(p=1\) for the moment.
At \(0<t<1\) the transition to a child copies its parent with
probability \((t^{-m_e}-1)/(D-1+t^{-m_e})\) and takes a fresh
uniform nonzero color otherwise. Thus cut each edge independently
with probability
\[
           \frac{D}{D-1+t^{-m_e}}\sim t^{m_e-1}.
\]
After cutting, give each component one independent uniform
nonzero color. The total is the sum of the colors of the odd
components. This gives another rational expression for \(P_0\),
valid for every real \(0<t<1\).

For \(j\) odd components after cutting, the probability of zero is
\((1+(-1)^jD^{1-j})/q\) by (2). Therefore the last parenthesis in
(1) is the mean of
\[
            L_j=\frac{-t^2+t(-1)^jD^{1-j}}{1+t}
             \ \sim\
             \begin{cases}
                1    &j=0,\\
                -t   &j=1,\\
                -t^3 &j=2,\\
                -t^2 &j\ge3 .
             \end{cases}                                        \tag{3}
\]
In particular \(L_2=-t^2/D\). Cutting cannot decrease the number
of odd components. With \(o(T)=2\) a single cut of probability
asymptotic to \(t\) can change the leading coefficient.
Let \(c(T)\) count the edges of multiplicity two splitting an
even component of \(F[T]\) into two odd ones. Then the first
term of the mean is given by (3) at \(j=o(T)\), except
that \(-t^3\) becomes \(-(1+c(T))t^3\). All multiple cuts have
probability \(O(t^2)\). For \(o(T)=0\) the event with no cuts
already has limiting value one, and for \(o(T)=1\) or at least
three no cut can improve the order.

Write \(\lambda(0)=0,\lambda(1)=1,\lambda(2)=3\) and
\(\lambda(j)=2\) for \(j\ge3\). We obtain
\[
       \nu\gamma_B(T)=-|T|+\sum_{e\in F[T]}(1-2m_e)+
                                        \lambda(o(T)),           \tag{4}
\]
where \(\nu\) is the minimum power of \(t\) at zero.
This includes the empty set. Removing any nonisolated vertex
of \(F\), even together with others, costs at least four
in the first two terms. The last term can save at most three.
Thus when \(F\) has no isolates all proper subsets have strictly
higher order than \(B\). Also \(\nu\gamma_B(B)<0\) by comparison
with the empty set. This proves exactly the strict local rule
used in [summing the ties](jones-nested-cliques.md#summing-the-ties)
and finishes the opening theorem.

### Additional cases

When \(p\ge3\) is odd, one can also use this test if \(o(B)\ne1\).
If \(o(B)=0\), the full parenthesis in (1) tends to one.
If \(o(B)\ge2\), for every possible \(j\) after cutting the zero
probability is asymptotic to \(t\), and the parenthesis is
asymptotic to \(t\) too. Either way removing any vertex costs
at least \(p\) in the first two terms of (4) with \(-p|T|\)
in place of \(-|T|\), and saves at most one in the last.
The strict local rule holds.

With \(p=1\) and isolated vertices the same proof gives
the following exact changes for the general test.

* For \(o(B)\ge3\), removing only isolates also gives strict
  loss by (4). For \(o(B)=1\), removing a sole isolate gives
  zero loss with ratio tending to one.
* For \(o(B)=2\), mark the isolates of \(F\), at most two,
  and take \(c_B=c(B)\). When there are two, join them by a
  marked edge. A single mark counts once in \(r_i\) and has
  the same weight factor \(1/(1+c_B)\), with no corresponding
  adjacency in the forest of eligible vertices. By (3)–(4)
  the loss is \(-1\) for deletion of either isolate or both.
  For one deletion the leading ratio is \(-t^{-1}/(1+c_B)\)
  as before. If there are no isolates no marks are needed.

Thus the criteria (4) and (10) of the
[general test](jones-nested-cliques.md#the-general-test) still
apply. A single mark already supplies strict inequality in the
degree count of its component of eligible vertices.

## Chains with two known end terms

Take a chain of \(r\ge1\) cliques of sizes \(n_j\ge4\).
Start with vertex 0 and repeatedly introduce \(n_j-1\) new
vertices. Each block consists in order of the last existing
vertex followed by the new ones. Use one full support and
two supports on each consecutive pair in this order. Put
\(x_i=d_i-y_i\), with \(d_i\) degree in the whole graph.
Use \(x_0=0\) and assign \(1,\ldots,n_j-1\) to the new
vertices of each block, never changing an assigned value.
Use noninterlacing twins and negative lengths \(2y_i+l_i\),
where \(l_i\) counts outside crossings at that vertex.

Here is a chord construction. Start with two visits to vertex 0.
At each step replace one visit to the attachment vertex \(a\)
by the list of new vertices, a new full-support label, the list
starting with \(a\) followed by the new vertices, and the same
full-support label. Surround every consecutive pair in the
block order by two nested chords, alternating between the second
list and the first, starting with the second. Within a list
these intervals are disjoint. Now expand each vertex into its
two positive twins and nested negatives as in the
[complete graph examples](jones-pair-degree.md#complete-graphs-and-checks).
This is a classical word by the same plane test. In detail the
twins have even degree \(2d_i+l_i+b_i\), and all other vertices
see unions of twins. For two different pairs, the common neighbors
outside the twins have odd count on edges and zero on nonedges.
For a twin and an outside or negative label the common neighbors
are whole pairs. Thus the usual checkerboard bit can be constant
on the twins and opposite on the other labels.

Put \(N=1+\sum_j(n_j-1)\). The second and third Jones
coefficients at one vanish since
\(\sum_i x_i=\sum_j\binom{n_j}2\) and
\(\sum_i\binom{x_i}2=\sum_j\binom{n_j}3\).
The lowest and highest terms, respectively, are
\[
       t^{-\sum_j(n_j^2+3n_j-3-(n_j\bmod 2))},
       \qquad t^{2N-3}.                                          \tag{5}
\]
Indeed each path is connected, so (4) gives block order
\(-n_j-3(n_j-1)+(n_j\bmod2)\) with coefficient one by
(1) and (3). Also \(\sum y_i=\sum_j\binom{n_j}2\).

At infinity only the last vertex has \(y=0\). In the last
block the private vertices have \(y=0,1,\ldots,n_r-2\).
Their two smallest values have edge coverage three.
In the [degree calculation](jones-clique-bouquets.md#the-degree-lost-inside-a-petal)
this gives \(U\sim t^{-3}\) and \(M=1+O(t^{-1})\) at the
attachment. The argument works here for every block size.
Indeed all local averages are bounded at infinity, since at
arbitrarily large powers of two the individual weights in the
average have absolute value at most one. A rational function
bounded on that sequence is bounded at infinity. Thus the
remaining private sites change \(U\) only in order \(t^{-4}\)
or smaller, and the two-site formula for \(M\) suffices for
its constant term.

If the attachment is active its factor \(z_i\) is
\(O(t^{-2(n_r-1)})\), since the last block added \(n_r-1\)
neighbors without changing \(x_i\). When it is inactive the
other remaining sites contribute \(1+O(t^{-2})\) after
normalization, as each has \(y_i\ge1\). Multiplying by
\(H^N\sim t^{2N}\) proves the highest term.

For four-cliques the span is \(31r-1\) on \(41r+2\) crossings.
The [checker](../scripts/jones-nested-cliques.py) verifies both
ends through \(r=7\) by recovering a two-by-two matrix from four
ordinary binary state sums on a single block. Specifically vary
the two endpoint values \(x\) independently over \(0,1\).
Inverting the matrix with rows \((1,1),(1,t^2)\) at each end
separates the inactive and active contributions with endpoint
values zero. At each joint multiply these by \(1/H\) and
\(t^6/(1-H)\), respectively, to remove the duplicated site
weight and insert \(x=3\). The free end gets \(t^6\) when active.
The resulting division is exact in Laurent polynomials.
