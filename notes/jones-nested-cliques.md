# Both ends of the Jones polynomial on a tree of cliques

**Theorem (paper).** Suppose every negative crossing of a classical
knot diagram interlaces just two crossings, both positive. As usual,
the distinct pairs that occur as these neighborhoods are the vertices
of a graph \(G\), joined when the pairs interlace. Suppose

* \(G\) is built from complete graphs of size at least three, starting
  with one and attaching each new one at any one old vertex;
* the positive crossings outside the pairs are mutually noninterlacing,
  and each sees a clique of vertices;
* on each block of size at least four there is one outside crossing
  seeing that entire block. Any further supports on two or more
  vertices of the block consist of **even** numbers of copies of
  nested or disjoint sets. At least three vertices in the block
  are outside all its proper supports of size at least two.

Then **\(V_K\ne1\)**. In particular there is no bound on clique
size, number of cliques or depth of attachment. Here and below a
block means one of the complete graphs in this construction.
The outside supports on triangles are unrestricted within the
second hypothesis. Singleton supports and the negative lengths
are unrestricted throughout.

Here are other choices that work for the larger blocks,
independently of the rest.

* The same full support with even extras as above, but the
  proper supports of size at least two are disjoint and cover
  the block. The coverage requirement can also be met by
  [nested supports](#the-general-test) subject to a local condition.
* On a four-clique take one support on the full clique and two
  copies of one pair of vertices. Mark the edge joining the
  **other two** vertices. This choice always works if these
  marked edges over all such blocks form a matching.
  [The more general bound](#summing-the-ties) allows branching.
* Take one full support. Put any positive even number of extra
  supports on each edge of a forest covering the vertices
  without isolates. These two-element supports can overlap.
  The [forest proof](jones-clique-support-forests.md) also
  gives exact formulas at both ends for a chain of cliques.

In fact the test combines a sign on \(1<t<\infty\) with the
**lowest** power at \(t=0\). A zero on the first interval already
gives detection. In the remaining case we will prove a strictly
negative minimum exponent, even when cancellation at the highest
power occurs in many blocks at once. These statements for blocks
of size at least three require no Taylor coefficients at one.

## Nested supports and two color classes

Use the [color formula and notation](jones-clique-bouquets.md#the-local-polynomials).
Thus \(d_i\) is degree in \(G\), \(b_i\) counts the negatives
seeing pair \(i\), \(\chi_i\) records its internal edge and \(l_i\)
counts outside positives seeing it. Put
\[
  y_i=(b_i-\chi_i-l_i)/2,\quad X=-t,\quad
  q=t+2+1/t,\quad D=q-1,\quad H=\frac{t(t^2+1)}{t+1}.
\]
The \(y_i\) are integers by even degrees. For \(T\subseteq B\),
\(\gamma_B(T)\) is the local average over independent uniform
nonzero binary colors on \(T\), initially at \(q=2^m\).
Use \(I(v)={\bf1}_{v\ne0}\). Each outside support \(S\) of
multiplicity \(a\) has factor
\[
             X^{a(I(\sum_{i\in T\cap S} u_i)-|T\cap S|)} .
\]
Singletons give one. There is also the character between the
two color classes in each block. This description and the identity
\[
 V_K(t)=\sum_{A\subseteq V(G)}
    H^{|V(G)|-|A|}(1-H)^{|A|} t^{-2\sum_{i\in A}y_i}
                      \prod_B\gamma_B(A\cap B)                  \tag{1}
\]
work for blocks of any size. The same proof by transitivity at a
shared color applies. All identities extend by rationality.

Call a family laminar if any two sets are nested or disjoint.
For a laminar block, discard singleton supports. In each binary
class with at least two vertices the whole class occurs with
odd multiplicity and every remaining multiplicity is even. Indeed
any pair within the class has odd coverage and every support lies
within a class. Thus the maximal sets cover all pairs in that
class, forcing a single maximal set equal to the class. At any
support choose two vertices in different maximal proper subsets,
counting ungrouped vertices separately. The sum of the
multiplicities from this support up to the class is odd, giving
the assertion by subtraction.

When both classes occur, replace one copy on each class and
the cross character by one copy on the whole block. Supply a
singleton copy at no cost on a class of size one. This replacement
preserves **every** \(\gamma_B(T)\). Indeed the remaining factors
are invariant under independent linear changes in the two classes.
Conditional on both class sums being nonzero these sums are
independent uniform nonzero colors, so the character averages to
\(-1/D\). The single combined factor agrees because
\[
                  -t^2/D=1/D-t(1-1/D).
\]
If one sum is zero the identity is immediate. The powers dividing
out individual colors also agree. From now on a laminar block
has one class, odd multiplicity \(p\) on the full block and even
multiplicities \(m_S\ge2\) on its distinct proper supports
of size at least two. This convention includes an edge of zero
coverage, which becomes \(p=1\).

## The sign for arbitrarily large blocks

**Real zero theorem.** Allow blocks of any size at least two,
laminar except possibly on blocks of size at most four, or on
blocks with [overlaps along a forest](jones-clique-support-forests.md).
If \(V_K>0\) everywhere on
\(t>1\), every induced polynomial \(Z(A)\) of the
[first-zero argument](jones-clique-bouquets.md#a-first-zero-on-the-positive-axis)
is strictly positive there. In particular
\[
             y_i\ge0,\qquad
             y_i\ge\#\{\text{neighbors of }i\text{ with }y=0\}.
                                                                    \tag{2}
\]
Failure implies a real zero in that interval.

Here is the new local inequality. For \(t>1\) set
\(z_i=(1-1/H)t^{-2y_i}\). In the block polynomial
\[
 Z(P)=\sum_{T\subseteq P}(-1)^{|T|}\gamma_B(T)\prod_{i\in T}z_i
\]
allow **arbitrary positive** arguments \(z_i\). For \(i\notin P\)
let \(M_i(P)\) be the coefficient of \(-z_i\) in
\(Z(P\cup\{i\})\). On a laminar block, \(M_i(P)>0\) without
any upper bound on the arguments.

To show this, sum colors from the bottom of the containment tree.
Each node reports two masses \(a,b\), on zero and on all nonzero
sums respectively. The convolution rule for independent inputs is
\[
      (a,b)*(c,d)=\big(ac+bd/D,\ ad+bc+(1-1/D)bd\big).           \tag{3}
\]
These are rational identities by splitting the nonzero inputs
according to equality. The coefficients in (3) are nonnegative
for every real \(q\ge4\). At each vertex \(j\in P\) the masses
before convolution are
\[
              (1,z_j t^{-p-\sum_{S\ni j}m_S}),
\]
where the sum uses proper supports only. Indeed the minus sign
on an active site cancels its odd inverse power of \(X\). Omitted
sites have masses \((1,0)\). At a proper support \(S\) multiply
the second mass after convolution by \(t^{m_S}\).

For the coefficient of \(-z_i\), require \(i\) active, starting
with \((0,1)\) and reserving the signed inverse power
\(-t^{-p-\sum_{S\ni i}m_S}\) for the end. On the path from \(i\)
the fraction \(a/(a+b)\) on zero stays at most \(1/D\). Indeed
after convolution the new fraction is a convex combination of
this fraction and \(b/(D(a+b))\). Multiplying the second mass
by \(t^{m_S}\) only decreases the fraction. Therefore at the
full block \(a-t^p b<0\), and the reserved negative factor
makes \(M_i(P)>0\).

For blocks of size at most four the earlier bound on \(M_i\)
suffices. For the forest case use the linked character argument.
The [first-zero proof](jones-clique-bouquets.md#a-first-zero-on-the-positive-axis)
now applies verbatim, using the substitution by positive arguments
from each attached branch. Singletons imply \(y_i\ge0\), and no
two adjacent vertices have \(y=0\). Thus the \(j\) neighbors of
\(i\) with \(y=0\) lie in distinct blocks and induce a star
with \(i\). Take that subset in \(Z\). When \(i\) is omitted,
the value is \(H^{-j}\). Its coefficient of \(-z_i\) is a product
of factors \(1+f_a z_k/D\ge1\) by the
[edge identity](jones-clique-bouquets.md#bounds-that-hold-between-the-finite-color-counts).
Positivity thus requires \(z_i<H^{-j}\), proving (2) as
\(t\to\infty\).

## The general test

Work on a connected tree of laminar blocks and arbitrary triangles
with at least one edge. The [forest extension](jones-clique-support-forests.md)
gives the additional rules for mixing in other blocks.
In a support \(S\), call its vertices outside all
strictly smaller nonsingleton supports **free in \(S\)**. Use the
same definition in the full block. Write \(h\) for the number
free in the full block after the two-class replacement.

1. For a laminar block with \(h\le1\), or with \(h=2,p=1\),
   require that no nonsingleton proper support has exactly one
   free vertex. For \(h\ge3\), or \(h=2,p\ge3\), no such
   restriction is needed. Nonlaminar triangles are allowed.
2. In each laminar block with \(h=2,p=1\) mark the edge between
   the two free vertices. Let \(c_B\) count the **maximal proper**
   nonsingleton supports of multiplicity two having at least
   two free vertices of their own. An ordinary edge with
   \(p=1\) is marked with \(c_B=0\).
3. If (2) fails, the real zero theorem already applies. Otherwise
   let \(r_i\) be the number of marked edges at \(i\). Require
   \[
                       r_i\le 2y_i+1.                           \tag{4}
   \]
   Require also that \(c_B\ge1\) on every marked edge meeting
   a vertex with equality in (4). A more precise version
   below replaces this last condition by a forest calculation.

Then **\(V_K\ne1\)**. The opening examples satisfy these conditions.
In particular for a matching of marked edges (4) follows from
(2). In the four-clique example \(c_B=1\).

We give the local calculation first. Write \(\nu\) for order at
\(t=0\), using \(\nu(0)=+\infty\). For \(T\subseteq B\) put
\[
         \Delta_B(T)=\nu\gamma_B(T)-\nu\gamma_B(B).
\]
We will show that \(\nu\gamma_B(B)\) is finite. The losses
\(\Delta_B\) for **proper** \(T\) obey the following rules.

* In a marked block the loss is at least \(-1\), with equality
  exactly when one or both free vertices and nothing else are
  removed. For removal of just one of them the leading ratio is
  \[
               \gamma_B(T)/\gamma_B(B)
                     \sim -t^{-1}/(1+c_B).                      \tag{5}
  \]
  All other losses in this block are strictly positive.
* In any other block the loss is strictly positive, with one
  possible exception. In a laminar block with \(h=1\), removing
  just its free vertex may have loss zero. When this happens
  the ratio tends to one.

## Calculation at zero

In a laminar block let \(F(T)\) be the expectation of the proper
support factors alone, with sites \(T\) active. These factors
are positive. Compute masses by (3), now at small \(t>0\).
Use \((0,1)\) on active sites, \((1,0)\) elsewhere and multiply
the two masses at a proper node \(S\) by
\(t^{-m_S|T\cap S|}\), with an extra \(t^{m_S}\) on the nonzero
mass. Before applying the full support write \(P_0\) for the
fraction on zero, so that
\[
        \gamma_B(T)=(-t)^{-p|T|} F(T) L(T),\qquad
        L(T)=(1+t^p)P_0-t^p.                                    \tag{6}
\]
In particular \(\nu L(T)\ge0\). Also
\(\nu F(T)\ge\nu F(B)\). Indeed adding a uniformly chosen active
color to the input of an even support decreases or preserves its
exponent, since its output indicator increases by at most one.
Couple the inputs using the same colors on the other sites. This
comparison at the sequence \(q=2^m,\ t\to0\) is enough to order
the valuations of the rational functions.

Suppose first that no proper node has exactly one free vertex.
At each proper node \(S\) with all its sites active, the outgoing
fraction on nonzero sums is asymptotic to
\(a_S t^{e_S}\), with \(e_S\) a positive **odd** integer and
\(a_S>0\). Indeed, write \(f\) for the number free there.
For \(f\ge2\) the incoming zero probability is asymptotic to \(t\),
so \(e_S=m_S-1,\ a_S=1\). This estimate follows already from
two independent uniform nonzero colors. Their sum has probability
\(1/D\) at zero and \((1-1/D)/D\) at any specified nonzero
value, both asymptotic to \(t\). For \(f=0\) the incoming nonzero
fraction has exponent the minimum of the child exponents with
coefficients added in a tie, by (3). Add \(m_S\) to this
exponent to get \(e_S\).

In these cases **any deletion within a maximal proper node
increases \(\nu F\) strictly**. Its final normalization on the
full input contributes \(-m_S|S|\) plus either zero or one
to the valuation of its children's product. Each deletion costs
at least \(m_S\) in the first term, the correction is always
nonnegative, and the valuation from children cannot decrease by
the coupling argument.

Let \(N\) be the incoming fraction on nonzero sums from combining
only the maximal proper nodes, before adding free vertices.
On the full input we have \(N\sim a t^e\) for \(e\) positive odd,
or \(N=0\) with \(e=+\infty\). In particular
\(N=c_B t+O(t^2)\) in a marked block. If no proper nodes
are present the empty input is concentrated at zero.

For every \(T\) the following formulas depend on its number of
remaining free vertices, using \(N\) for the corresponding input.

* With none, \(P_0=1-N\).
* With one, \(P_0=N/D\).
* With two, \(P_0=1/D-N/D^2\). Thus at \(p=1\)
  \[
                 L(T)=-t^2/D-(1+t)N/D^2.                       \tag{7}
  \]
* With three or more, the formula for two can still be used by
  absorbing the others into the input. Its new nonzero fraction
  tends to one since convolution with even one free vertex gives
  zero fraction at most \(1/D\).

This proves the local rules as follows.

* At \(h=0\) we have \(\nu L(B)=0\), hence strict loss
  from \(p|B-T|\) in (6). At \(h=1\) the order is
  \(\min(p,1+e)\) since \(p\) is odd. Only deletion of the free
  vertex alone can give equality, namely for \(p<1+e\).
  Then \(L(B)\sim-t^p\), \(L(T)\sim1\), and the ratio in (6)
  tends to one.
* At \(h=2,p=1\) we have \(L(B)\sim-(1+c_B)t^3\)
  by (7). With just one or both free vertices deleted, the
  corresponding factors are asymptotic to \(-t\) or \(1\).
  This gives the losses and (5). For any deletion including
  a covered vertex, let \(j\) count the deleted free vertices.
  The formulas give \(\nu L(T)\ge2-j\). The extra unit or
  more of loss from \(F\), together with \(|B-T|\ge j+1\),
  gives strict positivity.
* For \(h\ge2,p\ge3\), \(\nu L(B)=1\) and removal of a site
  costs at least three. For \(h\ge3,p=1\), \(\nu L(B)=2\).
  A single deletion leaves at least two free sites and hence
  \(\nu L(T)\ge2\). Two deletions leave at least one free site
  giving \(\nu L(T)\ge1\). Three or more deletions suffice
  regardless of \(L(T)\). These last two cases used only the
  weak monotonicity of \(\nu F\), allowing unrestricted nesting.

### Nonlaminar triangles

All three vertices must be in the same class. Let \(k\) count
full supports and \(a,b,c\) the pair-only counts. At least two
of these are positive and all have parity opposite to \(k\).
Put \(R=a+b+c,\ m=\max(a,b,c)\), so \(R-m\ge2\).
The [three-site sum](jones-complete-pairs.md#changing-the-supports)
after normalization gives, with \(J=t+t^{-1}\),
\[
 D^2\gamma_B(B)=t^{-2k-2R}
       \left[1+J\sum_{v\in(a,b,c)}t^{R-v}
              -J t^{R-k}+(-1)^{k+1}J(J-2)t^R\right].           \tag{8}
\]
Here \(R\ge3\). Only the third term can cancel the initial one,
requiring \(k=R-1\). Then their sum is \(-t^2\).
If \(R=3\) the list is \(1,1,1\) and the linear coefficient in
the bracket is two. For \(R\ge4\), if \(R-m=2\) there is a
positive linear term. Otherwise \(R-m\ge4\) by parity,
forcing \(R\ge6\), and the quadratic coefficient is \(-1\).
Thus the bracket has order at most two and
\[
     -\nu\gamma_B(B)\ge2k+2R-4> 2(k+m)-1 .
\]
No pair exceeds the latter pole bound by the edge identity.
This proves strict loss for every proper subset.

## Summing the ties

The all-active summand of (1) has order
\[
           E=-2\sum_i y_i + \sum_B\nu\gamma_B(B).
\]
Since \(H\sim t,\ 1-H\sim1\), omitting a nonempty set \(S\)
increases this order by
\[
       \sum_{i\in S}(1+2y_i)+\sum_B\Delta_B(B-S)
                     \ \ge\ \sum_{i\in S}(1+2y_i-r_i).           \tag{9}
\]
In each marked block only the two free vertices can earn a unit
of reduction, and even removing both earns only one. Under (4)
the right side is nonnegative.

Call a vertex eligible if \(r_i=1+2y_i\) and in each incident
block it is either an end of the marked edge or the unique free
vertex in the zero-loss case \(h=1,\ p<1+e\) above. Take the
graph on eligible vertices using the marked edges between them.
This is a forest since there is just one such edge per marked
block. By the local rules the sets attaining equality with
increase zero in (9) are **exactly the independent sets of this
forest**, including the empty set. In particular a zero loss
at the free vertex of a block with \(h=1\) requires no other
site in that block to be omitted.

By (5), omitting an eligible vertex contributes a sign
\((-1)^{r_i}=-1\) and a positive weight
\(w_i=\prod_{B:\ i\text{ on the marked edge}}(1+c_B)^{-1}\).
Thus the leading coefficient of the all-active summand is
multiplied by
\[
             I=\sum_{S\text{ independent}}\prod_{i\in S}(-w_i).
                                                                    \tag{10}
\]
Whenever \(I\ne0\) the minimum exponent is exactly \(E\).
This gives a test even with some \(c_B=0\).

To see why \(I>0\) under condition 3 of the general test, each
eligible vertex has \(w_i\le2^{-r_i}\). Each component of the
forest has a vertex with fewer than \(r_i\) neighbors inside
it. Otherwise all degrees are \(r_i=1+2y_i\). A singleton
is impossible, as are two leaves joined together by (2).
For a larger tree all leaves have \(y=0\), so their number
is at most the sum of \(y_i\) over internal vertices by (2).
But the degree sum makes the number of leaves exactly
\[
             2+\sum_{\text{internal }i}(2y_i-1)
                \ge 2+\sum_{\text{internal }i}y_i ,
\]
a contradiction.

Root each component at a vertex of strict inequality. Then
each vertex has at most \(r_i-1\) children. At a vertex let
\(J\) be (10) on its subtree and \(J_0\) the sum omitting
that vertex. By induction from the leaves,
\[
               J/J_0=1-w_i\prod_{\text{children }j}J_{0,j}/J_j
                         \ \ge\ 1-2^{-r_i}2^{r_i-1}=1/2.
\]
Indeed \(J_0\) is the product of the child sums. This proves
positivity, including the empty forest by convention.

Finally \(E<0\). A block that is just an edge with \(p=1\)
has order \(+1\) and is marked. All other blocks have
strictly negative order, by applying the local rules to the
empty subset for unmarked blocks. For a marked block of size
\(n>2\), (6) gives \(3-n+\nu F(B)<0\) as \(n\ge4\) and
\(\nu F(B)\le0\). To handle the positive edge orders we may
assume the quadratic Jones coefficient vanishes, as required
for Jones one. Then the [mixed edge count](jones-sparse-triangle.md#the-two-ways-to-pay-for-a-triangle)
gives \(\sum_i y_i=|E(G)|\). Hence \(E\le-|E(G)|<0\).
This proves detection.
