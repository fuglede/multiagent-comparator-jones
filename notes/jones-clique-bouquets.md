# Positive real zeros and bouquets of cliques

**Theorem (paper).** Suppose every negative crossing of a classical
knot diagram interlaces just two crossings, both positive. Take the
distinct pairs occurring as these neighborhoods and join two when
their members interlace. Suppose this graph \(G\) is obtained from
copies of \(K_2,K_3,K_4\) by identifying one vertex of every copy
to a common vertex \(o\). Call the copies petals. Assume

* at least one petal is a four-clique,
* the positive crossings outside the pairs are mutually noninterlacing,
* the pairs seen by each such crossing form a clique.

Then **\(V_K\ne1\)**. There are no restrictions on the number of
petals or on the multiplicities of any of the neighborhoods.
In particular arbitrarily many four-cliques can share a vertex.
The [independent triangle theorem](jones-independent-triangles.md)
already gives detection without the first assumption if there
are only triangles and edges, allowing arbitrary outside positives.

We also prove a **real zero test** for arbitrary connected graphs
built by attaching these cliques at one vertex at a time, with the
same two outside conditions. The attachment vertices can vary.
For instance if any pair has more outside positive neighbors plus
its internal edge bit than negative neighbors, then the Jones
polynomial has a zero on \(1<t<\infty\).

The proof uses the real axis to control cancellations at infinity.
In a putative Jones-one diagram every induced subgraph has a
strictly positive color sum there. In a bouquet this leaves
five possible losses of degree in a petal, including zero.
Together with the first two moments at \(t=1\), cancellation
of the top powers then forces exactly one four-clique.

## The local polynomials

Discard isolated crossings. The pairs are disjoint and their
members have identical neighbors apart from each other by
[common-neighbor parity](jones-sparse-negative.md#several-negative-classes).
Let \(d_i\) be the degree in \(G\), \(b_i\) the negative
multiplicity, \(\chi_i\) the internal edge bit and \(l_i\)
the number of outside positives seeing vertex \(i\). Put
\[
       x_i=d_i+(l_i+\chi_i-b_i)/2,\qquad
       y_i=d_i-x_i .
\]
These are integers by even degrees. Write \(S_j\) for the support
of outside positive \(j\), the vertices it sees. Each support with
at least two members is contained in exactly one block, meaning
one of the attached cliques. Singleton supports are already
accounted for in \(y\).

For real \(t>1\) set
\[
 X=-t,\quad q=t+2+1/t,\quad D=q-1,\qquad
 C=(1-X^2)/q,\quad H=X^2+C=\frac{t(t^2+1)}{t+1},\qquad
 \alpha=1-1/H,\qquad z_i=\alpha t^{-2y_i}.
\]
Thus \(H>1,\ DC=1-H\) and every \(z_i>0\).

On a subset \(T\) of a block \(B\), take the normalized color
average \(\gamma_B(T)\) as in the
[complete graph expansion](jones-complete-pairs.md#subsets-of-active-colors).
Here are precise conventions. Initially take \(q=2^m\) and use
independent uniform **nonzero** colors \(u_i\in\mathbb F_2^m\)
on \(T\). The binary bipartition divides \(B\) into two classes.
Every support is monochromatic. An edge has odd coverage
\(a_{ij}=\#\{s:i,j\in S_s\}\) within a class and zero coverage
between classes. Average the product of

* the signs \((-1)^{u_i\cdot u_j}\) on edges between classes in \(T\),
* the factors \(X^{-|S_s\cap T|+{\bf1}_{\sum_{i\in S_s\cap T}u_i\ne0}}\)
  for supports assigned to \(B\).

For any subset \(A\) of the vertices define
\[
 Z(A)=\sum_{T\subseteq A}(-1)^{|T|}\prod_{i\in T}z_i
                       \prod_B\gamma_B(T\cap B).
 \qquad V_K(t)=H^{|G|} Z(G).                                      \tag{1}
\]
Here \(|G|\) denotes the number of vertices. In an induced subset
keep the **original** \(y_i\) and the original support factors
restricted to that subset. No planar realization of the subset is
needed. The second identity follows by summing the pair colors.
At a shared vertex, conditional on its being active, the average
from either side is independent of its nonzero color. Indeed
apply an invertible linear change on its class and the inverse
transpose on the other. Thus the block averages multiply by
successive removal of end blocks. Both identities extend to
real \(t>1\) by rationality, also seen in the next calculation.

## Bounds that hold between the finite color counts

For sets of size zero and one the average is one. On an edge,
splitting equal from unequal colors or summing the character gives
\[
 \gamma_B(ij)=-f_a/D,\quad
 f_0=1,\qquad f_a=(t+t^{-1})t^{-a}-t^{-2a}\quad(a>0).             \tag{2}
\]
In particular \(f_a>0\). Call an edge short if \(a=0,1\).
Then \(f_a=1\) on short edges and \(f_a=O(t^{-2})\) otherwise.

For all \(t>1\) we have
\[
                 |\gamma_B(T)|\le1\quad (|T|=3),\qquad
                 |\gamma_B(T)|<2\quad (|T|=4).                  \tag{3}
\]
To justify interpolation of the bounds, classify the colors on each
side separately by **all** their binary linear relations. For a
fixed space of relations of codimension \(r\) on \(j\) sites,
its weight is
\[
                   \frac{\prod_{i=0}^{r-1}(q-2^i)}{D^j}.
\]
Indeed one injects the quotient by the relations into the color
space. Only relation spaces leaving all sites nonzero are used.
These weights sum to one identically by counting at arbitrarily
large powers of two. Each support factor now has determined value
of absolute value at most one. The cross sign is the character
between the **total** colors of the two classes. Its average is
one if either total vanishes, and \(-1/D\) otherwise by independence
and uniformity on nonzero totals.

For \(q\ge4\) the only potentially negative weight occurs with
four sites all in one class, rank four and \(q<8\). There is just
one such relation space. Its absolute weight satisfies
\[
          (q-2)(q-4)(8-q)/D^3 < 4/D^2\le4/9 .
\]
Thus the sum of absolute weights is at most \(1+8/9<2\),
proving (3). Using a probability bound directly at nonintegral
\(q\) would miss this sign.

## A first zero on the positive axis

On a single block with distinguished vertex \(i\), write its
polynomial on \(i\) and a set \(P\) of other vertices as
\(Z(P)-z_i M_i(P)\). From (1),
\[
 M_i(P)=1+\sum_{j\in P} f_{a_{ij}}z_j/D
     +\sum_{j<k\in P}\gamma_B(ijk)z_jz_k
     -\sum_{j<k<l\in P}\gamma_B(ijkl)z_jz_kz_l .
\]
If all singletons and pairs in \(P\) have nonnegative polynomial,
then \(0\le z_j\le1\) and \(z_j+z_k\le1\) by (2). Consequently
**\(M_i(P)>0\)**. In fact pad to three arguments by zeros.
Their sum is at most \(3/2\), their sum of pair products at most
\(3/4\) and their product at most \(1/8\) by the arithmetic mean
inequality. Use (3) and \(1-3/4-2/8=0\), with strictness from
the fourth-order bound if the product is nonzero.

We claim that if \(V_K(t)>0\) on \(1<t<\infty\), then
\[
                  Z(A)>0\quad\text{for every }A,\ t>1 .         \tag{4}
\]
All these finitely many functions start at one at \(t=1\).
At their first zero all are nonnegative. At this parameter,
on **every** connected induced subgraph \(S\) all of whose
proper subsets have strictly positive polynomial, the coefficient
of \(-z_i\) is strictly positive for every \(i\in S\).

To see this last assertion use induction on size, starting with
a singleton. At \(i\) take each incident block in \(S\), with
other vertices \(P\). Each \(j\in P\) has its own attached
subgraph \(T_j\) including \(j\), away from that block. Write
\(Z(T_j)=A_j-z_j B_j\), where \(A_j=Z(T_j-\{j\})>0\) and
\(B_j>0\) by induction. Factor out all the \(A_j\)'s and
substitute \(z'_j=z_jB_j/A_j\) on \(P\). This substitution
follows by conditioning on the active sites in (1). Singletons
and pairs in \(P\) now have positive polynomial since they
represent the unions of the corresponding \(T_j\)'s up to the
positive factors. Thus each incident block contributes a
positive \(M_i(P)\). Their product times the factored constants
is the required coefficient.

Choose a minimal vanishing subset \(S\) at the first zero. It is
connected by multiplicativity over components and proper since
\(V_K>0\). Add an adjacent vertex \(i\). Its neighbors in \(S\)
lie in just one incident block by the tree of blocks. Make the
same substitution there. Each \(A_j\) is still positive, and
\(B_j>0\) by the assertion just proved, even if \(T_j=S\).
Singletons and pairs after substitution now have **nonnegative**
polynomial, which still suffices for \(M_i(P)>0\). Hence
\(Z(S\cup\{i\})<Z(S)=0\), a contradiction. This proves (4).

In particular \(y_i\ge0\), since a negative value makes
\(1-z_i\) negative for large \(t\). No two adjacent vertices
can have \(y=0\) by (2). Also a vertex with \(y=0\) cannot have
two neighbors with \(y=1\). On these three vertices the
singleton contributions and the empty term sum to
\(-t^{-2}+O(t^{-3})\), incident pair terms are \(O(t^{-3})\)
and the rest are \(O(t^{-4})\), whether or not the two neighbors
are adjacent. Failure of any test implies a real zero, since
\(V_K(1)=1\). These consequences apply to the whole class of
block graphs above.

## The degree lost inside a petal

Now suppose \(G\) is a bouquet and \(V_K=1\). In a petal \(B\)
write \(P=B-\{o\}\), \(L=|P|\), \(U_B=Z(P)\), \(M_B=M_o(P)\).
Put \(u=1/t\). We have \(M_B=1+O(u)\) by (2)–(4) since
at most one private vertex has \(y=0\). Define \(k_B\)
by \(U_B\sim c_B u^{k_B}\) with \(c_B>0\). The complete
list follows, using only private vertices. A tied vertex
means \(y=0\).

| Private values | \(k_B\) |
|:---|---:|
| No tie | 0 |
| Tie, no 1 | 2 |
| Tie and 1, joining edge not short | 3 |
| Tie and 1, joining edge short, no 2 | 4 |
| Tie and 1, joining edge short, also a 2 | 5 |

Indeed a tie is unique, and in its presence there is at most
one 1. Two 1's would give \(U_B=-u^2+O(u^3)\) by (2)–(3),
since \(1-\alpha=H^{-1}=u^2+u^3+O(u^4)\). Without a 1 the
tie gives \(H^{-1}+O(u^4)\). For a tie and a 1 their two-site
polynomial is
\[
  1-\alpha(1+u^2)-f_a\alpha^2u^2/D
            = H^{-2}+(1-f_a)\alpha^2u^2/D.                     \tag{5}
\]
The identity uses \(H(1+\alpha/D)=H-C=t^2\).
Since \(D^{-1}=u+O(u^2)\), this starts with \(u^3\)
for a long edge. Any third site contributes only \(O(u^4)\).
For a short edge the first two sites give exactly \(H^{-2}\).
If the third has \(y=2\), subtract
\(u^4(1+\varepsilon u+O(u^2))\), where \(\varepsilon=1\)
if its edge to the tie is short and zero otherwise. This
follows by the formula for \(M_i\) applied to that third site.
As \(H^{-2}=u^4+2u^5+O(u^6)\), the result has leading
coefficient \(2-\varepsilon>0\) in order five.

Set \(s=x_o\), \(a_B=L-k_B/2\), using the block subscript to
distinguish this quantity from edge coverage. Each \(a_B\ge0\).
Condition on the center in (1). We get
\[
      t^{-2y_o}\prod_B\frac{M_B}{U_B}
       =\alpha^{-1}\left(1-\frac{1}{H\prod_B H^L U_B}\right)
       =1+O(u^2),                                                 \tag{6}
\]
because \(2L-k_B\ge0\). Comparing exponents and using
\(d_o=\sum L\) gives
\[
                             s=\sum_B a_B.                       \tag{7}
\]

## Combining infinity with the two moments at one

The [two low coefficients](jones-sparse-triangle.md#the-two-ways-to-pay-for-a-triangle)
give \(\sum x_i=|E|\) and \(\sum\binom{x_i}2=\#\text{triangles}\),
since every support is a clique. Write
\[
 d_B=\binom{L+1}2-\sum_{i\in P} x_i,\qquad
 F(x)=(x-1)(x-2)/2 .
\]
Thus
\[
              s=\sum_B d_B,\qquad
              F(s)+\sum_{i\ne o}F(x_i)=1+\#\{K_4\}.             \tag{8}
\]
Indeed each petal contributes \(\binom{L+1}3-\binom{L+1}2+L
=\binom L3\) to the second count apart from the center.

Let \(h\) count four-cliques without a private tie, and \(b\)
those with one. A tied private vertex in a four-clique has
\(x=3\) and contributes one to (8). All other private vertices
have \(x\le2\). Equations (7)–(8) give
\[
               s\ge3h+b/2,\qquad F(s)\le1+h.                  \tag{9}
\]
If \(h\ge1\), this forces \(h=1,\ b=0,\ s=3\), since
\(F(3h)>1+h\) for \(h\ge2\) and \(F(4)>2\). All other
petals have \(a_B=0\). If \(h=0\), then \(1\le s\le3\).
In both cases after the tied four-clique contributions at
most one unit of private cost remains. Thus all private
values \(x_i\) are nonnegative, with at most one zero,
since \(F(0)=1,\ F(-1)=3\).

For \(h=0\) the following is the entire list, in decreasing
order of private **\(x\)**. Use \(y=L-x\) in the preceding
degree table.

| Private \(x\) | \(d_B\) | Possible \(a_B\) |
|:---|---:|:---|
| \(3,2,1\) | 0 | \(1/2,3/2\) |
| \(3,2,0\) | 1 | \(1,3/2\) |
| \(3,1,1\) | 1 | \(2\) |
| \(3,1,0\) | 2 | \(2\) |
| \(2,1\) | 0 | \(0,1/2\) |
| \(2,0\) | 1 | \(1\) |
| \(1,1\) | 1 | \(2\) |
| \(1,0\) | 2 | \(2\) |
| \(1\) | 0 | \(0\) |
| \(0\) | 1 | \(1\) |

Since \(d_B\le a_B\) everywhere, the two expressions for
\(s\) force equality in every row used. Every four-clique
now requires a private zero. So there is exactly one, and
all other petals have \(a_B=d_B=0\). This last conclusion
holds for \(h=1\) as well, since then the other petals have
\(a_B=0\), which forces \(d_B=0\) by the same table.
There the four-clique has private sum three, no tie and
one zero by (8), hence private values \(2,1,0\).

## The remaining attachments

In the unique four-clique the list including \(s\) is
\(0,1,2,3\) in some order. Its \(k_B\) is \(0,2\) or \(4\).
The remaining petals are edges with private \(x=1\) or triangles
with private \(x=2,1\) and a short edge between those vertices.
For every one of these petals, including the four-clique, we have
\[
            u^{k_B} M_B/U_B
                   =1+(\epsilon_B-k_B/2)u+O(u^2),               \tag{10}
\]
where \(\epsilon_B=1\) if there is a private tie joined to the
center by a short edge and zero otherwise. In fact (2)–(3) give
\(M_B=1+\epsilon_B u+O(u^2)\). The degree calculation gives
\(U_B=H^{-k_B/2}(1+O(u^2))\). For \(k_B=4\) the only possible
additional site has \(y=3\), so the error is indeed of relative
order two.

Every linear coefficient in (10) is nonpositive. By (6) they
must all vanish. Thus there are no triangles as separate petals,
and each edge petal is short. Such an edge has \(U_B=1/H\)
and \(M_B=1+\alpha/D=t^2/H\). Removing it therefore leaves the
full polynomial unchanged when \(x_o\) is held fixed and
\(y_o\) decreases by one.

We are left with the color sum on one four-clique. The
[complete graph formula](jones-complete-pairs.md#the-formulas)
gives \([h^4]V_K(e^h)\ge30\) since the four values \(x\)
are exactly the reference list and every correction is
nonnegative. This contradicts \(V_K=1\), proving the theorem.

## Leading terms even when the ordinary degree test cancels

Suppose the second and third coefficients vanish and the three
local real zero tests following (4) find no violation. Put
\(r=\sum k_B,\ w=2y_o,\ N=|G|\). Then (1) is
\[
               V_K=H^N\left(\prod_B U_B-\alpha u^w\prod_B M_B\right).
\]
The degree table used only the local tests. Thus if \(r<w\)
the leading term is \((\prod c_B)t^{2N-r}\), where \(c_B=1\)
except possibly at \(k_B=5\), as computed after (5).
If \(r>w\) the leading term is \(-t^{2N-w}\).
With **two or more four-cliques these are the only cases**.
Indeed equality alone gives (7) and the deduction from (8)
to a unique four-clique. When \(r=w\), (10) gives coefficient
\(\sum_B(k_B/2-\epsilon_B)\) at the next degree \(2N-r-1\).
If this too vanishes, only the four-clique and removable edges
remain.

For example, use \(p\ge2\) four-cliques with \(s=0\) and
private values \(3,2,1\) on every petal. Put one outside
positive on each full clique. The private ties are independent
so the [earlier degree test](jones-pair-degree.md#the-degree-test)
gives zero at \(2N\). Here \(r=5p,\ w=6p\), so the leading
term is \(t^{p+2}\). Adding two outside positives on the private
vertices of values 3 and 1 in every petal, adjusting negative
lengths to keep the same \(x\), changes this to \(2^p t^{p+2}\).

## Checks and a real zero example

Take two four-cliques with common vertex 0 and private vertices
\(1,2,3\) and \(4,5,6\). Use one outside positive on each full
clique and two more each on the pairs of vertices \(1,2\)
and \(4,5\). Use noninterlacing twins and negative lengths
\[
            (12,1,5,3,7,7,5),\qquad x=(1,4,2,2,1,1,1).
\]
There are 60 crossings and no opposite-sign equal rows.
The real zero test applies at vertex 1. The
[full binary sum](../scripts/jones-seifert-flow.py) gives
highest term \(-t^{16}\) and
\[
                       V_K(e^h)=1-984h^5+O(h^6).
\]
The [checker](../scripts/jones-clique-bouquets.py) supplies
the classical word and further examples. It recovers the
polynomial efficiently using two separate binary sums on
each type of petal. Indeed if \(V_0,V_1\) are the polynomials
on the single petal at center values zero and one, respectively,
their equations are
\[
       V_j=H\,(H^L U_B)+(1-H)t^{2j}\,(t^{-2L}H^L M_B).
\]
Solving for the two bracketed factors and multiplying at
the center checks the predicted leading terms independently
of the degree table. The
[diagram interface](../scripts/jones-sparse-cycles.py) checks
the clique and support conditions before using the tests.
The [Lean module](../Proofs/JonesCliqueBouquets.lean) checks
the local estimates and the numerical case distinctions.
The color factorization, first-zero argument and asymptotic
analysis are paper proofs.

~~~sh
python3 -S scripts/jones-clique-bouquets.py
lean Proofs/JonesCliqueBouquets.lean
~~~
