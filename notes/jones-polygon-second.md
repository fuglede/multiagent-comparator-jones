# Two derivatives at the fourth root and an exponential twist bound

Continue with [even crossing totals](jones-at-i.md). There is
a second obstruction that compares the logarithmic derivatives
of the Jones polynomial at \(1\) and at \(\mathrm i\). It
separates the magnitudes of the signed half-lengths from a
quantity \(B\) depending only on their parities. For a polygon
dissection we compute \(B\) by two passes along its tree of
faces.

**Results (paper).** Consider the [family of triangulations](jones-polygon.md#why-the-derivative-can-vanish)
where the first derivative test can vanish. Start with an even
zigzag of \(t\ge4\) triangles and add \(s\) pairs of triangles
as specified there, with
\[
                        s=(3t-4+4\cdot2^t)/18 .
\]
Use the incidence graph as a whole interlacement component
and give every vertex an arbitrary **odd** signed half-length.
Jones one would force two opposite half-lengths \(a,-a\) at
the odd-degree vertices, and
\[
                 |a|\max_e |b_e|>2^{s+t},                      \tag{1}
\]
where the maximum uses only the **eight edges incident to
these vertices** and \(b_e\) is the half-length on the vertex
representing edge \(e\). No other size bounds are needed.
In particular detection holds if the half-lengths in (1)
have magnitude at most \(2^{(s+t)/2}\).

We also construct [choices of signs](#four-more-vanishing-derivatives)
with every twist of length two and
\[
    V_K(e^z)=1+O(z^5),\qquad
    V_K(\mathrm i)=1,\qquad V_K'(\mathrm i)=0,\qquad
    \operatorname{Re}\left.\frac{d^2}{dz^2}\log V_K(\mathrm i e^z)
       \right|_0 < -64\cdot 2^{s+t}.
\]
Thus the new test can distinguish knots missed by all four
[moments at one](jones-four-moments.md) and the first-order
test at the fourth root simultaneously.

## Separating the weights from the graph

For any component \(I\) with even totals, write \(V\) for its
factor, \(n_i\) for a signed half-length, \(G\) for the graph
induced by the vertices with \(n_i\) odd and
\(\epsilon_i=(-1)^{|N_I(i)\cap V(G)|}\). Use
[\(Z_G(D)\)](jones-at-i.md#the-two-parts-of-the-derivative)
with all vertex weights fixed at their signs. Put
\[
           B=(\log Z_G)''(2).
\]
Throughout the note logarithmic derivatives mean \(Z'/Z\)
and its derivative, well defined even when \(Z_G(2)=-1\).
Then
\[
 \operatorname{Re}\left.\frac{d^2}{dz^2}\log V(\mathrm i e^z)
                      \right|_0
    =-4\left(B+\sum_{ij\in E(I)}\epsilon_i\epsilon_j n_i n_j\right).
                                                                    \tag{2}
\]
Consequently **Jones one requires**
\[
                B=2\sum_{ij:\ \epsilon_i\ne\epsilon_j} n_i n_j,    \tag{3}
\]
with the sum over edges of \(I\). Indeed the second moment at
one already forces the full edge sum to be zero. In particular,
if the sign product is constant on edges, \(B\) must vanish.
Only the computation of \(B\) permits deleting twins from \(G\)
in (2) and (3). Use the original signs and edges for the sums.

To prove (2), first hold \(D=2\) in the binary color formula.
As the variable goes from \(\mathrm i\) to \(\mathrm i e^z\),
each forced color has weight \(e^{n_i z}\cosh(n_i z)\),
and the other color has weight \(-e^{n_i z}\sinh(n_i z)\).
Changing colors on \(S\) multiplies the edge sign by
\((-1)^{|E(I[S])|}\prod_{i\in S}\epsilon_i\).
Factor out the forced weights and the initial sign. The
remaining sum is
\[
   \sum_S(-1)^{|E(I[S])|}\prod_{i\in S}(-\epsilon_i\tanh(n_i z)).
\]
In its logarithm, the diagonal second derivatives cancel those
of the factored hyperbolic cosines. Nonedges cancel between
the two-element terms and the square of the linear term.
Each edge leaves \(-4\epsilon_i\epsilon_j n_i n_j\) in
the second derivative. Finally \(D=2+2\mathrm i\sinh z\).
The mixed derivatives are purely imaginary, and the second
derivative in \(D\) contributes \(-4B\), proving (2).

## One sum on faces and one on diagonals

Let \(G\) be the incidence graph of a polygon dissection
\(H\) with \(n\) vertices and \(m\) edges. Write
\(d_i=\deg_H i\), \(\sigma_i=(-1)^{d_i}\), and let \(o\)
be the number of odd degrees of \(H\).
Use the [tree \(T\) on bounded faces](jones-polygon.md#a-recursion-on-the-faces).
For a nonempty connected set \(W\) in \(T\), let
\[
    w(W)=4(-1)^{|W|-1}\prod_{v\in W}2^{\ell_v-2},
        \qquad \ell_v=\text{length of face }v .
\]
Write \(C_v\) for the sum of \(w(W)\) over sets containing
face \(v\), and \(C_e\) for its sum over sets containing
**both** faces along a diagonal \(e\). Then
\[
\begin{aligned}
 B={}&-2o-2\sum_i d_i\sigma_i\\
    &+\sum_{v\in T} C_v\left(2\ell_v+\sum_{i\in v}\sigma_i-C_v\right)\\
    &+\sum_{e=ij\ \mathrm{diagonal}} C_e(4-\sigma_i-\sigma_j+C_e).
\end{aligned}                                                       \tag{4}
\]
To compute these sums, cut a tree edge \(vw\) and denote by
\(U_{v|w}\) the rooted sum on the \(v\) side of the cut,
with weights divided by four as in (3) of the polygon proof.
Then
\[
 \begin{aligned}
 U_{v|w}&=2^{\ell_v-2}\prod_{x\sim v,\ x\ne w}(1-U_{x|v}),\\
 C_v&=4\cdot 2^{\ell_v-2}\prod_{x\sim v}(1-U_{x|v}),\\
 C_e&=-4U_{v|w}U_{w|v}\qquad(e\text{ shared by }v,w).
 \end{aligned}                                                       \tag{5}
\]
The minus sign comes from gluing two connected sets along
one tree edge. All \(U\)'s are even. A pass toward a root
followed by a pass away computes these products in linearly
many arithmetic operations, using exact division by the
nonzero factors \(1-U\).

### Differentiating the component weights

Use the [linear functional \(\mathbb E_2\)](jones-polygon.md#incidence-graphs-and-cycle-rank)
with edge weights two for presence and minus one for absence.
Use variance and covariance algebraically with respect to
this functional. They need no positivity here. Write \(X\)
for the number of present edges, \(c\) for the number of
components, \(L\) for the number of isolates and \(J\) for
the number of two-vertex components. The cycle rank is
\(\nu=X-n+c\) and \(P=\mathbb E_2\nu\).

Each component of size \(d\) has weight
\[
        g_d(D)=(2/D)^d\left(D-1+(-(D-2)/2)^d\right).
\]
Its value at two is one. Differentiating the logarithm of
the product of all the \(g_d\)'s at two gives
\(c-n/2-L/2\) and \(-c+n/4+3L/4+J/2\) for the first two
orders. The logarithm of the **sum** therefore gives
\[
    B=\mathbb E_2[-c+n/4+3L/4+J/2]
                  +\operatorname{Var}(\nu-X-L/2).
\]
The following identities use simplicity of \(H\).
Write \(R=\sum_{ij\in E(H)}\sigma_i\sigma_j\). Then
\[
\begin{aligned}
 \mathbb E_2 c&=P-2m+n, &\mathbb E_2 L&=n-2o,&\mathbb E_2 J&=2R,\\
 \operatorname{Var} X&=-2m, &\operatorname{Var} L&=-2o-4R,
    &\operatorname{Cov}(X,L)&=-2\sum_i d_i\sigma_i.
\end{aligned}
\]
Indeed an isolate has weight \(\sigma_i\). For two adjacent
vertices to be isolated the shared edge is absent just once,
reversing the product sign, and for them to form a component
that edge must instead be present. Two nonadjacent isolation
events factor. Each incidence contributes \(-2\sigma_i\) to
the last covariance. Substituting yields
\[
 B=-2o-2\sum_i d_i\sigma_i - P+\operatorname{Var}\nu
               -2\operatorname{Cov}(\nu,X)-\operatorname{Cov}(\nu,L).
                                                                    \tag{6}
\]

### Counting pairs of bounded faces

As in the polygon proof, \(\nu\) is the sum of indicators
that \(W\) becomes a bounded face after deleting the absent
edges. This event has weight \(w(W)\). It prescribes each
internal diagonal of \(W\) absent, and each boundary edge
present. Relative to the mean of \(X\) this costs two per
internal edge and one per boundary edge. Hence
\[
           \operatorname{Cov}(\nu,X)=-\sum_v \ell_v C_v .
\]
Each polygon vertex belonging to \(W\) lies on its boundary
and cannot be isolated. All other isolation events are
independent of this face event. The faces containing a given
vertex form a path in \(T\). Its intersection with \(W\)
is connected when nonempty, so the number of vertices of
the intersection minus its number of edges is the indicator
that the intersection is nonempty. This gives
\[
    \operatorname{Cov}(\nu,L)=
       -\sum_v C_v\sum_{i\in v}\sigma_i
           +\sum_{e=ij\ \mathrm{diagonal}} C_e(\sigma_i+\sigma_j).
\]

For ordered pairs of distinct connected sets, the two face
events cannot coexist on overlapping sets. For disjoint
adjacent sets the joint weight is half the product, since
a single common boundary edge is prescribed present twice.
For disjoint nonadjacent sets the weights multiply.
In the variance, equal sets contribute the extra \(P\)
from squaring the indicators. The product sum over all
overlapping pairs, including equal sets, is
\(\sum_v C_v^2-\sum_e C_e^2\), again by counting vertices
minus edges of a nonempty intersection. Half the product
sum over ordered adjacent disjoint sets is
\(\sum_{e}16U_{v|w}U_{w|v}=-4\sum_e C_e\) by (5).
Consequently
\[
       \operatorname{Var}\nu=P-\sum_v C_v^2+\sum_e C_e^2+4\sum_e C_e.
\]
Substitution into (6) proves (4).

## Proof of the exponential bound

Use the zigzag family from the introduction. Its graph \(H\)
has \(m=2t+1+4s\) edges. The starting triangles are
\((j,j+1,j+2)\) for \(0\le j<t\). At each step attach a
triangle on each exposed side of the current end triangle.
For clarity, if the tip is \(q\) and its neighbors are
\(p,r\) of odd and even degree respectively, attach on
\(pq,qr\) and take the new triangle on \(qr\) for the next
step. The initial triple is \((1,0,2)\). The new odd vertex
is \(r\), and the previous tip \(q\) takes its place as
the even neighbor. From the second step onward the new
odd vertex has degree five, since it was a tip of degree
two just before the preceding step. The other odd vertex
\(t\) keeps degree three. They are nonadjacent.

We prove
\[
                           B>16\cdot 2^{s+t}.                     \tag{7}
\]
The end face before any attachments has
\(C_0=8(1-2^t)/3\) by the path recursion \(U_j=2(1-U_{j-1})\),
\(U_0=0\). Adding a pair leaves all old face and diagonal
sums unchanged since the two new factors in (5) multiply
to one. Both faces in the \(k\)-th added pair have sum
\[
                C_k=8+2C_{k-1}=-8\left(1+\frac{2^t-4}{3}2^k\right).
\]
Indeed the new diagonal has sum \(2C_{k-1}\), and sets on
the new face alone contribute eight.

In (4) combine each new face with its attaching diagonal
\(ij\), writing \(h\) for its new tip. Their total contribution
using **final** degree signs is
\[
                (\sigma_h-6) C_k+32+8(\sigma_i+\sigma_j)
                              \ \ge\ -5C_k+16 .
\]
So all additions contribute at least \(32s-10 C_s\),
which exceeds \(32s+20\cdot 2^{t+s}\) for \(t\ge4\).

For an original face, \(|C_v|\le M=4\cdot2^t\) by (5),
since \(|U_j|\le 2^j\) and \(|1-U_j|\le 2^j\) on paths
of \(j\) faces by the explicit \(U_j=2(1-(-2)^j)/3\).
Thus its contribution is at least \(-M^2-9M\).
Each old diagonal contributes at least \(-9\) by completing
the square. The first line of (4) is at least \(-4-4m\).
Combining gives
\[
               B>20\cdot2^{t+s}-32t\,4^t .
\]
Indeed \(M^2+9M+9+8+8\le32\cdot4^t\) already for \(t=4\).
For \(t\ge6\), \(2^t\ge 10t\) by induction, so \(s\ge2t\)
and \(32t4^t\le4\cdot2^{t+s}\). This proves (7) there.

For \(t=4\) use the following small table in (4). The
starting faces in index order have sums \(-40,-24,-24,-40\),
and the three diagonals have sums \(-48,-16,-48\).
The four successive pairs have sums \(-72,-136,-264,-520\)
per face, with each new diagonal eight lower.
The odd vertices are \(4\) and the tip of the second
continuing triangle. Substitution gives \(B=9624>4096\).

Now the first real logarithmic derivative in the
[fourth-root test](jones-at-i.md#the-two-parts-of-the-derivative)
forces opposite weights \(a,-a\) at the two odd vertices
\(u,v\) if Jones is one. Let \(s_i\) sum the incident
edge half-lengths \(b_e\). Equation (3) then gives
\(B=2a(s_u-s_v)\), proving (1) by the degree count.
In particular \(2a\) must divide the explicitly computable
integer \(B\).

## Four more vanishing derivatives

We specify unit half-lengths for which the new obstruction
is needed even after testing the [first four moments at one](jones-four-moments.md#formulas-for-the-moments).
Write \(u=t\) for the degree-three vertex and \(v\) for
the degree-five vertex. We need an independent set \(A\)
containing \(v\) but not \(u\), such that
\[
  N_H(u)\cap A=\{t+1\},\qquad \sum_{i\in A}d_i=(m+1)/2.
\]
Put \(k=\lfloor(t-2)/4\rfloor\). Take \(v,t+1\), the
vertices \(3,6,\ldots,3k\) on the initial zigzag, and
\(s+t/2-3-2k\) of the tips from the noncontinuing triangles
that are not adjacent to \(v\).
Indeed \(3k\le t-3\) and the tip count is \(s-1\) or
\(s-2\). The noncontinuing tips all have degree two, are
mutually nonadjacent and see none of the chosen zigzag
vertices. Exactly one of them is adjacent to \(v\), namely
the one in the penultimate pair. The multiples of three
have degree four and are mutually nonadjacent.
The degree sum is \(5+2+4k+2(s+t/2-3-2k)=t+2s+1\),
as required.

Set \(a_i=-1\) on \(A\) and \(+1\) elsewhere. Take an
Euler trail in \(H\) from \(u\) to \(v\), starting with
\(u,t+1\). This is possible since deleting the first edge
leaves a connected graph with just \(t+1,v\) of odd degree.
Give the edges alternating \(b_e=+1,-1,\ldots,+1\). The
incident sums are \(s_u=s_v=1\), all others zero. Since
\(a_u=-a_v\), both parts of the first logarithmic derivative at
\(\mathrm i\) vanish by the [construction of the family](jones-polygon.md#why-the-derivative-can-vanish)
and (2) gives real second logarithmic derivative \(-4B\).

Here are the four-moment checks. Write \(d_e^*=a_i+a_j\)
for \(e=ij\). It is zero on edges meeting \(A\), two
elsewhere. Thus
\[
       T=\sum_i a_i s_i=0,\qquad
       \sum_i a_i s_i^j=\sum_e b_e(d_e^*)^j=0\quad(j\ge1)
\]
because the last sum is \(2^{j-1}T\). This gives \(S=0\).
The remaining term of \(R_4\) is
\(6\sum_{i\in e} a_i s_i b_e d_e^*\).
At \(v\) every incident edge has \(d_e^*=0\). At \(u\)
the sole such edge has sign \(+1\), leaving the other two
signs opposite. Thus \(R_4=0\). Finally
\[
 U=\sum_i s_i^2+2\sum_{ij\in E(H)}a_i a_j
   =2+2\left(m-2\sum_{i\in A}d_i\right)=0,
\]
by simplicity and independence. The moment formula proves
the four vanishings. The [polygon construction](jones-four-moments.md#overlapping-cycles-and-a-strictly-fourth-order-example)
realizes these as knot diagrams, with two crossings in
each of \(3(t+2s)+3\) twist strings.

## Checks

The [checker](../scripts/jones-polygon.py) accepts the bounded
faces in cyclic order, each as a list of vertex numbers.
Use consecutive vertex numbers from zero. The optional
weights are odd signed half-lengths, vertices first and then
edges in lexicographic order. The family command uses the
Euler trail signs by default. Its parameter is the initial
zigzag length, so the resulting graph grows exponentially.

~~~sh
python3 -S scripts/jones-polygon.py --self-test
python3 -S scripts/jones-polygon.py '[[0,1,2],[0,2,3]]' --weights=1,1,-1,1,1,-1,3,-3,1
python3 -S scripts/jones-polygon.py --family 4
~~~

The tests compare with full Jones polynomials on small diagrams
and an independent rank sum on a branching tree. They check
the first four moments separately for \(t=4,6,8\).
[Lean](../Proofs/JonesPolygonSecond.lean) checks scalar identities
in (2), (4) and (6), the estimates for (7), the tip count and
the last arithmetic steps. The color expansion, weighted
face calculation, graph construction and applications to
knots are paper arguments.
