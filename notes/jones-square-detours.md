# Jones detection with a square on each edge

There are even interlacement graphs with both signs on
both sides where **every neighbor sum is zero** and the
[fourth moment](jones-four-moments.md) also vanishes. We
give a determinant bound for a family of these graphs. For
a cycle the full polynomial has a closed form. The order of
its first difference from one at \(t=1\) is the cycle length.
For [independent signed lengths on a cycle](jones-cycle-squares.md),
comparison of the first two degrees at both ends forces an
exact tie at some vertex with unequal private lengths for
Jones one. In particular the cycle case with common private
weight \(b_v\) no longer needs \(b_v+\deg(v)n_v\ne0\) for
detection.

## Construction and results

Use a knot diagram after [erasures](jones-seifert-flow.md#simplifying-the-actual-knot)
with even totals. A vertex of the interlacement graph represents
one class and is weighted by half its signed total. Suppose
one component has the following form.

* Start with a simple bipartite graph \(G\) with \(m>0\)
  edges and minimum degree at least two. A vertex \(v\)
  has nonzero integer weight \(n_v\).
* Keep every edge \(uv\) and add a path of length three
  alongside it. The resulting square has corners \(u,u_e\)
  in one part and \(v,v_e\) in the other, where \(e=uv\).
  The new vertices are private to the edge \(e\).
  Give \(v_e\) weight \(-n_v\) for every incidence \(v,e\).

Write \(V\) for the factor from this component. We prove
\[
              \boxed{\quad |V(-1)|\ge 3^m.\quad}               \tag{1}
\]
This excludes Jones one for the knot. In fact (1) also holds
if all private copies of \(v\) are given a common nonzero
integer weight \(b_v\), provided
\(b_v+\deg(v)n_v\ne0\) at each vertex. The original weights
correspond to \(b_v=-n_v\).

For the rest of the results take the original weights.
Let \(r\) be the girth of \(G\), the shortest cycle length.
Then
\[
          V(e^z)=1+(2^r+2)z^r
                 \sum_{C:\, |C|=r}\prod_{v\in C}n_v
                 +O(z^{r+1}),                                  \tag{2}
\]
counting unoriented simple cycles once each. The sum can
cancel. In particular every \(r\ge6\) gives vanishing of the
first four moments.

For a **single cycle** on \(r\) vertices let \(D=2+t+t^{-1}\)
and \(y_v=t^{2n_v}\). We get
\[
 \boxed{
 V(t)=1+
 \left(\prod_v\frac{1-y_v}{D y_v^2}\right)
 \left(\prod_v(1+(D-1)y_v)+(D-2)D^{r/2}\right).}                \tag{3}
\]
Thus the order in (2) is exact and
\[
                V(-1)=\left(1-(-1)^{r/2}2^r
                                     \prod_v n_v\right)^2 .     \tag{4}
\]
Every even \(r\ge4\) and every choice of the nonzero weights
are realized by knots of diagram genus \(r\). We prove the
claims on paper.

## The determinant on edge coordinates

Use the [signed tree matrix](jones-common-divisor.md#the-traces-and-the-one-sign-theorem)
\(H\) on the component. It is totally unimodular with the stated
bipartite support. With \(A,B\) the diagonal half-weights on
the row and column sides,
\[
                 V(-1)=\det(I-4AHBH^t).
\]
On each square the two-by-two submatrix has entries \(\pm1\)
and determinant zero by total unimodularity. Write it as
an outer product of two signed unit pairs. All the squares
are edge-disjoint and cover the support, hence
\[
                  H=F_L F_R^t ,
\]
where each factor has \(m\) columns, one per base edge.
The column for \(e=uv\) on the side of \(v\) has signed
units at \(v,v_e\) only. In particular the private rows
supply an invertible diagonal submatrix on each side.

By the rectangular determinant identity,
\[
       V(-1)=\det(I_m-4P_L P_R),\qquad
       P_L=F_L^t A F_L,\quad P_R=F_R^t B F_R .                  \tag{5}
\]
On either side group the edge coordinates by their endpoint
\(v\) on that side. The block at \(v\) is
\[
                b_v I_{d_v}+n_v f_v f_v^t,\qquad
                d_v=\deg(v),\quad f_v\in\{\pm1\}^{d_v}.
\]
It has eigenvalues \(b_v\) on the orthogonal complement
of \(f_v\) and \(b_v+d_v n_v\) on its span. These are nonzero
integers under the hypotheses of (1). Thus both \(P_L\)
and \(P_R\) increase or preserve every Euclidean norm.
For every \(x\) we get
\[
         \|(I_m-4P_LP_R)x\|
             \ge 4\|P_LP_R x\|-\|x\|\ge3\|x\|.
\]
All \(m\) singular values are at least three, proving (1).
The rank of \(H\) over the binary field is exactly \(m\)
by the private rows, so this component contributes \(m\) to
the diagram genus.

## Why the first possible term comes from shortest cycles

In the [binary rank formula](jones-common-divisor.md#a-polynomial-with-many-prescribed-roots)
use independent variables \(y_v\) at the base vertices and
\(y_v^{-1}\) at their private copies, and keep \(D\) independent.
Setting \(y_v=1\) deletes that vertex and all its copies.
Other private vertices on the lost edges become isolated
and can be dropped, since toggling them leaves the rank
unchanged. Thus setting all variables outside \(S\) to one
gives exactly the construction on \(G[S]\).

A base vertex of degree one and its only private copy have
identical neighborhoods. Selecting either or both in the
rank formula has the same effect on rank. Their total
nonselection weight is \(y_v y_v^{-1}=1\), so their total
selection weight is zero. They disappear, and the private
copy of the other endpoint on this edge is now isolated.
Consequently deleting a base leaf preserves the entire
expression, as does deleting an isolated vertex.

Expand about \(y_v=1\). Any nonconstant monomial with
support \(S\) must have **minimum degree at least two in
\(G[S]\)**. Otherwise the expression restricted to \(S\)
is independent of at least one of its variables by the
preceding deletion. Such \(S\) contains a cycle, so has
size at least \(r\). At equality \(G[S]\) is a chordless
cycle. Only the product of the \(r\) first-order terms can
contribute there. Since the coefficients are regular at
\(D=4\), (2) now follows from the cycle formula (3).

## A Fourier calculation for one cycle

Keep \(y_v,D\) independent. Prove (3) at \(D=2^k\) for every
\(k\ge1\). This suffices by Laurent polynomial identity.
Use colors in \(\mathbb F_2^k\) with the symmetric matrix
\[
           W_{ab}=(-1)^{a\cdot b},\qquad W^2=DI.
\]
At a vertex of weight variable \(y\) give color \(a\)
the factor
\[
                   f_y(a)=y[a=0]+(1-y)/D .
\]
Sum the product of all color factors and all edge entries
of \(W\). This is the binary rank formula. Indeed expanding
the factors chooses zero colors or uniform colors. Averaging
the signs over the uniform colors on the row side imposes
the binary linear constraints on the column colors given by
the selected rectangular submatrix. At rank \(\rho\) their
probability is \(2^{-k\rho}=D^{-\rho}\).

Around one square the sign is
\[
          W_{x_u+x_{u_e},\ x_v+x_{v_e}} .
\]
At each base vertex \(v\) the two resulting colors on the
incident edges are the base color plus the two private
colors. With \(y=y_v\), their joint weight matrix is
\[
 K_y=B_y\,\operatorname{diag}(f_y)\, B_y,\qquad
 B_y=y^{-1} I+(1-y^{-1})\mathbf1\mathbf1^t/D.
\]
Indeed \(B_y(a,x)=f_{1/y}(a+x)\). The full sum for a cycle
is therefore the trace of the ordered product of \(K_yW\)
over its vertices.

The span of the zero-color basis vector \(e_0\) and the
all-ones vector \(\mathbf1\), and its orthogonal complement,
are invariant under all three matrices \(B_y,\operatorname{diag}(f_y),W\).
On the complement \(K_y\) acts by
\(\alpha_y=(1-y)/(Dy^2)\). The trace contribution is
\((D-2)D^{r/2}\prod_v\alpha_{y_v}\), since \(r\) is even.

On the two-dimensional span, \(W e_0=\mathbf1\) and
\(K_y\mathbf1=e_0\). The latter follows from
\(B_y\mathbf1=\mathbf1\) and \(B_y f_y=e_0\).
Thus the products are triangular in a common basis with
first diagonal entry one. The second entry of \(K_yW\)
is its determinant on this span, namely
\[
       y^{-2}\cdot\frac{(1+(D-1)y)(1-y)}{D^2}\cdot(-D)
                  =-(1+(D-1)y)\alpha_y .
\]
The product of these entries has positive overall sign
because the cycle is even. Adding the two traces proves (3).

For (2), put \(t=e^z\). Each \(\alpha_{y_v}\) starts with
\(-n_v z/2\), and the parenthesis in (3) at \(z=0\) is
\(4^r+2\cdot2^r\). For (4), put \(t=-e^z\).
Then \(D=-z^2+O(z^4)\),
\(\alpha_{y_v}=2n_v/z+O(1)\), and
\(1+(D-1)y_v=-2n_v z+O(z^2)\). Taking the limit gives (4).

## Diagrams and checks

For one cycle first subdivide each edge into three, obtaining
a cycle of length \(N=3r\). One double occurrence word for
the latter starts with \(0,N-1\), followed by the successive
pairs \(i,i-1\) for \(1\le i<N\). Its interlacement graph
is the cycle, directly by alternating endpoints.

At every subdivided edge \(u,p,q,v\) reverse the open
interval between visits to \(p\), then to \(q\), then to
\(p\) again. Each reversal toggles adjacency exactly among
the neighbors of its letter. Indeed a neighbor has just
one visit inside the interval. The first reversal adds
\(uq\). The second removes \(up\) and adds \(uv,pv\).
The third removes \(qv\). Exchanging the names \(p,q\) now
gives the desired square, with all other edges unchanged.
This works also for several base cycles joined one vertex
at a time. To identify the common letter \(v\) in
\(vAvB\) and \(vCvD\), use \(vACvDB\). No other pair of
letters from different words alternates.

The resulting graph is bipartite, so draw the two chord
families on opposite sides of a circle. Insert the prescribed
even twists by the [strip construction](jones-common-divisor.md#a-determinant-one-family).
This gives a single knot and precisely the specified class
graph. There are no duplicate neighborhoods since each base
vertex has degree at least four in the expanded graph,
and its incident private neighbors distinguish it. Each
private vertex has a distinct private neighbor of its own.

The [script](../scripts/jones-square-detours.py) verifies
the chord construction, compares (3) with the full polynomial
by [block contraction](jones-block-contraction.md) for
cycles of lengths four and six, and also uses the direct
binary sum for length four. It checks (4) and the first
nonzero moments, and uses the integral lift for length
twelve and two cycles meeting at one vertex.

[Lean](../Proofs/JonesSquareDetours.lean) checks the cancellation
of the two leaf weights, the Fourier transfer on the two-dimensional
summand, the triangular product rule and scalar identities in
(2) and (4). The rank, norm and diagram arguments are on paper.

~~~sh
python3 -S scripts/jones-square-detours.py --self-test
python3 -S scripts/jones-square-detours.py 1 -2 1 3
python3 -S scripts/jones-square-detours.py --gauss 1 1 1 1 1 1
~~~
