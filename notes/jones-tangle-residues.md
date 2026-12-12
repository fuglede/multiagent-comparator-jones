# A denominator test for branching tangle trees

For detection without a residue hypothesis, see the
[second-order argument](jones-arborescent-curvature.md).
The test below gives a separate obstruction at a root of unity.

Use the [operations and notation of the indefinite bracket form](jones-tangle-tree.md).
In particular, write an algebraic tangle by adding two children at each
node and allowing arbitrary boundary operations on the outputs. A leaf
is a rational tangle, measured in the coordinates at its first addition.

**Theorem (paper proof with Lean-checked scalar inequalities).**
Glue two nontrivial trees, each with at least one sum, to obtain a knot.
If for some even \(k\) from 8 through 28 **every leaf denominator**
satisfies
\[
                        q\not\equiv 0,1,-1\pmod k,           \tag{1}
\]
the Jones polynomial is nonunit. For example, all denominators from
2 through 26 may be used together, with unrestricted branching, depth,
numerators and intervening twists. The same choice \(k=28\) permits
every translate of this interval by a positive multiple of 28.

Condition (1) is sufficient, not necessary. It is tested in a *single*
presentation with a *common* \(k\). The theorem only needs the two
height bounds proved below, so they can be used directly if the residue
test is inconclusive.

## Heights of rational tangles

Take \(z=-A^4=\exp(2\pi i/k)\), put \(u=\pi/k\), and set
\(d=4\sin^2 u,\ r=1-d\). Then \(1/20\le d\le3/5\). For the lower bound
use \(\sin(\pi/28)>3.14/28-(3.14/28)^3/6\), and for the upper bound
use \(4\sin^2(\pi/8)=2-\sqrt2\).

In the coordinates \((a,c)=(a,b/A^2)\) of the chain proof let
\(H=|a|^2\). We will show that under (1)
\[
 \begin{split}
 H&\ge 4-d,\\
 H&\ge (3-d)^2\qquad\text{if }q\text{ is odd}.              \tag{2}
 \end{split}
\]
We give the path argument in detail, including why it terminates.
No discreteness or faithfulness assumption on a specialized braid
representation is needed.

### A graph with cyclically ordered neighbors

Let \(G\) be the abstract group with generators \(S,T\) and relations
\(S^2=(ST)^3=T^k=1\). There are two actions to keep track of.

* At \(z=e^{2iu}\), use the complex matrices
  \(S(a,c)=(c,-z^{-1}a),\ T(a,c)=(a,a+zc)\), up to a common scalar
  of modulus one. Direct multiplication verifies the relations up
  to such scalars. Each determinant has modulus one.
* At \(z=1\), use the integral matrices reduced modulo \(k\), up
  to overall sign. They also satisfy the relations in this quotient.

Use vertices \(g\langle T\rangle\), base vertex \(o=\langle T\rangle\)
and neighbors \(gT^j S\langle T\rangle\) for \(j\bmod k\).
This is a connected undirected graph because \(S\) is an involution
and the generators suffice. Consecutive neighbors are joined by an
edge: \(STS=T^{-1}ST^{-1}\). The indexing is only used to construct
paths and need not be assumed injective.

Write \(e=(0,1)^{\mathsf T}\), the infinity tangle up to phase.
At a vertex \(v=g\langle T\rangle\), the height \(h(v)\) is the
squared modulus of the first component of \(ge\). The first component
of \(ge\) in the modular action is its denominator residue up to sign.
Both are well defined since \(T\) fixes \(e\) projectively with unit
multiplier. A word producing a rational tangle of slope \(p/q\)
produces exactly these data by the boundary twist formulas. At
\(z=1\) the unimodular matrices give a primitive vector \(\pm(q,p)\)
before reduction. The denominator residue of \(o\) is zero and those
of its neighbors are \(\pm1\). All neighbors of \(o\) have height one.

### Removing a peak

Let \((a,c)=g^{-1}e\). Then \(|a|^2=h(v)\), by the two-by-two inverse
formula. Put \(\beta=a+(z-1)c\). Since \(F=-1\) for a rational tangle,
\(|\beta|^2=rh(v)+d\). The heights at the neighbors are
\[
         h_j=\frac{|a-z^{-j}\beta|^2}{d}.                   \tag{3}
\]
Indeed apply the inverse word \(ST^{-j}g^{-1}\) to \(e\).
The twist leaves \(a\) fixed and multiplies \(\beta\) by \(z^{-j}\),
then \(S\) takes the second coordinate to the first.

At positive height \(h=h(v)\), the indices with \(h_j\le h\) lie on
a single closed arc about alignment of \(z^{-j}\beta\) with \(a\).
If \(b_0=|\beta/a|>0\), the cosine of the angle must be at least
\((r+b_0^2)/(2b_0)\ge\sqrt r\). Thus the half-width is at most
\(\arcsin(2\sin u)<3u\). For the strict inequality use \(3u<\pi/2\)
and \(\sin(3u)-2\sin u=\sin u(1-4\sin^2 u)>0\).
The spacing is \(2u\), so there are at most three consecutive
indices. When two of them are separated by an intermediate index,
its height is strictly less than \(h\).

Choose a shortest path from \(o\) to a given vertex and among those
minimize the sum of heights. There are finitely many paths at that
length. This path has no internal weak local maximum of positive
height. Otherwise its two adjacent vertices are among the indices
just considered. Equal or consecutive indices shorten the path. For
indices two apart, go through the intermediate neighbor instead of
the peak. This has the same length and strictly smaller sum of heights.

The first step has height one, so the heights increase strictly
thereafter. Consequently \(o\) is the only vertex of height zero
and every vertex of height one is its neighbor. If the distance is
two, the vertex has representative \(T^i S T^j S\). The height and
denominator residue are
\[
             \frac{\sin^2(ju)}{\sin^2 u},\qquad \pm j\bmod k.
\]
At distance two the height exceeds one, hence is at least
\(4\cos^2u=4-d\), and at least \((3-d)^2\) if \(j\) is odd. This uses
\(\sin(3u)/\sin u=3-d\) and even \(k\). Monotonicity along the
selected path gives the first bound at all larger distances too.

### Excluding a small height at larger distance

For \(h>1\), \(\sqrt r\le b_0\le1\). Choose the nearest alignment
in (3), at angle at most \(u\). This gives some neighbor of height
\[
 \frac{h_j}{h}\le
 \frac{(1-\sqrt r)^2+2(1-\cos u)}{d}
 =\frac{1-\sqrt r}{1+\sqrt r}+\frac1{4\cos^2(u/2)}.
\]
The right hand side is less than \(1/2\) for \(u\le\pi/8\)
(use \(\sqrt r>0.63\) and \(\cos^2(\pi/16)>0.96\)).
If \(d\le1/3\), it is less than \(2/5\) using \(\sqrt r>0.8\).
For \(1/3\le d\le3/5\) we have
\((3-d)^2\le2(4-d)\) by expansion, and for \(0<d\le1/3\) we have
\((3-d)^2<(5/2)(4-d)\). Thus if \(1<h<(3-d)^2\), the chosen
neighbor has height less than \(4-d\), and is at distance at most
one from \(o\). This puts the original vertex at distance at most two.
The distance-two computation now proves (2), since (1) excluded the
base vertex and its neighbors. This proves the claimed gap.

## Propagating the bounds

The two proper arcs of a rational tangle of even denominator pair
the ends on each side vertically. For example this holds at infinity,
and the three endpoint pairings transform just as the three nonzero
vectors \((q,p)\) modulo two. Adding one exchanges the two pairings
with odd \(q\), and rotation exchanges horizontal and vertical.
Two rational leaves at the same sum cannot both have even denominator:
their abutting vertical pairs would create a closed component inside
the tangle. It would persist alongside the remainder in the final
closure, violating knothood.

Call a sum strong when \(F>3\) and \(dF>r\). At two leaves (2)
and the parity observation give
\[
 F+1\ge(1-d)(3-d)((3-d)^2-1)>4,\qquad d(F+1)>1 .
\]
For the first inequality use \(d\le3/5\). For the second, multiply
the displayed lower bound by \(d\). The resulting product of the
positive affine factors \(d,1-d,3-d,2-d,4-d\) is log-concave,
so it is bounded below by the smaller of its endpoint values on
\([1/20,3/5]\), both greater than one.

A rational attachment preserves strength since \(H\ge1\) there.
For two strong children, the last identity of
[the bracket proof](jones-tangle-tree.md#why-an-indefinite-form-helps)
gives \(rF_{x+y}\ge dF_x F_y>rF_y\). Thus by induction every
nontrivial subtree is strong independently of boundary operations.
At the final gluing,
\[
              |P(x,y)|^2\ge dF_xF_y>3r\ge6/5>1.
\]
This excludes the unknot polynomial.

[The Lean verification](../Proofs/TangleHermitian.lean) checks the
scalar estimate at two leaves by subdividing the parameter interval
instead of using logarithms. It checks both propagation steps and
the closing inequality. The graph argument and its connection to
the bracket and to knothood are on paper.

## A consequence for all arborescent knots

The same argument gives a test without any restrictions on the leaf
denominators. Here arborescent means a closure built from rational
tangles by horizontal sums and rotations, with boundary operations
allowed. A \(k\)-move inserts or deletes \(k\) consecutive half twists
of one sign on two parallel arcs in a ball, with no restriction on
their orientations. We also allow isotopy. Even \(k\) preserves the
endpoint pairing and hence the number of components.

**Theorem (paper proof with exact polynomial certificate).** Let \(K\)
be any such knot. For each
\[
  k\in\{12,14,16,18,20,22,24,26\},\qquad t=-e^{-2\pi i/k},
\]
one has
\[
 |V_K(t)|\ge1,\qquad
 |V_K(t)|=1\ \Longleftrightarrow\
 K\text{ is } k\text{-move equivalent to the unknot}.       \tag{4}
\]
In particular a unit-Jones arborescent counterexample must be trivial
under **each** of these eight move relations. The moves need not be
isotopies, and the reductions may depend on \(k\).

### Removing rational inputs of height zero or one

Keep \(z=e^{2\pi i/k}=-A^4\), so \(t=A^{-4}\). A \(k\)-move changes
the bracket by a unit-modulus scalar: the matrix \(T^k\) is the
identity in the chosen coordinates up to phase by the geometric sum.
Apply this locally to the through tangle and then pair with any
exterior. Writhe normalization preserves the modulus. This proves
one direction of (4), for arbitrary knots.

For the other direction, a rational tangle of height zero or one can
be made infinity or integral, respectively, by \(k\)-moves and isotopy
relative to its four ends. In fact in the graph above its word is at
the base vertex or at a neighbor. Thus its element of \(G\) is \(T^j\)
or \(T^i S T^j\). Word equality in this presentation is generated by
free cancellations and the relators. On rational tangles the moves
\(S^2,(ST)^3\) act trivially up to unframed isotopy by the classical
slope action and classification. Each insertion or deletion of \(T^k\)
is realized by a \(k\)-move. These replacements work in the middle
of a word, since the partial input there is rational and the subsequent
boundary operations are outside the replacement ball. Finally \(T^j\)
fixes infinity up to isotopy and \(T^i S T^j\) sends it to the integer
\(i\).

Thus in an expression for a knot we can eliminate a rational summand
of height one by boundary twists on the other summand. A height-zero
summand extracts a local denominator closure of the other summand and
leaves infinity, as in [the chain proof](jones-tangle-tree.md#closing-a-chain).
We handle extracted connected summands separately. Every surviving
rational summand has height greater than one, and hence satisfies (2)
by the graph argument, whether or not its denominator passes (1).
The parity restriction used in the strength estimate still holds.

### Three rational inputs

We need a bound when just three rational tangles of heights greater
than one remain in a cyclic sum. At most one has even denominator:
two would be adjacent in the cycle and create a separate component.
Write \(H_i\) for the heights, \(L=4-d,\ M=(3-d)^2\).
After relabeling \(H_1\ge L,\ H_2,H_3\ge M\). By the character
formula and the reverse triangle inequality, the numerator closure
bracket \(P\) satisfies
\[
 \sqrt d\,|P|
 \ \ge\ r\prod_i\sqrt{H_i}-\prod_i\sqrt{rH_i+d}
 =\prod_i\sqrt{H_i}\left(r-\prod_i\sqrt{r+d/H_i}\right).
\]
Indeed \(\delta P=\prod_i\beta_i-r\prod_i a_i\). Both factors
on the right increase in each height, and the parenthesis is positive
at the lower bounds by the next estimate.

For the eight indicated values of \(k\),
\(29/500\le d\le135/500\). Use
\(\sin(\pi/26)>3.14/26-(3.14/26)^3/6\) and
\(4\sin^2(\pi/12)=2-\sqrt3\). On this entire interval
\[
 r\sqrt L\,M > \sqrt d+B,\qquad B=(2-d)(rM+d).
\]
Here \((2-d)^2=rL+d\). To check the strict inequality, let
\(K=r^2 L M^2-B^2-d\). The [integer certificate](../scripts/tangle-three-leaf.py)
verifies \(K>0\) and \(K^2-4dB^2>0\), sufficient by squaring twice.
For each polynomial, divide by the positive factor \(d\), substitute
\(d=(29+135s)/(500(1+s))\), and clear denominators. All coefficients
are positive, including the leading one for the upper endpoint.
Thus \(|P|>1\) for this last three-input case.

### Induction on the expression

For clarity, begin with a rational filling of any expression. Push
final boundary operations onto the filling. The induction parameter
is the total number of addition nodes, counting rational tangles as
single leaves and ignoring boundary operations. Connected sums
multiply the moduli. If both factors reduce to the unknot by
\(k\)-moves, so does their connected sum: carry out the two finite
move sequences away from the joining arcs, moving the connected-sum
site along the component as necessary.

First eliminate any rational child of height at most one at an internal
addition, as above. Each resulting closed problem has fewer additions.
A purely rational gluing is the denominator closure of a rational
tangle after transferring boundary operations. Closing the vertical
ends on each side gives \(\beta=a+\delta b\), so the squared
modulus is \(J=rH+d\). Height zero would give the denominator
closure of infinity after \(k\)-moves, which has two components.
Thus \(H\ge1\), giving \(J\ge1\), with equality only at height
one. In that case the denominator closure reduces by \(k\)-moves
to the denominator closure of an integer, an unknot.

Otherwise the last sum and its rational filling make a cyclic sum
of three pieces \(X,Y,C\), with \(C\) rational. If \(C\) has height
zero, replace it by infinity and split off the denominator closures
of \(X,Y\). If its height is one, replace it by an integer. When
either \(X\) or \(Y\) is rational the integer can be merged with
that piece to form a rational filling of the other, decreasing the
addition count. When both are nontrivial trees the integer acts by
boundary twists and we have two strong outputs, giving strict
inequality by (1) of the [Hermitian form argument](jones-tangle-tree.md#why-an-indefinite-form-helps).

Finally let \(C\) have height greater than one. If both \(X,Y\)
are rational this is the three-input estimate. Otherwise pair a
nontrivial tree with the sum of the other piece and \(C\).
Both outputs are strong by (2) and the propagation proof, so again
the modulus exceeds one. Cyclically cutting the diagram between the
desired pieces realizes these groupings. This completes the induction
and proves (4).

### Why the move tests are insufficient

There is a family passing the determinant test and **any prescribed
finite list** of these move tests. Take \(a\ge6\) even and divisible
by all the listed orders. Form the cyclic sum of the three vertical
twist tangles of slopes
\[
           1/a,\qquad 1/(1-a),\qquad 1/(a^2-a+1).
\]
Here slope \(1/j\) is a quarter turn of the integer \(-j\).
There is one vertical endpoint pairing and two diagonal pairings,
so tracing the connections gives one component. The modulus at
\(t=-1\) is
\[
       |a(1-a)+(a+1-a)(a^2-a+1)|=1 .
\]
For every listed \(k\), reduce the three twist parameters modulo
\(k\) to \(0,1,1\). The first tangle is now infinity, giving the
connected sum of two denominator closures of integers, hence an
unknot. Nevertheless each original diagram has three proper inputs,
and [the variable-angle estimate](jones-tangle-tree.md#closing-three-rational-tangles-directly)
gives modulus strictly larger than one at another point. These are
nontrivial knots. Thus even simultaneous success at all eight orders
together with determinant one would not establish unit Jones.
