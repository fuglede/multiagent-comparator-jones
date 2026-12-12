# An indefinite bracket form for algebraic tangles

The [second-order cut identity](jones-arborescent-curvature.md)
now gives detection for all arborescent knots. The argument below
also gives a finite-angle modulus bound for two chains.

The Jones polynomial detects the unknot among **knots obtained by a
chain of rational tangle additions and arbitrary intervening boundary
twists**. Here a chain may have any length and the rational slopes
may have arbitrarily large numerators and denominators. A second
result handles [branching trees](jones-tangle-residues.md) subject
to a residue condition only on their rational inputs.

These are paper proofs. The algebra of the Hermitian form and the
bounds used in the induction are checked in
[Lean](../Proofs/TangleHermitian.lean). The braid application is in
[the four-run reduction](jones-four-run-reduction.md).

## Precise operations

Use the horizontal tangle convention of
[Sikora, §§2 and 5–6](https://arxiv.org/pdf/2005.08162).
Rational tangles have slopes \(p/q\) in lowest terms with \(q\ge0\).
Call an input **proper** here if \(q\ge2\), excluding integers and
infinity. A boundary operation is a quarter turn or the introduction
of a half twist of either sign on two adjacent ends. These operations
and their inverses preserve rationality. The mirrors of all statements
hold as well.

* For a **chain**, begin with a rational tangle. At each step perform
  arbitrary boundary operations and add a rational tangle on either
  side. Finish by gluing to a rational tangle, allowing boundary
  operations again. This includes numerator and denominator closures.
* For the quantitative theorem first build two chains, each starting
  with a sum of two proper inputs and thereafter adding only proper
  inputs. Glue the outputs along their four ends after arbitrary
  boundary operations. The two sides can have different lengths.
  We prove **the squared bracket modulus exceeds two at a common
  parameter on the unit circle**. No knot hypothesis is needed for
  this estimate. In particular it excludes unit Jones for a knot.
* For a **tree**, the two children of a sum can themselves be outputs
  of trees. At each sum any child that is a rational leaf must be
  proper in the coordinates in which it is added. Boundary operations
  are unrestricted on outputs of sums. A nontrivial tree has at least
  one sum. A useful sign lemma works for these trees without the
  residue condition.

The quantitative theorem and the chain statement are related by
[reducing the closing rational tangle](#closing-a-chain). This is
important because a rational closing tangle alone does not provide
one of the two lower bounds.

## Why an indefinite form helps

Write \(\delta=-A^2-A^{-2}\) and specialize on the unit circle with
\(0<d=\delta^2<1\). Put \(r=1-d\). Write \(x=(a,b)\) for the bracket
vector in the horizontal and vertical matchings, with a circle valued
at \(\delta\) in the open tangle. The numerator closure of the horizontal
sum of \(x,y\), normalized to give one on one circle, is the bilinear
pairing
\[
 P(x,y)=x^{\mathsf T}
 \begin{pmatrix}\delta&1\\1&\delta\end{pmatrix}y .
\]
This follows by closing the four basis cases, as in the repository's
[bracket pairing](bracket-tangle-pairing.md). Rotations swap the two
coordinates. A positive integer crossing has vector \((A^{-1},A)\).

Use the real quantities
\[
 H(x)=|a|^2,\quad J(x)=|a+\delta b|^2,\quad
 F(x)=-P(x,\bar x)/\delta .
\]
Then \(J=rH-dF\). Under horizontal addition both \(H,J\) multiply:
the new coordinates are \(aa',ab'+ba'+\delta bb'\). The quantity
\(F\) is invariant under boundary operations. For rotation this is
symmetry. For a crossing both multiplicative quantities are one,
so \(F\) is unchanged. Hence every rational tangle has \(F=-1\).
Framing changes multiply both entries by a unit complex scalar and
affect none of these quantities.

For arbitrary outputs \(x,y\) the Gram determinant identity gives
\[
 |P(x,y)|^2=d F(x)F(y)+r|\det(x,\bar y)|^2 .                \tag{1}
\]
In this range the last term is nonnegative. It gives a **lower**
bound whenever the two signs agree. Any gluing under consideration
can be drawn in this pairing by absorbing boundary operations into
one of the outputs.

Write \(F_x=F(x)\) and similarly for \(H,J\), and \(z=x+y\) for the
tangle sum. Multiplicativity gives three useful forms of one identity:
\[
\begin{aligned}
 F_z &= r(H_x-1)(H_y-1)-1
                &&(x,y\text{ rational}),\\
 F_z &= J_y F_x+r H_x(H_y-1)
                &&(y\text{ rational}),\\
 r F_z &= d F_x F_y+J_x F_y+J_y F_x+J_x J_y
                &&(\text{arbitrary }x,y).
\end{aligned}                                                    \tag{2}
\]
In particular a rational attachment with \(H_y\ge1\) preserves or
increases a positive \(F_x\), since \(J_y=1+r(H_y-1)\).
Two positive children have positive sum with
\(F_z\ge(d/r) F_x F_y\).

## A common parameter for all rational leaves

Let \(Q\ge2\) be the largest leaf denominator, taken across both
sides of the gluing. Choose
\[
 z=-A^4=e^{i\theta},\qquad \theta=1/Q,\qquad
 d=4\sin^2(\theta/2).
\]
Here \(z\) denotes a scalar. We have
\[
 \frac{9}{10Q^2}\le d\le\frac{1}{Q^2}\le\frac14             \tag{3}
\]
by \(u-u^3/6\le\sin u\le u\) for \(0\le u\le1/4\).
For a rational input of denominator \(q\in[2,Q]\) we claim
\[
                 H\ge 3q^2/4,\qquad H\ge 7/2.              \tag{4}
\]

Here is a short proof of the required positivity and degree bound.
In coordinates \((a,c)=(a,b/A^2)\), adding one and rotating act,
up to common phases, by
\[
 T(a,c)=(a,a+zc),\qquad S(a,c)=(c,-z^{-1}a).
\]
At \(z=1\) these give the slope \(c/a\), since the moves add one
and take the negative reciprocal. Integer shifts do not change \(H\).
Reduce \(p/q\) to \(0<p<q\). Begin with \((1,1)\), and use
\(T\) and \(ST^{-1}S\), the latter represented after rescaling by
\((a+zc,zc)\). These generate the pair \((q,p)\) at \(z=1\) by
reversing the subtractive Euclidean algorithm. Each subtraction
reduces the maximum of the two positive entries by at least one.
Thus there are at most \(q-1\) steps. By rational tangle classification
this constructs the given tangle up to the shifts and framing already
accounted for.

The resulting \(a(z)\) has nonnegative integer coefficients, sum
\(q\), and degree at most \(q-1\). Project onto the bisector of the
sector containing its terms. Then
\[
 |a(z)|\ge q\cos((q-1)\theta/2)\ge 7q/8 .
\]
This gives both bounds for \(q\ge3\). For \(q=2\), \(a=1+z\) and
\(H=4-d\ge15/4\). This proves (4).

## The chain bound and a sign test for arbitrary trees

For two proper rational inputs (2)–(4) give
\[
 F_{x+y}>3,\qquad F_{x+y}\ge\max(H_x,H_y).
\]
Indeed \(r\ge3/4\), \(H_x,H_y\ge7/2\), and already
\((3/4)(5/2)(H_x-1)-1\ge H_x\). Each further attachment of a proper
rational \(y\) preserves these bounds for all preceding inputs and
also gives \(F_{x+y}\ge H_y\), since \(F_x>3\) and \(J_y\ge 3H_y/4\).
Boundary operations between the additions preserve \(F\) exactly.

The side containing a leaf of denominator \(Q\) now has
\(F_x\ge 3Q^2/4\), so \(dF_x\ge27/40>2/3\).
On the other side \(F_y>3\). Equation (1) gives
\[
                         |P(x,y)|^2>2.
\]
At a unit parameter, the writhe normalization does not change this
modulus. In particular even a signed monomial bracket is impossible.

**Sign test.** At the very same parameter every nontrivial tree with
proper leaves has \(F>0\). This follows by the last two rules of (2)
even at a sum of two nontrivial children. Thus no such tree can have
the projective bracket vector of a rational tangle over the Laurent
field. Indeed equality would force the determinant of their vectors
to vanish at this parameter. Both vectors are nonzero and the opposite
signs preclude proportionality, since scalar multiplication rescales
\(F\) by the squared modulus. This rules out this source of a
[two-probe counterexample](tangle-equation-reduction.md).

The sign test alone does not give the quantitative conclusion for
all trees. At a join of two positive children the guaranteed factor
\(d/r\) can be small. The [residue argument](jones-tangle-residues.md)
chooses another parameter to address that loss.

## Closing a chain

We explain how the coefficient obstruction proves detection for the
whole chain class. Only in this paragraph do we require a knot.

An integer summand can be absorbed as boundary twists. If a partial
chain is rational we may replace it by its rational representative.
A sum with infinity separates a local denominator closure of the
other summand: the near vertical arc of infinity caps two of its
ends, and its remaining two ends form a long arc whose closure is
that denominator closure. The surviving tangle is infinity with the
long arc tied in. A closed component there would contradict knothood
of the final diagram. Thus this extracts a connected summand, to
which we apply the same proof with fewer additions. This also handles
an initial infinity input. Knot factors of a unit product are unit by
the [Laurent unit and first-moment argument](jones-singleton-cut-unit-factors.md).

Consequently, ignoring extracted factors, a chain is rational or
starts with two proper rationals and thereafter attaches only proper
rationals. Push the final boundary operations across the gluing sphere
onto the rational closing tangle \(C\), choosing coordinates so the
last diagram is the numerator closure of
\[
                             X+R+C
\]
with \(R\) the last proper rational and \(X\) the previous partial
chain. Use cyclic order of the summands in this closure to group
\(R,C\) together, reversing the order of the description if the last
attachment was on the other side.

* If \(C\) is integral, \(R+C\) is rational. This is a rational
  closure of the shorter chain \(X\).
* If \(C\) is infinity, the denominator closure of \(X+R\) is a
  connected sum of the denominator closures of \(X\) and \(R\).
* For proper \(C\) and rational \(X\) we have a Montesinos closure.
  For proper \(C\) and a nontrivial chain \(X\) we have exactly the
  two sides of the quantitative estimate, \(X\) and \(R+C\).

The induction starts with rational links, since a gluing of two
rational tangles is rational by moving the boundary operations of
one onto the other. The Montesinos and rational cases fall under
[Stoimenow, §4.2, Corollary 4.1](https://arxiv.org/pdf/math/0606255#page=16).
The following argument also handles the required cases directly.

## Closing three rational tangles directly

The denominator closure has bracket \(a+\delta b\). At \(A^2=i\)
its modulus is \(q\) for a rational tangle of slope \(p/q\), by the
unimodular slope action at \(z=1\). Modulus one forces an integer
tangle, whose denominator closure untwists. This handles all rational
gluings. In a cyclic sum of three rational tangles an integral one can
be absorbed, and infinity splits the denominator closures as above.

For three proper inputs, the modulus at \(A^2=i\) is
\[
        |p_1 q_2 q_3 + q_1 p_2 q_3 + q_1 q_2 p_3|.
\]
Indeed \((a_i,b_i)\) is \((q_i,i p_i)\) up to phase there, and at
\(\delta=0\) the numerator closure takes the second coordinate.
Thus modulus one requires pairwise coprime denominators. Order them
so \(2\le q_1<q_2<Q=q_3\). Then \(q_2\ge3,\ Q\ge5\).

Use the common parameter of (3), now with \(d\le1/25\) and
\(\sqrt d\ge 0.99/Q\) by the same sine bound. Let \(H_i\) denote
the three heights from (4). We have
\[
 H_1\ge 3.96,\qquad H_2\ge8,\qquad H_3\ge 75/4,\qquad
 \sum_i 1/H_i<0.44 .
\]
For denominator two use \(H=4-d\), and for three use
\(H=(3-d)^2\) since both positive residues give \(a=1+z+z^2\)
up to phase by the two Euclidean steps. Larger denominators use (4).

Put \(B=\prod_i\sqrt{1-d(1-1/H_i)}\). Expanding the three factors
of \(B^2\) gives
\[
 r^2-B^2\ge d(1-\textstyle\sum_i1/H_i-2d)>0.48d .
\]
In fact each of the three quadratic contributions in \(B^2\) is
at most \(d^2\) and the cubic contribution is negative. Hence
\(r-B>0.24d\) since \(r+B\le2\). The numerator bracket \(P\) of
the cyclic sum satisfies
\(\delta P=\prod_i(a_i+\delta b_i)-r\prod_i a_i\). Consequently
\[
 |P|\ge (r-B)\prod_i\sqrt{H_i}/\sqrt d
       >0.24\sqrt d\,\prod_i\sqrt{H_i}>1 .
\]
For the last inequality when \(q_1=2\), use
\(\sqrt{H_1}\ge0.99 q_1\) and
\(\sqrt{H_2 H_3}\ge(3/4)q_2 Q\), so the lower bound is at least
\(0.24(0.99)^2(3/4)\cdot6>1\).
Otherwise \(q_1q_2\ge12\) and each \(\sqrt{H_i}\ge7q_i/8\)
suffices. This proves the final base case of the chain argument.

## Verification boundary

[The Lean module](../Proofs/TangleHermitian.lean) imports the existing
two-strand bracket algebra. Theorems
`characters`, `diagonal`, `gram`, `twist` and `rotate` check the
ring identities with conjugate entries supplied separately.
`sum_formula`, `rational_pair` and `attach` give (2) in a linearly
ordered commutative ring on real scalar data. Theorems `chain_start`,
`chain_step` and `chain_closure` check the three numerical steps
of the chain estimate. Complex specialization, the rational input
estimate, topology and induction over diagrams are paper arguments.
